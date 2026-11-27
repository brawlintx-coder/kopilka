"""Локальный сервер копилки: http://localhost:8000

Хранит профили и юзернеймы в SQLite (файл kopilka.db рядом с app.py).
Вход через Google проверяется на сервере, юзернейм уникален для всех аккаунтов.
"""
import io
import json
import os
import re
import secrets
import sqlite3
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import defaultdict, deque
from datetime import datetime, timedelta, timezone
from pathlib import Path

from cryptography.fernet import Fernet, InvalidToken
from flask import Flask, Response, g, jsonify, redirect, request, send_from_directory, session
from PIL import Image, ImageOps, UnidentifiedImageError

ROOT = Path(__file__).resolve().parent
HOST, PORT = "localhost", 8000
DB_PATH = Path(os.environ.get("KOPILKA_DB", ROOT / "kopilka.db"))
BACKUP_DIR = Path(os.environ.get("KOPILKA_BACKUPS", ROOT / "backups"))
BACKUP_KEEP = 7                     # сколько последних копий базы хранить
AVATAR_MAX_UPLOAD = 6 * 1024 * 1024  # максимум для загружаемого файла
AVATAR_SIZE = 256                   # аватар всегда пересохраняется в 256x256
HTTPS = os.environ.get("KOPILKA_HTTPS") == "1"   # включите на боевом сервере с https

USER_RE = re.compile(r"^[a-z][a-z0-9_]{2,19}$")
RESERVED = {"admin", "administrator", "root", "support", "help", "api", "me", "null",
            "undefined", "kopilka", "moderator", "system", "settings", "login", "logout"}


def google_client_id():
    """Client ID берём из переменной окружения или из js/config.js (чтобы не дублировать)."""
    if os.environ.get("GOOGLE_CLIENT_ID"):
        return os.environ["GOOGLE_CLIENT_ID"]
    m = re.search(r"GOOGLE_CLIENT_ID\s*=\s*['\"]([^'\"]+)", (ROOT / "js" / "config.js").read_text("utf-8"))
    return m.group(1) if m else ""


def private_file(path, make):
    """Читает секретный файл; если его нет — создаёт и закрывает права (только владелец)."""
    if not path.exists():
        path.write_text(make())
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass
    return path.read_text().strip()


def secret_key():
    """Ключ для подписи cookie: создаётся один раз и лежит в .secret_key."""
    if os.environ.get("KOPILKA_SECRET"):
        return os.environ["KOPILKA_SECRET"]
    return private_file(ROOT / ".secret_key", lambda: secrets.token_hex(32))


def make_fernet():
    """Ключ шифрования почт в базе: лежит в .db_key (или в KOPILKA_DB_KEY), отдельно от базы."""
    key = os.environ.get("KOPILKA_DB_KEY") or private_file(ROOT / ".db_key", lambda: Fernet.generate_key().decode())
    return Fernet(key.encode())


FERNET = make_fernet()
ENC_PREFIX = "gAAAA"   # так начинается любой токен Fernet


def enc(text):
    return FERNET.encrypt(text.encode()).decode() if text else ""


def dec(token):
    """Расшифровывает почту. Старые незашифрованные значения возвращает как есть."""
    if not token:
        return ""
    if not token.startswith(ENC_PREFIX):
        return token
    try:
        return FERNET.decrypt(token.encode()).decode()
    except InvalidToken:
        return ""   # ключ потерян: почта обновится при следующем входе


app = Flask(__name__, static_folder=None)
app.secret_key = secret_key()
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax",
                  SESSION_COOKIE_SECURE=HTTPS,
                  PERMANENT_SESSION_LIFETIME=timedelta(days=30),
                  MAX_CONTENT_LENGTH=AVATAR_MAX_UPLOAD + 64 * 1024)
Image.MAX_IMAGE_PIXELS = 40_000_000   # защита от «бомб» — огромных картинок, которые съедают память

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    sub        TEXT PRIMARY KEY,                -- id аккаунта Google
    email      TEXT NOT NULL DEFAULT '',
    name       TEXT NOT NULL DEFAULT '',
    picture    TEXT NOT NULL DEFAULT '',
    nick       TEXT,                            -- никнейм (NULL, пока профиль не создан)
    username   TEXT UNIQUE COLLATE NOCASE,      -- юзернейм: уникален среди всех
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL
);
"""

# Новые колонки добавляются к уже существующей базе без потери данных
MIGRATIONS = [
    ("public_id", "ALTER TABLE users ADD COLUMN public_id INTEGER"),          # публичный ID профиля
    ("avatar", "ALTER TABLE users ADD COLUMN avatar BLOB"),                    # загруженная аватарка
    ("avatar_ver", "ALTER TABLE users ADD COLUMN avatar_ver INTEGER NOT NULL DEFAULT 0"),
]


def connect():
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys=ON")
    conn.execute("PRAGMA secure_delete=ON")   # удалённое реально затирается в файле
    conn.execute("PRAGMA busy_timeout=5000")
    return conn


def db():
    if "db" not in g:
        g.db = connect()
    return g.db


@app.teardown_appcontext
def close_db(_):
    conn = g.pop("db", None)
    if conn:
        conn.close()


def new_public_id(conn):
    """Случайный 8-значный ID: по нему нельзя угадать соседние профили и число пользователей."""
    while True:
        pid = 10_000_000 + secrets.randbelow(90_000_000)
        if not conn.execute("SELECT 1 FROM users WHERE public_id=?", (pid,)).fetchone():
            return pid


def lock_files():
    """Файлы базы доступны только владельцу (на Windows вызов безвреден)."""
    for suffix in ("", "-wal", "-shm"):
        try:
            os.chmod(str(DB_PATH) + suffix, 0o600)
        except OSError:
            pass


def init_db():
    conn = connect()
    try:
        conn.execute("PRAGMA journal_mode=WAL")   # устойчивее к сбоям и одновременным запросам
        conn.executescript(SCHEMA)
        cols = {r["name"] for r in conn.execute("PRAGMA table_info(users)")}
        for col, sql in MIGRATIONS:
            if col not in cols:
                conn.execute(sql)
        conn.execute("CREATE UNIQUE INDEX IF NOT EXISTS users_public_id ON users(public_id)")
        # ID для старых профилей
        for r in conn.execute("SELECT sub FROM users WHERE public_id IS NULL").fetchall():
            conn.execute("UPDATE users SET public_id=? WHERE sub=?", (new_public_id(conn), r["sub"]))
        # Почты в базе хранятся зашифрованными; старые открытые значения шифруем один раз
        for r in conn.execute("SELECT sub,email FROM users WHERE email!='' AND email NOT LIKE ?",
                              (ENC_PREFIX + "%",)).fetchall():
            conn.execute("UPDATE users SET email=? WHERE sub=?", (enc(r["email"]), r["sub"]))
        conn.commit()
    finally:
        conn.close()
    lock_files()


def backup_db():
    """Раз в сутки делает копию базы в папку backups/ и хранит последние BACKUP_KEEP штук."""
    BACKUP_DIR.mkdir(exist_ok=True)
    try:
        os.chmod(BACKUP_DIR, 0o700)
    except OSError:
        pass
    files = sorted(BACKUP_DIR.glob("kopilka-*.db"))
    if files and time.time() - files[-1].stat().st_mtime < 20 * 3600:
        return
    dst = BACKUP_DIR / datetime.now().strftime("kopilka-%Y%m%d-%H%M%S.db")
    src, out = connect(), sqlite3.connect(dst)
    try:
        src.backup(out)   # безопасная копия, даже если база сейчас используется
    finally:
        out.close()
        src.close()
    try:
        os.chmod(dst, 0o600)
    except OSError:
        pass
    for old in sorted(BACKUP_DIR.glob("kopilka-*.db"))[:-BACKUP_KEEP]:
        old.unlink(missing_ok=True)


def backup_loop():
    while True:
        time.sleep(6 * 3600)
        try:
            backup_db()
        except Exception as e:   # копия не должна ронять сервер
            print("backup error:", e)


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------- помощники ----------

def verify_google(credential):
    """Проверяет ID-токен Google и возвращает его данные. Бросает ValueError, если токен плохой."""
    url = "https://oauth2.googleapis.com/tokeninfo?" + urllib.parse.urlencode({"id_token": credential})
    try:
        with urllib.request.urlopen(url, timeout=8) as r:
            d = json.load(r)
    except urllib.error.HTTPError:
        raise ValueError("bad token")
    if d.get("aud") != google_client_id() or d.get("iss") not in ("accounts.google.com", "https://accounts.google.com"):
        raise ValueError("wrong audience")
    if not d.get("sub"):
        raise ValueError("no sub")
    return d


def current_user():
    sub = session.get("sub")
    return db().execute("SELECT * FROM users WHERE sub=?", (sub,)).fetchone() if sub else None


def picture_url(row):
    """Своя аватарка важнее фото Google; в ответ попадают только наши пути или https-ссылки."""
    if row["avatar_ver"]:
        return f"/avatar/{row['public_id']}?v={row['avatar_ver']}"
    return row["picture"] if row["picture"].startswith("https://") else ""


def payload(row):
    """Данные для самого владельца аккаунта (почта отдаётся только ему)."""
    return {
        "user": {"sub": row["sub"], "name": row["name"], "email": dec(row["email"]),
                 "picture": picture_url(row), "custom": bool(row["avatar_ver"])},
        "profile": {"id": row["public_id"], "nick": row["nick"], "user": row["username"],
                    "since": row["created_at"]} if row["username"] else None,
    }


def username_status(name, own_sub=None):
    """'invalid' | 'taken' | 'ok'"""
    if not USER_RE.match(name):
        return "invalid"
    if name in RESERVED:
        return "taken"
    row = db().execute("SELECT sub FROM users WHERE username=?", (name,)).fetchone()
    return "taken" if row and row["sub"] != own_sub else "ok"


def json_body():
    data = request.get_json(silent=True)
    return data if isinstance(data, dict) else {}


# ---------- защита API ----------

_hits = defaultdict(deque)
_hits_lock = threading.Lock()


def limited(bucket, limit, per=60):
    """True, если с этого адреса за `per` секунд было больше `limit` запросов в группе `bucket`."""
    key, t = (bucket, request.remote_addr), time.monotonic()
    with _hits_lock:
        q = _hits[key]
        while q and t - q[0] > per:
            q.popleft()
        if len(q) >= limit:
            return True
        q.append(t)
        if len(_hits) > 5000:   # чистим старые записи, чтобы память не росла
            for k in [k for k, v in _hits.items() if not v or t - v[-1] > per]:
                _hits.pop(k, None)
    return False


def too_many():
    r = jsonify(error="rate_limited")
    r.status_code = 429
    r.headers["Retry-After"] = "60"
    return r


@app.before_request
def csrf_guard():
    """Изменяющие запросы принимаются только от нашей страницы (защита от CSRF)."""
    if request.method in ("GET", "HEAD", "OPTIONS") or not request.path.startswith("/api/"):
        return None
    origin = request.headers.get("Origin")
    if origin and urllib.parse.urlparse(origin).netloc != request.host:
        return jsonify(error="forbidden"), 403
    if request.headers.get("X-Requested-With") != "kopilka":   # такой заголовок чужой сайт отправить не может
        return jsonify(error="forbidden"), 403
    return None


@app.errorhandler(413)
def too_large(_):
    return jsonify(error="too_large"), 413


# ---------- API ----------

@app.post("/api/login")
def api_login():
    if limited("login", 10):
        return too_many()
    cred = json_body().get("credential")
    if not isinstance(cred, str) or not cred:
        return jsonify(error="bad_request"), 400
    try:
        info = verify_google(cred)
    except ValueError:
        return jsonify(error="bad_token"), 401
    except (urllib.error.URLError, TimeoutError, OSError):
        return jsonify(error="network"), 502
    t = now()
    for _ in range(5):   # ID случайный; при редком совпадении пробуем другой
        try:
            db().execute(
                """INSERT INTO users(sub,email,name,picture,public_id,created_at,updated_at) VALUES(?,?,?,?,?,?,?)
                   ON CONFLICT(sub) DO UPDATE SET email=excluded.email, name=excluded.name,
                   picture=excluded.picture""",
                (str(info["sub"]), enc(info.get("email", "")), (info.get("name") or info.get("email", ""))[:100],
                 info.get("picture", "")[:500], new_public_id(db()), t, t))
            db().commit()
            break
        except sqlite3.IntegrityError:
            db().rollback()
    else:
        return jsonify(error="server"), 500
    session.clear()
    session.permanent = True
    session["sub"] = str(info["sub"])
    return jsonify(payload(current_user()))


@app.post("/api/logout")
def api_logout():
    session.clear()
    return jsonify(ok=True)


@app.get("/api/me")
def api_me():
    row = current_user()
    if not row:
        return jsonify(error="unauthorized"), 401
    return jsonify(payload(row))


@app.get("/api/username/<name>")
def api_username(name):
    if limited("username", 40):
        return too_many()
    row = current_user()
    status = username_status(name.lower(), row["sub"] if row else None)
    return jsonify(available=status == "ok", reason=None if status == "ok" else status)


@app.put("/api/profile")
def api_profile():
    if limited("profile", 20):
        return too_many()
    row = current_user()
    if not row:
        return jsonify(error="unauthorized"), 401
    data = json_body()
    nick = str(data.get("nick", "")).strip()
    username = str(data.get("user", "")).strip().lower()
    if not 2 <= len(nick) <= 30:
        return jsonify(error="nick"), 400
    status = username_status(username, row["sub"])
    if status == "invalid":
        return jsonify(error="user"), 400
    if status == "taken":
        return jsonify(error="taken"), 409
    try:
        db().execute("UPDATE users SET nick=?, username=?, updated_at=? WHERE sub=?",
                     (nick, username, now(), row["sub"]))
        db().commit()
    except sqlite3.IntegrityError:  # кто-то занял юзернейм между проверкой и записью
        return jsonify(error="taken"), 409
    return jsonify(payload(current_user()))


@app.post("/api/avatar")
def api_avatar_upload():
    if limited("avatar", 8):
        return too_many()
    row = current_user()
    if not row:
        return jsonify(error="unauthorized"), 401
    f = request.files.get("file")
    raw = f.read(AVATAR_MAX_UPLOAD + 1) if f else b""
    if not raw:
        return jsonify(error="bad_image"), 400
    if len(raw) > AVATAR_MAX_UPLOAD:
        return jsonify(error="too_large"), 413
    try:
        img = Image.open(io.BytesIO(raw))
        if img.format not in ("JPEG", "PNG", "WEBP") or getattr(img, "is_animated", False):
            raise ValueError("format")
        img.load()
        img = ImageOps.exif_transpose(img)
        img = ImageOps.fit(img.convert("RGBA"), (AVATAR_SIZE, AVATAR_SIZE), Image.LANCZOS)
        out = io.BytesIO()
        img.save(out, "WEBP", quality=85)   # пересохраняем заново: метаданные и скрытое содержимое пропадают
    except (UnidentifiedImageError, ValueError, OSError, Image.DecompressionBombError):
        return jsonify(error="bad_image"), 400
    db().execute("UPDATE users SET avatar=?, avatar_ver=?, updated_at=? WHERE sub=?",
                 (out.getvalue(), int(time.time()), now(), row["sub"]))
    db().commit()
    return jsonify(payload(current_user()))


@app.delete("/api/avatar")
def api_avatar_delete():
    if limited("avatar", 8):
        return too_many()
    row = current_user()
    if not row:
        return jsonify(error="unauthorized"), 401
    db().execute("UPDATE users SET avatar=NULL, avatar_ver=0, updated_at=? WHERE sub=?", (now(), row["sub"]))
    db().commit()
    return jsonify(payload(current_user()))


@app.get("/api/u/<name>")
def api_public_profile(name):
    """Открытый профиль: ник, юзернейм, ID, аватар, дата. Почты здесь нет. Ищется по @юзернейму или по ID."""
    if limited("public", 60):
        return too_many()
    name = name.strip().lower()
    if name.isdigit() and len(name) <= 9:
        row = db().execute("SELECT * FROM users WHERE public_id=? AND username IS NOT NULL", (int(name),)).fetchone()
    else:
        row = db().execute("SELECT * FROM users WHERE username=?", (name,)).fetchone()
    if not row:
        return jsonify(error="not_found"), 404
    return jsonify(id=row["public_id"], nick=row["nick"], user=row["username"],
                   picture=picture_url(row), since=row["created_at"])


@app.get("/avatar/<int:pid>")
def avatar_file(pid):
    if limited("avatar_get", 240):
        return too_many()
    row = db().execute("SELECT avatar, avatar_ver FROM users WHERE public_id=? AND username IS NOT NULL", (pid,)).fetchone()
    if not row or not row["avatar"]:
        return Response(status=404)
    resp = Response(row["avatar"], mimetype="image/webp")
    resp.headers["Cache-Control"] = "public, max-age=31536000, immutable"   # адрес меняется вместе с ?v=
    resp.headers["Content-Security-Policy"] = "default-src 'none'"
    return resp


# ---------- страницы ----------

@app.before_request
def use_localhost():
    # Google пускает только с адреса, указанного в консоли, поэтому 127.0.0.1 -> localhost
    if request.host.startswith("127.0.0.1"):
        return redirect(request.url.replace("127.0.0.1", HOST, 1))


CSP = "; ".join([
    "default-src 'self'",
    "script-src 'self' https://accounts.google.com/gsi/client",
    "style-src 'self' 'unsafe-inline' https://fonts.googleapis.com https://accounts.google.com/gsi/style",
    "font-src https://fonts.gstatic.com",
    "img-src 'self' data: https:",
    "connect-src 'self' https://accounts.google.com/gsi/ https://open.er-api.com "
    "https://cdn.jsdelivr.net https://api.frankfurter.app",
    "frame-src https://accounts.google.com/gsi/",
    "object-src 'none'",
    "base-uri 'none'",
    "form-action 'self'",
    "frame-ancestors 'none'",
])


@app.after_request
def headers(response):
    # Нужно Google Sign-In при проверке по http://localhost
    response.headers["Referrer-Policy"] = "no-referrer-when-downgrade"
    # Чтобы изменения в файлах (например, в config.js) применялись сразу
    response.headers.setdefault("Cache-Control", "no-store")
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers.setdefault("Content-Security-Policy", CSP)
    if HTTPS:
        response.headers["Strict-Transport-Security"] = "max-age=31536000"
    return response


@app.route("/")
def index():
    return send_from_directory(ROOT, "index.html")


@app.route("/u/<name>")
def public_profile(name):
    return send_from_directory(ROOT, "profile.html")


# Наружу отдаются только папки css и js, сам app.py и база скачать нельзя
@app.route("/css/<path:name>")
def css(name):
    return send_from_directory(ROOT / "css", name)


@app.route("/js/<path:name>")
def js(name):
    return send_from_directory(ROOT / "js", name)


init_db()
backup_db()

if __name__ == "__main__":
    threading.Thread(target=backup_loop, daemon=True).start()
    print(f"Копилка запущена: http://{HOST}:{PORT}")
    app.run(host=HOST, port=PORT)
