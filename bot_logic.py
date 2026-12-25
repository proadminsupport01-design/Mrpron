"""Interactive Telegram Bot logic using ReplyKeyboardMarkup only (no inline buttons)."""

from __future__ import annotations

import asyncio
import contextvars
import base64
import datetime
import html
import io
import json
import logging
import os
import random
import re
import secrets
import signal
import tempfile
import time
import unicodedata
import zipfile
from decimal import Decimal, InvalidOperation
from typing import Any
from urllib.parse import quote

import httpx

from db import BotDatabase
from formatter import boxed_number_block, public_safe_markup, public_safe_text, strip_range_prefix
from mk_catalog import (
    COUNTRY_META,
    DEFAULT_PROVIDER_RATE_BDT,
    MK_CATALOG,
    RANGE_RATES,
    SERVICE_CHOICES,
    country_for_range,
    find_country_by_label,
    flag_for_number,
    format_country_with_flag,
    get_all_services,
    get_countries_for_service,
    get_default_user_rate,
)
from ivas_client import IVASClient, IVASError
from miahsms_client import MiahSMSClient, MiahSMSError
from mk_client import MKNetworkClient, MKNetworkError
from stex_client import DEFAULT_VOLTX_BASE_URL, StexSMSClient, StexSMSError

logger = logging.getLogger("mk-telegram-bot")

# All times shown to Prime/users are Bangladesh time (UTC+6), wherever the
# server runs. Internal provider expiry timestamps stay UTC ISO (…Z).
BDT_TZ = datetime.timezone(datetime.timedelta(hours=6), name="BDT")

_RANGE_BTN_PATTERN = re.compile(r"^(.+?)\s*\(\d+\)$")
_HIDE_BTN_PATTERN = re.compile(r"^[✅🚫]\s+.+?\(([^)]+)\)$")
# "Get Number", "Get Number 5", "Get Number 15" (max 15), "/number 5"
_GET_NUMBER_PATTERN = re.compile(
    r"^(?:𝗚𝗘𝗧\s+𝗡𝗨𝗠𝗕𝗘𝗥|get\s+number|/number)(?:\s+(\d{1,2}))?$",
    re.IGNORECASE,
)
_TRAFFIC_SERVICES = ("Facebook", "Instagram", "Imo", "Discord", "TikTok", "PayPal")
_PICK_SERVICES = SERVICE_CHOICES
_WITHDRAW_METHODS = ("bKash", "Nagad", "Rocket", "Binance")
# The WITHDRAW button appears in the user menu only once the user's balance
# reaches this amount (admins always see it).
WITHDRAW_UNLOCK_BALANCE = 205.0

# ---------------------------------------------------------------------------
# Railway hosting panel + $0.50-step cost alert (Prime, 2026-12-21).
# GraphQL: https://backboard.railway.com/graphql/v2
# Token: RAILWAY_TOKEN (project token -> Project-Access-Token header, or
# workspace/account token -> Authorization: Bearer; both are tried, the one
# that works is remembered) or RAILWAY_API_TOKEN (always Bearer).
# Railway auto-provides RAILWAY_PROJECT_ID / RAILWAY_ENVIRONMENT_ID /
# RAILWAY_SERVICE_ID / RAILWAY_DEPLOYMENT_ID inside the service, so Prime
# only has to add the token. Every call is defensive: any failure returns
# an English error string for the panel and never crashes the bot.
# ---------------------------------------------------------------------------
_RAILWAY_GQL_URL = "https://backboard.railway.com/graphql/v2"
_RAILWAY_AUTH_MODE: str | None = None  # "project" | "bearer" once proven
# Railway list prices (railway.com/pricing): CPU $20/vCPU-month,
# RAM $10/GB-month, volume/backup $0.15/GB-month, egress $0.05/GB.
# A month is counted as 43,200 minutes. CPU_USAGE is vCPU-minutes,
# MEMORY_USAGE_GB / DISK_USAGE_GB / BACKUP_USAGE_GB are GB-minutes,
# NETWORK_TX_GB is egress GB.
_RAILWAY_PRICE_PER_UNIT = {
    "CPU_USAGE": 20.0 / 43200.0,
    "MEMORY_USAGE_GB": 10.0 / 43200.0,
    "DISK_USAGE_GB": 0.15 / 43200.0,
    "BACKUP_USAGE_GB": 0.15 / 43200.0,
    "NETWORK_TX_GB": 0.05,
}
_RAILWAY_MEASUREMENTS = "[CPU_USAGE, MEMORY_USAGE_GB, NETWORK_TX_GB, DISK_USAGE_GB, BACKUP_USAGE_GB]"
RAILWAY_ALERT_STEP_USD = 0.50
RAILWAY_LOG_REFRESH_SECONDS = 5.0
RAILWAY_LOG_SESSION_SECONDS = 600.0  # live log auto-stops after 10 minutes
RAILWAY_LOG_LINES = 20
RAILWAY_METRICS_REFRESH_SECONDS = 15.0  # live RAM/CPU; keeps API calls low
RAILWAY_DAILY_REPORT_HOUR_BDT = 23  # 11:00 PM Asia/Dhaka
_RAILWAY_BAD_STATUSES = {"FAILED", "CRASHED", "REMOVED"}

# Variables Manager + All API Keys inside Prime Hosters (Prime, 2026-12-21):
# every hosting variable auto-shows in the bot, Prime (admin) can show a
# value in the SAME message (auto-hide after 30s), edit/add/delete from
# the bot, changes batch until he taps Deploy Changes. Values are never
# logged or stored in the bot.
_KNOWN_API_KEYS = (
    ("MK_API_KEY", "MK Network"),
    ("IVAS_API_KEY", "IVAS"),
    ("MIAHSMS_API_KEY", "MiahSMS"),
    ("STEX_API_KEY", "STEX"),
    ("VOLTX_API_KEY", "VoltxSMS"),
    ("AI_API_KEY", "AI (Gemini)"),
    ("GITHUB_TOKEN", "GitHub"),
    ("RAILWAY_TOKEN", "Prime Hosters"),
)
_VAR_PROTECTED_EDIT = frozenset({
    "TELEGRAM_BOT_TOKEN", "DATABASE_URL", "RAILWAY_TOKEN",
    "GITHUB_TOKEN", "ADMIN_IDS",
})
_VAR_PROTECTED_DELETE = frozenset({
    "TELEGRAM_BOT_TOKEN", "DATABASE_URL", "RAILWAY_TOKEN", "ADMIN_IDS",
})
# Auto-injected by the hosting platform: shown locked, never editable.
_VAR_AUTO_NAMES = frozenset({
    "PORT", "RAILWAY_PROJECT_ID", "RAILWAY_ENVIRONMENT_ID",
    "RAILWAY_SERVICE_ID", "RAILWAY_DEPLOYMENT_ID", "RAILWAY_PROJECT_NAME",
    "RAILWAY_ENVIRONMENT_NAME", "RAILWAY_SERVICE_NAME",
    "RAILWAY_PUBLIC_DOMAIN", "RAILWAY_PRIVATE_DOMAIN", "RAILWAY_STATIC_URL",
    "RAILWAY_VOLUME_NAME", "RAILWAY_VOLUME_MOUNT_PATH",
    "RAILWAY_REPLICA_ID", "RAILWAY_REPLICA_REGION",
})
# RAILWAY_* names Prime himself sets: editable like normal variables.
_VAR_USER_RAILWAY = frozenset({
    "RAILWAY_TOKEN", "RAILWAY_API_TOKEN", "RAILWAY_CREDIT_TOTAL",
})
_VAR_KNOWN_ENV = (
    "TELEGRAM_BOT_TOKEN", "ADMIN_IDS", "DATABASE_URL", "MK_API_KEY",
    "IVAS_API_KEY", "MIAHSMS_API_KEY", "STEX_API_KEY", "VOLTX_API_KEY",
    "AI_API_KEY", "AI_MODEL", "AI_BASE_URL", "GITHUB_TOKEN", "GITHUB_REPO",
    "GITHUB_BRANCH", "RAILWAY_TOKEN", "BOT_USERNAME", "OTP_GROUP_URL",
    "TELEGRAM_LOG_CHAT_ID", "SUPPORT_CONTACT", "FORCE_JOIN_CHAT_ID",
    "FORCE_JOIN_ENABLED", "MK_API_BASE_URL", "VOLTX_API_BASE_URL",
)
_VAR_PAGE_SIZE = 10
_VAR_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,63}")
_VAR_MASK = "••••••"
_VAR_SHOW_SECONDS = 30.0  # shown value auto-hides after this
_VAR_SHOW_MAX_CHARS = 3000  # display cap inside the Telegram message
_VAR_COPY_MAX_CHARS = 256  # Telegram copy_text button limit


def _var_is_auto(name: str) -> bool:
    return name in _VAR_AUTO_NAMES or (
        name.startswith("RAILWAY_") and name not in _VAR_USER_RAILWAY)


def _railway_env() -> dict[str, Any]:
    try:
        credit_total = float(os.getenv("RAILWAY_CREDIT_TOTAL", "5") or 5)
    except ValueError:
        credit_total = 5.0
    return {
        "token": (os.getenv("RAILWAY_TOKEN", "") or os.getenv("RAILWAY_API_TOKEN", "")).strip(),
        "api_token": os.getenv("RAILWAY_API_TOKEN", "").strip(),
        "project_id": os.getenv("RAILWAY_PROJECT_ID", "").strip(),
        "environment_id": os.getenv("RAILWAY_ENVIRONMENT_ID", "").strip(),
        "service_id": os.getenv("RAILWAY_SERVICE_ID", "").strip(),
        "deployment_id": os.getenv("RAILWAY_DEPLOYMENT_ID", "").strip(),
        "credit_total": credit_total,
    }


def _railway_cost_from_usage(rows: Any) -> float | None:
    """Dollar cost from aggregated usage rows [{measurement, value}]."""
    if not isinstance(rows, list) or not rows:
        return None
    total = 0.0
    seen = False
    for row in rows:
        if not isinstance(row, dict):
            continue
        price = _RAILWAY_PRICE_PER_UNIT.get(str(row.get("measurement") or ""))
        if price is None:
            continue
        try:
            value = float(row.get("value") or 0)
        except (TypeError, ValueError):
            continue
        total += value * price
        seen = True
    return total if seen else None


async def _railway_gql(
    client: httpx.AsyncClient, query: str, variables: dict[str, Any] | None = None
) -> tuple[dict[str, Any] | None, str]:
    """One Prime Hosters GraphQL call. Returns (data, error_text); never raises."""
    global _RAILWAY_AUTH_MODE
    env = _railway_env()
    token = env["token"]
    if not token:
        return None, "RAILWAY_TOKEN is not set."
    if env["api_token"]:
        modes = ["bearer"]
    elif _RAILWAY_AUTH_MODE:
        modes = [_RAILWAY_AUTH_MODE]
    else:
        modes = ["project", "bearer"]
    last_error = "Prime Hosters API error."
    for mode in modes:
        headers = {
            "Content-Type": "application/json",
            "User-Agent": "Mozilla/5.0 (MRPrimeNumberBot)",
        }
        if mode == "project":
            headers["Project-Access-Token"] = token
        else:
            headers["Authorization"] = f"Bearer {token}"
        try:
            resp = await client.post(
                _RAILWAY_GQL_URL,
                json={"query": query, "variables": variables or {}},
                headers=headers,
                timeout=20.0,
            )
        except Exception as exc:  # network problem: same for both modes
            return None, f"Prime Hosters API unreachable: {exc}"
        try:
            payload = resp.json()
        except Exception:
            payload = {}
        errors = payload.get("errors") if isinstance(payload, dict) else None
        if resp.status_code == 200 and isinstance(payload, dict) and payload.get("data") is not None and not errors:
            _RAILWAY_AUTH_MODE = mode
            return payload["data"], ""
        if errors:
            last_error = str(errors[0].get("message") or last_error)
        elif resp.status_code != 200:
            last_error = f"Prime Hosters API HTTP {resp.status_code}."
        # Auth-looking failure: try the other header mode once.
        low = last_error.lower()
        if not any(word in low for word in ("not authorized", "unauthorized", "invalid token", "authentication")):
            if isinstance(payload, dict) and payload.get("data") is not None:
                _RAILWAY_AUTH_MODE = mode
                return payload["data"], last_error
            return None, last_error
    return None, last_error


# ---------------------------------------------------------------------------
# Bot Update via GitHub (Prime, 2026-12-21): admin sends a zip/.py file in
# the bot, bot validates it and commits to GitHub in ONE commit, hosting
# auto-deploys and the Prime Hosters deploy watcher confirms. The GitHub
# token comes ONLY from the GITHUB_TOKEN environment variable: it is never
# accepted in chat, stored in the database, or written to logs/messages.
# ---------------------------------------------------------------------------
_BOT_UPDATE_ALLOWED_FILES = frozenset({
    "app.py", "bot_logic.py", "db.py", "formatter.py", "mk_catalog.py",
    "mk_client.py", "ivas_client.py", "miahsms_client.py", "stex_client.py",
    "voltx_client.py", "requirements.txt", "Procfile",
})
_BOT_UPDATE_MAX_ZIP_BYTES = 5 * 1024 * 1024
_BOT_UPDATE_MAX_FILE_BYTES = 2 * 1024 * 1024
_BOT_UPDATE_MAX_TOTAL_BYTES = 10 * 1024 * 1024
_BOT_UPDATE_MAX_FILES = 12
_BOT_UPDATE_PENDING_SECONDS = 600.0
_GITHUB_API_BASE = "https://api.github.com"


def _bot_update_env() -> dict[str, str]:
    return {
        "token": os.getenv("GITHUB_TOKEN", "").strip(),
        "repo": (os.getenv("GITHUB_REPO", "").strip() or "adminmithu/nmbt"),
        "branch": (os.getenv("GITHUB_BRANCH", "").strip() or "main"),
    }


def _bot_update_validate_files(items: list[tuple[str, bytes]]) -> tuple[dict[str, bytes], str]:
    """Validate (name, content) pairs. Returns (files, error_text)."""
    if not items:
        return {}, "No files found. Send a zip or a .py file."
    if len(items) > _BOT_UPDATE_MAX_FILES:
        return {}, f"Too many files ({len(items)}). Maximum is {_BOT_UPDATE_MAX_FILES}."
    files: dict[str, bytes] = {}
    total = 0
    for name, data in items:
        clean = str(name or "").replace("\\", "/").strip()
        if not clean or clean.startswith("/") or ".." in clean.split("/") or "/" in clean:
            return {}, f"Rejected: <code>{html.escape(clean or '(empty)')}</code> — files must be at the root, no folders."
        if clean in (".env", "bot.db") or clean.endswith((".db", ".env")):
            return {}, f"Rejected: <code>{html.escape(clean)}</code> must never be uploaded."
        if clean not in _BOT_UPDATE_ALLOWED_FILES:
            return {}, (f"Rejected: <code>{html.escape(clean)}</code> is not an allowed bot file.\n"
                        "Allowed: " + ", ".join(sorted(_BOT_UPDATE_ALLOWED_FILES)))
        if clean in files:
            return {}, f"Rejected: duplicate file <code>{html.escape(clean)}</code>."
        if not data:
            return {}, f"Rejected: <code>{html.escape(clean)}</code> is empty."
        if len(data) > _BOT_UPDATE_MAX_FILE_BYTES:
            return {}, f"Rejected: <code>{html.escape(clean)}</code> is larger than 2 MB."
        total += len(data)
        if total > _BOT_UPDATE_MAX_TOTAL_BYTES:
            return {}, "Rejected: total file size is too large (maximum 10 MB)."
        if clean.endswith(".py"):
            try:
                compile(data, clean, "exec")
            except SyntaxError as exc:
                return {}, (f"Rejected: <code>{html.escape(clean)}</code> has a syntax error "
                            f"at line {exc.lineno or '?'}: {html.escape(str(exc.msg))}")
            except (ValueError, MemoryError):
                return {}, f"Rejected: <code>{html.escape(clean)}</code> could not be checked."
        elif clean == "requirements.txt":
            try:
                lines = data.decode("utf-8").splitlines()
            except UnicodeDecodeError:
                return {}, "Rejected: <code>requirements.txt</code> is not plain text."
            for line in lines:
                item = line.strip()
                if not item or item.startswith("#"):
                    continue
                if item.startswith("-") or "://" in item or item.startswith("git+"):
                    return {}, "Rejected: <code>requirements.txt</code> may only list package names."
                if not re.fullmatch(r"[A-Za-z0-9_.-]+(\[[A-Za-z0-9_,.-]+\])?\s*([<>=!~]=?[^;\s]+)?\s*(;.*)?", item):
                    return {}, f"Rejected: bad line in <code>requirements.txt</code>: <code>{html.escape(item[:60])}</code>"
        elif clean == "Procfile":
            try:
                text = data.decode("utf-8")
            except UnicodeDecodeError:
                return {}, "Rejected: <code>Procfile</code> is not plain text."
            if not any(line.strip().startswith("web:") for line in text.splitlines()):
                return {}, "Rejected: <code>Procfile</code> must contain a <code>web:</code> line."
        files[clean] = data
    return files, ""


def _bot_update_extract(filename: str, data: bytes) -> tuple[dict[str, bytes], str]:
    """Turn an uploaded zip/single file into validated bot files."""
    name = str(filename or "").replace("\\", "/").strip()
    base = name.rsplit("/", 1)[-1]
    if base.lower().endswith(".zip"):
        if len(data) > _BOT_UPDATE_MAX_ZIP_BYTES:
            return {}, "Rejected: zip file is larger than 5 MB."
        try:
            archive = zipfile.ZipFile(io.BytesIO(data))
            infos = [i for i in archive.infolist() if not i.is_dir()]
        except (zipfile.BadZipFile, OSError):
            return {}, "Rejected: this is not a valid zip file."
        if not infos:
            return {}, "Rejected: the zip file is empty."
        if len(infos) > _BOT_UPDATE_MAX_FILES:
            return {}, f"Rejected: too many files in zip ({len(infos)}). Maximum is {_BOT_UPDATE_MAX_FILES}."
        items: list[tuple[str, bytes]] = []
        total = 0
        for info in infos:
            if info.flag_bits & 0x1:
                return {}, "Rejected: password-protected zip files are not accepted."
            if info.file_size > _BOT_UPDATE_MAX_FILE_BYTES:
                return {}, f"Rejected: <code>{html.escape(info.filename)}</code> is larger than 2 MB."
            total += info.file_size
            if total > _BOT_UPDATE_MAX_TOTAL_BYTES:
                return {}, "Rejected: uncompressed size is too large (maximum 10 MB)."
            if info.file_size > 1024 * 1024 and info.compress_size and info.file_size / info.compress_size > 100:
                return {}, "Rejected: zip compression looks unsafe."
            try:
                items.append((info.filename, archive.read(info)))
            except (zipfile.BadZipFile, RuntimeError, OSError):
                return {}, f"Rejected: could not read <code>{html.escape(info.filename)}</code> from the zip."
        return _bot_update_validate_files(items)
    if "/" in name or ".." in name.split("/"):
        return {}, "Rejected: send the file directly, not from a folder path."
    return _bot_update_validate_files([(base, data)])


def _github_error_text(status: int, payload: Any) -> str:
    detail = ""
    if isinstance(payload, dict):
        detail = str(payload.get("message") or "")[:160]
    if status == 401:
        return "GitHub token is wrong or expired. Create a new token and update GITHUB_TOKEN in Railway Variables."
    if status == 403:
        return "GitHub refused the upload (403). The token needs Contents: Read and write permission for the nmbt repo only."
    if status == 404:
        return "GitHub repo or branch not found (404). Check GITHUB_REPO / GITHUB_BRANCH and that the token can access the nmbt repo."
    if status == 409:
        return "GitHub conflict (409): the branch changed during upload. Please send the file again."
    if status == 422:
        return f"GitHub rejected the commit (422). {html.escape(detail)}".strip()
    return f"GitHub upload failed (HTTP {status}). {html.escape(detail)}".strip()


async def _github_commit_files(
    client: httpx.AsyncClient, files: dict[str, bytes], token: str, repo: str, branch: str
) -> tuple[bool, str]:
    """Commit all files to GitHub in ONE commit via the Git Data API.
    Returns (ok, message). The token is only used in the auth header."""
    if not token:
        return False, "GITHUB_TOKEN is not set in Railway Variables."
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo or ""):
        return False, "GITHUB_REPO is not valid. Use the format owner/repo."
    if not branch or any(c in branch for c in " ~^:?*[\\") or ".." in branch:
        return False, "GITHUB_BRANCH is not valid."
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "MRPrimeNumberBot",
    }
    base = f"{_GITHUB_API_BASE}/repos/{repo}"

    async def call(method: str, url: str, payload: dict[str, Any] | None = None):
        resp = await client.request(method, url, json=payload, headers=headers, timeout=30.0)
        try:
            body = resp.json()
        except Exception:
            body = {}
        return resp.status_code, body

    try:
        status, ref = await call("GET", f"{base}/git/ref/heads/{quote(branch, safe='/')}")
        if status != 200:
            return False, _github_error_text(status, ref)
        head_sha = str(((ref.get("object") or {}).get("sha")) or "")
        if not head_sha:
            return False, "GitHub branch head could not be read."
        status, head_commit = await call("GET", f"{base}/git/commits/{head_sha}")
        if status != 200:
            return False, _github_error_text(status, head_commit)
        base_tree = str(((head_commit.get("tree") or {}).get("sha")) or "")
        tree_items = []
        for name in sorted(files):
            status, blob = await call("POST", f"{base}/git/blobs", {
                "content": base64.b64encode(files[name]).decode("ascii"),
                "encoding": "base64",
            })
            if status not in (200, 201) or not blob.get("sha"):
                return False, _github_error_text(status, blob)
            tree_items.append({"path": name, "mode": "100644", "type": "blob", "sha": blob["sha"]})
        status, tree = await call("POST", f"{base}/git/trees",
                                  {"base_tree": base_tree, "tree": tree_items})
        if status not in (200, 201) or not tree.get("sha"):
            return False, _github_error_text(status, tree)
        when = datetime.datetime.now(BDT_TZ).strftime("%Y-%m-%d %I:%M %p BDT")
        status, commit = await call("POST", f"{base}/git/commits", {
            "message": f"Bot Update via MR Prime Number bot ({when}): " + ", ".join(sorted(files)),
            "tree": tree["sha"],
            "parents": [head_sha],
        })
        if status not in (200, 201) or not commit.get("sha"):
            return False, _github_error_text(status, commit)
        status, updated = await call("PATCH", f"{base}/git/refs/heads/{quote(branch, safe='/')}",
                                     {"sha": commit["sha"], "force": False})
        if status != 200:
            return False, _github_error_text(status, updated)
        return True, str(commit["sha"])[:7]
    except Exception as exc:  # network etc.: never leak headers/token
        logger.warning("GitHub Bot Update upload failed: %s", type(exc).__name__)
        return False, "GitHub could not be reached. Please try again."

_FAKE_NAME_POOLS: tuple[tuple[str, tuple[str, ...], tuple[str, ...]], ...] = (
    (
        "🇦🇪 Arabic",
        ("مها", "حبيب", "نور", "سارة", "عمر", "فاطمة", "علي", "ليلى", "أحمد", "مريم", "خالد", "زينب", "يوسف", "هدى"),
        ("حسن", "العتيبي", "المنصور", "الحربي", "الزهراني", "القحطاني", "الشمري", "السيد", "محمود", "إبراهيم", "سالم", "ناصر"),
    ),
    (
        "🇺🇸 English",
        ("Liam", "Olivia", "Noah", "Emma", "Ethan", "Sophia", "Mason", "Ava", "Lucas", "Mia", "James", "Chloe"),
        ("Carter", "Bennett", "Parker", "Brooks", "Hayes", "Foster", "Reed", "Morgan", "Cooper", "Bailey", "Walker", "Price"),
    ),
    (
        "🇫🇷 French",
        ("Lucas", "Camille", "Léo", "Chloé", "Gabriel", "Manon", "Louis", "Léa", "Hugo", "Inès", "Arthur", "Jade"),
        ("Martin", "Bernard", "Dubois", "Moreau", "Laurent", "Simon", "Lefèvre", "Girard", "Roux", "Fournier", "Mercier", "Blanc"),
    ),
    (
        "🇪🇸 Spanish",
        ("Mateo", "Sofía", "Santiago", "Valentina", "Diego", "Lucía", "Alejandro", "Camila", "Daniel", "Valeria", "Hugo", "Paula"),
        ("García", "Rodríguez", "Martínez", "López", "González", "Pérez", "Sánchez", "Ramírez", "Torres", "Flores", "Rivera", "Díaz"),
    ),
    (
        "🇮🇩 Indonesian",
        ("Rizky", "Putri", "Aditya", "Siti", "Dimas", "Aulia", "Fajar", "Nadia", "Bagas", "Dewi", "Ilham", "Rani"),
        ("Pratama", "Saputra", "Wijaya", "Santoso", "Kusuma", "Hidayat", "Nugroho", "Ramadhan", "Siregar", "Setiawan", "Utama", "Lestari"),
    ),
    (
        "🇹🇷 Turkish",
        ("Emre", "Zeynep", "Yusuf", "Elif", "Kerem", "Defne", "Mert", "Aslı", "Can", "Ece", "Burak", "Nehir"),
        ("Yılmaz", "Kaya", "Demir", "Şahin", "Çelik", "Yıldız", "Aydın", "Öztürk", "Arslan", "Doğan", "Koç", "Kurt"),
    ),
    (
        "🇷🇺 Russian",
        ("Алексей", "Анна", "Дмитрий", "Мария", "Иван", "Елена", "Максим", "Ольга", "Сергей", "Наталья", "Артём", "Дарья"),
        ("Иванов", "Смирнов", "Кузнецов", "Попов", "Соколов", "Лебедев", "Козлов", "Новиков", "Морозов", "Волков", "Зайцев", "Павлов"),
    ),
    (
        "🇧🇩 Bengali",
        ("আরিফ", "তানিয়া", "রাফি", "নুসরাত", "সাকিব", "মিম", "তাহমিদ", "সাদিয়া", "নাফিস", "জেরিন", "ইমরান", "ফারহানা"),
        ("আহমেদ", "রহমান", "ইসলাম", "খান", "হোসেন", "চৌধুরী", "মাহমুদ", "হাসান", "করিম", "সরকার", "তালুকদার", "আলী"),
    ),
)


def _build_fake_name_card(header: str = "") -> tuple[str, dict[str, Any]]:
    lang_label, first_pool, last_pool = secrets.choice(_FAKE_NAME_POOLS)
    first_name = secrets.choice(first_pool)
    last_name = secrets.choice(last_pool)
    full_name = f"{first_name} {last_name}"
    text = "\n".join([
        header or "👑 <b>Fake Name</b> 👑\n━━━━━━━━━━━━━━",
        f"👤 <b>Name:</b> {html.escape(full_name)}",
        f"🌐 <b>Language:</b> {html.escape(lang_label)}",
        "👇 Tap a button below to copy.",
    ])
    markup = {
        "inline_keyboard": [
            [{"text": f"📋 Copy: {full_name}", "copy_text": {"text": full_name}, "style": "success"}],
            [{"text": f"👤 {first_name}", "copy_text": {"text": first_name}, "style": "primary"},
             {"text": f"👤 {last_name}", "copy_text": {"text": last_name}, "style": "primary"}],
            [{"text": "🔄 New Name", "callback_data": "fake_name_next", "style": "success"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
    }
    return text, markup

_TWO_DIGIT_CC = {
    "20", "27", "30", "31", "32", "33", "34", "36", "39", "40", "41", "43", "44",
    "45", "46", "47", "48", "49", "51", "52", "53", "54", "55", "56", "57", "58",
    "60", "61", "62", "63", "64", "65", "66", "81", "82", "84", "86", "90", "91",
    "92", "93", "94", "95", "98",
}


def _strip_country_code(number: str) -> str:
    """Remove leading international country code from a phone number."""
    digits = number.strip().lstrip("+")
    if len(digits) <= 7:
        return digits
    if digits[0] in ("1", "7") and len(digits) >= 10:
        return digits[1:]
    if digits[:2] in _TWO_DIGIT_CC and len(digits) >= 9:
        return digits[2:]
    if len(digits) >= 9:
        return digits[3:]
    return digits


def _parse_admin_ids(raw: str) -> set[int]:
    ids: set[int] = set()
    for part in raw.split(","):
        part = part.strip()
        if part.lstrip("-").isdigit():
            ids.add(int(part))
    return ids


# Premium (custom) emoji IDs from MiahSMS V5 format (Prime, 2026-12-20).
# Telegram custom emoji: <tg-emoji> in HTML message text only. Buttons
# keep their original emoji/flag in the label (icon_custom_emoji_id did
# not render live, 2026-12-20). If the bot account cannot use them,
# tg_call falls back to the normal-emoji payload automatically.
_PE_EMOJI_ID = {'📞': '5382357040008021292', '💰': '6233367447789899509', '💵': '6233367447789899509', '💸': '6233367447789899509', '🏆': '5280769763398671636', '💬': '5253742260054409879', '📩': '5253742260054409879', '⚙️': '5341715473882955310', '⚙': '5341715473882955310', '🚫': '5420323339723881652', '⛔': '5420323339723881652', '✅': '6298670698948724690', '🔓': '6298670698948724690', '❌': '5420130255174145507', '🔙': '5267490665117275176', '◀️': '5267490665117275176', '◀': '5267490665117275176', '📡': '5355102594886833928', '📢': '6215074610845585917', '⏳': '6217721388736712699', '🎁': '5970074171449808121', '🔗': '5271604874419647061', '🔄': '5402186569006210455', '🗑️': '5422557736330106570', '🗑': '5422557736330106570', '➕': '5397916757333654639', '📊': '5231200819986047254', '📈': '5231200819986047254', '👋': '5247133031235329609', '🔜': '5440621591387980068', '❓': '6113685078825505075', '👇': '5231102735817918643', '⚠': '5395358455768837479', '💝': '5192879906295397710', '⭕': '5188699696230573320', '🤑': '5310177404474390190', '💳': '5999336376342940892', '⌛': '5386367538735104399', '👤': '5249053508681883137', '👛': '5215420556089776398', '📥': '5443127283898405358', '📆': '5199740957636970134', '➡': '6269085886177087845', '🎄': '6266905086467773719', '✏': '5395444784611480792', '✍': '4951897026552922930', '😽': '6127238488078163452', '⏰': '5348236797606379943', '🔔': '5458603043203327669', '💱': '5402186569006210455', '🟢': '5416081784641168838', 'ℹ': '5334544901428229844', '🎉': '6267117038808870117', '🌐': '6206141766064674936', '🆔': '5841276284155467413', '🔑': '5256248974767046755', '🔐': '6114136544312824398', '🔧': '5341715473882955310', '🌍': '5780471598922337683', '🌎': '6206141766064674936', '🌏': '6206141766064674936', '🗝': '5256248974767046755', '📅': '5199740957636970134', '📝': '5192739271886282680', '👥': '5249053508681883137', '😒': '5334763399299506604', '🖥': '5334880948259427772', '🌟': '5337102391244263212', '🕓': '5336983442125001376', '❔': '5336850036145823599', '🔥': '5337267511261960341', '🔢': '5352862640592949843', '📁': '5352721946054268944', '🚀': '5352597830089347330', '📍': '5352922460897452503', '🔤': '5352727417842606016', '📣': '5352980533150259581', '📤': '5353001161878182134', '✨': '5352552689983067014', '🔹': '5352638632278660622', '🎙': '5355102594886833928', '📴': '5352974971167611327', '📱': '5337132498965010628', '🫂': '5420145051336485498', '🏢': '5420156334215565595', '🛡': '5190447043545438788', '🤝': '5192805934073685937', '👀': '5190645917711114179', '🕹': '5193100774988617665', '🧪': '5190781475468915802', '🎨': '5190751148704833975', '📂': '5257969839313526622', '📌': '5318986077455795572', '🔍': '5463352748751753567', '📶': '5429353834881261942', '🚦': '5429571662737611814', '🔸': '5429576112323732785', '➖': '5870818207383686839', '🥇': '5440539497383087970', '🥈': '5447203607294265305', '🥉': '5453902265922376865', '🏠': '5416041192905265756', '⬆': '5244837092042750681', '⬇': '5246762912428603768', '🛑': '5956074558044770726', '🆓': '5406756500108501710', '🇺🇸': '5913463998522592692', '🇺🇦': '5911406692007941050', '🇵🇱': '5913550391789752571', '🇰🇿': '5913724621433082323', '🇨🇳': '5913779335021466780', '🇦🇿': '5911197578640233518', '🇪🇺': '5911106310585193018', '🇦🇲': '5913272455866093666', '🇷🇺': '5913274246867456342', '🇺🇿': '5911051846104912282', '🇩🇪': '5911096835887337583', '🇯🇵': '5913293711659241040', '🇹🇷': '5910995113881901195', '🇧🇾': '5911011185649521599', '🇬🇧': '5913443365499703513', '🇮🇳': '5913754823643107921', '🇧🇷': '5911148568768418614', '🇿🇲': '5913564754160389778', '🇾🇪': '5913346492512341993', '🇻🇳': '5913428887164949581', '🇨🇲': '5911172109484167745', '🇨🇮': '5222233374948602940', '🇲🇬': '5913766918271012920', '🇷🇴': '5913460373570195273', '🇨🇫': '5913443245240619222', '🇹🇬': '5913423260757790970', '🇧🇯': '5913735869952430547', '🇸🇱': '5911210450657218661', '🇧🇩': '5911365056594973179', '🇰🇷': '5913371673905598425', '🇬🇶': '5911306279967529251', '🇬🇱': '5292014752283774878', '🇫🇴': '5296469342039327674', '🇧🇳': '5911336409163109113', '🇧🇬': '5294329219965272288', '🇧🇫': '5913407764515786948', '🇪🇷': '5433723401464198287', '🇲🇼': '5433968339154122439', '🇲🇷': '5433859405898594234', '🇳🇷': '5434131139889478358', '🇸🇦': '4985897134424328239', '🇹🇴': '5433640100573491806', '🇹🇻': '5433684690923961019', '🇹🇼': '5366187256937726720', '🇭🇰': '5292166459118606932', '🇲🇴': '6323557758096377611', '🇨🇺': '5431551436502611633', '🇰🇵': '5434142701941437163', '🇻🇪': '5434009132753499322', '🇸🇾': '5433910876786670092', '🇲🇲': '5433666360003540231', '🇳🇮': '5334807849418003620', '🇬🇳': '5913471858312744319', '🇰🇪': '5222279743415531561', '🇻🇦': '5911211932420938860', '🇻🇺': '5913511535220625585', '🇺🇾': '5913623088406204470', '🇦🇪': '5913726554168365343', '🇺🇬': '5913488939397681980', '🇹🇲': '5913315521503170180', '🇹🇳': '5911332947419468671', '🇹🇹': '5911228635548750294', '🇹🇭': '5913617968805187987', '🇹🇿': '5911418949844603556', '🇹🇯': '5911287639809463107', '🇨🇭': '5913271227505448072', '🇸🇪': '5911156510162949403', '🇸🇿': '5913374525763883286', '🇸🇷': '5913275539652611719', '🇸🇩': '5911387497799094470', '🇪🇸': '5911193287967904547', '🇱🇰': '5911293163137406640', '🇸🇸': '5911406262511211744', '🇿🇦': '5911203119148044594', '🇸🇴': '5911397852965244436', '🇸🇧': '5911482712929080608', '🇸🇮': '5913431983836368644', '🇸🇰': '5913751666842145020', '🇸🇬': '5911531460808051849', '🇸🇨': '5911185183364616913', '🇷🇸': '5913592598433369871', '🇸🇳': '5910995302860461643', '🇸🇹': '5913574331937462345', '🇸🇲': '5913587968458625465', '🇼🇸': '5913325971158602854', '🇰🇳': '5913691898077253637', '🇻🇨': '5911318941531116255', '🇱🇨': '5911243659344351824', '🇵🇸': '5913684768431541668', '🇷🇼': '5911455229433352234', '🇶🇦': '5911260864983339619', '🇵🇷': '5911504350974317480', '🇵🇹': '5911023653939581472', '🇵🇭': '5911268638874145162', '🇵🇪': '5911207993935925780', '🇵🇾': '5911014265141072316', '🇵🇬': '5911107251183030903', '🇵🇦': '5913428968769327174', '🇵🇼': '5911283903187915549', '🇵🇰': '5913705895375672082', '🇴🇲': '5913570801474343473', '🇳🇴': '5913617397574537046', '🇳🇬': '5911143844304393105', '🇳🇪': '5911270086278124251', '🇳🇿': '5913640044937089340', '🇳🇱': '5913367645226275100', '🇳🇵': '5913496520014958723', '🇳🇦': '5911108535378252443', '🇲🇿': '5911333419865871464', '🇲🇦': '5911482111633658301', '🇲🇪': '5913239436157522151', '🇲🇳': '5911041383564580038', '🇲🇨': '5911245347266500057', '🇲🇩': '5913456847402045950', '🇲🇻': '5913501399097806832', '🇲🇱': '5911305266355245916', '🇲🇹': '5911023714069123567', '🇧🇲': '5913680005312811090', '🇲🇶': '5911378005921370347', '🇲🇭': '5913235935759175692', '🇲🇺': '5913291113204027321', '🇲🇽': '5913687302462246518', '🇫🇲': '5911271104185373336', '🇲🇾': '5913654360063087453', '🇲🇰': '5913394029210374721', '🇱🇺': '5913390842344640293', '🇱🇹': '5911172315642597775', '🇱🇮': '5911166650580734660', '🇱🇾': '5911236989260140996', '🇱🇷': '5913324167272337727', '🇰🇮': '5911294443037660118', '🇽🇰': '5911433681582429010', '🇰🇼': '5913290705182134003', '🇰🇬': '5911202161370337549', '🇱🇦': '5913718526874489279', '🇱🇻': '5913738489882480243', '🇱🇧': '5911504273664905447', '🇱🇸': '5911059881988723711', '🇮🇩': '5913479361620611038', '🇮🇷': '5911308891307643032', '🇮🇶': '5911382442622587735', '🇮🇪': '5913440715504881532', '🇮🇱': '5911471936856134692', '🇮🇹': '5913688444923547525', '🇯🇲': '5913232280742006526', '🇯🇴': '5913234136167878475', '🇮🇸': '5911047899029967246', '🇭🇺': '5913767635530551104', '🇭🇳': '5911406889576436289', '🇭🇹': '5913459789454643194', '🇬🇾': '5913579412883771480', '🇬🇼': '5911398694778836149', '🇬🇹': '5913324858762072330', '🇬🇩': '5913228063084121946', '🇬🇷': '5911210399117611448', '🇬🇭': '5913391155877252952', '🇬🇪': '5913434771270144023', '🇬🇲': '5913657267755945883', '🇬🇦': '5911037896051137264', '🇫🇷': '5913605586414473124', '🇫🇮': '5911041344909873378', '🇫🇯': '5911393832875856716', '🇪🇹': '5911078333168227043', '🇩🇴': '5911152099231536123', '🇩🇲': '5911377121158107430', '🇩🇯': '5911407709915190157', '🇩🇰': '5911206009661034712', '🇨🇾': '5911023550860366409', '🇨🇷': '5911261745451635030', '🇨🇬': '5911338788574990168', '🇨🇩': '5913770362834783827', '🇰🇲': '5911338582416560604', '🇰🇭': '5913699998385573485', '🇨🇦': '5913623736946265914', '🇨🇻': '5913571501554012193', '🇹🇩': '5913299849167507310', '🇨🇿': '5911198691036764307', '🇨🇱': '5911470957603592832', '🇨🇴': '5913773060074246009', '🇧🇮': '5913766441529642752', '🇧🇼': '5911513782722499475', '🇧🇦': '5913700002680541032', '🇧🇴': '5913638795101606133', '🇧🇹': '5913236734623093021', '🇦🇷': '5913573356979884082', '🇦🇺': '5913632326880858455', '🇦🇹': '5911338831524664592', '🇧🇸': '5911451643135660214', '🇧🇭': '5913581663446634403', '🇧🇧': '5911016996740272263', '🇧🇪': '5913529642802745141', '🇧🇿': '5913355005137522807', '🇦🇬': '5913389025573475085', '🇦🇴': '5913753316109586411', '🇦🇩': '5911314702398396902', '🇩🇿': '5913782968563800236', '🇦🇱': '5911357458797826163', '🇿🇼': '5911092502265336396', '🇪🇬': '5913694831539916769', '🇪🇨': '5911273865849347408', '🇪🇪': '5910986042910969906', '🇭🇷': '5913692684056269311', '🇦🇫': '5913492040364068694', '🇸🇻': '5913238624408703010'}
_PE_NAME_ID = {'telegram': '5271801931814165886', 'instagram': '5269682734820777950', 'facebook': '5269427536453984598', 'tiktok': '5271527792641595125', 'x': '5269500885905468781', 'whatsapp': '5271536803482981220', 'discord': '5807892405306791778', 'uber': '5298715455316303708', 'up': '5244837092042750681', 'down': '5246762912428603768', 'add': '5397916757333654639', 'setting': '5341715473882955310', '1st': '5440539497383087970', '2st': '5447203607294265305', '3rd': '5453902265922376865', 'free': '5406756500108501710', 'msg': '5253742260054409879', 'chain_icon': '5271604874419647061', 'status': '5231200819986047254', 'home': '5416041192905265756', 'gift_box': '5970074171449808121', 'delete': '5422557736330106570', 'refer_btn': '5420396762189831222', 'get_number_btn': '5382357040008021292', 'cross': '5420130255174145507', 'stop': '5956074558044770726', 'ban': '5420323339723881652', 'done': '6298670698948724690', 'nagad': '5352985330628730418', 'bkash': '5348469219761626211', 'rocket': '5346042941196507141', 'binance': '5348212415077064131', 'live': '5355102594886833928', 'channel': '6215074610845585917', 'admin': '5350396951407895212', 'waiting': '6217721388736712699', 'back': '5267490665117275176', 'leader_board': '5280769763398671636', 'money': '6233367447789899509', 'change_number': '5402186569006210455', 'google': '5429558795015593080', 'microsoft': '5979047775470358891', 'snapchat': '5429398137468919845', 'amazon': '5431358656895568355', 'viber': '5429470576387335368', 'twitter': '5431899135580087595', 'netflix': '5431641055290235797', 'spotify': '5429235839244739644', 'chatgpt': '5429503209548847635', 'imo': '5431378937731129128', 'wallet': '5429105001655999635', 'support': '5303138782004924588', 'withdraw': '5445221832074483553', 'traffic': '5429571662737611814', 'invite': '5384394344859974865'}
_PE_KEYWORDS = (
    ('get number', 'get_number_btn'), ('change number', 'change_number'),
    ('instagram', 'instagram'), ('facebook', 'facebook'), ('tiktok', 'tiktok'),
    ('whatsapp', 'whatsapp'), ('telegram', 'telegram'), ('discord', 'discord'),
    ('imo', 'imo'), ('viber', 'viber'), ('paypal', 'wallet'), ('support', 'support'),
    ('withdraw', 'withdraw'), ('bkash', 'bkash'), ('nagad', 'nagad'),
    ('rocket', 'rocket'), ('binance', 'binance'), ('admin', 'admin'),
    ('back', 'back'), ('delete', 'delete'), ('otp group', 'channel'),
)
_PE_SORTED = sorted(_PE_EMOJI_ID, key=len, reverse=True)


def _pe_transform_text(text: str) -> str:
    if not text or '<tg-emoji' in text:
        return text
    # Never put <tg-emoji> inside <pre>/<code> (centered number block):
    # Telegram rejects nested formatting there.
    parts = re.split(r'(<pre>.*?</pre>|<code>.*?</code>)', text, flags=re.DOTALL)
    out_parts = []
    for part in parts:
        if part.startswith(('<pre>', '<code>')):
            out_parts.append(part)
            continue
        for emo in _PE_SORTED:
            if emo in part:
                part = part.replace(emo, f'<tg-emoji emoji-id="{_PE_EMOJI_ID[emo]}">{emo}</tg-emoji>')
        out_parts.append(part)
    return ''.join(out_parts)


def _pe_transform_markup(markup):
    # Live bug 2026-12-20: Telegram accepted icon_custom_emoji_id but did
    # not render the icon, and stripping the emoji from the label hid
    # country flags (Nigeria/Burundi/...) and menu emoji. Buttons must
    # always keep their original emoji/flag in the text; premium emoji
    # transform applies to message text only (_pe_transform_text).
    return markup

_MENU_BUTTONS = (
    ("get_number", "📞 𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "success"),
    ("my_profile", "👤 𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "primary"),
    ("custom_number", "🔢 𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "primary"),
    ("fake_name", "🎭 𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "primary"),
    ("support", "💬 𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "success"),
)


_MENU_ALL_BUTTONS = (
    ("get_number", "📞 𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "success"),
    ("my_profile", "👤 𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "primary"),
    ("withdraw", "💸 𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "success"),
    ("custom_number", "🔢 𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "primary"),
    ("fake_name", "🎭 𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "primary"),
    ("support", "💬 𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "success"),
)
_MENU_CANONICAL = {
    "get_number": "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "my_profile": "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘",
    "withdraw": "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "custom_number": "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
    "fake_name": "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "support": "𝗦𝗨𝗣𝗣𝗢𝗥𝗧",
}


def user_menu_keyboard(
    is_admin: bool = False, balance: float | None = None,
    buttons_on: set[str] | None = None, customize: dict | None = None,
) -> dict[str, Any]:
    """Main user menu. WITHDRAW only at 205+ tk (admin always).
    Menu Customize (Prime 2026-12-23): admin rename/icon/order/layout +
    custom buttons; defaults are exactly the previous menu."""
    show_withdraw = is_admin or (
        balance is not None and balance >= WITHDRAW_UNLOCK_BALANCE
    )
    cust = customize if isinstance(customize, dict) else {}
    labels = cust.get("labels") if isinstance(cust.get("labels"), dict) else {}
    order = [k for k in (cust.get("order") or []) if k in _MENU_CANONICAL]
    for k, _l, _s in _MENU_ALL_BUTTONS:
        if k not in order:
            order.append(k)
    defaults = {k: (l, st) for k, l, st in _MENU_ALL_BUTTONS}
    btns = []
    for key in order:
        if key == "withdraw":
            if not show_withdraw:
                continue
        elif not is_admin and buttons_on is not None and key not in buttons_on:
            continue
        label, style = defaults[key]
        item = labels.get(key) if isinstance(labels.get(key), dict) else {}
        if item.get("style") in ("success", "primary", "danger"):
            style = item["style"]
        name = str(item.get("name") or "")
        icon = str(item.get("icon") or "")
        if name or icon:
            base_icon, _, base_name = label.partition(" ")
            label = f"{icon or base_icon} {name or base_name}"
        btns.append({"text": label, "style": style})
    for cb in cust.get("custom") or []:
        if isinstance(cb, dict) and cb.get("on", True) and str(cb.get("label") or ""):
            btns.append({"text": str(cb["label"]),
                         "style": cb.get("style") if cb.get("style") in
                         ("success", "primary", "danger") else "primary"})
    layout = str(cust.get("layout") or "2")
    if layout == "1":
        rows = [[b] for b in btns]
    elif layout == "3":
        rows = [btns[i:i + 3] for i in range(0, len(btns), 3)]
    elif layout == "first_full" and btns:
        rows = [[btns[0]]] + [btns[i:i + 2] for i in range(1, len(btns), 2)]
    else:
        rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    if is_admin:
        rows.append([{"text": "⚙️ Admin Panel", "style": "danger"}])
    return {"keyboard": rows, "resize_keyboard": True}


def service_select_keyboard(
    enabled_services: set[str] | None = None,
    dynamic_rows: list[dict[str, Any]] | None = None,
    hidden_services: set[str] | None = None,
    colors: dict[str, str] | None = None,
) -> dict[str, Any]:
    """User service list: default-hide, only admin-ON services show."""
    enabled = enabled_services or set()
    hidden = hidden_services or set()
    rows: list[list[dict[str, str]]] = []
    row: list[dict[str, str]] = []
    for svc in get_all_services(dynamic_rows):
        if svc not in enabled or svc in hidden:
            continue
        style = "success" if svc == "All Platforms" else "primary"
        if colors and colors.get(svc.lower()) in ("success", "primary", "danger"):
            style = colors[svc.lower()]
        row.append({"text": svc, "style": style})
        if len(row) == 3:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([{"text": "🏠 Main Menu", "style": "danger"}])
    return {"keyboard": rows, "resize_keyboard": True}


def admin_service_select_keyboard(
    enabled_services: set[str],
    dynamic_rows: list[dict[str, Any]] | None = None,
    hidden_services: set[str] | None = None,
) -> dict[str, Any]:
    """Admin pick list: every service, ✅ = ON for users, 🚫 = hidden."""
    hidden = hidden_services or set()
    rows: list[list[dict[str, str]]] = []
    row: list[dict[str, str]] = []
    for svc in get_all_services(dynamic_rows):
        on = svc in enabled_services and svc not in hidden
        row.append({
            "text": f"{'✅' if on else '🚫'} {svc}",
            "style": "success" if on else "danger",
        })
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([
        {"text": "Back to Admin", "style": "primary"},
        {"text": "🏠 Main Menu", "style": "danger"},
    ])
    return {"keyboard": rows, "resize_keyboard": True}


def service_countries_keyboard(
    service_name: str,
    enabled_ranges: set[str] | None = None,
    hot_ranges: set[str] | None = None,
    dynamic_rows: list[dict[str, Any]] | None = None,
    include_mk: bool = True,
    include_miahsms: bool = False,
    include_stex: bool = False,
    include_voltx: bool = False,
    hidden_ranges: set[str] | None = None,
) -> dict[str, Any]:
    """User country list: default-hide, only admin-ON countries show."""
    enabled = enabled_ranges or set()
    hidden = hidden_ranges or set()
    hot = hot_ranges or set()
    countries = [
        c for c in get_countries_for_service(
            service_name,
            dynamic_rows=dynamic_rows,
            include_mk=include_mk,
            include_voltx=include_voltx,
            include_miahsms=include_miahsms,
            include_stex=include_stex,
        )
        if c.range_code in enabled and c.range_code not in hidden
    ]
    countries.sort(key=lambda c: 0 if (c.range_code in hot or c.country.lower() in hot) else 1)

    rows: list[list[dict[str, str]]] = []
    row: list[dict[str, str]] = []
    for c in countries:
        is_hot = c.range_code in hot or c.country.lower() in hot
        text = f"{c.label} 🔥" if is_hot else c.label
        row.append({"text": text, "style": "success" if is_hot else "primary"})
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([{"text": "⬅️ Back to Services", "style": "primary"},
                 {"text": "🏠 Main Menu", "style": "danger"}])
    return {"keyboard": rows, "resize_keyboard": True}


def admin_hide_countries_keyboard(
    service_name: str,
    enabled_ranges: set[str],
    service_enabled: bool,
    dynamic_rows: list[dict[str, Any]] | None = None,
    hidden_ranges: set[str] | None = None,
    include_mk: bool = True,
    include_miahsms: bool = True,
    include_stex: bool = True,
    include_voltx: bool = True,
    ivas_ranges: list[str] | None = None,
    custom_items: list[tuple[str, str]] | None = None,
) -> dict[str, Any]:
    """Admin ON/OFF list: ✅ = ON for users, 🚫 = hidden (default)."""
    hidden = hidden_ranges or set()
    countries = get_countries_for_service(
        service_name,
        dynamic_rows=dynamic_rows,
        include_mk=include_mk,
        include_voltx=include_voltx,
        include_miahsms=include_miahsms,
        include_stex=include_stex,
    )
    svc_btn = (
        {"text": f"OFF Service ({service_name})", "style": "danger"}
        if service_enabled
        else {"text": f"ON Service ({service_name})", "style": "success"}
    )
    rows: list[list[dict[str, str]]] = [
        [
            {"text": f"OFF All ({service_name})", "style": "danger"},
            {"text": f"ON All ({service_name})", "style": "success"},
        ],
        [svc_btn],
    ]
    items: list[tuple[str, str]] = [(c.label, c.range_code) for c in countries]
    for rng in ivas_ranges or []:
        items.append((f"IVAS {rng}", f"IV:{rng}"))
    for label, code in custom_items or []:
        if code not in {c for _, c in items}:
            items.append((label, code))
    row: list[dict[str, str]] = []
    for label, code in items:
        on = code in enabled_ranges and code not in hidden
        row.append({
            "text": f"{'✅' if on else '🚫'} {label} ({code})",
            "style": "success" if on else "danger",
        })
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([{"text": "➕ Add Country/Range", "style": "success"}])
    rows.append([
        {"text": "Back to Admin", "style": "primary"},
        {"text": "🏠 Main Menu", "style": "danger"},
    ])
    return {"keyboard": rows, "resize_keyboard": True}


_NUMBER_TIMER_MINUTES = 60
_COUNTRY_FLAG_ON = True


def number_card_inline_keyboard(
    service_name: str,
    numbers: list[str] | str,
    cc_removed: bool = False,
    otp_group_url: str = "",
    country: str = "",
) -> dict[str, Any]:
    num_list = [numbers] if isinstance(numbers, str) else list(numbers)
    cc_btn_text = "ADD CC" if cc_removed else "REMOVE CC"

    keyboard: list[list[dict[str, Any]]] = []
    if len(num_list) == 1:
        keyboard.append([{"text": service_name or "All Platforms", "callback_data": "noop", "style": "success"}])

    for raw_num in num_list:
        clean = str(raw_num).strip().lstrip("+")
        display_num = _strip_country_code(clean) if cc_removed else f"+{clean}"
        copy_val = display_num
        flag, _ = format_country_with_flag(country, clean)
        keyboard.append([{"text": f"{flag} {display_num}" if _COUNTRY_FLAG_ON else display_num, "copy_text": {"text": copy_val}, "style": "primary"}])

    row_change: list[dict[str, Any]] = [
        {"text": "🔄 CHANGE NUMBER", "callback_data": "change_same_range", "style": "danger"}
    ]
    if otp_group_url.startswith(("http://", "https://")):
        row_change.append({"text": "OTP GROUP", "url": otp_group_url, "style": "primary"})

    keyboard.append(row_change)
    keyboard.append([
        {"text": cc_btn_text, "callback_data": "toggle_cc", "style": "primary"},
        {"text": "⬅️ BACK", "callback_data": "back_to_countries", "style": "danger"},
    ])
    return {"inline_keyboard": keyboard}


def otp_group_inline_keyboard(otp: str | None, bot_username: str) -> dict[str, Any] | None:
    row: list[dict[str, Any]] = []
    if otp:
        row.append({"text": otp, "copy_text": {"text": otp}, "style": "success"})
    if bot_username:
        row.append({"text": "📞 Get Number", "url": f"https://t.me/{bot_username}", "style": "primary"})
    if not row:
        return None
    return {"inline_keyboard": [row]}


def user_otp_inline_keyboard(otp: str | None, added_tk: float = 0.0) -> dict[str, Any] | None:
    # Prime's OTP premium format: one row [ 482913 ] [ 💰 Added 1 tk ]
    row: list[dict[str, Any]] = []
    if otp:
        row.append({"text": otp, "copy_text": {"text": otp}, "style": "success"})
    if added_tk > 0:
        amt_str = f"{added_tk:g}" if round(added_tk, 2) == round(added_tk, 1) else f"{added_tk:.2f}"
        row.append({"text": f"💰 Added {amt_str} tk", "callback_data": "noop", "style": "primary"})
    if not row:
        return None
    return {"inline_keyboard": [row]}


def radar_group_inline_keyboard(range_code: str, bot_username: str) -> dict[str, Any] | None:
    row: list[dict[str, Any]] = []
    if range_code and range_code != "-":
        row.append({"text": range_code, "copy_text": {"text": range_code}, "style": "success"})
    if bot_username:
        row.append({"text": "📞 Get Number", "url": f"https://t.me/{bot_username}", "style": "primary"})
    if not row:
        return None
    return {"inline_keyboard": [row]}


def live_traffic_keyboard() -> dict[str, Any]:
    return {
        "keyboard": [
            [
                {"text": "Facebook", "style": "primary"},
                {"text": "Instagram", "style": "primary"},
                {"text": "Imo", "style": "primary"},
            ],
            [
                {"text": "Discord", "style": "primary"},
                {"text": "TikTok", "style": "primary"},
                {"text": "PayPal", "style": "primary"},
            ],
            [
                {"text": "All Services", "style": "success"},
                {"text": "Back to Admin", "style": "primary"},
                {"text": "🏠 Main Menu", "style": "danger"},
            ],
        ],
        "resize_keyboard": True,
    }


def admin_panel_keyboard(
    maintenance_on: bool = False,
    otp_group_on: bool = True,
    radar_feed_on: bool = True,
    hot_post_on: bool = True,
    dead_guard_on: bool = True,
    order: list | None = None,
) -> dict[str, Any]:
    # Every button always stays visible (Admin Sajano only reorders,
    # Prime 2026-12-23); new buttons append at the end, Main Menu last.
    buttons = [
        {"text": "Stats", "style": "primary"},
        {"text": "💰 Panel Balance", "style": "success"},
        {"text": "Daily OTPs", "style": "primary"},
        {"text": "Today Profit", "style": "primary"},
        {"text": "Success Rate %", "style": "primary"},
        {"text": "Withdraw History", "style": "primary"},
        {"text": "🔘 Bot Switches", "style": "primary"},
        {"text": "Users List", "style": "primary"},
        {"text": "Top Users", "style": "primary"},
        {"text": "All User IDs", "style": "primary"},
        {"text": "User Balance", "style": "success"},
        {"text": "Send Message", "style": "success"},
        {"text": "Logs", "style": "primary"},
        {"text": "Access List", "style": "primary"},
        {"text": "Recent SMS", "style": "primary"},
        {"text": "Live Radar", "style": "primary"},
        {"text": "Prime Whoami", "style": "primary"},
        {"text": "Active Orders", "style": "primary"},
        {"text": "UserID Lookup", "style": "primary"},
        {"text": "Set Limit", "style": "success"},
        {"text": "Set Rate", "style": "success"},
        {"text": "Global Rate %", "style": "success"},
        {"text": "User Rate %", "style": "success"},
        {"text": "Min Withdraw", "style": "success"},
        {"text": "Withdraw Methods", "style": "primary"},
        {"text": "Lucky Code", "style": "success"},
        {"text": "Number Timer", "style": "primary"},
        {"text": "Reset User PIN", "style": "danger"},
        {"text": "🔌 API Control", "style": "primary"},
        {"text": "📢 Notice", "style": "primary"},
        {"text": "Broadcast", "style": "success"},
        {"text": "Ban / Unban", "style": "danger"},
        {"text": "Hide / Show", "style": "primary"},
        {"text": "Delete Range", "style": "danger"},
        {"text": "➕ Add Service / Range", "style": "success"},
        {"text": "🎨 Button Sajano", "style": "primary"},
        {"text": "✏️ Text Edit", "style": "primary"},
        {"text": "🔘 Manage Buttons", "style": "primary"},
        {"text": "🎫 Support Tickets", "style": "primary"},
        {"text": "👑 Admin Sajano", "style": "primary"},
        {"text": "Backup DB", "style": "primary"},
        {"text": "Full Report", "style": "primary"},
        {"text": "Reset Used", "style": "danger"},
        {"text": "Clear Available", "style": "danger"},
        {"text": "📤 Bot Update", "style": "success"},
        {"text": "👑 Prime Hosters", "style": "primary"},
        {"text": "Restart Bot", "style": "danger"},
    ]
    if order:
        by_text = {b["text"]: b for b in buttons}
        ordered, seen = [], set()
        for name in order:
            if name in by_text and name not in seen:
                seen.add(name)
                ordered.append(by_text[name])
        ordered += [b for b in buttons if b["text"] not in seen]
        buttons = ordered
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    rows.append([{"text": "🏠 Main Menu", "style": "danger"}])
    return {"keyboard": rows, "resize_keyboard": True}


def cancel_keyboard() -> dict[str, Any]:
    return {
        "keyboard": [[{"text": "Cancel", "style": "danger"}]],
        "resize_keyboard": True,
    }


class TelegramBotHandler:
    """Handles Telegram updates with ReplyKeyboard menus for users and admins."""

    def __init__(self, db: BotDatabase, client: httpx.AsyncClient) -> None:
        self.db = db
        self.client = client
        self.mk = MKNetworkClient(client)
        saved_mk_url = self.db.get_setting("mk_api_base_url", "").strip()
        if saved_mk_url:
            self.mk.set_base_url(saved_mk_url)
        self.ivas = IVASClient(client)
        self.miahsms = MiahSMSClient(client)
        self.stex = StexSMSClient(client)
        self.voltx = StexSMSClient(
            client,
            api_key=os.getenv("VOLTX_API_KEY", ""),
            base_url=os.getenv("VOLTX_API_BASE_URL", DEFAULT_VOLTX_BASE_URL),
            origin_url="https://voltxsms.com",
            provider_label="VoltxSMS",
        )
        self.token = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
        self.admin_ids = _parse_admin_ids(os.getenv("ADMIN_IDS", ""))
        self.support_contact = os.getenv("SUPPORT_CONTACT", "@YourSupportUsername").strip()
        self.otp_group_url = os.getenv("OTP_GROUP_URL", "").strip()
        self.force_join_chat_id = (
            os.getenv("FORCE_JOIN_CHAT_ID", "").strip()
            or os.getenv("TELEGRAM_LOG_CHAT_ID", "").strip()
        )
        self.force_join_enabled = os.getenv("FORCE_JOIN_ENABLED", "true").strip().lower() in ("1", "true", "yes")
        self.bot_username = os.getenv("BOT_USERNAME", "").strip().lstrip("@")
        self.mk_api_key = os.getenv("MK_API_KEY", "").strip()
        self.mk_api_base = self.mk.base_url
        global _NUMBER_TIMER_MINUTES, _COUNTRY_FLAG_ON
        _COUNTRY_FLAG_ON = self.db.get_setting("country_flag_enabled", "on") != "off"
        try:
            _NUMBER_TIMER_MINUTES = int(float(self.db.get_setting("number_timer_minutes", "60") or 60))
        except ValueError:
            _NUMBER_TIMER_MINUTES = 60
        self._user_state: dict[int, str] = {}
        self._tg_group_lock = asyncio.Lock()
        self._tg_group_last = 0.0
        self._user_service: dict[int, str] = {}
        self._user_number_count: dict[int, int] = {}
        self._last_range: dict[int, str] = {}
        self._admin_hide_service: dict[int, str] = {}
        self._apinum: dict[int, dict] = {}
        self._addrange: dict[int, dict] = {}
        self._addsvc_msg: dict[int, int] = {}
        self._sajano: dict[int, dict] = {}
        self._tools: dict[int, dict] = {}
        self._api_status: dict[str, str] = {}
        self._mk_balance_lock = asyncio.Lock()
        self._mk_balance_cards: dict[int, dict[str, Any]] = {}
        self._textedit: dict[int, dict] = {}
        self._menucust: dict[int, dict] = {}
        self._lookup_target: dict[int, int] = {}
        self._hide: dict[int, dict] = {}
        self._svc_pick: dict[int, list] = {}
        self._cty_pick: dict[int, list] = {}
        self._delrange: dict[int, list] = {}
        self._country_page: dict[int, int] = {}
        # API Number/Providers: shudhu missing key seed ON.
        # Admin er OFF choice kokhono overwrite hobe na — restore e
        # api_default_on_v2 row na thakleo OFF thakbe OFF.
        for _prov in ("mk", "ivas", "miahsms", "stex", "voltx"):
            for _kind in ("number", "console"):
                _key = f"api_{_prov}_{_kind}_enabled"
                if self.db.get_setting(_key, "\x00missing") == "\x00missing":
                    self.db.set_setting(_key, "on")
        if self.db.get_setting("api_default_on_v2", "") != "done":
            self.db.set_setting("api_default_on_v2", "done")
        self._user_cc_removed: dict[int, bool] = {}
        self._last_num_action: dict[int, float] = {}
        self._change_last: dict[int, float] = {}
        self._last_card_msg: dict[int, int] = {}
        self._price_pick: dict[int, dict] = {}
        self._started_at: float = time.monotonic()
        self._dm_target: dict[int, int] = {}
        self._withdraw_method: dict[int, str] = {}
        self._withdraw_amount: dict[int, float] = {}
        self._withdraw_account: dict[int, str] = {}
        self._pin_new: dict[int, str] = {}
        self._flood_tracker: dict[int, list[float]] = {}
        self._traffic_tasks: dict[int, asyncio.Task[None]] = {}
        self._profile_tasks: dict[int, asyncio.Task[None]] = {}
        self._railway_log_tasks: dict[int, asyncio.Task[None]] = {}
        self._railway_metrics_tasks: dict[int, asyncio.Task[None]] = {}
        self._bot_update_pending: dict[int, dict[str, Any]] = {}
        self._ai_last_reply: dict[int, float] = {}
        self._ai_key_pending: dict[int, dict[str, Any]] = {}
        self._ai_key_status_override: bool | None = None
        self._var_pending: dict[int, dict[str, Any]] = {}
        self._var_detail: dict[int, dict[str, Any]] = {}
        self._var_view: dict[int, list[str]] = {}
        self._var_view_page: dict[int, int] = {}
        self._var_presence_override: dict[str, bool] = {}
        self._var_names_cache: set[str] | None = None
        self._var_show_tasks: dict[int, asyncio.Task[None]] = {}
        # Live Loading + Live Progress Timer (Prime 2026-12-22)
        self._live_assign_ctx: dict[int, dict[str, Any]] = {}
        self._live_cards: dict[tuple[int, int], dict[str, Any]] = {}
        self._live_card_tasks: dict[tuple[int, int], asyncio.Task[None]] = {}
        self._live_card_token: dict[tuple[int, int], int] = {}
        self._live_loading_delay = 1.0
        self._live_stage_interval = 0.8
        self._live_timer_interval = 5.0
        self._live_timer_last_interval = 1.0
        self._live_timer_cap = 500
        self._var_show_token: dict[int, int] = {}
        self._var_show_seconds: float = _VAR_SHOW_SECONDS
        self._hot_ranges_cache: dict[str, tuple[float, set[str]]] = {}
        self._group_member_cache: dict[int, float] = {}
        self._mk_reserve_sem = asyncio.Semaphore(25)
        self._mk_consecutive_failures: int = 0
        # Maps (admin_chat_id, forwarded_msg_id) -> target_user_id for direct replies
        self._relay_map: dict[tuple[int, int], int] = {}
        self._miniapp_capture: dict[int, list[dict[str, Any]]] = {}
        self._mini_capture_ctx: contextvars.ContextVar = contextvars.ContextVar('mini_capture_uid', default=None)
        self._current_user_ctx: contextvars.ContextVar = contextvars.ContextVar('current_user_id', default=None)

    async def tg_call(self, method: str, payload: dict[str, Any]) -> dict[str, Any] | None:
        if not self.token:
            return None
        url = f"https://api.telegram.org/bot{self.token}/{method}"
        chat_id = payload.get("chat_id")
        is_group = isinstance(chat_id, int) and chat_id < 0
        # Public-name guard (Prime 2026-12-23): only the admin's own
        # private chat may see real provider/panel/host names. Every
        # other recipient (ordinary user, OTP group, log group) gets
        # Prime Number / Prime Hosters instead, whatever path built it
        # (error, support reply, notice, broadcast, custom label...).
        if method in ("sendMessage", "editMessageText", "sendPhoto",
                      "editMessageCaption", "editMessageReplyMarkup"):
            try:
                _cid = int(chat_id)  # type: ignore[arg-type]
            except (TypeError, ValueError):
                _cid = 0
            if payload.get("reply_markup") is not None:
                try:
                    payload["reply_markup"] = self._a2z_transform(
                        payload["reply_markup"],
                        admin_recipient=(_cid > 0 and _cid in self.admin_ids))
                except Exception:
                    pass
            if not (_cid > 0 and _cid in self.admin_ids):
                if isinstance(payload.get("text"), str):
                    payload["text"] = public_safe_text(payload["text"])
                if isinstance(payload.get("caption"), str):
                    payload["caption"] = public_safe_text(payload["caption"])
                if payload.get("reply_markup") is not None:
                    payload["reply_markup"] = public_safe_markup(
                        payload["reply_markup"])
        _pe_original = None
        if method in ("sendMessage", "editMessageText", "sendPhoto", "editMessageCaption") and self._premium_emoji_on():
            try:
                import copy as _copy
                _pe_original = _copy.deepcopy(payload)
                if isinstance(payload.get("text"), str):
                    payload["text"] = _pe_transform_text(payload["text"])
                if isinstance(payload.get("caption"), str):
                    payload["caption"] = _pe_transform_text(payload["caption"])
                if payload.get("reply_markup") is not None:
                    payload["reply_markup"] = _pe_transform_markup(payload["reply_markup"])
                if payload == _pe_original:
                    _pe_original = None
            except Exception:
                payload = _pe_original or payload
                _pe_original = None
        try:
            if is_group and method in ("sendMessage", "editMessageText"):
                async with self._tg_group_lock:
                    wait = self._tg_group_last + 1.1 - time.monotonic()
                    if wait > 0:
                        await asyncio.sleep(wait)
                    self._tg_group_last = time.monotonic()
            _no_retry = method in ("getUpdates", "getMe", "deleteWebhook",
                                   "setMyCommands", "setChatMenuButton",
                                   "getChatMember", "answerCallbackQuery")
            _timeout = 35.0 if method == "getUpdates" else 15.0
            resp = await self.client.post(url, json=payload, timeout=_timeout)
            data = resp.json()
            for _try in range(3):
                if data.get("error_code") != 429 or _no_retry:
                    break
                retry_after = int((data.get("parameters") or {}).get("retry_after") or 5)
                logger.warning("Telegram 429, %ss wait kore abar pathacchi", retry_after)
                await asyncio.sleep(min(retry_after + 1, 60))
                resp = await self.client.post(url, json=payload, timeout=_timeout)
                data = resp.json()
            if not data.get("ok") and _pe_original is not None:
                # Premium emoji not usable by this bot account -> normal emoji.
                logger.warning("Premium emoji fallback: %s", data.get("description"))
                payload = _pe_original
                _pe_original = None
                resp = await self.client.post(url, json=payload, timeout=_timeout)
                data = resp.json()
            if data.get("ok"):
                logger.info("Telegram %s sent ok", method)
            if not data.get("ok"):
                desc = str(data.get("description") or "").lower()
                if "message is not modified" in desc or "message can't be edited" in desc or "query is too old" in desc:
                    logger.debug("Telegram %s skipped: %s", method, data.get("description"))
                else:
                    logger.error("Telegram %s failed: %s", method, data)
            return data
        except (httpx.HTTPError, ValueError) as exc:
            logger.error("Telegram %s error: %s", method, exc)
            return None

    def _mini_capture(self, chat_id, text, reply_markup=None):
        try:
            uid = int(chat_id)
        except (TypeError, ValueError):
            return None
        if uid in self._miniapp_capture and self._mini_capture_ctx.get() == uid:
            _txt, _mk = str(text or ""), reply_markup
            try:
                # Internal capture only (never sent): keep every button
                # so number parsing works even if copy button is OFF.
                _mk = self._a2z_transform(_mk, admin_recipient=True)
            except Exception:
                pass
            if uid not in self.admin_ids:
                _txt = public_safe_text(_txt)
                _mk = public_safe_markup(_mk)
            self._miniapp_capture[uid].append({"text": _txt, "markup": _mk})
            return {"ok": True, "result": {"message_id": 0}}
        return None

    async def _send_message_raw(
        self,
        chat_id: int | str,
        text: str,
        reply_markup: dict[str, Any] | None = None,
        message_thread_id: int | None = None,
    ) -> dict[str, Any] | None:
        cap = self._mini_capture(chat_id, text, reply_markup)
        if cap is not None:
            return cap
        payload: dict[str, Any] = {
            "chat_id": chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if reply_markup is not None:
            payload["reply_markup"] = reply_markup
        if message_thread_id is not None:
            payload["message_thread_id"] = message_thread_id
        return await self.tg_call("sendMessage", payload)

    async def _edit_message_text_raw(
        self,
        chat_id: int | str,
        message_id: int,
        text: str,
        reply_markup: dict[str, Any] | None = None,
    ) -> dict[str, Any] | None:
        cap = self._mini_capture(chat_id, text, reply_markup)
        if cap is not None:
            return cap
        payload: dict[str, Any] = {
            "chat_id": chat_id,
            "message_id": message_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if reply_markup is not None:
            payload["reply_markup"] = reply_markup
        return await self.tg_call("editMessageText", payload)


    # -- Live Loading + Live Progress Timer (Prime 2026-12-22) --------
    def _live_loading_on(self) -> bool:
        return self.db.get_setting("live_loading_enabled", "on") != "off"

    def _live_timer_on(self) -> bool:
        return self.db.get_setting("live_timer_enabled", "on") != "off"

    @staticmethod
    def _live_bar(pct: float) -> str:
        pct = max(0.0, min(100.0, float(pct)))
        filled = int(round(pct / 10.0))
        return "▰" * filled + "▱" * (10 - filled) + f" {int(round(pct))}%"

    def _live_loading_text(self, ctx: dict[str, Any], label: str, pct: int) -> str:
        svc = str(ctx.get("service") or "All Platforms")
        country = str(ctx.get("country") or "").strip()
        head = f"{self._service_icon(svc)} {html.escape(svc)}"
        if country:
            head += f" · {html.escape(country)}"
        return ("👑 𝗠𝗥 𝗣𝗥𝗜𝗠𝗘 𝗡𝗨𝗠𝗕𝗘𝗥 👑\n"
                "━━━━━━━━━━━━━━\n"
                f"{head}\n\n"
                f"{label}\n{self._live_bar(pct)}")

    @staticmethod
    def _live_back_markup() -> dict[str, Any]:
        return {"inline_keyboard": [[
            {"text": "⬅️ Back to Countries", "callback_data": "back_to_countries", "style": "primary"},
            {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"},
        ]]}

    def _live_no_stock_text(self) -> str:
        return self._text_header("no_number")

    @staticmethod
    def _live_expired_markup(numbers: list[str],
                             existing_markup: Any = None) -> dict[str, Any]:
        # Prime correction 2026-12-22: expired buttons exactly old style —
        # number copy button(s) on top, SESSION EXPIRED button below.
        # No GET NUMBER AGAIN / Main Menu, no extra buttons.
        rows: list[list[dict[str, Any]]] = []
        if isinstance(existing_markup, dict):
            for row in existing_markup.get("inline_keyboard") or []:
                kept = [dict(btn) for btn in (row or [])
                        if isinstance(btn, dict) and isinstance(btn.get("copy_text"), dict)
                        and len(re.sub(r"\D", "", str(btn["copy_text"].get("text") or ""))) >= 7]
                if kept:
                    rows.append(kept)
        if not rows:
            for num in numbers:
                clean = str(num).strip().lstrip("+")
                if clean:
                    flag, _ = format_country_with_flag("", clean)
                    label = f"{flag} +{clean}" if _COUNTRY_FLAG_ON else f"+{clean}"
                    rows.append([{"text": label, "copy_text": {"text": f"+{clean}"},
                                  "style": "primary"}])
        exp_min = _NUMBER_TIMER_MINUTES if _NUMBER_TIMER_MINUTES > 0 else 15
        rows.append([
            {"text": f"SESSION EXPIRED ({exp_min} MIN)", "callback_data": "noop",
             "style": "danger"}
        ])
        return {"inline_keyboard": rows}

    def _live_expired_text(self) -> str:
        # Prime final correction 2026-12-22: expired card is exactly the
        # old style — no Time Left / 0% bar, no extra text. Number button
        # on top, SESSION EXPIRED button below (see _live_expired_markup).
        exp_min = _NUMBER_TIMER_MINUTES if _NUMBER_TIMER_MINUTES > 0 else 15
        if self._custom_text("expiry"):
            return self._render_text("expiry", "", minutes=exp_min)
        return f"Session Expired ({exp_min} min)"

    @staticmethod
    def _card_numbers_from_markup(markup: Any) -> list[str]:
        nums: list[str] = []
        if not isinstance(markup, dict):
            return nums
        for row in markup.get("inline_keyboard") or []:
            for btn in row or []:
                if not isinstance(btn, dict):
                    continue
                copy_text = (btn.get("copy_text") or {}).get("text") if isinstance(btn.get("copy_text"), dict) else ""
                digits = re.sub(r"\D", "", str(copy_text or ""))
                # OTP copy buttons are short; number copy buttons are long.
                if len(digits) >= 7:
                    nums.append(digits)
        return nums

    def _is_number_card(self, text: str, markup: Any) -> bool:
        return ("𝗬𝗼𝘂𝗿 𝗡𝘂𝗺𝗯𝗲𝗿" in str(text or "")
                and bool(self._card_numbers_from_markup(markup)))

    @staticmethod
    def _strip_live_lines(text: str) -> str:
        lines = []
        for line in str(text or "").splitlines():
            plain = re.sub(r"<[^>]+>", "", line).strip()
            if plain.startswith(("✅ Number Ready", "⏳ Time Left:")):
                continue
            if re.fullmatch(r"[▰▱]{10} \d+%", plain):
                continue
            lines.append(line)
        return "\n".join(lines).strip("\n")

    def _live_timer_lines(self, remaining: float, total: float) -> str:
        remaining = max(0.0, remaining)
        mm, ss = divmod(int(round(remaining)), 60)
        pct = (remaining / total * 100.0) if total > 0 else 0.0
        return f"\n\n⏳ Time Left: {mm:02d}:{ss:02d}\n{self._live_bar(pct)}"

    @staticmethod
    def _live_numbers_match(a: list[str], b: list[str]) -> bool:
        """Same numbers, allowing CC-stripped vs full international form.

        ADD CC / REMOVE CC only changes the copy-button digits, so the
        stripped form is a suffix of the full number (diff <= 3 digits).
        Exact-list equality here was the reset bug: a CC toggle looked
        like a brand-new card and the countdown restarted at full.
        """
        if not a or len(a) != len(b):
            return False
        remaining = list(b)
        for num in a:
            hit = None
            for cand in remaining:
                if (len(num) >= 7 and len(cand) >= 7
                        and abs(len(num) - len(cand)) <= 3
                        and (num.endswith(cand) or cand.endswith(num))):
                    hit = cand
                    break
            if hit is None:
                return False
            remaining.remove(hit)
        return True

    def _live_existing_card(self, chat_id: int, user_id: int,
                            message_id: int,
                            numbers: list[str]) -> dict[str, Any] | None:
        key = (int(chat_id), int(message_id)) if message_id else None
        ordered = []
        if key and key in self._live_cards:
            ordered.append(self._live_cards[key])
        ordered.extend(
            card for k, card in self._live_cards.items()
            if k != key and k[0] == int(chat_id)
            and int(card.get("user_id") or 0) == int(user_id))
        for card in ordered:
            if card.get("deadline") and self._live_numbers_match(
                    list(card.get("numbers") or []), numbers):
                return card
        return None

    def _live_card_deadline(self, chat_id: int, user_id: int, message_id: int,
                            numbers: list[str], total: float,
                            fresh: bool = False) -> tuple[float, float]:
        """(deadline_monotonic, total_seconds) for a number card.

        Only a genuinely new/replacement number (fresh=True, set by the
        assignment wrapper) starts at the full admin timer. Every
        display-only re-render — ADD/REMOVE CC, existing-card re-send,
        Back/reopen, style/flag/premium toggles — preserves the exact
        original deadline, recovered from the in-memory card first and
        then from DB assignment timestamps (provider created_at /
        local-pool assigned_at, CC-stripped forms included).
        """
        now_mono = time.monotonic()
        if fresh or total <= 0:
            return now_mono + total, total
        existing = self._live_existing_card(chat_id, user_id, message_id, numbers)
        if existing:
            return float(existing["deadline"]), float(existing.get("total") or total)
        stamps: list[int] = []
        try:
            if message_id:
                reqs = self.db.get_mk_requests_by_card(user_id, int(message_id))
                # Only trust the card's DB rows when they are for THESE
                # numbers — a Change Number reuses the same message, and
                # the old request rows must not shorten the new timer.
                if reqs and self._live_numbers_match(
                        [str(r.get("number") or "") for r in reqs], numbers):
                    stamps.extend(int(r["created_at"]) for r in reqs
                                  if r.get("created_at"))
        except Exception:
            pass
        try:
            stamps.extend(self.db.get_number_assignment_times(user_id, numbers))
        except Exception:
            pass
        stamps = [s for s in stamps if 0 < s <= time.time() + 60]
        if stamps:
            elapsed = max(0.0, time.time() - min(stamps))
            return now_mono + (total - elapsed), total
        return now_mono + total, total

    def _register_live_card(self, chat_id: int, user_id: int, message_id: int,
                            base_text: str, markup: Any,
                            fresh: bool = False,
                            deadline: float | None = None,
                            total_override: float | None = None) -> None:
        if not message_id or int(chat_id) != int(user_id):
            return
        numbers = self._card_numbers_from_markup(markup)
        if not numbers:
            return
        key = (int(chat_id), int(message_id))
        total = float(_NUMBER_TIMER_MINUTES * 60) if _NUMBER_TIMER_MINUTES else 0.0
        if deadline is None:
            deadline, total = self._live_card_deadline(
                int(chat_id), int(user_id), int(message_id), numbers, total,
                fresh=fresh)
        elif total_override:
            total = float(total_override)
        self._live_cards[key] = {
            "chat_id": int(chat_id), "user_id": int(user_id),
            "message_id": int(message_id), "numbers": numbers,
            "base_text": self._strip_live_lines(base_text), "markup": markup,
            "total": total, "deadline": deadline,
        }
        # A fresh card for this user replaces older card timers.
        for other in list(self._live_cards):
            if other != key and other[0] == int(chat_id):
                self._stop_live_timer(other[0], other[1])
                self._live_cards.pop(other, None)
        if not self._live_timer_on() or total <= 0:
            self._stop_live_timer(*key)
            return
        if len(self._live_card_tasks) >= self._live_timer_cap and key not in self._live_card_tasks:
            return
        token = self._live_card_token.get(key, 0) + 1
        self._live_card_token[key] = token
        old = self._live_card_tasks.pop(key, None)
        if old and not old.done():
            old.cancel()
        try:
            self._live_card_tasks[key] = asyncio.create_task(self._live_timer_loop(key, token))
        except RuntimeError:
            pass

    def _stop_live_timer(self, chat_id: int, message_id: int | None = None) -> None:
        keys = [(int(chat_id), int(message_id))] if message_id else [
            k for k in list(self._live_card_tasks) if k[0] == int(chat_id)]
        for key in keys:
            self._live_card_token[key] = self._live_card_token.get(key, 0) + 1
            task = self._live_card_tasks.pop(key, None)
            if task and not task.done() and task is not asyncio.current_task():
                task.cancel()

    def _stop_live_timers_for_user(self, user_id: int) -> None:
        self._stop_live_timer(int(user_id), None)

    async def _live_timer_loop(self, key: tuple[int, int], token: int) -> None:
        chat_id, message_id = key
        failures = 0
        try:
            while self._live_card_token.get(key) == token:
                card = self._live_cards.get(key)
                if not card or not self._live_timer_on() or not card.get("total"):
                    return
                # Code arrived: stop silently, never overwrite the OTP card.
                try:
                    if await asyncio.to_thread(
                            self.db.card_has_received_otp, card["user_id"], message_id) or await asyncio.to_thread(
                            self.db.any_number_received_sms, card["numbers"]):
                        # Remove the stale countdown once, keep the number card.
                        await self._edit_message_text_raw(
                            chat_id, message_id, card["base_text"],
                            reply_markup=card["markup"])
                        return
                except Exception:
                    pass
                remaining = float(card["deadline"]) - time.monotonic()
                if remaining <= 0:
                    await self._edit_message_text_raw(
                        chat_id, message_id, self._live_expired_text(),
                        reply_markup=self._live_expired_markup(card["numbers"], card.get("markup")))
                    return
                interval = (self._live_timer_last_interval if remaining <= 60
                            else self._live_timer_interval)
                await asyncio.sleep(max(0.05, min(interval, remaining)))
                if self._live_card_token.get(key) != token:
                    return
                card = self._live_cards.get(key)
                if not card:
                    return
                remaining = float(card["deadline"]) - time.monotonic()
                if remaining <= 0:
                    continue
                res = await self._edit_message_text_raw(
                    chat_id, message_id,
                    card["base_text"] + self._live_timer_lines(remaining, float(card["total"])),
                    reply_markup=card["markup"])
                if res and res.get("ok"):
                    failures = 0
                else:
                    desc = str((res or {}).get("description") or "").lower()
                    if "message is not modified" in desc:
                        failures = 0
                    elif "message to edit not found" in desc or "message can't be edited" in desc:
                        return
                    else:
                        failures += 1
                        # 429 / transient: back off, never spam edits.
                        await asyncio.sleep(min(30.0, 5.0 * failures))
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.debug("Live timer stopped for %s", key, exc_info=True)
        finally:
            if self._live_card_token.get(key) == token:
                self._live_card_tasks.pop(key, None)

    async def _live_animator(self, ctx: dict[str, Any]) -> None:
        stages = (("⏳ Searching number…", 10),
                  ("⏳ Checking live range…", 40),
                  ("🚀 Connecting…", 70),
                  ("⏳ Searching number…", 85))
        try:
            await asyncio.sleep(max(0.0, self._live_loading_delay))
            idx = 0
            while not ctx.get("done") and self._live_loading_on():
                label, pct = stages[min(idx, len(stages) - 1)]
                text = self._live_loading_text(ctx, label, pct)
                ctx["animator_editing"] = True
                if ctx.get("edit_message_id"):
                    res = await self._edit_message_text_raw(
                        ctx["chat_id"], int(ctx["edit_message_id"]), text,
                        reply_markup={"inline_keyboard": []})
                    if res and res.get("ok"):
                        ctx["loading_message_id"] = int(ctx["edit_message_id"])
                        ctx["shown"] = True
                elif ctx.get("loading_message_id"):
                    res = await self._edit_message_text_raw(
                        ctx["chat_id"], int(ctx["loading_message_id"]), text,
                        reply_markup={"inline_keyboard": []})
                    if res and res.get("ok"):
                        ctx["shown"] = True
                else:
                    res = await self._send_message_raw(ctx["chat_id"], text)
                    mid = int((res or {}).get("result", {}).get("message_id") or 0)
                    if mid:
                        ctx["loading_message_id"] = mid
                        ctx["shown"] = True
                ctx["animator_editing"] = False
                if ctx.get("done"):
                    return
                idx += 1
                await asyncio.sleep(max(0.05, self._live_stage_interval))
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.debug("Live loading animator stopped", exc_info=True)

    def _live_ctx_for_chat(self, chat_id: Any) -> dict[str, Any] | None:
        try:
            return self._live_assign_ctx.get(int(chat_id))
        except (TypeError, ValueError):
            return None

    @staticmethod
    def _is_no_stock_error(text: str) -> bool:
        plain = re.sub(r"<[^>]+>", "", str(text or "")).lower()
        if "number assign error" in plain:
            return False
        return any(x in plain for x in (
            "no numbers available", "no active range", "no fresh numbers",
            "could not reserve", "no number available", "not available right now",
            "that range is not available", "that country/range is not available"))

    async def send_message(
        self,
        chat_id: int | str,
        text: str,
        reply_markup: dict[str, Any] | None = None,
        message_thread_id: int | None = None,
    ) -> dict[str, Any] | None:
        cap = self._mini_capture(chat_id, text, reply_markup)
        if cap is not None:
            return cap
        ctx = self._live_ctx_for_chat(chat_id) if message_thread_id is None else None
        plain = re.sub(r"<[^>]+>", "", str(text or "")).strip()
        if ctx and plain == "✅ Number Ready":
            return {"ok": True, "result": {"message_id": int(ctx.get("loading_message_id") or 0)}}
        if self._is_number_card(text, reply_markup):
            base = self._strip_live_lines(text)
            out = base
            if ctx and ctx.get("shown"):
                out = f"✅ <b>Number Ready</b>\n{self._live_bar(100)}\n\n" + out
            total = float(_NUMBER_TIMER_MINUTES * 60) if _NUMBER_TIMER_MINUTES else 0.0
            # Fresh assignment = full timer. Existing-card re-send (ctx
            # without fresh_number) or any display-only send preserves
            # the original deadline — never reset to full here.
            fresh = bool(ctx and ctx.get("fresh_number"))
            numbers = self._card_numbers_from_markup(reply_markup)
            deadline, total = self._live_card_deadline(
                int(chat_id), int(chat_id), 0, numbers, total, fresh=fresh)
            if self._live_timer_on() and total > 0:
                out += self._live_timer_lines(
                    max(0.0, deadline - time.monotonic()), total)
            if ctx and ctx.get("shown") and ctx.get("loading_message_id"):
                mid = int(ctx["loading_message_id"])
                res = await self._edit_message_text_raw(chat_id, mid, out, reply_markup=reply_markup)
                if res and res.get("ok"):
                    ctx["result_card"] = True
                    ctx["result_text"], ctx["result_markup"], ctx["result_msg"] = out, reply_markup, mid
                    self._register_live_card(int(chat_id), int(chat_id), mid, base, reply_markup,
                                             fresh=fresh, deadline=deadline,
                                             total_override=total)
                    await self._track_number_card(chat_id, mid)
                    return {"ok": True, "result": {"message_id": mid}}
            res = await self._send_message_raw(chat_id, out, reply_markup=reply_markup,
                                               message_thread_id=message_thread_id)
            mid = int((res or {}).get("result", {}).get("message_id") or 0)
            if mid:
                if ctx:
                    ctx["result_card"] = True
                self._register_live_card(int(chat_id), int(chat_id), mid, base, reply_markup,
                                         fresh=fresh, deadline=deadline,
                                         total_override=total)
                await self._track_number_card(chat_id, mid)
            return res
        if ctx and self._is_no_stock_error(text):
            out = self._live_no_stock_text()
            markup = self._live_back_markup()
            if ctx.get("shown") and ctx.get("loading_message_id"):
                mid = int(ctx["loading_message_id"])
                res = await self._edit_message_text_raw(chat_id, mid, out, reply_markup=markup)
                if res and res.get("ok"):
                    ctx["result_error"] = True
                    ctx["result_text"], ctx["result_markup"], ctx["result_msg"] = out, markup, mid
                    return {"ok": True, "result": {"message_id": mid}}
            res = await self._send_message_raw(chat_id, out, reply_markup=markup)
            if ctx:
                ctx["result_error"] = True
            return res
        if ctx and ctx.get("shown") and ctx.get("loading_message_id") and int(chat_id) == int(ctx["chat_id"]):
            # Any other assignment result replaces the loading message in place.
            mid = int(ctx["loading_message_id"])
            markup = reply_markup if isinstance(reply_markup, dict) and "inline_keyboard" in reply_markup else self._live_back_markup()
            res = await self._edit_message_text_raw(chat_id, mid, text, reply_markup=markup)
            if res and res.get("ok"):
                if "Number Assign Error" in str(text):
                    ctx["result_error"] = True
                    ctx["result_text"], ctx["result_markup"], ctx["result_msg"] = text, markup, mid
                return {"ok": True, "result": {"message_id": mid}}
        return await self._send_message_raw(chat_id, text, reply_markup=reply_markup,
                                            message_thread_id=message_thread_id)

    async def edit_message_text(
        self,
        chat_id: int | str,
        message_id: int,
        text: str,
        reply_markup: dict[str, Any] | None = None,
    ) -> dict[str, Any] | None:
        cap = self._mini_capture(chat_id, text, reply_markup)
        if cap is not None:
            return cap
        ctx = self._live_ctx_for_chat(chat_id)
        plain = re.sub(r"<[^>]+>", "", str(text or "")).strip()
        if ctx and plain == "✅ Number Ready":
            return {"ok": True, "result": {"message_id": int(message_id)}}
        if self._is_number_card(text, reply_markup):
            base = self._strip_live_lines(text)
            out = base
            if ctx and ctx.get("shown"):
                out = f"✅ <b>Number Ready</b>\n{self._live_bar(100)}\n\n" + out
            numbers = self._card_numbers_from_markup(reply_markup)
            total = float(_NUMBER_TIMER_MINUTES * 60) if _NUMBER_TIMER_MINUTES else 0.0
            # Display-only edits (ADD/REMOVE CC etc.) have no fresh ctx:
            # preserve the exact remaining time, CC form included.
            # Change Number / new assignment sets fresh_number in ctx.
            fresh = bool(ctx and ctx.get("fresh_number"))
            deadline, total = self._live_card_deadline(
                int(chat_id), int(chat_id), int(message_id), numbers, total,
                fresh=fresh)
            if self._live_timer_on() and total > 0:
                out += self._live_timer_lines(
                    max(0.0, deadline - time.monotonic()), total)
            res = await self._edit_message_text_raw(chat_id, int(message_id), out,
                                                    reply_markup=reply_markup)
            if res and res.get("ok"):
                if ctx:
                    ctx["result_card"] = True
                    ctx["result_text"], ctx["result_markup"], ctx["result_msg"] = out, reply_markup, int(message_id)
                self._register_live_card(int(chat_id), int(chat_id), int(message_id), base, reply_markup,
                                         fresh=fresh, deadline=deadline,
                                         total_override=total)
                await self._track_number_card(chat_id, int(message_id))
            return res
        if ctx and self._is_no_stock_error(text):
            res = await self._edit_message_text_raw(
                chat_id, int(message_id), self._live_no_stock_text(),
                reply_markup=self._live_back_markup())
            if res and res.get("ok"):
                ctx["result_error"] = True
            return res
        return await self._edit_message_text_raw(chat_id, int(message_id), text,
                                                 reply_markup=reply_markup)

    async def edit_message_reply_markup(
        self,
        chat_id: int | str,
        message_id: int,
        reply_markup: dict[str, Any],
    ) -> dict[str, Any] | None:
        return await self.tg_call(
            "editMessageReplyMarkup",
            {
                "chat_id": chat_id,
                "message_id": message_id,
                "reply_markup": reply_markup,
            },
        )

    async def answer_callback(self, callback_id: str, text: str = "", show_alert: bool = False) -> None:
        # Popup guard: admin keeps real names, ordinary user never sees them.
        if self._current_user_ctx.get() not in self.admin_ids:
            text = public_safe_text(text)
        await self.tg_call(
            "answerCallbackQuery",
            {"callback_query_id": callback_id, "text": text, "show_alert": show_alert},
        )

    async def _show(self, chat_id, text, reply_markup=None, message_id=None):
        """Inline screen: edit same message if message_id, else send new.
        Select/ON-OFF tap e niche notun format ashbe na (Prime fix)."""
        if message_id:
            res = await self.edit_message_text(chat_id, int(message_id), text, reply_markup=reply_markup)
            if res and res.get("ok"):
                return res
            desc = str((res or {}).get("description") or "").lower()
            if "message is not modified" in desc:
                return res
            # edit fail (old/deleted message) -> fallback send
        return await self.send_message(chat_id, text, reply_markup=reply_markup)

    async def send_document(self, chat_id: int | str, file_path: str, caption: str = "") -> bool:
        if not self.token or not os.path.exists(file_path):
            return False
        url = f"https://api.telegram.org/bot{self.token}/sendDocument"
        try:
            try:
                _dcid = int(chat_id)  # type: ignore[arg-type]
            except (TypeError, ValueError):
                _dcid = 0
            if not (_dcid > 0 and _dcid in self.admin_ids):
                caption = public_safe_text(caption)
            with open(file_path, "rb") as fh:
                resp = await self.client.post(
                    url,
                    data={"chat_id": str(chat_id), "caption": caption},
                    files={"document": (os.path.basename(file_path), fh)},
                    timeout=30.0,
                )
            data = resp.json()
            return bool(data.get("ok"))
        except Exception as exc:
            logger.error("sendDocument failed: %s", exc)
            return False

    async def _is_group_member(self, user_id: int) -> bool:
        """Check if user_id is a member of the configured OTP group/channel (cached 5m)."""
        if not self.force_join_enabled or not self.force_join_chat_id:
            return True
        now = time.monotonic()
        cached_ts = self._group_member_cache.get(user_id)
        if cached_ts is not None and (now - cached_ts) < 300.0:
            return True
        try:
            res = await asyncio.wait_for(self.tg_call(
                "getChatMember",
                {"chat_id": self.force_join_chat_id, "user_id": user_id},
            ), timeout=5.0)
        except Exception:
            logger.warning("[watchdog] getChatMember timeout user=%s; fail-open", user_id)
            return True
        if not res or not res.get("ok"):
            return False
        member = res.get("result") or {}
        status = member.get("status")
        is_member = status in ("member", "administrator", "creator") or (
            status == "restricted" and bool(member.get("is_member"))
        )
        if is_member:
            self._group_member_cache[user_id] = now
        return is_member

    async def _send_force_join_prompt(self, chat_id: int | str) -> None:
        buttons: list[list[dict[str, Any]]] = []
        if self.otp_group_url.startswith(("http://", "https://")):
            buttons.append([{"text": "📢 Join OTP Group", "url": self.otp_group_url, "style": "primary"}])
        buttons.append([{"text": "✅ I Joined / Verify", "callback_data": "verify_join", "style": "success"}])
        await self.send_message(
            chat_id, self._text_header("force_join"),
            reply_markup={"inline_keyboard": buttons},
        )
    async def _get_hot_ranges(self, service_name: str) -> set[str]:
        now = time.monotonic()
        cached = self._hot_ranges_cache.get(service_name)
        if cached is not None and (now - cached[0]) < 45.0:
            return set(cached[1])

        hot: set[str] = set()
        # Include any ranges currently marked 'excellent' in live dynamic_ranges
        for row in self.db.get_dynamic_ranges():
            if row.get("is_active") and "excellent" in str(row.get("health") or "").lower():
                hot.add(str(row["range_code"]))
        if self._is_mk_enabled():
            q_val = service_name if service_name != "All Platforms" else None
            try:
                radar_data = await self.mk.radar(q=q_val, limit=100, charts=False)
                for it in self._extract_items(radar_data):
                    rng = str(it.get("range") or it.get("range_code") or "").strip()
                    cty = str(it.get("country") or "").strip().lower()
                    if rng:
                        hot.add(rng)
                    if cty:
                        hot.add(cty)
            except MKNetworkError:
                pass
        self._hot_ranges_cache[service_name] = (now, set(hot))
        return hot

    def _check_cooldown(self, user_id: int, seconds: float = 4.0) -> float:
        now = time.monotonic()
        last = self._last_num_action.get(user_id, 0.0)
        rem = seconds - (now - last)
        if rem > 0:
            return rem
        self._last_num_action[user_id] = now
        return 0.0

    def _is_flooding(self, user_id: int, limit: int = 20, window: float = 60.0) -> bool:
        """Hard anti-flood protection: max `limit` actions per `window` seconds per user."""
        now = time.monotonic()
        recent = [t for t in self._flood_tracker.get(user_id, []) if now - t < window]
        if len(recent) >= limit:
            self._flood_tracker[user_id] = recent
            return True
        recent.append(now)
        self._flood_tracker[user_id] = recent
        return False
        task = self._traffic_tasks.pop(user_id, None)
        if task and not task.done():
            task.cancel()

    def _stop_traffic_task(self, user_id: int) -> None:
        task = self._traffic_tasks.pop(user_id, None)
        if task and not task.done():
            task.cancel()

    def _stop_profile_task(self, user_id: int) -> None:
        task = self._profile_tasks.pop(user_id, None)
        if task and not task.done():
            task.cancel()

    async def run_polling(self, stop_event: asyncio.Event) -> None:
        if not self.token:
            logger.warning("TELEGRAM_BOT_TOKEN not set; bot polling disabled.")
            return

        async def _polling_setup() -> None:
            # Cosmetic/setup calls NEVER block polling (429/hang here =
            # every button dead). Each hard-capped, failures ignored.
            try:
                if not self.bot_username:
                    me = await asyncio.wait_for(self.tg_call("getMe", {}), timeout=5.0)
                    if me and me.get("ok"):
                        self.bot_username = str((me.get("result") or {}).get("username") or "")
                        logger.info("Detected bot username: @%s", self.bot_username)
            except Exception as exc:
                logger.warning("[watchdog] getMe setup skipped: %s", exc)
            for _m, _pl in (("deleteWebhook", {"drop_pending_updates": False}),
                            ("setMyCommands", {"commands": [
                                {"command": "start", "description": "Start"}]})):
                try:
                    await asyncio.wait_for(self.tg_call(_m, _pl), timeout=5.0)
                except Exception as exc:
                    logger.warning("[watchdog] %s setup skipped: %s", _m, exc)
            logger.info("[watchdog] polling setup done")
        asyncio.create_task(_polling_setup())

        logger.info("[watchdog] Starting Telegram bot polling loop...")
        offset = 0
        sem = asyncio.Semaphore(100)

        async def _dispatch(upd: dict[str, Any]) -> None:
            async with sem:
                _kind = ("callback" if "callback_query" in upd else
                         "message" if "message" in upd else "other")
                logger.info("[watchdog] update received id=%s kind=%s",
                            upd.get("update_id"), _kind)
                try:
                    await asyncio.wait_for(self.handle_update(upd), timeout=180.0)
                except asyncio.TimeoutError:
                    logger.error("[watchdog] update id=%s kind=%s TIMEOUT 180s",
                                 upd.get("update_id"), _kind)
                except Exception as exc:
                    logger.exception("Error handling Telegram update: %s", exc)

        while not stop_event.is_set():
            data = await self.tg_call(
                "getUpdates",
                {
                    "offset": offset,
                    "timeout": 25,
                    "allowed_updates": ["message", "callback_query"],
                },
            )
            if not data or not data.get("ok"):
                if data and data.get("error_code") == 409:
                    logger.warning("409 Conflict on getUpdates (another instance running?); backing off 5s")
                    await asyncio.sleep(5)
                else:
                    await asyncio.sleep(2)
                continue

            if data.get("result"):
                logger.info("[watchdog] getUpdates ok, %s update(s)",
                            len(data["result"]))
            for update in data.get("result", []):
                offset = max(offset, update["update_id"] + 1)
                asyncio.create_task(_dispatch(update))

    def _is_admin(self, user_id: int) -> bool:
        return bool(self.admin_ids) and user_id in self.admin_ids

    def _is_maintenance(self) -> bool:
        return self.db.get_setting("maintenance_mode", "off") == "on"

    def _is_otp_group_enabled(self) -> bool:
        return self.db.get_setting("otp_group_enabled", "on") != "off"

    def _is_radar_feed_enabled(self) -> bool:
        return self.db.get_setting("radar_group_enabled", "on") != "off"

    def _is_hot_post_enabled(self) -> bool:
        return self.db.get_setting("hot_post_enabled", "on") != "off"

    def _is_dead_guard_enabled(self) -> bool:
        return self.db.get_setting("dead_guard_enabled", "on") != "off"

    def _is_mk_enabled(self) -> bool:
        return self.mk.is_configured and self.db.get_setting("api_mk_number_enabled", "on") != "off"

    def _is_ivas_enabled(self) -> bool:
        return self.ivas.is_configured and self.db.get_setting("api_ivas_number_enabled", "on") != "off"

    # ---- IVAS global request budget (Prime 2026-12-24) ----
    # Live 429: "Rate limit of 10 requests per minute exceeded.
    # Retry after 50 seconds." So ALL IVAS endpoints (messages /
    # numbers stock / statistics balance) share ONE budget:
    # max 8 requests/minute, min 7.5s between any two requests.
    # Pending-code message checks get priority; stock/balance only
    # use leftover slots and yield while a code check is waiting.
    _IVAS_BUDGET_PER_MIN = 8
    _IVAS_MIN_GAP = 7.5

    def _ivas_budget_state(self):
        st = getattr(self, "_ivas_budget", None)
        if st is None:
            st = self._ivas_budget = {
                "times": [], "last": 0.0, "blocked_until": 0.0,
                "code_waiting": 0, "lock": asyncio.Lock()}
        return st

    def _ivas_note_429(self, message) -> float:
        """Honor Retry-After from a 429 body; returns wait seconds."""
        m = re.search(r"retry[^0-9]{0,20}(\d+)\s*(?:s|sec)", str(message or ""), re.I)
        wait = float(m.group(1)) if m else 60.0
        wait = max(5.0, min(wait, 600.0))
        st = self._ivas_budget_state()
        st["blocked_until"] = max(st["blocked_until"], time.time() + wait)
        self._ivas_sync_backoff_until = st["blocked_until"]
        return wait

    async def _ivas_budget_acquire(self, kind: str, max_wait: float) -> bool:
        """Reserve one IVAS request slot. kind: code|stockp|stock|balance.

        Fairness (Prime 2026-12-25: sob return diye 1ta nichi, bot e
        purono 6 range 1172, notun range asena): the old reserve rule
        let stock spend only when <6 of 8 slots were used, but the
        pending-code checker itself uses 6/min, so stock NEVER got a
        slot and authoritative replace never ran. Now manual/priority
        stock (stockp) may use the full 8/min budget (code checks
        still get 6/min; a stock page only delays one check by the
        7.5s gap), background stock may use up to 7, balance stays
        lowest. Total never exceeds 8/min, gap always honoured."""
        st = self._ivas_budget_state()
        started = time.time()
        deadline = started + max(0.0, max_wait)
        if kind == "code":
            st["code_waiting"] += 1
        elif kind == "stockp":
            st["stockp_waiting"] = int(st.get("stockp_waiting") or 0) + 1
        try:
            while True:
                now = time.time()
                async with st["lock"]:
                    st["times"] = [t for t in st["times"] if now - t < 60.0]
                    ready_at = max(
                        st["blocked_until"],
                        st["last"] + self._IVAS_MIN_GAP if st["last"] else 0.0,
                        (st["times"][0] + 60.0
                         if len(st["times"]) >= self._IVAS_BUDGET_PER_MIN else 0.0))
                    used = len(st["times"])
                    if kind == "code":
                        reserve_ok = used < self._IVAS_BUDGET_PER_MIN
                        # A priority stock page waiting >20s takes the
                        # next slot first, else it starves forever.
                        yield_ok = not (int(st.get("stockp_waiting") or 0) > 0
                                        and float(st.get("stockp_since") or 0)
                                        and now - float(st["stockp_since"]) > 20.0
                                        and used >= 6)
                    elif kind == "stockp":
                        reserve_ok = used < self._IVAS_BUDGET_PER_MIN
                        yield_ok = True
                    elif kind == "stock":
                        reserve_ok = used < 7
                        yield_ok = st["code_waiting"] == 0
                    else:  # balance: lowest
                        reserve_ok = used < 6
                        yield_ok = (st["code_waiting"] == 0
                                    and not int(st.get("stockp_waiting") or 0))
                    if kind == "stockp" and not st.get("stockp_since"):
                        st["stockp_since"] = started
                    if now >= ready_at and reserve_ok and yield_ok:
                        st["times"].append(now)
                        st["last"] = now
                        return True
                    wait = max(0.2, min(ready_at - now if ready_at > now else 0.5, 2.0))
                if now + wait > deadline:
                    return False
                await asyncio.sleep(wait)
        finally:
            if kind == "code":
                st["code_waiting"] = max(0, st["code_waiting"] - 1)
            elif kind == "stockp":
                st["stockp_waiting"] = max(
                    0, int(st.get("stockp_waiting") or 0) - 1)
                if not st["stockp_waiting"]:
                    st["stockp_since"] = 0.0

    async def ivas_call(self, kind: str, factory, max_wait: float = 0.0):
        """Run one IVAS API call inside the global budget.
        Returns None (no request made) if no slot within max_wait."""
        if not await self._ivas_budget_acquire(kind, max_wait):
            return None
        try:
            return await factory()
        except IVASError as exc:
            if exc.status_code == 429:
                self._ivas_note_429(exc.message)
            raise

    def _is_miahsms_enabled(self) -> bool:
        return self.miahsms.is_configured and self.db.get_setting("api_miahsms_number_enabled", "on") != "off"

    def _is_stex_enabled(self) -> bool:
        return self.stex.is_configured and self.db.get_setting("api_stex_number_enabled", "on") != "off"

    def _is_voltx_enabled(self) -> bool:
        return self.voltx.is_configured and self.db.get_setting("api_voltx_number_enabled", "on") != "off"

    # API Providers = shudhu console + OTP group forward (API Number theke alada)
    def _is_mk_console_enabled(self) -> bool:
        return self.mk.is_configured and self.db.get_setting("api_mk_console_enabled", "on") != "off"

    def _is_ivas_console_enabled(self) -> bool:
        return self.ivas.is_configured and self.db.get_setting("api_ivas_console_enabled", "on") != "off"

    def _is_miahsms_console_enabled(self) -> bool:
        return self.miahsms.is_configured and self.db.get_setting("api_miahsms_console_enabled", "on") != "off"

    def _is_stex_console_enabled(self) -> bool:
        return self.stex.is_configured and self.db.get_setting("api_stex_console_enabled", "on") != "off"

    def _is_voltx_console_enabled(self) -> bool:
        return self.voltx.is_configured and self.db.get_setting("api_voltx_console_enabled", "on") != "off"

    def _is_failover_enabled(self) -> bool:
        return (
            self.mk.is_configured
            and self.miahsms.is_configured
            and self.db.get_setting("api_failover_enabled", "off") == "on"
        )

    async def trigger_mk_failover(self, reason: str = "502/Timeout") -> bool:
        """Auto-switch from MK Network to MiahSMS when MK is down and alert admins."""
        if not self._is_failover_enabled() or not self._is_mk_enabled():
            return False
        self.db.set_setting("api_mk_number_enabled", "off")
        self.db.set_setting("api_miahsms_number_enabled", "on")
        self.db.set_setting("api_failover_active", "1")
        self._hot_ranges_cache.clear()
        try:
            await self.sync_miahsms_ranges()
        except Exception:
            pass
        if self.admin_ids:
            await self._notify_admins(
                f"⚠️ <b>MK Down ({html.escape(reason)}) → Switched to MiahSMS</b>\n"
                "Users will automatically receive numbers from <b>MiahSMS</b> until MK recovers."
            )
        return True

    def _mk_domain_label(self) -> str:
        url = self.mk.base_url.replace("https://", "").replace("http://", "")
        return url.split("/", 1)[0] or "v1mknetwork.com"


    # ---- MK Live Balance (Prime 2026-12-23) ----
    # Admin-only. Balance comes from MK whoami user.balance; no currency
    # is returned, so the exact number is shown with no tk/$ guess.
    def _mk_balance_cache(self) -> dict[str, Any]:
        try:
            data = json.loads(self.db.get_setting("mk_balance_cache", "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        return data if isinstance(data, dict) else {}

    @staticmethod
    def _mk_decimal(value: Any) -> Decimal | None:
        if value is None or isinstance(value, bool):
            return None
        try:
            return Decimal(str(value).strip())
        except (InvalidOperation, ValueError):
            return None

    @staticmethod
    def _mk_decimal_text(value: Decimal) -> str:
        text = format(value, "f")
        if "." in text:
            text = text.rstrip("0").rstrip(".")
        return text or "0"

    def _mk_balance_display(self) -> str:
        cache = self._mk_balance_cache()
        bal = self._mk_decimal(cache.get("balance"))
        if bal is None:
            return "—"
        text = "$" + self._mk_decimal_text(bal)
        if cache.get("stale"):
            text += " (last known)"
        return text

    def _admin_panel_text(self) -> str:
        # Prime 2026-12-24: no separate IVAS Balance header/button;
        # IVAS balance lives inside 💰 Panel Balance only.
        return "👑 <b>ADMIN PANEL</b>\nChoose an action:"

    def _mk_panel_url(self) -> str:
        # Existing MK Link domain (admin-set base URL host), panel root.
        return f"https://{self._mk_domain_label()}/"

    def _mk_balance_card(self) -> tuple[str, dict[str, Any]]:
        cache = self._mk_balance_cache()
        bal = self._mk_decimal(cache.get("balance"))
        change = self._mk_decimal(cache.get("last_change"))
        if change is None or change == 0:
            change_text = "—"
        else:
            sign = "+" if change > 0 else "-"
            change_text = sign + self._mk_decimal_text(abs(change))
        total_otp = cache.get("total_otps_received")
        pending = cache.get("pending_requests")
        access = str(cache.get("api_access") or "").strip()
        if cache.get("stale"):
            api_line = "🟡 API: Last known (MK unreachable)"
        elif access:
            api_line = f"🟢 API: {html.escape(access.title())}"
        else:
            api_line = "🟡 API: Checking…"
        updated_ts = cache.get("updated_at")
        if isinstance(updated_ts, (int, float)) and updated_ts:
            updated = datetime.datetime.fromtimestamp(
                float(updated_ts), tz=BDT_TZ).strftime("%I:%M %p BDT")
        else:
            updated = "—"
        lines = [
            "👑 <b>MK LIVE BALANCE</b> 👑",
            "━━━━━━━━━━━━━━",
            f"💰 Total Amount: <b>{("$" + html.escape(self._mk_decimal_text(bal))) if bal is not None else '—'}</b>",
            f"📈 Last Change: <b>{html.escape(change_text)}</b>",
            f"📩 Total OTP: <b>{html.escape(str(total_otp)) if total_otp is not None else '—'}</b>",
            f"⏳ Pending: <b>{html.escape(str(pending)) if pending is not None else '—'}</b>",
            api_line,
            f"🕐 Updated: {updated}",
        ]
        if cache.get("error"):
            lines.append(f"⚠️ {html.escape(str(cache['error']))}")
        kb = [
            [{"text": "🔄 Refresh", "callback_data": "mkbal_refresh",
              "style": "success"}],
            [{"text": "💸 MK Withdraw", "url": self._mk_panel_url(),
              "style": "primary"}],
            [{"text": "🔙 Back", "callback_data": "mkbal_back",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        return "\n".join(lines), {"inline_keyboard": kb}

    async def _send_mk_balance_card(self, chat_id, user_id, message_id=None,
                                    refresh: bool = True) -> None:
        if refresh:
            await self._refresh_mk_balance(force=True)
        text, markup = self._mk_balance_card()
        res = await self._show(chat_id, text, markup, message_id)
        mid = int((res or {}).get("result", {}).get("message_id") or message_id or 0)
        if mid:
            self._mk_balance_cards[int(user_id)] = {
                "chat_id": int(chat_id), "message_id": mid,
                "signature": self._mk_balance_signature(),
                "expires": time.monotonic() + 1800,
            }

    def _mk_balance_signature(self) -> str:
        cache = self._mk_balance_cache()
        return json.dumps({
            k: cache.get(k) for k in (
                "balance", "last_change", "total_otps_received",
                "pending_requests", "api_access", "stale", "error")
        }, sort_keys=True, default=str)

    async def _refresh_mk_balance(self, force: bool = False) -> dict[str, Any]:
        """Fetch MK whoami balance and cache it (silent; no alerts)."""
        cache = self._mk_balance_cache()
        now = time.time()
        if not force:
            try:
                if int(self.db.get_stats().get("assigned_numbers") or 0) > 0:
                    return cache  # code poll budget first while pending
            except Exception:
                pass
        if (not force and cache.get("updated_at")
                and now - float(cache["updated_at"]) < 10):
            return cache
        async with self._mk_balance_lock:
            cache = self._mk_balance_cache()
            now = time.time()
            if (not force and cache.get("updated_at")
                    and now - float(cache["updated_at"]) < 10):
                return cache
            if not self.mk.is_configured:
                cache = {**cache, "stale": True,
                         "error": "MK API key is not set in hosting Variables."}
                self.db.set_setting("mk_balance_cache", json.dumps(cache))
                return cache
            try:
                who = await asyncio.wait_for(self.mk.whoami(), timeout=8.0)
            except Exception:
                cache = {**cache, "stale": True,
                         "error": "MK is unreachable right now. Showing last known balance."}
                self.db.set_setting("mk_balance_cache", json.dumps(cache))
                await self._edit_open_mk_balance_cards()
                return cache
            user = who.get("user") if isinstance(who, dict) else None
            activity = who.get("activity") if isinstance(who, dict) else None
            user = user if isinstance(user, dict) else {}
            activity = activity if isinstance(activity, dict) else {}
            new_bal = self._mk_decimal(user.get("balance"))
            if new_bal is None:
                cache = {**cache, "stale": True,
                         "error": "MK did not return a balance. Showing last known balance."}
                self.db.set_setting("mk_balance_cache", json.dumps(cache))
                await self._edit_open_mk_balance_cards()
                return cache
            old_bal = self._mk_decimal(cache.get("balance"))
            changed = old_bal is not None and new_bal != old_bal
            last_change = cache.get("last_change")
            if changed:
                last_change = str(new_bal - old_bal)
            new_cache = {
                "balance": str(new_bal),
                "last_change": last_change,
                "total_otps_received": activity.get("total_otps_received"),
                "pending_requests": activity.get("pending_requests"),
                "api_access": user.get("api_access"),
                "updated_at": now,
                "stale": False,
                "error": "",
            }
            self.db.set_setting("mk_balance_cache", json.dumps(new_cache))
            # Milestone alert only (Prime 2026-12-23): each whole dollar
            # crossed upward, once ever per level (highest persisted, so
            # drop + rise again never re-alerts). Small changes: silent.
            milestone_raw = self.db.get_setting("mk_balance_milestone", "")
            level = int(new_bal // 1)
            if milestone_raw == "":
                self.db.set_setting("mk_balance_milestone", str(level))
            else:
                try:
                    milestone = int(milestone_raw)
                except ValueError:
                    milestone = level
                if level > milestone:
                    self.db.set_setting("mk_balance_milestone", str(level))
                    _now_bdt = datetime.datetime.now(BDT_TZ).strftime("%I:%M %p BDT")
                    await self._notify_admins(
                        f"👑 <b>MK BALANCE +{level}$</b> 👑\n"
                        "━━━━━━━━━━━━━━\n"
                        f"💰 Total Amount: <b>${html.escape(self._mk_decimal_text(new_bal))}</b>\n"
                        f"📈 Milestone: <b>${level}</b>\n"
                        f"🕐 {_now_bdt}")
            await self._edit_open_mk_balance_cards()
            return new_cache

    async def _edit_open_mk_balance_cards(self) -> None:
        if not self._mk_balance_cards:
            return
        signature = self._mk_balance_signature()
        text, markup = self._mk_balance_card()
        now = time.monotonic()
        for uid, card in list(self._mk_balance_cards.items()):
            if card.get("expires", 0) < now:
                self._mk_balance_cards.pop(uid, None)
                continue
            if card.get("signature") == signature:
                continue
            card["signature"] = signature
            try:
                await self.edit_message_text(
                    int(card["chat_id"]), int(card["message_id"]),
                    text, reply_markup=markup)
            except Exception:
                self._mk_balance_cards.pop(uid, None)

    async def check_mk_balance(self) -> None:
        """Panel Balance poll (Prime 2026-12-24): all panels ~20s, silent."""
        await self._refresh_all_panel_balances()

    def mini_mk_balance(self) -> dict[str, Any]:
        """Admin-only Mini App payload (called only after admin auth)."""
        cache = self._mk_balance_cache()
        return {
            "balance": self._mk_balance_display(),
            "last_change": cache.get("last_change"),
            "total_otps_received": cache.get("total_otps_received"),
            "pending_requests": cache.get("pending_requests"),
            "api_access": cache.get("api_access"),
            "stale": bool(cache.get("stale")),
            "withdraw_url": self._mk_panel_url(),
        }


    # ---- IVAS Balance (Prime 2026-12-24) ----
    # Admin-only. No balance endpoint/field exists in ivas_client
    # (only /numbers, /messages, /statistics), so capture a balance-like
    # field from any IVAS response if the API ever sends one; never
    # invent an amount. Stock/used always shown from the local pool.
    _IVAS_BALANCE_KEYS = (
        "balance", "available_balance", "current_balance",
        "account_balance", "wallet_balance", "credit", "credits",
        "credit_balance", "earnings", "total_earnings", "earned",
        "revenue", "total_revenue", "payout_balance",
    )

    def _ivas_balance_cache(self) -> dict[str, Any]:
        try:
            data = json.loads(self.db.get_setting("ivas_balance_cache", "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        return data if isinstance(data, dict) else {}

    @classmethod
    def _extract_ivas_balance(cls, payload: Any) -> tuple[Any, str, str] | None:
        """Return (value, field, currency) from nested IVAS payload."""
        stack = [(payload, 0)]
        currency = ""
        while stack:
            cur, depth = stack.pop(0)
            if depth > 4:
                continue
            if isinstance(cur, dict):
                for ck in ("currency", "currency_code", "currency_symbol"):
                    if isinstance(cur.get(ck), str) and cur[ck].strip():
                        currency = cur[ck].strip()
                for k in cls._IVAS_BALANCE_KEYS:
                    if k in cur:
                        v = cur[k]
                        if isinstance(v, dict):
                            for sub in ("amount", "value", "total"):
                                if sub in v:
                                    return v[sub], f"{k}.{sub}", currency
                        elif v is not None and not isinstance(v, (list, bool)):
                            return v, k, currency
                for v in cur.values():
                    if isinstance(v, (dict, list)):
                        stack.append((v, depth + 1))
            elif isinstance(cur, list):
                for v in cur[:20]:
                    if isinstance(v, (dict, list)):
                        stack.append((v, depth + 1))
        return None

    def _capture_ivas_balance(self, payload: Any) -> bool:
        found = self._extract_ivas_balance(payload)
        if not found:
            if isinstance(payload, dict):
                logger.info("ivas balance: no balance field; keys=%s",
                            sorted(str(k) for k in payload.keys())[:30])
            return False
        value, field, currency = found
        bal = self._mk_decimal(str(value).replace(",", "").replace("$", "").strip())
        if bal is None:
            return False
        cache = self._ivas_balance_cache()
        old = self._mk_decimal(cache.get("balance"))
        new_cache = {
            "balance": str(bal), "field": field, "currency": currency,
            "last_change": (str(bal - old) if old is not None and bal != old
                            else cache.get("last_change")),
            "updated_at": time.time(), "stale": False, "error": "",
        }
        self.db.set_setting("ivas_balance_cache", json.dumps(new_cache))
        return True

    def _ivas_balance_display(self) -> str:
        cache = self._ivas_balance_cache()
        bal = self._mk_decimal(cache.get("balance"))
        if bal is None:
            return "Not available from API"
        cur = str(cache.get("currency") or "").strip()
        prefix = "$" if cur in ("", "USD", "$") else (cur + " ")
        text = prefix + self._mk_decimal_text(bal)
        if cache.get("stale"):
            text += " (last known)"
        return text

    def _ivas_stock_counts(self) -> tuple[int, int, int]:
        avail = used = assigned = 0
        for r in self.db.list_all_ranges_stock():
            avail += int(r.get("avail") or 0)
            used += int(r.get("used") or 0)
            assigned += int(r.get("assigned") or 0)
        return avail, used, assigned

    async def _refresh_ivas_balance(self, force: bool = False) -> dict[str, Any]:
        cache = self._ivas_balance_cache()
        now = time.time()
        # Balance is lowest priority: background refresh at most
        # every 5 min, manual refresh at most every 60s, and only
        # inside the shared IVAS budget (code checks first).
        _fresh = 60 if force else 300
        if (cache.get("updated_at")
                and now - float(cache["updated_at"]) < _fresh):
            return cache
        if not self.ivas.is_configured:
            cache = {**cache, "stale": True,
                     "error": "IVAS API key is not set in hosting Variables."}
            self.db.set_setting("ivas_balance_cache", json.dumps(cache))
            return cache
        got = False
        try:
            stats = await asyncio.wait_for(
                self.ivas_call("balance", lambda: self.ivas.get_statistics(),
                               max_wait=8.0 if force else 0.0), timeout=20.0)
            if stats is not None:
                got = self._capture_ivas_balance(stats)
        except Exception:
            pass
        if not got:
            cache = self._ivas_balance_cache()
            cache = {**cache, "stale": bool(cache.get("balance")),
                     "error": "" if cache.get("balance") else
                     "Balance field not returned by IVAS API."}
            self.db.set_setting("ivas_balance_cache", json.dumps(cache))
        return self._ivas_balance_cache()

    # ---- Panel Balance (Prime 2026-12-24): all panels live ----
    _BALANCE_PANELS = (("mk","MK Network"),("ivas","IVAS"),("miahsms","MiahSMS"),
               ("stex","STEX"),("voltx","VoltxSMS"))
    def _panel_cache(self, panel):
        if panel=="mk": return self._mk_balance_cache()
        if panel=="ivas": return self._ivas_balance_cache()
        try:
            d=json.loads(self.db.get_setting(f"panel_balance_{panel}","{}") or "{}")
        except Exception: return {}
        return d if isinstance(d,dict) else {}
    def _panel_display(self, panel):
        if panel=="mk": return self._mk_balance_display()
        if panel=="ivas": return self._ivas_balance_display()
        c=self._panel_cache(panel); bal=self._mk_decimal(c.get("balance"))
        if bal is None: return "Not available from API"
        cur=str(c.get("currency") or "").strip()
        pre="$" if cur in ("","USD","$") else cur+" "
        t=pre+self._mk_decimal_text(bal)
        return t+(" (last known)" if c.get("stale") else "")
    def _panel_status(self,panel):
        client={"mk":self.mk,"ivas":self.ivas,"miahsms":self.miahsms,
                "stex":self.stex,"voltx":self.voltx}[panel]
        if not client.is_configured: return "🚫 No API key"
        c=self._panel_cache(panel)
        if self._mk_decimal(c.get("balance")) is None: return "🟡 Checking / no balance field"
        return "🟡 Last known" if c.get("stale") else "🟢 Live"
    async def _refresh_generic_panel(self,panel,force=False):
        client={"miahsms":self.miahsms,"stex":self.stex,"voltx":self.voltx}[panel]
        cache=self._panel_cache(panel); now=time.time()
        if not force and cache.get("updated_at") and now-float(cache["updated_at"])<25:
            return cache
        if not client.is_configured:
            cache={**cache,"stale":True,"error":"API key is not set in hosting Variables."}
            self.db.set_setting(f"panel_balance_{panel}",json.dumps(cache)); return cache
        got=None
        for fn in ("live_access","success_otp_info","success_otp","console","live_console"):
            f=getattr(client,fn,None)
            if not f: continue
            try:
                payload=await asyncio.wait_for(f(),timeout=8.0)
            except Exception: continue
            got=self._extract_ivas_balance(payload)
            if got: break
            if isinstance(payload,dict):
                logger.info("%s balance: no balance field; keys=%s",panel,
                            sorted(str(k) for k in payload.keys())[:30])
        if got:
            value,field,currency=got
            bal=self._mk_decimal(str(value).replace(",","").replace("$","").strip())
            if bal is not None:
                old=self._mk_decimal(cache.get("balance"))
                cache={"balance":str(bal),"field":field,"currency":currency,
                       "last_change":(str(bal-old) if old is not None and bal!=old else cache.get("last_change")),
                       "updated_at":now,"stale":False,"error":""}
                self.db.set_setting(f"panel_balance_{panel}",json.dumps(cache))
                return cache
        cache={**cache,"stale":bool(cache.get("balance")),
               "error":"" if cache.get("balance") else "Balance field not returned by API."}
        self.db.set_setting(f"panel_balance_{panel}",json.dumps(cache)); return cache
    async def _refresh_panel_balance(self,panel,force=False):
        if panel=="mk": return await self._refresh_mk_balance(force=force)
        if panel=="ivas": return await self._refresh_ivas_balance(force=force)
        return await self._refresh_generic_panel(panel,force=force)
    async def _refresh_all_panel_balances(self,force=False):
        await asyncio.gather(*[self._refresh_panel_balance(p,force=force)
                               for p,_ in self._BALANCE_PANELS],return_exceptions=True)
        await self._edit_open_panel_cards()
    def _panel_balance_list(self):
        lines=["👑 <b>PANEL BALANCE</b> 👑","━━━━━━━━━━━━━━"]
        kb=[]
        for panel,name in self._BALANCE_PANELS:
            lines.append(f"💰 {name}: <b>{html.escape(self._panel_display(panel))}</b> • {self._panel_status(panel)}")
            kb.append([{"text":f"💰 {name} — {self._panel_display(panel)}",
                        "callback_data":f"panelbal:{panel}","style":"success"}])
        lines.append("🕐 Live update: every ~20 seconds")
        kb.append([{"text":"🔄 Refresh All","callback_data":"panelbal_refresh","style":"primary"}])
        kb.append([{"text":"🔙 Back","callback_data":"panelbal_back","style":"primary"},
                   {"text":"🏠 Main Menu","callback_data":"back_to_menu","style":"danger"}])
        return "\n".join(lines),{"inline_keyboard":kb}
    def _panel_balance_card(self,panel):
        name=dict(self._BALANCE_PANELS)[panel]; c=self._panel_cache(panel)
        change=self._mk_decimal(c.get("last_change"))
        ch="—" if not change else ("+" if change>0 else "-")+self._mk_decimal_text(abs(change))
        upd=c.get("updated_at")
        upd_txt=(datetime.datetime.fromtimestamp(float(upd),tz=BDT_TZ).strftime("%I:%M %p BDT")
                 if isinstance(upd,(int,float)) and upd else "—")
        lines=[f"👑 <b>{name.upper()} BALANCE</b> 👑","━━━━━━━━━━━━━━",
               f"💰 Balance: <b>{html.escape(self._panel_display(panel))}</b>",
               f"📈 Last Change: <b>{html.escape(ch)}</b>",
               f"{self._panel_status(panel)}"]
        if panel=="mk":
            lines.append(f"📩 Total OTP: <b>{c.get('total_otps_received') if c.get('total_otps_received') is not None else '—'}</b> · ⏳ Pending: <b>{c.get('pending_requests') if c.get('pending_requests') is not None else '—'}</b>")
        if panel=="ivas":
            a,u,asg=self._ivas_stock_counts()
            lines.append(f"📦 Stock: <b>{a}</b> · ✅ Used: <b>{u}</b> · ⏳ Assigned: <b>{asg}</b>")
        lines.append(f"🕐 Updated: {upd_txt}")
        if self._mk_decimal(c.get("balance")) is None:
            lines.append(f"⚠️ {name} API balance field dey na — amount banano hobe na.")
        if c.get("error"): lines.append(f"⚠️ {html.escape(str(c['error']))}")
        kb=[[{"text":"🔄 Refresh","callback_data":f"panelbal_refresh:{panel}","style":"success"}],
            [{"text":"🔙 Back","callback_data":"panelbal_list","style":"primary"},
             {"text":"🏠 Main Menu","callback_data":"back_to_menu","style":"danger"}]]
        return "\n".join(lines),{"inline_keyboard":kb}
    async def _send_panel_balance(self,chat_id,user_id,message_id=None,panel=None,refresh=True):
        # IVAS buttons fix: cached card age, refresh background e —
        # budget/API wait e page dead thakbe na, card auto-edit hobe.
        text,markup=(self._panel_balance_card(panel) if panel else self._panel_balance_list())
        res=await self._show(chat_id,text,markup,message_id)
        mid=int((res or {}).get("result",{}).get("message_id") or message_id or 0)
        if mid:
            if not hasattr(self,"_panel_balance_cards"): self._panel_balance_cards={}
            sig="\n".join(l for l in text.split("\n") if "Updated:" not in l)
            self._panel_balance_cards[int(user_id)]={"chat_id":int(chat_id),"message_id":mid,
                "panel":panel,"signature":sig,"expires":time.monotonic()+1800}
        if refresh:
            async def _bg_refresh():
                try:
                    if panel: await self._refresh_panel_balance(panel,force=True)
                    else: await self._refresh_all_panel_balances(force=True)
                except Exception:
                    pass
                await self._edit_open_panel_cards()
            asyncio.create_task(_bg_refresh())
    async def _edit_open_panel_cards(self):
        cards=getattr(self,"_panel_balance_cards",{})
        for uid,card in list(cards.items()):
            if card.get("expires",0)<time.monotonic(): cards.pop(uid,None); continue
            panel=card.get("panel")
            text,markup=(self._panel_balance_card(panel) if panel else self._panel_balance_list())
            # ignore Updated-time-only changes
            sig="\n".join(l for l in text.split("\n") if "Updated:" not in l)
            if card.get("signature")==sig: continue
            card["signature"]=sig
            try: await self.edit_message_text(int(card["chat_id"]),int(card["message_id"]),text,reply_markup=markup)
            except Exception: cards.pop(uid,None)


    def _admin_mk_url_keyboard(self) -> dict[str, Any]:
        cur = self.mk.base_url
        presets = [
            ("v1mknetwork.com", "https://v1mknetwork.com/api/v3/public"),
            ("mknetworkbd.com", "https://mknetworkbd.com/api/v3/public"),
        ]
        rows: list[list[dict[str, Any]]] = []
        for label, url in presets:
            active = cur == url
            rows.append([{
                "text": f"{'✅ ' if active else ''}{label}",
                "callback_data": f"api_mk_preset:{label}",
                "style": "success" if active else "primary",
            }])
        rows.append([{"text": "✏️ Custom MK URL", "callback_data": "api_mk_custom", "style": "primary"}])
        rows.append([{"text": "🔙 Back", "callback_data": "apictl_detail:mk", "style": "primary"}, {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        return {"inline_keyboard": rows}

    def _admin_api_providers_keyboard(self) -> dict[str, Any]:
        mk_on = self._is_mk_console_enabled()
        iv_on = self._is_ivas_console_enabled()
        ms_on = self._is_miahsms_console_enabled()
        sx_on = self._is_stex_console_enabled()
        vx_on = self._is_voltx_console_enabled()
        fo_on = self._is_failover_enabled()
        mk_cfg = "" if self.mk.is_configured else " (No Key)"
        iv_cfg = "" if self.ivas.is_configured else " (No Key)"
        ms_cfg = "" if self.miahsms.is_configured else " (No Key)"
        sx_cfg = "" if self.stex.is_configured else " (No Key)"
        vx_cfg = "" if self.voltx.is_configured else " (No Key)"
        return {
            "inline_keyboard": [
                [
                    {
                        "text": f"MK Network: {'ON' if mk_on else 'OFF'}{mk_cfg}",
                        "callback_data": "api_toggle:mk",
                        "style": "success" if mk_on else "danger",
                    },
                    {
                        "text": f"🌐 {self._mk_domain_label()}",
                        "callback_data": "api_mk_url",
                        "style": "primary",
                    },
                ],
                [
                    {
                        "text": f"MiahSMS: {'ON' if ms_on else 'OFF'}{ms_cfg}",
                        "callback_data": "api_toggle:miahsms",
                        "style": "success" if ms_on else "danger",
                    },
                    {
                        "text": f"StexSMS: {'ON' if sx_on else 'OFF'}{sx_cfg}",
                        "callback_data": "api_toggle:stex",
                        "style": "success" if sx_on else "danger",
                    },
                ],
                [
                    {
                        "text": f"VoltxSMS: {'ON' if vx_on else 'OFF'}{vx_cfg}",
                        "callback_data": "api_toggle:voltx",
                        "style": "success" if vx_on else "danger",
                    },
                    {
                        "text": f"IVAS SMS: {'ON' if iv_on else 'OFF'}{iv_cfg}",
                        "callback_data": "api_toggle:ivas",
                        "style": "success" if iv_on else "danger",
                    },
                ],
                [
                    {
                        "text": f"Auto-Failover (MK↔MiahSMS): {'ON' if fo_on else 'OFF'}",
                        "callback_data": "api_toggle:failover",
                        "style": "success" if fo_on else "danger",
                    }
                ],
                [
                    {
                        "text": "🔄 Sync MiahSMS",
                        "callback_data": "api_test:miahsms",
                        "style": "primary",
                    },
                    {
                        "text": "🔄 Sync StexSMS",
                        "callback_data": "api_test:stex",
                        "style": "primary",
                    },
                ],
                [
                    {
                        "text": "🔄 Sync Voltx",
                        "callback_data": "api_test:voltx",
                        "style": "primary",
                    },
                    {
                        "text": "🔄 Sync IVAS",
                        "callback_data": "api_test:ivas",
                        "style": "primary",
                    },
                ],
                [{"text": "⬅️ Back to Admin", "callback_data": "api_back_admin", "style": "danger"}],
            ]
        }

    async def _sync_2oo9_ranges(self, api_client: StexSMSClient, prefix: str, badge: str) -> tuple[int, str]:
        """Pull live services & ranges from a 2oo9-based provider (StexSMS / VoltxSMS) into dynamic_ranges."""
        if not api_client.is_configured:
            return 0, f"{api_client.provider_label} API_KEY not set"
        try:
            acc = await api_client.live_access()
        except StexSMSError as exc:
            return 0, f"{exc.status_code}: {exc.message}"

        services = self._liveaccess_services(acc)
        hot_ranges: set[str] = set()
        try:
            con = await api_client.console()
            for row in (con.get("data") or {}).get("hits") or []:
                rng_c = str(row.get("range") or "").strip().upper()
                if rng_c:
                    hot_ranges.add(rng_c)
        except StexSMSError:
            pass

        by_range: dict[str, set[str]] = {}
        rate_by_range: dict[str, float] = {}
        for svc_obj in services:
            sid = self._svc_obj_name(svc_obj)
            if not sid:
                continue
            svc_rate = self._extract_provider_rate(svc_obj)
            for raw_rng in svc_obj.get("ranges") or []:
                rng = self._range_obj_code(raw_rng)
                rng_rate = (self._extract_provider_rate(raw_rng) if isinstance(raw_rng, dict) else 0) or svc_rate
                if rng:
                    by_range.setdefault(rng, set()).add(sid)
                    if rng_rate > rate_by_range.get(rng, 0):
                        rate_by_range[rng] = rng_rate

        if not by_range:
            return 0, "No live ranges returned"

        items: list[dict[str, Any]] = []
        for rng, svcs in by_range.items():
            clean_digits = "".join(ch for ch in rng if ch.isdigit())
            resolved = country_for_range(clean_digits or rng)
            country = resolved if resolved != "Unknown" else rng
            items.append({
                "range": f"{prefix}{rng}",
                "country": f"{country} {badge}",
                "services": sorted(svcs),
                "health": "excellent" if rng in hot_ranges else "good",
                "provider_rate": rate_by_range.get(rng, 0),
            })

        self.db.sync_mk_ranges(items, prefix=prefix)
        return len(items), f"synced {len(items)} ranges"

    async def sync_stex_ranges(self) -> tuple[int, str]:
        return await self._sync_2oo9_ranges(self.stex, "SX:", "💠")

    async def sync_voltx_ranges(self) -> tuple[int, str]:
        return await self._sync_2oo9_ranges(self.voltx, "VX:", "❇️")

    async def sync_miahsms_ranges(self) -> tuple[int, str]:
        """Pull live services & ranges from MiahSMS /api/liveaccess into dynamic_ranges."""
        if not self.miahsms.is_configured:
            return 0, "MIAHSMS_API_KEY not set"
        try:
            acc = await self.miahsms.live_access()
        except MiahSMSError as exc:
            return 0, f"{exc.status_code}: {exc.message}"

        services = self._liveaccess_services(acc)
        console_countries: dict[str, str] = {}
        hot_ranges: set[str] = set()
        try:
            con = await self.miahsms.live_console(since=0, limit=100)
            for row in (con.get("data") or {}).get("otps") or []:
                if row.get("hidden"):
                    continue
                rng_c = str(row.get("range") or "").strip().upper()
                cty_c = str(row.get("country") or "").strip()
                if rng_c:
                    hot_ranges.add(rng_c)
                    if cty_c:
                        console_countries[rng_c] = cty_c
        except MiahSMSError:
            pass

        by_range: dict[str, set[str]] = {}
        rate_by_range: dict[str, float] = {}
        for svc_obj in services:
            sid = self._svc_obj_name(svc_obj)
            if not sid:
                continue
            svc_rate = self._extract_provider_rate(svc_obj)
            for raw_rng in svc_obj.get("ranges") or []:
                rng = self._range_obj_code(raw_rng)
                rng_rate = (self._extract_provider_rate(raw_rng) if isinstance(raw_rng, dict) else 0) or svc_rate
                if rng:
                    by_range.setdefault(rng, set()).add(sid)
                    if rng_rate > rate_by_range.get(rng, 0):
                        rate_by_range[rng] = rng_rate

        if not by_range:
            return 0, "No live ranges returned"

        items: list[dict[str, Any]] = []
        for rng, svcs in by_range.items():
            clean_digits = "".join(ch for ch in rng if ch.isdigit())
            country = console_countries.get(rng) or ""
            if not country or country.lower() == "unknown":
                resolved = country_for_range(clean_digits or rng)
                country = resolved if resolved != "Unknown" else rng
            items.append({
                "range": f"MS:{rng}",
                "country": country,
                "services": sorted(svcs),
                "health": "excellent" if rng in hot_ranges else "good",
                "provider_rate": rate_by_range.get(rng, 0),
            })

        self.db.sync_mk_ranges(items, prefix="MS:")
        return len(items), f"synced {len(items)} ranges"

    def _ivas_sync_task(self, clear_cache: bool = False,
                        priority: bool = False):
        """One shared in-flight IVAS sync task (Prime 2026-12-24).

        Button pages must never sit dead waiting on the 8/min IVAS
        budget: they render cached stock at once, this task syncs in
        the background, and the page re-edits itself when it lands.
        A clear-cache request arriving mid-sync queues one follow-up
        clear sync instead of being silently dropped."""
        task = getattr(self, "_ivas_sync_task_obj", None)
        if task is not None and not task.done():
            if clear_cache:
                self._ivas_sync_clear_pending = True
            if priority:
                # Upgrade the running background sync to priority
                # slots so a manual Resync queued behind it still
                # completes instead of starving on the budget.
                self._ivas_sync_boost = True
            return task

        async def _run():
            try:
                result = await self._sync_ivas_numbers_inner(
                    clear_cache=clear_cache, priority=priority)
                if getattr(self, "_ivas_sync_clear_pending", False):
                    self._ivas_sync_clear_pending = False
                    result = await self._sync_ivas_numbers_inner(
                        clear_cache=True, priority=True)
                return result
            finally:
                self._ivas_sync_boost = False

        task = asyncio.create_task(_run())
        self._ivas_sync_task_obj = task
        return task

    async def sync_ivas_numbers(self, clear_cache: bool = False, priority: bool = False) -> tuple[int, str]:
        # Parallel sync calls share one in-flight fetch; shielded so a
        # caller timing out never cancels the sync itself.
        return await asyncio.shield(
            self._ivas_sync_task(clear_cache=clear_cache, priority=priority))

    def _ivas_sync_background(self, clear_cache: bool = False,
                              priority: bool = True, on_done=None):
        task = self._ivas_sync_task(clear_cache=clear_cache,
                                     priority=priority)
        if on_done is not None:
            async def _after():
                try:
                    result = await asyncio.shield(task)
                except Exception as exc:  # sync errors are reported, not raised
                    result = (0, str(exc))
                try:
                    await on_done(result)
                except Exception:
                    logger.exception("ivas sync on_done failed")
            asyncio.create_task(_after())
        return task

    async def _sync_ivas_numbers_inner(self, clear_cache: bool = False, priority: bool = False) -> tuple[int, str]:
        """Pull the full stocked-number list from IVAS into the local pool.

        IVAS model (Prime 2026-12-24): numbers are already taken/stocked
        on the IVAS account; the bot only allocates from that pool. Sync
        reconciles the pool with the account: new stock in, stale stock
        (left the account) out, assigned/used untouched."""
        if not self.ivas.is_configured:
            return 0, "IVAS_API_KEY not set"
        items: list[tuple[str, str]] = []
        _seen_nums = set()
        _raw_rows = 0
        self._ivas_sync_progress = {"page": 0, "fetched": 0, "error": ""}
        self._ivas_prev_page_items = 0
        try:
            page = 1
            while page <= 50:
                self._ivas_sync_progress["page"] = page
                # Retry THIS page on 429/transient instead of throwing
                # away every fetched page and keeping the old pool
                # forever (Prime 2026-12-25: purono range gayeb
                # hocche na, notun asche na). 429 waits Retry-After
                # inside the budget gate; max 4 tries per page.
                res = None
                _try = 0
                while True:
                    _try += 1
                    try:
                        res = await self.ivas_call(
                            "stockp" if (priority or getattr(
                                self, "_ivas_sync_boost", False)) else "stock",
                            lambda page=page: self.ivas.get_numbers(
                                page=page, per_page=100),
                            max_wait=300.0)
                    except IVASError as _exc:
                        if _try >= 4 or _exc.status_code in (400, 401, 403, 404):
                            raise
                        self._ivas_sync_progress["error"] = (
                            f"page {page} retry {_try}: "
                            f"{_exc.status_code} {_exc.message}")
                        await asyncio.sleep(
                            5.0 if _exc.status_code == 429 else 3.0)
                        continue
                    if res is not None:
                        break
                    if _try >= 4:
                        raise IVASError(
                            429, "IVAS budget full; stock sync deferred")
                    await asyncio.sleep(5.0)
                self._ivas_sync_progress["error"] = ""
                self._capture_ivas_balance(res)
                rows = []
                _stack = [res]
                while _stack and not rows:
                    _cur = _stack.pop()
                    if isinstance(_cur, list):
                        rows = [x if isinstance(x, dict) else {"number": x}
                                for x in _cur
                                if isinstance(x, (dict, str, int))]
                    elif isinstance(_cur, dict):
                        for _k in ("numbers", "items", "data", "results",
                                   "records", "list", "ranges"):
                            _v = _cur.get(_k)
                            if isinstance(_v, list) and _v:
                                rows = [x if isinstance(x, dict)
                                        else {"number": x} for x in _v
                                        if isinstance(x, (dict, str, int))]
                                break
                            if isinstance(_v, dict):
                                _stack.append(_v)
                # Expand nested range groups {range_name, numbers:[...]}
                _expanded = []
                for _r in rows:
                    if isinstance(_r, dict):
                        _nested = None
                        for _nk in ("numbers", "items", "records"):
                            if isinstance(_r.get(_nk), list) and _r[_nk] and \
                                    isinstance(_r[_nk][0], (dict, str, int)):
                                _nested = _r[_nk]
                                break
                        _own = str(_r.get("number") or _r.get("phone")
                                   or "").strip()
                        if _nested and not _own:
                            _prng = str(_r.get("range_name") or _r.get("range")
                                        or _r.get("name") or "").strip()
                            for _x in _nested:
                                _d = dict(_x) if isinstance(_x, dict) \
                                    else {"number": _x}
                                if _prng and not _d.get("range_name"):
                                    _d["range_name"] = _prng
                                _expanded.append(_d)
                            continue
                    _expanded.append(_r)
                rows = _expanded
                for r in rows:
                    if not isinstance(r, dict):
                        continue
                    # Skip rows the panel itself marks dead/returned.
                    st = str(r.get("status") or r.get("state") or "").strip().lower()
                    if st in ("removed", "deleted", "expired", "inactive",
                              "disabled", "returned", "released",
                              "withdrawn", "cancelled", "canceled"):
                        continue
                    num = ""
                    for k in ("number", "phone", "msisdn", "phone_number",
                              "mobile", "num", "value"):
                        _nv = r.get(k)
                        if isinstance(_nv, dict):
                            _nv = next((_nv.get(_kk) for _kk in
                                        ("number", "phone", "msisdn", "value")
                                        if _nv.get(_kk)), "")
                        num = "".join(ch for ch in str(_nv or "") if ch.isdigit())
                        if len(num) >= 7:
                            break
                    rng = ""
                    for k in ("range_name", "range", "rangeName", "country",
                              "country_name", "name", "operator"):
                        rng = str(r.get(k) or "").strip()
                        if rng:
                            break
                    # Already used on the IVAS website? Panel SMS-history
                    # fields -> auto-exclude from the assignable pool.
                    used_flag = False
                    for k in ("has_received_sms", "received_sms", "sms_received",
                              "has_sms", "used", "is_used"):
                        v = r.get(k)
                        if v is True or str(v).strip().lower() in ("1", "true", "yes"):
                            used_flag = True
                    for k in ("sms_count", "messages_count", "message_count",
                              "total_sms", "sms_total", "received_count",
                              "otp_count", "total_otps", "hits"):
                        try:
                            if int(float(r.get(k) or 0)) > 0:
                                used_flag = True
                        except (TypeError, ValueError):
                            pass
                    for k in ("last_sms_at", "last_message_at", "last_otp_at",
                              "last_received_at"):
                        if str(r.get(k) or "").strip() not in ("", "0", "None", "null"):
                            used_flag = True
                    if len(num) >= 7:
                        _raw_rows += 1
                        if num not in _seen_nums:
                            _seen_nums.add(num)
                            items.append((num, rng or "Unknown", used_flag))
                self._ivas_sync_progress["fetched"] = len(items)
                pag = res.get("pagination") or res.get("meta") or {}
                if not isinstance(pag, dict):
                    pag = {}
                _data = res.get("data") if isinstance(res.get("data"), dict) else {}
                last = (pag.get("last_page") or pag.get("total_pages")
                        or pag.get("pages") or _data.get("last_page"))
                try:
                    last_i = int(last) if last else 0
                except (TypeError, ValueError):
                    last_i = 0
                _total = (pag.get("total") or pag.get("total_count")
                          or res.get("total") or _data.get("total"))
                try:
                    _total_i = int(_total) if _total else 0
                except (TypeError, ValueError):
                    _total_i = 0
                # Duplicate-page guard (Prime 2026-12-24 Resync
                # asena): if the panel ignores page params and
                # repeats page 1, 50 pages x budget slots meant the
                # sync never finished. A page with zero NEW numbers
                # ends the fetch.
                _page_new = len(items) - int(
                    getattr(self, "_ivas_prev_page_items", 0) or 0)
                self._ivas_prev_page_items = len(items)
                if page == 1 and not rows and _total_i > 0:
                    raise IVASError(502, "IVAS numbers shape bujha jayni "
                                    f"(total {_total_i}, rows 0)")
                if last_i and page >= last_i:
                    break
                if _total_i and len(items) >= _total_i:
                    break
                _more = bool((last_i and page < last_i)
                             or (_total_i and len(items) < _total_i))
                if _page_new == 0:
                    if _more:
                        raise IVASError(502, "IVAS page repeat hocche, "
                                        f"fetched {len(items)}/{_total_i or '?'}")
                    break
                if len(rows) < 100 and not _more:
                    break
                page += 1
        except Exception as exc:
            # Failed fetch: keep pool, mark stale. Assign still uses
            # known cached stock (Prime 2026-12-24: 429/stale must
            # not block a number the panel already stocked).
            _code = getattr(exc, "status_code", 502)
            _msg = getattr(exc, "message", str(exc))
            self._ivas_last_sync_error = f"{_code}: {_msg}"
            self._ivas_sync_failed_at = time.time()
            self._ivas_sync_progress = {"page": page, "fetched": len(items),
                                        "error": self._ivas_last_sync_error}
            _added_partial = 0
            if items:
                # Partial fetch: notun range/number bot e ashuk ekhoni,
                # purono removal shudhu full fetch holei hobe.
                try:
                    _t, _added_partial, _st = await asyncio.to_thread(
                        lambda: self.db.sync_ivas_stock(
                            items, authoritative=False))
                except Exception:
                    pass
            self._ivas_last_sync_info = {
                "fetched": len(items), "raw": _raw_rows,
                "added": _added_partial,
                "removed": 0, "error": self._ivas_last_sync_error,
                "partial": True}
            if _code == 429:
                self._ivas_note_429(_msg)
            # Auto-retry once in background so old ranges do not stay
            # forever waiting for Prime to tap Resync again.
            if not getattr(self, "_ivas_sync_retry_armed", False):
                self._ivas_sync_retry_armed = True
                async def _retry_later():
                    try:
                        await asyncio.sleep(65.0)
                        await asyncio.shield(self._ivas_sync_task(
                            priority=True))
                    except Exception:
                        pass
                    finally:
                        self._ivas_sync_retry_armed = False
                try:
                    asyncio.create_task(_retry_later())
                except Exception:
                    self._ivas_sync_retry_armed = False
            return 0, self._ivas_last_sync_error
        # Authoritative sync (Prime 2026-12-24): reaching here means
        # EVERY page fetched OK. Empty items = Prime returned all
        # numbers on IVAS -> available pool clears exactly, countries
        # disappear. (Old bug: empty was treated as error and the
        # stale 785-number pool kept being handed out.)
        # Old-cache clear (Prime 2026-12-24): on the first successful
        # sync after this deploy, and whenever admin taps Clear Cache,
        # drop the stale available pool first, then rebuild from the
        # panel. Fetch already succeeded above, so a failed/empty
        # fetch never wipes stock. Assigned/used/blocked preserved.
        _first = self.db.get_setting("ivas_cache_clear_v1", "") != "1"
        cleared = 0
        if clear_cache or _first:
            cleared = await asyncio.to_thread(
                self.db.clear_ivas_available_cache)
            self.db.set_setting("ivas_cache_clear_v1", "1")
        total, new_count, stale = await asyncio.to_thread(
            self.db.sync_ivas_stock, items)
        self._ivas_last_sync_error = ""
        self._ivas_last_sync_at = time.time()
        self._ivas_prev_page_items = 0
        self._ivas_sync_progress = {"page": page, "fetched": len(items),
                                    "error": ""}
        self._ivas_last_sync_info = {
            "fetched": len(items), "raw": _raw_rows, "added": new_count,
            "removed": stale, "error": "", "at": self._ivas_last_sync_at}
        # Stock crossing/rearm check per merged country: low alert
        # below 20 and a separate one-time empty alert at 0. Include
        # zero-available groups, plus countries that vanished from
        # the pool entirely (all numbers returned -> rows removed),
        # so stock sesh hole admin msg jay (Prime 2026-12-24).
        try:
            _groups = self._ivas_stock_groups(include_empty=True)
            _seen_countries = set()
            for _g in _groups:
                _seen_countries.add(_g["country"].lower())
                _any_num = next((n for _k in ("available", "assigned",
                                               "used", "blocked")
                                 for n in _g[_k]), "")
                await self._ivas_low_stock_check(
                    _g["country"], len(_g["available"]),
                    flag=(flag_for_number(_any_num) if _any_num else "🌍"))
            for _key, _prev in list(
                    getattr(self, "_ivas_stock_known", {}).items()):
                if _key not in _seen_countries and int(_prev or 0) > 0:
                    _meta = getattr(self, "_ivas_stock_known_meta", {}).get(_key, {})
                    await self._ivas_low_stock_check(
                        _meta.get("country") or _key.title(), 0,
                        flag=_meta.get("flag") or "🌍")
        except Exception:
            pass
        avail = sum(int(r.get("avail") or 0)
                    for r in self.db.list_all_ranges_stock())
        return total, (f"stock {total} (new {new_count}, stale removed {stale}, "
                       f"available {avail}"
                       + (f", cache cleared {cleared}" if cleared else "")
                       + ")")

    def _is_withdraw_method_enabled(self, method: str) -> bool:
        if method not in self._withdraw_methods():
            return False
        raw = self.db.get_setting(f"wm_{method}", "\x00missing")
        if raw == "\x00missing":
            return method in ("bKash", "Nagad")
        return raw == "on"

    def _get_enabled_withdraw_methods(self) -> list[str]:
        return [m for m in self._withdraw_methods()
                if self._is_withdraw_method_enabled(m)]

    def _admin_withdraw_methods_keyboard(self) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        for i, m in enumerate(self._withdraw_methods()):
            on = self._is_withdraw_method_enabled(m)
            rows.append([{
                "text": f"💸 {m} • {'✅ ON' if on else '🚫 OFF'}",
                "callback_data": f"wm_detail:{i}",
                "style": "success" if on else "danger",
            }])
        rows.append([{"text": "➕ Add Method", "callback_data": "wm_add",
                      "style": "success"}])
        rows.append([{"text": "🔙 Back", "callback_data": "wm_back", "style": "primary"},
                     {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                      "style": "danger"}])
        return {"inline_keyboard": rows}

    def _user_withdraw_keyboard(self) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        _methods = self._get_enabled_withdraw_methods()
        _order = [str(x) for x in ((self._a2z().get("wm") or {}).get("order") or [])]
        if _order:
            _methods = sorted(_methods, key=lambda m: (
                _order.index(m) if m in _order else len(_order)))
        for m in _methods:
            rows.append([{"text": m, "callback_data": f"withdraw_method:{m}", "style": "primary"}])
        rows.append([{"text": "🏠 Main Menu", "callback_data": "withdraw_cancel", "style": "danger"}])
        return {"inline_keyboard": rows}

    @staticmethod
    def _withdraw_step_keyboard() -> dict[str, Any]:
        return {"inline_keyboard": [[
            {"text": "⬅️ Back", "callback_data": "withdraw_back", "style": "primary"},
            {"text": "🏠 Main Menu", "callback_data": "withdraw_cancel", "style": "danger"},
        ]]}

    def miniapp_url(self) -> str:
        url = os.getenv("MINIAPP_URL", "").strip()
        if not url:
            domain = os.getenv("RAILWAY_PUBLIC_DOMAIN", "").strip()
            if domain:
                url = f"https://{domain}/miniapp"
        elif not url.rstrip("/").endswith("/miniapp"):
            url = url.rstrip("/") + "/miniapp"
        return url if url.startswith("https://") else ""

    def _miniapp_on(self) -> bool:
        return False  # Prime 2026-12-24: Mini App removed

    def _user_menu_keyboard(
        self, user_id: int, is_admin: bool = False
    ) -> dict[str, Any]:
        """User menu for this user, with WITHDRAW shown only at 205+ tk."""
        kb = user_menu_keyboard(
            is_admin=is_admin, balance=self.db.get_user_balance(user_id),
            buttons_on=self._menu_buttons_on(),
            customize=self._menu_customize(),
        )
        # NOTE: reply-keyboard web_app buttons get EMPTY initData from
        # Telegram, so the Mini App cannot authenticate from them.
        # OPEN APP is sent as an inline button + chat menu button instead.
        return kb

    def _miniapp_inline_keyboard(self) -> dict[str, Any] | None:
        url = self.miniapp_url()
        if not url or not self._miniapp_on():
            return None
        cfg = self._a2z_cfg("open_app")
        if cfg.get("on") is False:
            return None
        btn = {"text": self._a2z_label("open_app"),
               "web_app": {"url": url}}
        if cfg.get("style") in ("success", "primary", "danger"):
            btn["style"] = cfg["style"]
        return {"inline_keyboard": [[btn]]}

    async def _ensure_miniapp_menu_button(self, force: bool = False) -> None:
        """Sync chat menu button with Mini App switch (Prime 2026-12-23).

        ON + public URL -> web_app OPEN APP. OFF (or no URL) -> default
        commands button, so OPEN APP disappears everywhere. NEVER block
        startup//start/toggle on this cosmetic call: tg_call retries
        Telegram 429 with long sleeps, and awaiting it in the lifespan
        before polling starts made every button dead live (2026-12-22).
        Hard 5s timeout + attempt throttle; force bypasses throttle on
        an explicit admin toggle."""
        if not self.token:
            return
        url = self.miniapp_url() if self._miniapp_on() else ""
        if self._a2z_cfg("open_app").get("on") is False:
            url = ""
        state = (url + "|" + self._a2z_label("open_app")) if url else "default"
        if not force and getattr(self, "_miniapp_menu_set_for", "") == state:
            return
        now = time.monotonic()
        if not force and now - getattr(self, "_miniapp_menu_last_try", 0.0) < 60:
            return
        self._miniapp_menu_last_try = now
        menu = ({"type": "web_app", "text": self._a2z_label("open_app"),
                 "web_app": {"url": url}} if url else {"type": "default"})
        try:
            res = await asyncio.wait_for(
                self.tg_call("setChatMenuButton", {"menu_button": menu}),
                timeout=5.0)
            if res and res.get("ok"):
                self._miniapp_menu_set_for = state
        except Exception:
            pass

    def _schedule_miniapp_menu_button(self, force: bool = False) -> None:
        """Fire-and-forget menu-button sync; failure/hang affects nothing."""
        try:
            task = getattr(self, "_miniapp_menu_task", None)
            if task is not None and not task.done() and not force:
                return
            self._miniapp_menu_task = asyncio.create_task(
                self._ensure_miniapp_menu_button(force=force))
        except Exception:
            pass

    # -- MiahSMS-format features (Prime, 2026-12-20) ---------------------
    def _menu_buttons_off(self) -> set[str]:
        try:
            data = json.loads(self.db.get_setting("menu_buttons_off", "[]") or "[]")
        except (ValueError, TypeError):
            data = []
        raw = {str(x) for x in data} if isinstance(data, list) else set()
        # Normalise any legacy label/case variants to canonical keys so
        # admin state and the user menu can never disagree.
        aliases = {}
        for k, label, _s in _MENU_BUTTONS:
            aliases[k.lower()] = k
            aliases[label.lower()] = k
            aliases[_MENU_CANONICAL[k].lower()] = k
            aliases[k.replace("_", " ")] = k
        return {aliases[x.strip().lower()] for x in raw
                if x.strip().lower() in aliases}

    def _menu_buttons_on(self) -> set[str]:
        off = self._menu_buttons_off()
        return {k for k, _l, _s in _MENU_BUTTONS if k not in off}

    def _toggle_menu_button(self, key: str) -> bool:
        """Toggle one user-menu button. Returns True if now ON for users."""
        off = self._menu_buttons_off()
        if key in off:
            off.discard(key)   # was OFF -> turn ON (user will see it)
        else:
            off.add(key)       # was ON -> turn OFF (user will not see it)
        self.db.set_setting("menu_buttons_off", json.dumps(sorted(off)))
        return key not in off

    def _premium_emoji_on(self) -> bool:
        return self.db.get_setting("premium_emoji_enabled", "on") != "off"

    def _country_flag_on(self) -> bool:
        global _COUNTRY_FLAG_ON
        _COUNTRY_FLAG_ON = self.db.get_setting("country_flag_enabled", "on") != "off"
        return _COUNTRY_FLAG_ON

    @staticmethod
    def _strip_flag(text: str) -> str:
        return re.sub(r"^(?:[\U0001F1E6-\U0001F1FF]{2}|🌍)\s*", "", str(text))

    # Panel-wise Hide/Show + clean user country buttons (Prime 2026-12-24):
    # user sees only flag + country name (no range name, stock count or
    # provider); admin Hide/Show is grouped panel by panel and admin
    # alone sees range + stock detail.
    _PANELS = (("mk", "MK Network"), ("ivas", "IVAS"),
               ("miahsms", "MiahSMS"), ("stex", "STEX"),
               ("voltx", "VoltxSMS"), ("auto", "Auto (Custom)"))

    @classmethod
    def _panel_of(cls, code: str = "", provider: str | None = None) -> str:
        prov = str(provider or "").strip().lower()
        if prov in ("mk", "ivas", "miahsms", "stex", "voltx", "auto"):
            return prov
        code = str(code or "")
        if code.startswith("IV:"):
            return "ivas"
        if code.startswith("MS:"):
            return "miahsms"
        if code.startswith("SX:"):
            return "stex"
        if code.startswith(("VX:", "S2:")):
            return "voltx"
        return "mk"

    @classmethod
    def _panel_name(cls, panel: str) -> str:
        return dict(cls._PANELS).get(panel, panel)

    @staticmethod
    def _ivas_country_name(range_name: str) -> str:
        """'SENEGAL 954' -> 'Senegal'; range digits never reach users."""
        words = [w for w in re.split(r"[^A-Za-zÀ-ÿ' -]+", str(range_name or ""))
                 if w.strip() and not any(ch.isdigit() for ch in w)]
        name = " ".join(" ".join(words).split()).strip(" -")
        name = re.sub(r"\s+\d+$", "", name).strip()
        if not name or name.lower() in ("unknown", "ivas"):
            resolved = country_for_range(str(range_name or ""))
            return resolved if resolved != "Unknown" else "Unknown"
        return name.title() if name.isupper() else name

    @staticmethod
    def _country_base_name(name: str) -> str:
        clean = TelegramBotHandler._strip_flag(str(name or ""))
        clean = clean.replace("🔥", "").replace("✿", "").strip()
        clean = re.sub(r"\s*·\s*[0-9.]+৳$", "", clean).strip()
        clean = re.sub(r"\s*\([^)]*\)$", "", clean).strip()
        clean = re.sub(r"\s+\d+$", "", clean).strip()
        return clean

    def _withdraw_on(self) -> bool:
        # Default ON. OFF holeo WITHDRAW button menu te thake (205+),
        # click korle shudhu OFF text pabe, flow khulbe na (Prime 2026-12-21).
        return self.db.get_setting("withdraw_enabled", "on") != "off"

    def _box_style_on(self) -> bool:
        # Default OFF (Prime live: box hijibiji lagche, 2026-12-21);
        # Admin Panel -> Bot Switches -> Box Style ON korle box ashbe.
        return self.db.get_setting("box_style_enabled", "off") == "on"

    def _old_number_delete_on(self) -> bool:
        return self.db.get_setting("old_number_delete", "on") != "off"  # Prime 2026-12-25: default ON

    def _numbers_per_click(self) -> int:
        if self.db.get_setting("multi_num_3", "off") == "on":
            return 3
        if self.db.get_setting("multi_num_2", "off") == "on":
            return 2
        return 1

    def _effective_count(self, requested_count):
        per = self._numbers_per_click()
        if requested_count is not None:
            return max(per, max(1, min(15, requested_count)))
        return per if per > 1 else None

    def _service_design(self) -> int:
        try:
            v = int(self.db.get_setting("service_design", "1") or 1)
        except ValueError:
            v = 1
        return v if v in (1, 2, 3) else 1

    def _service_layout(self, mini: bool = False) -> int:
        """Service buttons per row (Button Sajano). Chat default 2,
        Mini App default 3 — both exactly as before until admin sets it."""
        raw = self.db.get_setting("service_layout", "")
        if raw in ("1", "2", "3"):
            return int(raw)
        return 3 if mini else 2

    def _tracked_card_ids(self, user_id) -> list[int]:
        ids: list[int] = []
        try:
            raw = json.loads(self.db.get_setting(f"number_card_msgs:{int(user_id)}", "[]") or "[]")
            ids = [int(x) for x in raw if int(x) > 0]
        except Exception:
            ids = []
        if not ids:
            # Seed from pre-update assignments so old cards hide too.
            try:
                ids = [int(x) for x in self.db.get_user_card_message_ids(int(user_id)) if int(x) > 0]
            except Exception:
                ids = []
        mem = self._last_card_msg.get(int(user_id))
        if mem and int(mem) not in ids:
            ids.append(int(mem))
        return list(dict.fromkeys(ids))[-20:]

    async def _delete_old_card(self, chat_id, user_id, keep_msg_id=None):
        if not self._old_number_delete_on():
            return
        for old in self._tracked_card_ids(user_id):
            if keep_msg_id and old == int(keep_msg_id):
                continue
            self._stop_live_timer(int(chat_id), old)
            self._live_cards.pop((int(chat_id), old), None)
            try:
                await self.tg_call("deleteMessage", {"chat_id": chat_id, "message_id": int(old)})
            except Exception:
                pass

    def _remember_card(self, user_id, card_msg_id):
        if card_msg_id:
            self._last_card_msg[int(user_id)] = int(card_msg_id)
            try:
                self.db.set_setting(f"number_card_msgs:{int(user_id)}",
                                    json.dumps([int(card_msg_id)]))
            except Exception:
                pass

    async def _track_number_card(self, chat_id, message_id):
        """New number card sent/edited: delete every previous number
        card for this user (1 or multi), keep OTP earning cards."""
        try:
            chat_id = int(chat_id); message_id = int(message_id)
        except (TypeError, ValueError):
            return
        if not message_id or chat_id <= 0:
            return
        await self._delete_old_card(chat_id, chat_id, keep_msg_id=message_id)
        self._remember_card(chat_id, message_id)

    # -- Menu Customize (Prime 2026-12-23) -------------------------------
    _MENU_ICONS = ("📞", "👤", "💸", "🔢", "🎭", "💬", "📱", "🔥", "⭐",
                   "🎁", "📢", "🎬", "🌐", "💎", "🚀", "👑", "🔐", "🎯")

    def _menu_customize(self) -> dict:
        try:
            data = json.loads(self.db.get_setting("menu_customize", "{}") or "{}")
        except (ValueError, TypeError):
            data = {}
        if not isinstance(data, dict):
            data = {}
        labels = data.get("labels") if isinstance(data.get("labels"), dict) else {}
        order = [k for k in (data.get("order") or []) if k in _MENU_CANONICAL]
        for k, _l, _s in _MENU_ALL_BUTTONS:
            if k not in order:
                order.append(k)
        def clean_list(raw):
            out = []
            for i, b in enumerate(raw or []):
                if not isinstance(b, dict):
                    continue
                label = str(b.get("label") or "")
                kind = b.get("kind") if b.get("kind") in ("link", "text") else "text"
                value = str(b.get("value") or "")
                if label and value:
                    out.append({"id": str(b.get("id") or i), "label": label,
                                "kind": kind, "value": value,
                                "on": bool(b.get("on", True)),
                                "style": b.get("style") if b.get("style") in
                                ("success", "primary", "danger") else "primary"})
            return out[:10]
        layout = str(data.get("layout") or "2")
        wlayout = str(data.get("welcome_layout") or "1")
        return {"labels": {k: v for k, v in labels.items()
                           if k in _MENU_CANONICAL and isinstance(v, dict)},
                "order": order,
                "layout": layout if layout in ("1", "2", "3", "first_full") else "2",
                "welcome_layout": wlayout if wlayout in ("1", "2", "3") else "1",
                "custom": clean_list(data.get("custom")),
                "welcome": clean_list(data.get("welcome"))}

    def _save_menu_customize(self, cust: dict) -> None:
        self.db.set_setting("menu_customize", json.dumps(cust))

    # -- Button colours (Prime 2026-12-23): Telegram style supports
    # success=green, primary=blue, danger=red on BOTH reply-keyboard
    # (user menu) and inline (service/custom/welcome) buttons.
    _COLOR_NAMES = {"success": "🟢 Green", "primary": "🔵 Blue",
                    "danger": "🔴 Red"}
    _COLOR_DOT = {"success": "🟢", "primary": "🔵", "danger": "🔴"}

    @classmethod
    def _color_row(cls, current: str, cb_prefix: str) -> list:
        row = []
        for style in ("success", "primary", "danger"):
            row.append({"text": ("✅ " if current == style else "")
                        + cls._COLOR_NAMES[style],
                        "callback_data": f"{cb_prefix}:{style}",
                        "style": style})
        row.append({"text": ("✅ " if current == "default" else "")
                    + "⚪ Default",
                    "callback_data": f"{cb_prefix}:default",
                    "style": "primary"})
        return row

    def _service_colors(self) -> dict:
        try:
            data = json.loads(self.db.get_setting(
                "service_button_colors", "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        if not isinstance(data, dict):
            return {}
        return {str(k).lower(): v for k, v in data.items()
                if v in ("success", "primary", "danger")}

    def _service_color(self, service_name: str) -> str:
        return self._service_colors().get(str(service_name).lower(), "default")

    async def _send_service_colour(self, chat_id, user_id, service_name,
                                   message_id=None, note=""):
        services = self._all_services()
        self._sajano.setdefault(user_id, {})["svc_color_services"] = services
        idx = services.index(service_name) if service_name in services else 0
        current = self._service_color(service_name)
        preview_style = current if current != "default" else (
            "success" if service_name == "All Platforms" else "primary")
        kb = [
            [{"text": f"{self._service_icon(service_name)} {self._svc_display_name(service_name)}",
              "callback_data": "noop", "style": preview_style}],
            [{"text": "✏️ Rename", "callback_data": f"sajano_svcrename:{idx}",
              "style": "success"},
             {"text": "🎨 Icon", "callback_data": f"sajano_svcicon:{idx}",
              "style": "primary"},
             {"text": "♻️ Reset", "callback_data": f"sajano_svcreset:{idx}",
              "style": "danger"}],
            self._color_row(current, f"sajano_svccolor_set:{idx}"),
            [{"text": "🔙 Back", "callback_data": "sajano_home",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        text = (f"🎨 <b>Service Button Colour — {html.escape(service_name)}</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"Colour: <b>{self._COLOR_NAMES.get(current, '⚪ Default')}</b>\n"
                "Choose a colour. Users see it on the next GET NUMBER "
                "service list (realtime). Default = design colour.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    def _menu_button_label(self, key: str, cust: dict | None = None) -> str:
        cust = cust or self._menu_customize()
        label = {k: l for k, l, _s in _MENU_ALL_BUTTONS}[key]
        item = (cust.get("labels") or {}).get(key) or {}
        name = str(item.get("name") or "")
        icon = str(item.get("icon") or "")
        if name or icon:
            base_icon, _, base_name = label.partition(" ")
            label = f"{icon or base_icon} {name or base_name}"
        return label

    @staticmethod
    def _valid_exact_label(label: str, max_len: int = 40) -> bool:
        # Prime 2026-12-23: confirmed text shows EXACTLY as typed —
        # capital/small, emoji and symbols (><)([]$ etc.) included.
        # Only safety limits: length, no control/newline, no leading or
        # trailing space (Telegram buttons trim those), no leading /
        # (would read as a command).
        label = str(label or "")
        if not (1 <= len(label) <= max_len):
            return False
        if label != label.strip() or label.startswith("/"):
            return False
        return not any(ord(ch) < 32 or ord(ch) == 127 for ch in label)

    @classmethod
    def _valid_menu_label(cls, label: str) -> bool:
        if not cls._valid_exact_label(label, 40):
            return False
        reserved = {"admin panel", "main menu", "cancel", "back to menu",
                    "get number", "my profile", "withdraw", "custom number",
                    "fake name", "support"}
        plain = re.sub(r"[^A-Za-z ]", "", label).strip().lower()
        plain = " ".join(plain.split())
        return plain not in reserved

    @staticmethod
    def _valid_button_value(kind: str, value: str) -> bool:
        value = str(value or "")
        if kind == "link":
            return bool(re.fullmatch(r"https://[^\s<>\"']{4,500}", value))
        return 1 <= len(value) <= 1000

    async def _send_manage_buttons(self, chat_id, user_id, message_id=None, note=""):
        cust = self._menu_customize()
        on = self._menu_buttons_on()
        kb = []
        for key in cust["order"]:
            label = self._menu_button_label(key, cust)
            state = "205+" if key == "withdraw" else ("User: ✅ ON" if key in on else "User: ❌ OFF")
            kb.append([{"text": f"{label} • {state}",
                        "callback_data": f"menubtn_detail:{key}", "style": "primary"}])
        kb.append([{"text": "🎨 Menu Layout", "callback_data": "menubtn_layout", "style": "success"},
                   {"text": f"➕ Custom Buttons ({len(cust['custom'])})",
                    "callback_data": "menubtn_custom", "style": "success"}])
        kb.append([{"text": f"👋 Welcome Buttons ({len(cust['welcome'])})",
                    "callback_data": "menubtn_welcome", "style": "success"}])
        kb.append([{"text": "🎛 All Buttons A2Z",
                    "callback_data": "menubtn_a2z", "style": "success"}])
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_back", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        text = ("👑 <b>Menu Customize</b> 👑\n━━━━━━━━━━━━━━\n"
                "Tap a button to rename, change icon/colour, move or ON/OFF it.\n"
                "Changes show on the user's next /start or menu (realtime).\n"
                "WITHDRAW still unlocks at 205+ tk.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_menubtn_detail(self, chat_id, user_id, key, message_id=None, note=""):
        cust = self._menu_customize()
        on = self._menu_buttons_on()
        label = self._menu_button_label(key, cust)
        pos = cust["order"].index(key) + 1
        state = "205+ tk unlock" if key == "withdraw" else ("User: ✅ ON (user sees it)" if key in on else "User: ❌ OFF (user cannot see it)")
        kb = [
            [{"text": "✏️ Rename", "callback_data": f"menubtn_rename:{key}", "style": "success"},
             {"text": "🎨 Icon", "callback_data": f"menubtn_icon:{key}", "style": "primary"}],
            [{"text": "⬆️ Move Up", "callback_data": f"menubtn_move:{key}:up", "style": "primary"},
             {"text": "⬇️ Move Down", "callback_data": f"menubtn_move:{key}:down", "style": "primary"}],
        ]
        if key != "withdraw":
            kb.append([{"text": "🔴 Turn OFF for User" if key in on else "🟢 Turn ON for User",
                        "callback_data": f"menubtn_toggle:{key}",
                        "style": "danger" if key in on else "success"}])
        colour = ((cust.get("labels") or {}).get(key) or {}).get("style")
        colour = colour if colour in self._COLOR_NAMES else "default"
        kb.append(self._color_row(colour, f"menubtn_color:{key}"))
        kb.append([{"text": "♻️ Reset Name/Icon/Colour", "callback_data": f"menubtn_reset:{key}",
                    "style": "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_home", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        text = (f"👑 <b>{html.escape(label)}</b> 👑\n━━━━━━━━━━━━━━\n"
                f"Position: <b>{pos}</b>\nStatus: <b>{state}</b>\n"
                f"Colour: <b>{self._COLOR_NAMES.get(colour, '⚪ Default')}</b>")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_menubtn_layout(self, chat_id, user_id, message_id=None, note=""):
        cust = self._menu_customize()
        opts = [("2", "2 per row (default)"), ("1", "1 per row"),
                ("3", "3 per row"), ("first_full", "First full + 2 per row")]
        kb = [[{"text": ("✅ " if cust["layout"] == v else "") + label,
                "callback_data": f"menubtn_layout_set:{v}",
                "style": "success" if cust["layout"] == v else "primary"}]
              for v, label in opts]
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_home", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        text = ("👑 <b>Menu Layout</b> 👑\n━━━━━━━━━━━━━━\n"
                "Choose how user menu buttons are arranged.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_extra_buttons(self, chat_id, user_id, which, message_id=None, note=""):
        cust = self._menu_customize()
        items = cust[which]
        title = "Custom Buttons" if which == "custom" else "Welcome Buttons"
        kb = []
        for i, b in enumerate(items):
            kb.append([{"text": f"{'✅' if b['on'] else '❌'} {b['label']} • {b['kind']}",
                        "callback_data": f"menubtn_extra:{which}:{i}",
                        "style": b.get("style") or "primary"}])
        kb.append([{"text": "➕ Add Button", "callback_data": f"menubtn_extra_add:{which}",
                    "style": "success"}])
        if which == "welcome":
            _wl = cust.get("welcome_layout") or "1"
            kb.append([{"text": f"{'✅ ' if _wl == v else ''}Layout {v} per row",
                        "callback_data": f"menubtn_welcome_layout:{v}",
                        "style": "success" if _wl == v else "primary"}
                       for v in ("1", "2", "3")])
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_home", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        where = "in the user menu" if which == "custom" else "under the welcome message"
        text = (f"👑 <b>{title}</b> 👑\n━━━━━━━━━━━━━━\n"
                f"These buttons show {where}. Link buttons open a link; "
                "text buttons show your text.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_extra_detail(self, chat_id, user_id, which, idx, message_id=None, note=""):
        cust = self._menu_customize()
        items = cust[which]
        if not (0 <= idx < len(items)):
            await self._send_extra_buttons(chat_id, user_id, which, message_id)
            return
        b = items[idx]
        kb = [
            [{"text": "🔴 Turn OFF" if b["on"] else "🟢 Turn ON",
              "callback_data": f"menubtn_extra_toggle:{which}:{idx}",
              "style": "danger" if b["on"] else "success"}],
            [{"text": "✏️ Rename", "callback_data": f"menubtn_extra_rename:{which}:{idx}",
              "style": "primary"},
             {"text": "✏️ Edit Value", "callback_data": f"menubtn_extra_value:{which}:{idx}",
              "style": "primary"}],
            [{"text": "⬆️ Move Up", "callback_data": f"menubtn_extra_move:{which}:{idx}:up",
              "style": "primary"},
             {"text": "⬇️ Move Down", "callback_data": f"menubtn_extra_move:{which}:{idx}:down",
              "style": "primary"}],
            self._color_row(b.get("style") or "primary",
                            f"menubtn_extra_color:{which}:{idx}"),
            [{"text": "🗑 Delete", "callback_data": f"menubtn_extra_delete:{which}:{idx}",
              "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": f"menubtn_{which}", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        text = (f"👑 <b>{html.escape(b['label'])}</b> 👑\n━━━━━━━━━━━━━━\n"
                f"Type: <b>{b['kind']}</b>\nStatus: <b>{'✅ ON' if b['on'] else '❌ OFF'}</b>\n"
                f"Colour: <b>{self._COLOR_NAMES.get(b.get('style'), '🔵 Blue')}</b>\n"
                f"Value: <code>{html.escape(b['value'])}</code>")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # -- All Buttons A2Z edit (Prime 2026-12-23) -------------------------
    # Every user-facing button outside the main menu can be renamed /
    # icon / colour / order / layout / ON-OFF by admin. Function stays
    # exactly the same: callback_data, url, copy value and routing are
    # never touched — only the visible label/style/position changes,
    # applied centrally in tg_call so every path (send/edit/capture)
    # shows it realtime. Defaults = current buttons, byte-identical.
    _A2Z_GROUPS = (
        ("number", "📞 Number Card", (
            ("service_header", "📱 Service Name (top button)", True),
            ("number_copy", "📋 Number (copy button)", False),
            ("change_number", "🔄 CHANGE NUMBER", True),
            ("otp_group", "OTP GROUP", True),
            ("toggle_cc", "ADD / REMOVE CC", True),
            ("back_countries", "⬅️ BACK", True),
            ("otp_copy", "📋 OTP Code (copy button)", False),
            ("added_tk", "💰 Added tk (button)", True),
            ("range_copy", "📋 Range Code (copy button)", False),
            ("session_expired", "SESSION EXPIRED", True),
            ("get_number_link", "📞 Get Number", True))),
        ("profile", "👤 Profile", (
            ("work_history", "📊 Work History", True),
            ("set_pin", "🔐 Set / Change Withdraw PIN", True))),
        ("withdraw", "💸 Withdraw", (
            ("withdraw_back", "⬅️ Back", True),
            ("withdraw_main", "🏠 Main Menu", True))),
        ("fake", "🎭 Fake Name", (
            ("fake_copy", "📋 Copy Name (copy buttons)", False),
            ("fake_next", "🔄 New Name", True))),
        ("support", "💬 Support", (
            ("cancel_btn", "Cancel", True),
            ("view_ticket", "🎫 View Ticket", True))),
        ("forcejoin", "🔒 Force Join", (
            ("join_group", "📢 Join OTP Group", True),
            ("verify_join", "✅ I Joined / Verify", True),
            ("start_bot", "🚀 Start Bot", True))),
        ("nav", "🧭 Back / Main Menu / Page", (
            ("prev_page", "⬅️ Prev Page", True),
            ("page_info", "📄 Page", True),
            ("next_page", "➡️ Next Page", True),
            ("back_services", "⬅️ Back to Services", True),
            ("main_menu", "🏠 Main Menu", True))),
    )
    _A2Z_FLAT = [k for _g, _t, items in _A2Z_GROUPS for k, _l, _r in items]
    _A2Z_INFO = {k: (g, label, ren) for g, _t, items in _A2Z_GROUPS
                 for k, label, ren in items}
    _A2Z_CB = {
        "change_same_range": "change_number", "toggle_cc": "toggle_cc",
        "back_to_countries": "back_countries",
        "back_to_services": "back_services", "back_to_menu": "main_menu",
        "withdraw_back": "withdraw_back", "withdraw_cancel": "withdraw_main",
        "work_history": "work_history", "set_withdraw_pin": "set_pin",
        "fake_name_next": "fake_next", "verify_join": "verify_join",
        "cty_page:-1": "prev_page", "cty_page:1": "next_page",
    }

    def _a2z(self) -> dict:
        try:
            data = json.loads(self.db.get_setting("button_a2z", "{}") or "{}")
        except (ValueError, TypeError):
            data = {}
        if not isinstance(data, dict):
            data = {}
        btns = data.get("buttons") if isinstance(data.get("buttons"), dict) else {}
        layouts = data.get("layouts") if isinstance(data.get("layouts"), dict) else {}
        svc = data.get("svc_display") if isinstance(data.get("svc_display"), dict) else {}
        wm = data.get("wm") if isinstance(data.get("wm"), dict) else {}
        cty = data.get("cty_display") if isinstance(
            data.get("cty_display"), dict) else {}
        return {"buttons": {k: v for k, v in btns.items()
                            if k in self._A2Z_INFO and isinstance(v, dict)},
                "layouts": {k: v for k, v in layouts.items()
                            if v in ("1", "2", "3")},
                "svc_display": {str(k).lower(): v for k, v in svc.items()
                                if isinstance(v, dict)},
                "cty_display": {str(k).lower(): v for k, v in cty.items()
                                if isinstance(v, dict)},
                "wm": wm}

    def _save_a2z(self, data: dict) -> None:
        self.db.set_setting("button_a2z", json.dumps(data))

    def _a2z_cfg(self, key: str, data: dict | None = None) -> dict:
        data = data or self._a2z()
        return (data.get("buttons") or {}).get(key) or {}

    def _a2z_label(self, key: str, data: dict | None = None) -> str:
        cfg = self._a2z_cfg(key, data)
        name, icon = str(cfg.get("name") or ""), str(cfg.get("icon") or "")
        default = self._A2Z_INFO[key][1]
        if name:
            return f"{icon} {name}" if icon else name
        if icon:
            _i, sep, rest = default.partition(" ")
            if not sep or _i[:1].isalnum():
                return f"{icon} {default}"
            return f"{icon} {rest}"
        return default

    def _a2z_key_for(self, btn: dict) -> str | None:
        if not isinstance(btn, dict):
            return None
        if "web_app" in btn:
            return "open_app"
        cb = str(btn.get("callback_data") or "")
        if cb in self._A2Z_CB:
            return self._A2Z_CB[cb]
        if cb.startswith("withdraw_method:"):
            return "wm:" + cb.split(":", 1)[1]
        if cb.startswith("myticket:"):
            return "view_ticket"
        text = str(btn.get("text") or "")
        if "url" in btn:
            if text == "OTP GROUP":
                return "otp_group"
            if text == "📢 Join OTP Group":
                return "join_group"
            if text == "📞 Get Number":
                return "get_number_link"
            if text == "🚀 Start Bot":
                return "start_bot"
            return None
        if "copy_text" in btn:
            if text == "📋 Copy Value":
                return None
            val = str((btn.get("copy_text") or {}).get("text") or "")
            if text == val and re.fullmatch(r"[A-Za-z]?-?\d{4,8}|\d{3}-\d{3,5}", val):
                return "otp_copy"
            if (text == val and "X" in val.upper()
                    and re.fullmatch(r"[0-9Xx+\- ]+", val)):
                return "range_copy"
            if val.lstrip("+").isdigit():
                return "number_copy"
            return "fake_copy"
        if cb == "noop":
            if text.startswith("SESSION EXPIRED"):
                return "session_expired"
            if re.fullmatch(r"💰 Added [0-9.]+ tk", text):
                return "added_tk"
            if re.fullmatch(r"📄 Page \d+/\d+", text):
                return "page_info"
            _svcs = {str(x) for x in SERVICE_CHOICES} | {"All Platforms"}
            _svcs |= set(self._manual_services())
            try:
                _svcs |= set(self._all_services())
            except Exception:
                pass
            _svcs |= {str(v.get("name") or "") for v in
                      (self._a2z().get("svc_display") or {}).values()
                      if isinstance(v, dict)}
            if text in _svcs:
                return "service_header"
            return None
        if not cb:
            if text == "Cancel":
                return "cancel_btn"
            if text in ("⬅️ Back to Services", "Back to Services"):
                return "back_services"
            if text == "🏠 Main Menu":
                return "main_menu"
        return None

    def _a2z_transform(self, markup, admin_recipient: bool = False):
        """Apply A2Z rename/icon/colour/order/layout/ON-OFF to a markup.
        Routing fields (callback_data/url/copy_text/web_app) untouched.
        OFF hides for users only — admin always sees every button."""
        if not isinstance(markup, dict):
            return markup
        data = self._a2z()
        if not data["buttons"] and not data["layouts"] and not data["wm"]:
            return markup
        kind = ("inline_keyboard" if "inline_keyboard" in markup
                else "keyboard" if "keyboard" in markup else None)
        if not kind or not isinstance(markup.get(kind), list):
            return markup
        import copy as _copy
        markup = _copy.deepcopy(markup)
        rows = markup[kind]
        flat = []          # (btn, key)
        for row in rows:
            if isinstance(row, list):
                for btn in row:
                    if isinstance(btn, dict):
                        flat.append([btn, self._a2z_key_for(btn)])
        if not any(k for _b, k in flat):
            return markup
        wm = data.get("wm") or {}
        wm_order = [str(x) for x in (wm.get("order") or [])]
        kept = []
        for btn, key in flat:
            if key is None:
                kept.append([btn, key])
                continue
            if key.startswith("wm:"):
                method = key[3:]
                cfg = (wm.get("methods") or {}).get(method) or {}
                if cfg.get("style") in ("success", "primary", "danger"):
                    btn["style"] = cfg["style"]
                if cfg.get("icon"):
                    btn["text"] = f"{cfg['icon']} {method}"
                kept.append([btn, key])
                continue
            cfg = self._a2z_cfg(key, data)
            if cfg.get("on") is False and not admin_recipient:
                continue
            if cfg.get("style") in ("success", "primary", "danger"):
                btn["style"] = cfg["style"]
            name, icon = str(cfg.get("name") or ""), str(cfg.get("icon") or "")
            renameable = self._A2Z_INFO[key][2]
            if renameable and (name or icon):
                if key == "view_ticket" and name:
                    tid = str(btn.get("callback_data") or "").split(":", 1)[-1]
                    btn["text"] = (f"{icon} {name} #{tid}" if icon
                                   else f"{name} #{tid}")
                elif name:
                    _new = f"{icon} {name}" if icon else name
                    if key == "session_expired":
                        _m = re.search(r"\(\d+ MIN\)$",
                                       str(btn.get("text") or ""))
                        if _m and _m.group(0) not in _new:
                            _new = f"{_new} {_m.group(0)}"
                    elif key == "added_tk":
                        _m = re.search(r"([0-9.]+ tk)$",
                                       str(btn.get("text") or ""))
                        if _m and _m.group(1) not in _new:
                            _new = f"{_new} {_m.group(1)}"
                    elif key == "page_info":
                        _m = re.search(r"(\d+/\d+)$",
                                       str(btn.get("text") or ""))
                        if _m and _m.group(1) not in _new:
                            _new = f"{_new} {_m.group(1)}"
                    btn["text"] = _new
                elif icon:
                    _orig = str(btn.get("text") or "")
                    _i, sep, rest = _orig.partition(" ")
                    # No leading icon token (ADD CC, OTP GROUP, SESSION
                    # EXPIRED...): prepend, never drop the first word.
                    if not sep or _i[:1].isalnum():
                        btn["text"] = f"{icon} {_orig}"
                    else:
                        btn["text"] = f"{icon} {rest}"
            kept.append([btn, key])
        # Order: registry buttons reorder among their own slots only;
        # dynamic buttons (copy number etc.) keep their slots.
        def _pos(item):
            key = item[1]
            if key is None:
                return 0
            if key.startswith("wm:"):
                m = key[3:]
                return (wm_order.index(m) if m in wm_order
                        else len(wm_order) + flat.index(item))
            cfg = self._a2z_cfg(key, data)
            pos = cfg.get("pos")
            return pos if isinstance(pos, (int, float)) else self._A2Z_FLAT.index(key)
        slots = [i for i, (_b, k) in enumerate(kept) if k]
        ordered = sorted((kept[i] for i in slots), key=_pos)
        for slot, item in zip(slots, ordered):
            kept[slot] = item
        btns = [b for b, _k in kept]
        if not btns:
            if kind == "keyboard":
                return {"remove_keyboard": True}
            markup[kind] = []
            return markup
        # Layout: only when every button belongs to one A2Z group
        # (main_menu may ride along), so mixed keyboards never break.
        groups = {self._A2Z_INFO[k][0] for _b, k in kept
                  if k and not k.startswith("wm:")}
        groups.discard("nav")
        layout = None
        if len(groups) == 1 and all(k for _b, k in kept):
            layout = data["layouts"].get(next(iter(groups)))
        if layout in ("1", "2", "3"):
            n = int(layout)
            markup[kind] = [btns[i:i + n] for i in range(0, len(btns), n)]
        else:
            sizes = [len(r) for r in rows if isinstance(r, list)]
            new_rows, i = [], 0
            for size in sizes:
                if i >= len(btns):
                    break
                take = min(size, len(btns) - i)
                if take:
                    new_rows.append(btns[i:i + take])
                    i += take
            if i < len(btns):
                new_rows.append(btns[i:])
            markup[kind] = [r for r in new_rows if r]
        return markup

    def _svc_display(self, service_name: str) -> dict:
        return (self._a2z().get("svc_display") or {}).get(
            str(service_name).lower()) or {}

    def _svc_display_name(self, service_name: str) -> str:
        return str(self._svc_display(service_name).get("name") or service_name)

    def _cty_display_cfg(self, service_name: str, key: str) -> dict:
        return (self._a2z().get("cty_display") or {}).get(
            f"{service_name}|{key}".lower()) or {}

    def _cty_display_text(self, service_name: str, btn: dict) -> str:
        """Visible country label. Routing label (btn['text']) never
        changes; only what the user reads. Hot fire + price suffix stay."""
        text = str(btn.get("text") or "")
        cfg = self._cty_display_cfg(service_name, str(btn.get("key") or ""))
        name, icon = str(cfg.get("name") or ""), str(cfg.get("icon") or "")
        if not name and not icon:
            return text
        price = ""
        m = re.search(r"\s*·\s*[0-9.]+৳$", text)
        if m:
            price, text = m.group(0), text[:m.start()]
        hot = text.endswith(" 🔥")
        core = text[:-2].rstrip() if hot else text
        # IVAS ✿ marker: admin rename/icon exact thakbe, ✿ jog hobe na.
        core = core.replace(" ✿", "").rstrip()
        suffix = ""
        _sm = re.search(r"\s*(\([^)]*(?:XXX|#\d+|\d+)[^)]*\))$", core)
        if _sm and name:
            suffix = " " + _sm.group(1)
            core = core[:_sm.start()].rstrip()
        if name:
            core = f"{icon} {name}" if icon else name
        elif icon:
            _i, sep, rest = core.partition(" ")
            core = f"{icon} {rest}" if sep and not _i[:1].isalnum() \
                else f"{icon} {core}"
        return core + suffix + (" 🔥" if hot else "") + price

    def mini_button_config(self) -> dict:
        """Mini App button labels/colours/visibility for /api/mini/me."""
        data = self._a2z()
        out = {}
        for group, _title, items in self._A2Z_GROUPS:
            if group != "mini":
                continue
            for key, _label, _ren in items:
                cfg = self._a2z_cfg(key, data)
                _pos = cfg.get("pos")
                out[key] = {"label": self._a2z_label(key, data),
                            "style": cfg.get("style") or "default",
                            "on": cfg.get("on") is not False,
                            "pos": _pos if isinstance(_pos, (int, float))
                            else self._A2Z_FLAT.index(key)}
        out["_layout"] = data["layouts"].get("mini", "default")
        return out

    async def _send_a2z_home(self, chat_id, user_id, message_id=None, note=""):
        kb = []
        for group, title, items in self._A2Z_GROUPS:
            kb.append([{"text": f"{title} ({len(items)})",
                        "callback_data": f"menubtn_a2z_group:{group}",
                        "style": "primary"}])
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_home",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = ("👑 <b>All Buttons A2Z</b> 👑\n━━━━━━━━━━━━━━\n"
                "Rename, icon, colour, order, layout, ON/OFF — every "
                "user button. Function stays exactly the same, changes "
                "show realtime.\n"
                "Main menu, custom and welcome buttons are in Manage "
                "Buttons. Service/country rename, icon, colour, order "
                "and layout are in Button Sajano; ON/OFF in Hide / Show.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_a2z_group(self, chat_id, user_id, group,
                              message_id=None, note=""):
        data = self._a2z()
        title, items = next(((t, it) for g, t, it in self._A2Z_GROUPS
                             if g == group), (group, ()))
        ordered = sorted(items, key=lambda it: (
            self._a2z_cfg(it[0], data).get("pos")
            if isinstance(self._a2z_cfg(it[0], data).get("pos"), (int, float))
            else self._A2Z_FLAT.index(it[0])))
        kb = []
        for key, _label, _ren in ordered:
            cfg = self._a2z_cfg(key, data)
            state = "❌ OFF" if cfg.get("on") is False else "✅ ON"
            kb.append([{"text": f"{self._a2z_label(key, data)} • {state}",
                        "callback_data": f"menubtn_a2z_detail:{key}",
                        "style": cfg.get("style") or "primary"}])
        layout = data["layouts"].get(group, "default")
        kb.append([{"text": f"🎨 Layout: {layout}",
                    "callback_data": f"menubtn_a2z_layout:{group}",
                    "style": "success"}])
        kb.append([{"text": "🔙 Back", "callback_data": "menubtn_a2z",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = (f"👑 <b>{html.escape(title)}</b> 👑\n━━━━━━━━━━━━━━\n"
                "Tap a button to edit it.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_a2z_detail(self, chat_id, user_id, key,
                               message_id=None, note=""):
        if key not in self._A2Z_INFO:
            await self._send_a2z_home(chat_id, user_id, message_id)
            return
        data = self._a2z()
        group, _default, renameable = self._A2Z_INFO[key]
        cfg = self._a2z_cfg(key, data)
        on = cfg.get("on") is not False
        colour = cfg.get("style") if cfg.get("style") in self._COLOR_NAMES else "default"
        kb = []
        if renameable:
            kb.append([{"text": "✏️ Rename",
                        "callback_data": f"menubtn_a2z_rename:{key}",
                        "style": "success"},
                       {"text": "🎨 Icon",
                        "callback_data": f"menubtn_a2z_icon:{key}",
                        "style": "primary"}])
        kb.append([{"text": "⬆️ Move Up",
                    "callback_data": f"menubtn_a2z_move:{key}:up",
                    "style": "primary"},
                   {"text": "⬇️ Move Down",
                    "callback_data": f"menubtn_a2z_move:{key}:down",
                    "style": "primary"}])
        kb.append([{"text": "🔴 Turn OFF for User" if on else "🟢 Turn ON for User",
                    "callback_data": f"menubtn_a2z_toggle:{key}",
                    "style": "danger" if on else "success"}])
        kb.append(self._color_row(colour, f"menubtn_a2z_color:{key}"))
        kb.append([{"text": "♻️ Reset",
                    "callback_data": f"menubtn_a2z_reset:{key}",
                    "style": "danger"}])
        kb.append([{"text": "🔙 Back",
                    "callback_data": f"menubtn_a2z_group:{group}",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = (f"👑 <b>{html.escape(self._a2z_label(key, data))}</b> 👑\n"
                "━━━━━━━━━━━━━━\n"
                f"Status: <b>{'User: ✅ ON (user sees it)' if on else 'User: ❌ OFF (user cannot see it)'}</b>\n"
                f"Colour: <b>{self._COLOR_NAMES.get(colour, '⚪ Default')}</b>\n"
                "Function stays exactly the same.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    def _welcome_inline_rows(self) -> list:
        cust = self._menu_customize()
        btns = []
        for b in cust["welcome"]:
            if not b["on"]:
                continue
            if b["kind"] == "link":
                btns.append({"text": b["label"], "url": b["value"],
                             "style": b.get("style") or "primary"})
            else:
                btns.append({"text": b["label"],
                             "callback_data": f"welcomebtn:{b['id']}",
                             "style": b.get("style") or "primary"})
        n = int(cust.get("welcome_layout") or "1")
        return [btns[i:i + n] for i in range(0, len(btns), n)]

    # -- Default-hide service/country visibility -------------------------
    def _service_visible(self, service_name: str) -> bool:
        svc = str(service_name or "").strip().lower()
        return (
            svc in {str(x).strip().lower() for x in self.db.get_enabled_services()}
            and svc not in {str(x).strip().lower() for x in self.db.get_hidden_services()}
        )

    def _ivas_admin_ranges_migrate(self) -> None:
        """One-time legacy migration (Prime 2026-12-25): merged-country
        toggle age sob range ekshathe ON korto / notun range country
        carry diye ON hoto. Ekhn admin prottek range alada ON/OFF
        korbe, tai prothombar current stock er same-country range gula
        legacy country-ON theke exact code e bosiye dao — Prime er ON
        state harabe na. Erpor notun range default OFF, admin nije
        Hide/Show IVAS theke ON korbe; ekta OFF korle onnota ON thakbe.
        """
        if getattr(self, "_ivas_admin_ranges_migrated", False):
            return
        try:
            if self.db.get_setting("ivas_admin_ranges_v1", "") == "done":
                self._ivas_admin_ranges_migrated = True
                return
            stock = [r for r in self.db.list_all_ranges_stock()
                     if int(r.get("avail") or 0) > 0]
            if not stock:
                return  # stock sync er age flag bosbe na
            hidden = self.db.get_hidden_ranges()
            services = set(self._all_services()) | set(self.db.get_enabled_services())
            for svc in services:
                enabled = self.db.get_enabled_ranges(svc)
                on_countries = {
                    self._ivas_country_name(str(c)[3:]).lower()
                    for c in enabled
                    if str(c).startswith("IV:") and c not in hidden}
                on_countries.discard("unknown"); on_countries.discard("")
                if not on_countries:
                    continue
                codes = [f"IV:{r['range_name']}" for r in stock
                         if self._ivas_country_name(str(r["range_name"])).lower()
                         in on_countries]
                if codes:
                    self.db.set_ranges_enabled(codes, True, svc)
            self.db.set_setting("ivas_admin_ranges_v1", "done")
            self._ivas_admin_ranges_migrated = True
        except Exception:
            logger.exception("ivas admin ranges migration failed")

    def _range_visible(self, range_code: str, service_name: str | None = None) -> bool:
        # Exact range only (Prime 2026-12-25): IVAS SENEGAL 954 OFF
        # thakle 955 ON thakleo 954 assign/show hobe na. User merged
        # country button e shudhu admin ON range guloi dhoke.
        if str(range_code).startswith("IV:"):
            self._ivas_admin_ranges_migrate()
        hidden = self.db.get_hidden_ranges()
        if range_code in hidden:
            return False
        return range_code in self.db.get_enabled_ranges(service_name)

    def _ivas_live_range_names(self) -> list[str]:
        """Ranges IVAS ekhn sotti stock e ache: available > 0.

        Returned / ager neoa range er available 0 hole seta Hide/Show,
        Stock List ar user button theke hide hobe (Prime 2026-12-25).
        Assigned/watching/used/blocked history DB te thakbe, kintu
        purono range hisabe dekhabe na.
        """
        return [str(r["range_name"]) for r in self.db.list_all_ranges_stock()
                if int(r.get("avail") or 0) > 0]

    def _ivas_custom_range_live(self, row, live_ranges=None) -> bool:
        """Admin custom IVAS range ekhn live stock cover kore kina.

        Country milei hobe na: ager BANGLADESH 36704 custom range
        notun BANGLADESH 36927 stock er jonno dekhabe na. Exact range
        naam, digit-pattern prefix, ba stocked number prefix mile
        tobei live. Range code shudhu country naam hole country-r
        live stock ei live (pattern chara alada range chinna jay na).
        """
        if str(row.get("provider") or "").lower() != "ivas":
            return True
        live = (self._ivas_live_range_names() if live_ranges is None
                else list(live_ranges))
        if not live:
            return False
        bare = re.sub(r"^IV:", "", str(row.get("range_code") or "").strip(),
                      flags=re.I)
        def _key(x):
            return re.sub(r"[^0-9A-Z]+", "", str(x or "").upper())
        if _key(bare) and _key(bare) in {_key(x) for x in live}:
            return True
        bd = self._range_digits(bare)
        if bd:
            for pool in live:
                pd = self._range_digits(pool)
                if pd and len(bd) >= 4 and (pd.startswith(bd)
                                            or bd.startswith(pd)):
                    return True
            try:
                return bool(set(self.db.pool_ranges_for_prefix(bd)) & set(live))
            except Exception:
                return False
        country = str(row.get("country") or "").strip().lower()
        return bool(country) and _key(bare) == _key(country) and any(
            self._ivas_country_name(x).lower() == country for x in live)

    def _ivas_explicit_off(self) -> set[str]:
        try:
            data = json.loads(self.db.get_setting("ivas_range_explicit_off", "[]") or "[]")
        except (ValueError, TypeError):
            return set()
        return {str(x) for x in data} if isinstance(data, list) else set()

    def _set_ivas_explicit_off(self, service_name, codes, off: bool) -> None:
        cur = self._ivas_explicit_off()
        for code in codes:
            key = f"{service_name}|{code}"
            if off:
                cur.add(key)
            else:
                cur.discard(key)
        self.db.set_setting("ivas_range_explicit_off", json.dumps(sorted(cur)))

    def _ivas_pool_range_on(self, pool_name: str, service_name: str | None,
                            requested: str | None = None) -> bool:
        """IVAS assign gate (Prime 2026-12-24): a stocked pool range
        may be assigned only when its country/range is ON in
        Hide/Show -> IVAS panel for this service, or an enabled
        IVAS/Auto custom range for this service covers it. OFF IVAS
        range never assigns, even inside a merged country button."""
        if self._range_visible(f"IV:{pool_name}", service_name):
            return True
        if not service_name:
            return False
        # Admin exact range OFF koreche: custom range cover korleo
        # ei pool range theke assign hobe na (Prime 2026-12-25).
        if f"{service_name}|IV:{pool_name}" in self._ivas_explicit_off():
            return False
        pool_digits = self._range_digits(pool_name)
        for r in self._visible_custom_ranges(service_name):
            codes = self._custom_assign_codes(r)
            for code in codes:
                if not code.startswith("IV:"):
                    continue
                bare = code[3:]
                if requested and bare == str(requested):
                    return True
                bd = self._range_digits(bare)
                if bd and pool_digits and len(bd) >= 4 and (
                        pool_digits.startswith(bd) or bd.startswith(pool_digits)):
                    return True
                # Custom digits match stocked numbers by prefix: pool
                # range holding such numbers is covered by the ON
                # custom range.
                if bd and pool_name in self.db.pool_ranges_for_prefix(bd):
                    return True
        return False

    # -- Manual services (Add Service, Prime 2026-12-21) -----------------
    # Saved as JSON in settings (already Supabase-synced, restore replaces
    # the whole settings table, so a deleted service cannot resurrect).
    # ON/OFF lives in enabled_services (Hide/Show); new = OFF/hidden.
    def _manual_services(self) -> list[str]:
        try:
            data = json.loads(self.db.get_setting("manual_services", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        out, seen = [], set()
        if isinstance(data, list):
            for x in data:
                name = str(x)
                if name and name.lower() not in seen:
                    seen.add(name.lower())
                    out.append(name)
        return out

    def _save_manual_services(self, names: list[str]) -> None:
        self.db.set_setting("manual_services", json.dumps(names))

    def _all_services(self, dynamic_rows=None) -> list[str]:
        rows = dynamic_rows if dynamic_rows is not None else self.db.get_dynamic_ranges()
        base = get_all_services(rows)
        seen = {x.lower() for x in base}
        manual = [m for m in self._manual_services() if m.lower() not in seen]
        if "All Platforms" in base:
            i = base.index("All Platforms")
            combined = base[:i] + manual + base[i:]
        else:
            combined = base + manual
        return self._apply_service_order(combined)

    def _user_service_keyboard(self, dynamic_rows=None, user_id=None) -> dict[str, Any]:
        rows = dynamic_rows if dynamic_rows is not None else self.db.get_dynamic_ranges()
        enabled = self.db.get_enabled_services()
        hidden_ranges = self.db.get_hidden_ranges()
        visible_svcs: set[str] = set()
        for svc in enabled:
            countries = get_countries_for_service(
                svc, dynamic_rows=rows,
                include_mk=self._is_mk_enabled(),
                include_miahsms=self._is_miahsms_enabled(),
                include_stex=self._is_stex_enabled(),
                include_voltx=self._is_voltx_enabled(),
            )
            svc_ranges = self.db.get_enabled_ranges(svc)
            if any(c.range_code in svc_ranges and c.range_code not in hidden_ranges for c in countries):
                visible_svcs.add(svc)
                continue
            if self._is_ivas_enabled() and any(
                self._ivas_pool_range_on(str(r['range_name']), svc)
                for r in self.db.list_all_ranges_stock() if int(r.get("avail") or 0) > 0
            ):
                visible_svcs.add(svc)
                continue
            if self._visible_custom_ranges(svc):
                visible_svcs.add(svc)
        hidden_svcs = self.db.get_hidden_services()
        ordered = [svc for svc in self._all_services(rows)
                   if svc in visible_svcs and svc not in hidden_svcs]
        if user_id is not None:
            self._svc_pick[user_id] = ordered
        design = self._service_design()
        kb, row = [], []
        for i, svc in enumerate(ordered):
            count = len(self._collect_country_buttons(svc, dynamic_rows=rows))
            style = "success" if count >= 10 else ("primary" if count >= 3 else "danger")
            if svc == "All Platforms":
                style = "success"
            _disp = self._svc_display_name(svc)
            if design == 2:
                label = f"{self._service_icon(svc)} {_disp} · {count}"
            elif design == 3:
                filled = 3 if count >= 10 else (2 if count >= 3 else 1)
                label = f"{_disp} {'▰' * filled}{'▱' * (3 - filled)} {count}"
            else:
                label = f"{self._svc_display(svc).get('icon') or '🚀'} {_disp} ({count})"
                style = "success" if svc == "All Platforms" else "primary"
            custom_style = self._service_colors().get(svc.lower())
            if custom_style in ("success", "primary", "danger"):
                style = custom_style
            row.append({"text": label, "callback_data": f"svc:{i}", "style": style})
            if len(row) == self._service_layout():
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        return {"inline_keyboard": kb}

    def _admin_visibility_keyboard(self, service_name: str) -> dict[str, Any]:
        ivas_ranges: list[str] = []
        if self._is_ivas_enabled():
            ivas_ranges = [
                str(r["range_name"])
                for r in self.db.list_all_ranges_stock()
                if int(r.get("avail") or 0) > 0
            ]
        return admin_hide_countries_keyboard(
            service_name,
            self.db.get_enabled_ranges(service_name),
            self._service_visible(service_name),
            self.db.get_dynamic_ranges(),
            hidden_ranges=self.db.get_hidden_ranges(),
            include_mk=True,
            include_miahsms=True,
            include_stex=True,
            include_voltx=True,
            ivas_ranges=ivas_ranges,
            custom_items=[
                (f"{self._custom_label(r)} ➕", str(r["range_code"]))
                for r in self.db.list_custom_ranges(service_name)
            ],
        )

    def _admin_country_codes(self, service_name: str) -> list[str]:
        """Every country/range code the admin can ON/OFF for a service."""
        codes = [
            c.range_code
            for c in get_countries_for_service(
                service_name,
                dynamic_rows=self.db.get_dynamic_ranges(),
                include_mk=True,
                include_voltx=True,
                include_miahsms=True,
                include_stex=True,
            )
        ]
        if self.ivas.is_configured:
            # Zero-available purono IVAS range ON All eo ashbe na.
            codes += [f"IV:{name}" for name in self._ivas_live_range_names()]
        _live = self._ivas_live_range_names()
        for r in self.db.list_custom_ranges(service_name):
            if not self._ivas_custom_range_live(r, _live):
                continue
            if str(r["range_code"]) not in codes:
                codes.append(str(r["range_code"]))
        return codes

    # -- Add Range (admin custom country/range, Format 1 + 3) -------------
    _ADDRANGE_PROVIDERS = (
        ("auto", "🤖 Auto (ON API)"), ("mk", "MK Network"), ("ivas", "IVAS"),
        ("miahsms", "MiahSMS"), ("stex", "STEX"), ("voltx", "VoltxSMS"),
    )

    @staticmethod
    def _custom_label(row: dict[str, Any]) -> str:
        flag, _ = format_country_with_flag(str(row.get("country") or ""), str(row.get("range_code") or ""))
        return f"{flag} {row.get('country')}"

    def _visible_custom_ranges(self, service_name: str) -> list[dict[str, Any]]:
        """Custom ranges user can see: this range's own enabled flag only.

        Keyed by custom id, never by shared range_code, so two ranges
        Prime created with the same code toggle independently.
        """
        rows = self.db.list_custom_ranges(service_name, enabled_only=True)
        # Range API lock (Prime 2026-12-23): a specific-API range is only
        # promised to users while that API Number is ON; Auto needs any ON.
        # IVAS custom range er live stock sesh/return hole user button,
        # typed country ar service visibility thekeo hide (2026-12-25);
        # ON state DB te thake, stock fire ashle abar dekhabe.
        _live = self._ivas_live_range_names()
        out = []
        for r in rows:
            prov = str(r.get("provider") or "auto").lower()
            if prov in ("mk", "ivas", "miahsms", "stex", "voltx"):
                if self._provider_on(prov) and \
                        self._ivas_custom_range_live(r, _live):
                    out.append(r)
            elif any(self._provider_on(x) for x in ("mk", "miahsms", "stex", "voltx", "ivas")):
                out.append(r)
        return out

    def _custom_country_buttons(self, service_name: str) -> list[dict[str, str]]:
        btns, seen = [], set()
        for r in self._visible_custom_ranges(service_name):
            label = self._custom_label(r)
            if label.lower() in seen:
                continue
            seen.add(label.lower())
            btns.append({"text": label, "style": "success"})
        return btns

    def _append_custom_buttons(self, kb: dict[str, Any], service_name: str) -> dict[str, Any]:
        existing = {b["text"].replace(" 🔥", "") for row in kb["keyboard"] for b in row}
        btns = [b for b in self._custom_country_buttons(service_name) if b["text"] not in existing]
        if not btns:
            return kb
        rows = kb["keyboard"][:-1]
        for i in range(0, len(btns), 2):
            rows.append(btns[i:i + 2])
        rows.append([{"text": "⬅️ Back to Services", "style": "primary"},
                     {"text": "🏠 Main Menu", "style": "danger"}])
        kb["keyboard"] = rows
        return kb

    def _custom_assign_codes(self, row: dict[str, Any]) -> list[str]:
        """Provider onujayi assign code; Auto = ON API gula por por try."""
        bare = str(row["range_code"])
        prov = str(row.get("provider") or "auto").lower()
        prefix = {"mk": "", "miahsms": "MS:", "stex": "SX:", "voltx": "VX:", "ivas": "IV:"}
        if prov in prefix:
            return [prefix[prov] + bare]
        return [
            prefix[p] + bare
            for p in ("mk", "miahsms", "stex", "voltx", "ivas")
            if self._provider_on(p)
        ]

    def _find_custom_by_button(self, service_name: str, text: str) -> dict[str, Any] | None:
        clean = re.sub(r"\s*·\s*[0-9.]+৳$", "", text.replace("🔥", "").replace("✿", "")).strip()
        m_id = re.search(r"#(\d+)\s*\)?$", clean)
        rows = self._visible_custom_ranges(service_name)
        if m_id:
            for r in rows:
                if int(r["id"]) == int(m_id.group(1)):
                    return r
        want = self._norm_label(re.sub(r"\s*\([^)]*\)$", "", clean))
        for r in rows:
            label = self._custom_label(r)
            if clean in (label, f"{label} ({r['range_code']})",
                         f"{label} ({r['range_code']} #{r['id']})"):
                return r
            if want and want == self._norm_label(r.get("country")):
                # Duplicate country names: only match when unambiguous or
                # the range code in the button text picks this row.
                same = [x for x in rows if self._norm_label(x.get("country")) == want]
                if len(same) == 1 or str(r["range_code"]).upper() in clean.upper():
                    return r
        return None


    # -- Admin Tools 6,7,9,10,11-20 (Prime 2026-12-23) -------------------
    # 6 Withdraw Methods list/detail/add/edit/delete
    def _withdraw_methods(self) -> list[str]:
        raw = self.db.get_setting("withdraw_methods_list", "\x00missing")
        names: list[str] = []
        if raw != "\x00missing":
            try:
                data = json.loads(raw or "[]")
            except (ValueError, TypeError):
                data = []
            if isinstance(data, list):
                seen = set()
                for x in data:
                    name = str(x)
                    if name and name.lower() not in seen:
                        seen.add(name.lower())
                        names.append(name)
                return names
        return list(_WITHDRAW_METHODS)

    def _save_withdraw_methods(self, names: list[str]) -> None:
        self.db.set_setting("withdraw_methods_list", json.dumps(names))

    @classmethod
    def _valid_method_name(cls, name: str) -> bool:
        # Exact as typed (emoji/symbols/case); callback_data byte limit.
        return (cls._valid_exact_label(name, 30)
                and len(f"withdraw_method:{name}".encode()) <= 64)

    async def _send_wm_list(self, chat_id, user_id, message_id=None, note=""):
        self._user_state.pop(user_id, None)
        methods = self._withdraw_methods()
        kb = []
        for i, m in enumerate(methods):
            on = self._is_withdraw_method_enabled(m)
            kb.append([{"text": f"💸 {m} • {'✅ ON' if on else '🚫 OFF'}",
                        "callback_data": f"wm_detail:{i}",
                        "style": "success" if on else "danger"}])
        if not methods:
            kb.append([{"text": "No withdraw method yet", "callback_data": "noop",
                        "style": "primary"}])
        kb.append([{"text": "➕ Add Method", "callback_data": "wm_add",
                    "style": "success"}])
        kb.append([{"text": "🔙 Back", "callback_data": "wm_back", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = ("💳 <b>Withdraw Methods</b>\n"
                "Tap a method to manage it. Users only see ON methods.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_wm_detail(self, chat_id, user_id, idx, message_id=None, note=""):
        methods = self._withdraw_methods()
        if not (0 <= idx < len(methods)):
            await self._send_wm_list(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        m = methods[idx]
        on = self._is_withdraw_method_enabled(m)
        text = (f"💸 <b>{html.escape(m)}</b>\n"
                f"Status: {'✅ ON' if on else '🚫 OFF'}\n"
                f"Minimum: {self._get_min_withdraw():g} tk")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔴 Turn OFF" if on else "🟢 Turn ON",
              "callback_data": f"wm_toggle_idx:{idx}",
              "style": "danger" if on else "success"}],
            [{"text": "✏️ Edit Name", "callback_data": f"wm_edit:{idx}",
              "style": "primary"},
             {"text": "🗑 Delete", "callback_data": f"wm_delete:{idx}",
              "style": "danger"}],
            [{"text": "🎨 Icon", "callback_data": f"wm_icon:{idx}",
              "style": "primary"},
             {"text": "⬆️ Move Up", "callback_data": f"wm_move:{idx}:up",
              "style": "primary"},
             {"text": "⬇️ Move Down", "callback_data": f"wm_move:{idx}:down",
              "style": "primary"}],
            self._color_row(
                ((self._a2z().get("wm") or {}).get("methods") or {})
                .get(m, {}).get("style") or "default",
                f"wm_color:{idx}"),
            [{"text": "🔙 Back", "callback_data": "wm_list", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_wm_delete_confirm(self, chat_id, user_id, idx, message_id=None):
        methods = self._withdraw_methods()
        if not (0 <= idx < len(methods)):
            await self._send_wm_list(chat_id, user_id, message_id=message_id)
            return
        m = methods[idx]
        on = self._is_withdraw_method_enabled(m)
        text = ("🗑 <b>Delete Withdraw Method?</b>\n\n"
                f"💸 <b>{html.escape(m)}</b>\n"
                f"Status: {'✅ ON' if on else '🚫 OFF'}\n\n"
                "⚠️ Users will no longer see this method. "
                "Old withdraw requests will stay in history.")
        kb = [
            [{"text": "✅ Yes, Delete", "callback_data": f"wm_delete_yes:{idx}",
              "style": "danger"},
             {"text": "❌ Cancel", "callback_data": f"wm_detail:{idx}",
              "style": "primary"}],
            [{"text": "🔙 Back", "callback_data": f"wm_detail:{idx}",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 7 API Control (Console vs Number stay fully separate, default all ON)
    def _provider_console_on(self, prov: str) -> bool:
        return {
            "mk": self._is_mk_console_enabled,
            "ivas": self._is_ivas_console_enabled,
            "miahsms": self._is_miahsms_console_enabled,
            "stex": self._is_stex_console_enabled,
            "voltx": self._is_voltx_console_enabled,
        }[prov]()

    def _provider_configured(self, prov: str) -> bool:
        return {
            "mk": self.mk, "ivas": self.ivas, "miahsms": self.miahsms,
            "stex": self.stex, "voltx": self.voltx,
        }[prov].is_configured

    def _api_status_label(self, prov: str) -> str:
        if not self._provider_configured(prov):
            return "🔴 No Key"
        return getattr(self, "_api_status", {}).get(prov, "🟢 Working")

    async def _send_apictl_list(self, chat_id, user_id, message_id=None, note=""):
        self._user_state.pop(user_id, None)
        kb = []
        for prov, name in self._APINUM_PROVIDERS:
            con = self.db.get_setting(f"api_{prov}_console_enabled", "on") != "off"
            num = self.db.get_setting(f"api_{prov}_number_enabled", "on") != "off"
            kb.append([{"text": (f"{name} • Console {'✅' if con else '🚫'}"
                                 f" • Number {'✅' if num else '🚫'}"),
                        "callback_data": f"apictl_detail:{prov}",
                        "style": "success" if (con and num) else "primary"}])
        fo = self._is_failover_enabled()
        kb.append([{"text": f"🔁 Auto-Failover (MK↔MiahSMS): {'ON' if fo else 'OFF'}",
                    "callback_data": "apictl_failover",
                    "style": "success" if fo else "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "apictl_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = ("🔌 <b>API Control</b>\n"
                "Tap an API to manage it.\n"
                "Console = console + OTP group forward only.\n"
                "Number = user numbers only.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_apictl_detail(self, chat_id, user_id, prov, message_id=None, note=""):
        if prov not in dict(self._APINUM_PROVIDERS):
            await self._send_apictl_list(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        name = dict(self._APINUM_PROVIDERS)[prov]
        con = self.db.get_setting(f"api_{prov}_console_enabled", "on") != "off"
        num = self.db.get_setting(f"api_{prov}_number_enabled", "on") != "off"
        text = (f"🔌 <b>{html.escape(name)}</b>\n"
                f"Console: {'✅ ON' if con else '🚫 OFF'}\n"
                f"Number: {'✅ ON' if num else '🚫 OFF'}\n"
                f"Status: {self._api_status_label(prov)}")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "Console OFF" if con else "Console ON",
              "callback_data": f"apictl_toggle:{prov}:console",
              "style": "danger" if con else "success"},
             {"text": "Number OFF" if num else "Number ON",
              "callback_data": f"apictl_toggle:{prov}:number",
              "style": "danger" if num else "success"}],
            [{"text": "📞 Get API Number", "callback_data": f"apictl_get:{prov}",
              "style": "success"}],
            [{"text": "🔄 Check Status", "callback_data": f"apictl_check:{prov}",
              "style": "primary"}],
        ]
        if prov == "mk":
            kb.append([{"text": f"🌐 MK Link: {self._mk_domain_label()}",
                        "callback_data": "api_mk_url", "style": "primary"}])
        if prov == "ivas":
            _avail = sum(int(r.get("avail") or 0)
                         for r in self.db.list_all_ranges_stock())
            _last = float(getattr(self, "_ivas_last_sync_at", 0) or 0)
            _last_txt = (datetime.datetime.fromtimestamp(
                _last, datetime.timezone(datetime.timedelta(hours=6))
            ).strftime("%I:%M %p") if _last else "not yet")
            text += (f"\n📦 Stock available: <b>{_avail}</b>"
                     f"\n🕐 Last sync: {_last_txt}")
            _blk = len(self.db.ivas_blocked_numbers())
            _gid = os.getenv("TELEGRAM_LOG_CHAT_ID", "").strip()
            _g_on = self._is_otp_group_enabled()
            text += (f"\n📢 OTP Group: {'✅ Connected' if _gid else '🚫 Not set (TELEGRAM_LOG_CHAT_ID)'}"
                     f" · Forward {'ON ✅' if _g_on else 'OFF 🚫'}"
                     f" · Console {'ON ✅' if con else 'OFF 🚫'}")
            _dom = os.getenv("RAILWAY_PUBLIC_DOMAIN", "").strip()
            _wh_url = f"https://{_dom}/webhook/ivas" if _dom else "domain not set"
            _wh_last = float(getattr(self, "_ivas_last_webhook_at", 0) or 0)
            text += (f"\n⚡ Code speed: Webhook "
                     f"{'✅ received' if _wh_last else '⏳ not received yet'}"
                     f" · Poll {getattr(self, '_ivas_poll_state', '9s code (6/min, budget 8/min)')}"
                     f"\n🔗 Webhook URL: <code>{html.escape(_wh_url)}</code>"
                     "\nIVAS website → Developer API → Webhook e ei URL "
                     "bosale code instant ashbe (poll backup thakbe).")
            kb.append([{"text": "📢 Test OTP Group",
                        "callback_data": "ivas_group_test", "style": "primary"}])
            kb.append([{"text": "📦 IVAS Stock List",
                        "callback_data": "ivas_stock_list", "style": "success"}])
            kb.append([{"text": f"🚫 Used Numbers ({_blk})",
                        "callback_data": "ivas_blocked_page", "style": "danger"},
                       {"text": "🔄 Clear Cache & Resync",
                        "callback_data": "ivas_cache_clear", "style": "primary"}])
        kb.append([{"text": "🔙 Back", "callback_data": "apictl_list",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)


    async def _ivas_low_stock_check(self, country, avail,
                                    assign_result=False, flag="🌍"):
        # Stock alerts (Prime 2026-12-24): normally no Admin Source
        # card. Below 20 -> ONE low-stock admin alert, throttled per
        # merged country until back at 20+ (rearm). At 0 -> ONE
        # stock-empty admin alert, throttled until restock (>0)
        # rearms it. No range suffix, no number.
        country = str(country or "").strip()
        if not country or country.lower() == "unknown":
            return False
        try:
            avail = max(0, int(avail))
        except (TypeError, ValueError):
            return False
        known = getattr(self, "_ivas_stock_known", None)
        if known is None:
            known = self._ivas_stock_known = {}
        meta = getattr(self, "_ivas_stock_known_meta", None)
        if meta is None:
            meta = self._ivas_stock_known_meta = {}
        alerted = getattr(self, "_ivas_low_stock_alerted", None)
        if alerted is None:
            alerted = self._ivas_low_stock_alerted = set()
        empty_alerted = getattr(self, "_ivas_empty_stock_alerted", None)
        if empty_alerted is None:
            empty_alerted = self._ivas_empty_stock_alerted = set()
        key = country.lower()
        prev = known.get(key)
        known[key] = avail
        if flag and flag != "🌍":
            meta[key] = {"country": country, "flag": flag}
        else:
            meta.setdefault(key, {"country": country, "flag": flag or "🌍"})
        if avail > 0:
            empty_alerted.discard(key)  # restock rearms empty alert
        if avail >= 20:
            alerted.discard(key)
            return False
        if avail == 0:
            if key in empty_alerted:
                return False
            # Only a real sesh: stock was known >0, or this very
            # assign just took the last number(s). A country already
            # empty at startup/sync-first-sight stays silent.
            if not ((prev is not None and prev > 0) or assign_result):
                return False
            empty_alerted.add(key)
            alerted.add(key)  # empty card replaces the low card
            await self._notify_admins(
                "🚫 <b>IVAS Stock Sesh</b>\n"
                "━━━━━━━━━━━━━━\n"
                f"{flag} Country: <b>{html.escape(country)} ✿</b>\n"
                "📦 Stock: <b>0</b> — ei range er stock sesh, "
                "country hide hoye geche.\n"
                "👉 IVAS e notun number stock add koro.")
            return True
        if key in alerted:
            return False
        crossing = prev is not None and prev >= 20
        if not (crossing or assign_result):
            return False
        alerted.add(key)
        await self._notify_admins(
            "⚠️ <b>IVAS Low Stock</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"{flag} Country: <b>{html.escape(country)} ✿</b>\n"
            f"📦 Stock: <b>{avail}</b> (20 er niche)\n"
            "👉 IVAS e notun number stock add koro.")
        return True

    def _ivas_stock_groups(self, include_empty=False):
        # Eki country-r sob range ek group e (Prime 2026-12-24):
        # SENEGAL 954 + 955 = ek Senegal ✿, sob number ek jaygay,
        # user ek country dekhbe; admin Stock List e range breakdown.
        groups = {}
        _rows = self.db.ivas_stock_rows()
        if not include_empty:
            # Stock List main (Prime 2026-12-25): shudhu available > 0
            # range. Ager returned range er assigned/used/blocked
            # number ekhane dekhabe na; history Used Numbers / DB te
            # thakbe, assigned watcher timer porjonto cholbe.
            _live = {str(x["range_name"])
                     for x in self.db.list_all_ranges_stock()
                     if int(x.get("avail") or 0) > 0}
            _rows = [r for r in _rows if str(r.get("range_name")) in _live]
        for r in _rows:
            rng = str(r.get("range_name") or "Unknown")
            country = self._ivas_country_name(rng)
            g = groups.setdefault(country.lower(), {"range": country,
                "country": country,
                "available": [], "assigned": [], "used": [], "blocked": [],
                "ranges": {}})
            st = str(r.get("status") or "available")
            if st == "watching":
                st = "assigned"  # changed-away, still code-waiting
            if st in g:
                g[st].append(str(r.get("number") or ""))
            # Admin range breakdown (Prime 2026-12-25): country total
            # er vitore prottek range alada count, user kichui dekhbe na.
            rg = g["ranges"].setdefault(rng, {"range": rng,
                "available": [], "assigned": [], "used": [], "blocked": []})
            if st in rg:
                rg[st].append(str(r.get("number") or ""))
        for g in groups.values():
            for k in ("available", "assigned", "used", "blocked"):
                g[k] = sorted(set(g[k]))
            g["ranges"] = sorted(
                (x for x in g["ranges"].values() if x["available"]),
                key=lambda x: (-len(set(x["available"])), x["range"]))
            for rg in g["ranges"]:
                for k in ("available", "assigned", "used", "blocked"):
                    rg[k] = sorted(set(rg[k]))
        # Returned / zero-stock country auto-remove (Prime
        # 2026-12-24): only countries with available stock list;
        # used/blocked/assigned history stays in DB, country
        # reappears by itself when stock is added again.
        return sorted((g for g in groups.values()
                       if g["available"] or include_empty),
                      key=lambda g: (-len(g["available"]), g["country"]))

    @staticmethod
    def _ivas_country_slug(country) -> str:
        return re.sub(r"[^a-z0-9]+", "-", str(country or "").lower()).strip("-")

    async def _send_ivas_stock_list(self, chat_id, user_id, message_id=None, note="", _auto=False):
        _syncing = False if _auto else await self._maybe_sync_ivas_for_listing(priority=True)
        if _syncing and not _auto:
            note = ((note + "\n") if note else "") + \
                "🔄 <b>Syncing IVAS stock…</b> page auto-update hobe."
            async def _rerender(_result):
                await self._send_ivas_stock_list(
                    chat_id, user_id, message_id=message_id, _auto=True)
            self._ivas_sync_background(priority=True, on_done=_rerender)
        # Live stock breakdown: current available range gulor
        # avail+assigned+used+blocked. Zero-available purono range/
        # country main list e na (Prime 2026-12-25: ager neoa number
        # hide hobe); history Used Numbers e thakbe.
        groups = [g for g in self._ivas_stock_groups(include_empty=False)
                  if any(g[k] for k in ("available", "assigned",
                                         "used", "blocked"))]
        tot = {k: sum(len(g[k]) for g in groups)
               for k in ("available", "assigned", "used", "blocked")}
        _info = getattr(self, "_ivas_last_sync_info", {}) or {}
        _prog = getattr(self, "_ivas_sync_progress", {}) or {}
        lines = ["📦 <b>IVAS Stock List</b>", "━━━━━━━━━━━━━━",
                 f"✅ Available: <b>{tot['available']}</b> · "
                 f"📞 Assigned: {tot['assigned']} · "
                 f"✔️ Used: {tot['used']} · 🚫 Blocked: {tot['blocked']}",
                 f"Total: <b>{sum(tot.values())}</b> = {tot['available']} + "
                 f"{tot['assigned']} + {tot['used']} + {tot['blocked']} "
                 f"(assigned/used/blocked user pabe na)"]
        if _info:
            lines.append(
                f"🔄 Last sync: IVAS theke <b>{_info.get('fetched', 0)}</b> "
                f"number · notun {_info.get('added', 0)} · "
                f"removed {_info.get('removed', 0)}"
                + (f" · ⚠️ {html.escape(str(_info.get('error')))}"
                   if _info.get("error") else ""))
        _task = getattr(self, "_ivas_sync_task_obj", None)
        if _task is not None and not _task.done():
            lines.append(f"⏳ Sync cholche… page {_prog.get('page', 0)}, "
                         f"paoa {_prog.get('fetched', 0)} number")
        lines.append("")
        kb = []
        if not groups:
            lines.append("Stock khali — IVAS e number nao, tarpor 🔄 Resync dao.")
        for i, g in enumerate(groups):
            lines.append(
                f"{flag_for_number(g['available'][0]) if g['available'] else '🌍'} "
                f"<b>{html.escape(g['country'])} ✿</b> — "
                f"✅ {len(g['available'])} · 📞 {len(g['assigned'])} · "
                f"✔️ {len(g['used'])} · 🚫 {len(g['blocked'])}")
            for rg in g.get("ranges") or []:
                lines.append(
                    f"   • {html.escape(rg['range'])} — "
                    f"✅ {len(rg['available'])} · 📞 {len(rg['assigned'])} · "
                    f"✔️ {len(rg['used'])} · 🚫 {len(rg['blocked'])}")
            kb.append([{"text": f"{g['country']} ✿ — ✅ {len(g['available'])} available",
                        "callback_data": f"ivas_stockc:{self._ivas_country_slug(g['country'])}:0",
                        "style": "success"}])
        kb.append([{"text": "🔄 Resync", "callback_data": "ivas_stock_resync",
                    "style": "primary"},
                   {"text": "🚫 Used Numbers", "callback_data": "ivas_blocked_page",
                    "style": "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "apictl_detail:ivas",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_ivas_stock_country(self, chat_id, user_id, idx, page=0,
                                       message_id=None):
        groups = [g for g in self._ivas_stock_groups(include_empty=False)
                  if any(g[k] for k in ("available", "assigned",
                                         "used", "blocked"))]
        # Slug key (new buttons): sync e order bodle geleo thik
        # country-i khulbe. Int idx = purono message er button.
        if isinstance(idx, str):
            g = next((x for x in groups
                      if self._ivas_country_slug(x["country"]) == idx), None)
            if g is None:
                await self._send_ivas_stock_list(
                    chat_id, user_id, message_id=message_id,
                    note="⚠️ <b>Ei country stock e nai ekhn.</b>")
                return
            idx = self._ivas_country_slug(g["country"])
        else:
            if idx < 0 or idx >= len(groups):
                await self._send_ivas_stock_list(chat_id, user_id, message_id=message_id)
                return
            g = groups[idx]
            idx = self._ivas_country_slug(g["country"])
        per = 20
        avail = g["available"]
        pages = max(1, (len(avail) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        shown = avail[page * per:(page + 1) * per]
        lines = [f"📦 <b>{html.escape(g['country'])} ✿ — IVAS Stock</b>",
                 "━━━━━━━━━━━━━━",
                 f"✅ Available: <b>{len(avail)}</b> · 📞 Assigned: {len(g['assigned'])} · "
                 f"✔️ Used: {len(g['used'])} · 🚫 Blocked: {len(g['blocked'])} · "
                 f"Total: {len(avail)+len(g['assigned'])+len(g['used'])+len(g['blocked'])}",
                 "", "🔢 <b>Range breakdown (Admin Only):</b>"]
        lines += [f"• {html.escape(rg['range'])} — ✅ {len(rg['available'])} · "
                  f"📞 {len(rg['assigned'])} · ✔️ {len(rg['used'])} · "
                  f"🚫 {len(rg['blocked'])}"
                  for rg in g.get("ranges") or []] or ["(no range)"]
        lines += ["", f"✅ <b>Available numbers</b> (page {page+1}/{pages}):"]
        lines += [f"• <code>+{html.escape(n.lstrip('+'))}</code>" for n in shown] or ["(none)"]
        for _key, _label in (("assigned", "📞 Assigned/Watching"),
                             ("used", "✔️ Used (website/code history)"),
                             ("blocked", "🚫 Blocked")):
            if g[_key]:
                lines += ["", f"{_label} ({len(g[_key])}):"] + \
                         [f"• <code>+{html.escape(n.lstrip('+'))}</code>"
                          for n in g[_key][:10]]
                if len(g[_key]) > 10:
                    lines.append(f"… and {len(g[_key])-10} more")
        kb = []
        if pages > 1:
            kb.append([{"text": "⬅️ Prev", "callback_data": f"ivas_stockc:{idx}:{page-1}",
                        "style": "primary"},
                       {"text": f"{page+1}/{pages}", "callback_data": f"ivas_stockc:{idx}:{page}",
                        "style": "primary"},
                       {"text": "Next ➡️", "callback_data": f"ivas_stockc:{idx}:{page+1}",
                        "style": "primary"}])
        kb.append([{"text": "🔄 Resync", "callback_data": "ivas_stock_resync",
                    "style": "primary"}])
        kb.append([{"text": "🔙 Back to Stock List", "callback_data": "ivas_stock_list",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, "\n".join(lines), {"inline_keyboard": kb}, message_id)

    async def _send_ivas_blocked_page(self, chat_id, user_id, message_id=None,
                                      note="", show_list=False):
        blocked = self.db.ivas_blocked_numbers()
        text = ("🚫 <b>IVAS Used Numbers</b>\n"
                "━━━━━━━━━━━━━━\n"
                "Numbers you already used on the IVAS website.\n"
                "Bot will <b>never</b> give these to any user.\n"
                f"Blocked: <b>{len(blocked)}</b>\n"
                "Auto: stock numbers with SMS history are excluded "
                "automatically.\n"
                "Manual: tap ➕ Block Numbers and paste numbers "
                "(one per line, any format).")
        if show_list and blocked:
            shown = blocked[:30]
            text += "\n\n" + "\n".join(f"• <code>{html.escape(b)}</code>"
                                          for b in shown)
            if len(blocked) > 30:
                text += f"\n… and {len(blocked) - 30} more"
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "➕ Block Numbers", "callback_data": "ivas_block_add",
              "style": "danger"},
             {"text": "📋 List", "callback_data": "ivas_block_list",
              "style": "primary"}],
            [{"text": "♻️ Unblock", "callback_data": "ivas_block_remove",
              "style": "success"},
             {"text": "🗑 Clear All", "callback_data": "ivas_block_clear",
              "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": "apictl_detail:ivas",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _handle_ivas_block_input(self, chat_id, user_id, text, mode):
        nums = [ln.strip() for ln in str(text or "").replace(",", "\n").splitlines()
                if ln.strip()]
        if not nums:
            await self._send_ivas_blocked_page(
                chat_id, user_id, note="⚠️ No number found. Try again.")
            return
        if mode == "add":
            added, total, pool_hit = await asyncio.to_thread(
                self.db.block_ivas_numbers, nums)
            note = (f"✅ <b>Blocked.</b> New: {added} · Total blocked: {total} · "
                    f"Stock removed: {pool_hit}")
        else:
            removed, total = await asyncio.to_thread(
                self.db.unblock_ivas_numbers, nums)
            note = (f"♻️ <b>Unblocked.</b> Removed: {removed} · "
                    f"Total blocked: {total}")
        await self._send_ivas_blocked_page(chat_id, user_id, note=note)

    async def _apictl_check(self, prov: str) -> str:
        if not self._provider_configured(prov):
            return "🔴 No Key"
        try:
            if prov == "mk":
                await asyncio.wait_for(self.mk.whoami(), timeout=8.0)
            elif prov == "ivas":
                # Budget wait e Check Status dead hobe na: 3s e na
                # hole background e cholbe, status Checking dekhabe.
                try:
                    await asyncio.wait_for(
                        asyncio.shield(asyncio.create_task(
                            self._refresh_ivas_balance(force=True))),
                        timeout=3.0)
                except asyncio.TimeoutError:
                    status = "🟡 Checking"
                    if not hasattr(self, "_api_status"):
                        self._api_status = {}
                    self._api_status[prov] = status
                    return status
            elif prov == "miahsms":
                await asyncio.wait_for(self.miahsms.live_access(), timeout=8.0)
            elif prov == "stex":
                await asyncio.wait_for(self.stex.live_access(), timeout=8.0)
            else:
                await asyncio.wait_for(self.voltx.live_access(), timeout=8.0)
            status = "🟢 Working"
        except Exception:
            status = "🔴 Down"
        if not hasattr(self, "_api_status"):
            self._api_status = {}
        self._api_status[prov] = status
        return status

    # 9 Service Order (Sajano)
    def _service_order_saved(self) -> list[str]:
        try:
            data = json.loads(self.db.get_setting("service_order", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        return [str(x) for x in data] if isinstance(data, list) else []

    def _apply_service_order(self, services: list[str]) -> list[str]:
        saved = self._service_order_saved()
        if not saved:
            return list(services)
        by_lower = {s.lower(): s for s in services}
        out, seen = [], set()
        for name in saved:
            svc = by_lower.get(str(name).lower())
            if svc and svc.lower() not in seen:
                seen.add(svc.lower())
                out.append(svc)
        for svc in services:
            if svc.lower() not in seen:
                seen.add(svc.lower())
                out.append(svc)
        return out

    def _svc_order_list(self) -> list[str]:
        visible = [s for s in self._all_services() if self._service_visible(s)]
        return visible if visible else self._all_services()[:20]

    async def _send_svc_order(self, chat_id, user_id, message_id=None, note=""):
        services = self._svc_order_list()
        self._sajano.setdefault(user_id, {})["svc_order"] = services
        lines = ["🔢 <b>Service Order</b>",
                 "Use ⬆️ ⬇️ to move a service. Users will see GET NUMBER "
                 "services in this order. New services are added at the end.",
                 ""]
        kb = []
        for i, svc in enumerate(services):
            lines.append(f"{i + 1}. {self._service_icon(svc)} {html.escape(svc)}")
            kb.append([
                {"text": f"⬆️ {svc}"[:64], "callback_data": f"sajano_svcmove:{i}:-1",
                 "style": "primary"},
                {"text": f"⬇️ {svc}"[:64], "callback_data": f"sajano_svcmove:{i}:1",
                 "style": "primary"},
            ])
        if not services:
            lines.append("No service is ON yet — turn one ON in Hide / Show.")
        kb.append([{"text": "🔙 Back", "callback_data": "sajano_home",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, (note + "\n\n" if note else "") + "\n".join(lines),
                         {"inline_keyboard": kb}, message_id)

    # 10 Notice
    def _notice_text_raw(self) -> str:
        return self.db.get_setting("bot_notice", "")

    def _notice_on(self) -> bool:
        raw = self.db.get_setting("bot_notice_enabled", "\x00missing")
        if raw == "\x00missing":
            return bool(self._notice_text_raw())
        return raw == "on"

    async def _send_notice_page(self, chat_id, user_id, message_id=None, note=""):
        self._user_state.pop(user_id, None)
        txt = self._notice_text_raw()
        on = self._notice_on() and bool(txt)
        text = ("📢 <b>Notice</b>\n"
                f"Status: {'✅ ON' if on else '🚫 OFF'}\n\n"
                + (f"📢 {html.escape(txt)}" if txt else "No notice set yet."))
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔴 Turn OFF" if self._notice_on() else "🟢 Turn ON",
              "callback_data": "notice_toggle",
              "style": "danger" if self._notice_on() else "success"}],
            [{"text": "✏️ Edit", "callback_data": "notice_edit", "style": "primary"},
             {"text": "🗑 Delete", "callback_data": "notice_delete",
              "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": "notice_back", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 11 Admin Panel Sajano
    def _admin_button_texts(self) -> list[str]:
        kb = admin_panel_keyboard()
        return [b["text"] for row in kb["keyboard"] for b in row
                if b["text"] != "🏠 Main Menu"]

    def _admin_panel_order(self) -> list[str]:
        try:
            saved = json.loads(self.db.get_setting("admin_panel_order", "[]") or "[]")
        except (ValueError, TypeError):
            saved = []
        default = self._admin_button_texts()
        out, seen = [], set()
        for name in saved if isinstance(saved, list) else []:
            if name in default and name not in seen:
                seen.add(name)
                out.append(name)
        for name in default:
            if name not in seen:
                seen.add(name)
                out.append(name)
        return out

    async def _send_admin_sajano(self, chat_id, user_id, message_id=None, note=""):
        order = self._admin_panel_order()
        lines = ["👑 <b>Admin Panel Sajano</b>",
                 "Use ⬆️ ⬇️ to move a button. Every button stays visible — "
                 "nothing can be hidden. 🏠 Main Menu always stays last.",
                 "Open Admin Panel again to see the new order.", ""]
        kb = []
        for i, name in enumerate(order):
            lines.append(f"{i + 1}. {html.escape(name)}")
            kb.append([
                {"text": f"⬆️ {name}"[:64], "callback_data": f"adminsaj_move:{i}:-1",
                 "style": "primary"},
                {"text": f"⬇️ {name}"[:64], "callback_data": f"adminsaj_move:{i}:1",
                 "style": "primary"},
            ])
        kb.append([{"text": "🔙 Back", "callback_data": "adminsaj_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, (note + "\n\n" if note else "") + "\n".join(lines),
                         {"inline_keyboard": kb}, message_id)

    # 12 Bot Switch detail
    async def _toggle_switch(self, key: str) -> str | None:
        match = [x for x in self._SWITCHES if x[0] == key]
        if not match:
            return None
        _k, _label, setting = match[0]
        new_val = "off" if self._switch_on(key) else "on"
        self.db.set_setting(setting, new_val)
        if key == "live_timer" and new_val == "off":
            for _k2 in list(self._live_card_tasks):
                self._stop_live_timer(*_k2)
            for _card in list(self._live_cards.values()):
                await self._edit_message_text_raw(
                    _card["chat_id"], _card["message_id"],
                    _card["base_text"], reply_markup=_card["markup"])
        if key == "live_timer" and new_val == "on":
            for _card in list(self._live_cards.values()):
                _deadline = float(_card.get("deadline") or 0)
                _total = float(_card.get("total") or 0)
                if not _deadline or not _total:
                    continue
                self._register_live_card(
                    _card["chat_id"], _card["user_id"], _card["message_id"],
                    _card["base_text"], _card["markup"], deadline=_deadline,
                    total_override=_total)
                _rem = _deadline - time.monotonic()
                if _rem > 0:
                    await self._edit_message_text_raw(
                        _card["chat_id"], _card["message_id"],
                        _card["base_text"] + self._live_timer_lines(_rem, _total),
                        reply_markup=_card["markup"])
        if key == "mini_app":
            self._schedule_miniapp_menu_button(force=True)
        if key in ("multi_num_2", "multi_num_3") and new_val == "on":
            other = "multi_num_3" if key == "multi_num_2" else "multi_num_2"
            self.db.set_setting(other, "off")
        return new_val

    async def _send_switch_detail(self, chat_id, user_id, key, message_id=None, note=""):
        match = [x for x in self._SWITCHES if x[0] == key]
        if not match:
            await self._send_switches(chat_id, user_id, message_id=message_id)
            return
        _k, label, _setting = match[0]
        on = self._switch_on(key)
        text = (f"{label}\nStatus: {'✅ ON' if on else '🚫 OFF'}")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔴 Turn OFF" if on else "🟢 Turn ON",
              "callback_data": f"switch_toggle:{key}",
              "style": "danger" if on else "success"}],
            [{"text": "🔙 Back", "callback_data": "switch_list", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 13 Rate detail
    def _rate_values(self, country: str) -> tuple[str, str, str]:
        group = self._country_rate_groups().get(country) or {"ranges": []}
        user_rates, provider_rates = [], []
        for code in group["ranges"]:
            bare = self._bare_range(code).upper()
            user_rates.append(self.db.get_effective_user_rate(
                code, get_default_user_rate(bare)))
            provider_rates.append(
                self.db.get_provider_rate(code)
                or RANGE_RATES.get(bare, (0.0, 0.0))[0]
                or DEFAULT_PROVIDER_RATE_BDT)
        if not user_rates:
            user_rates = [0.0]
            provider_rates = [DEFAULT_PROVIDER_RATE_BDT]
        fmt = lambda vals: "/".join(f"{v:g}" for v in sorted(set(vals)))
        profits = sorted({round(p - u, 2) for p in provider_rates for u in user_rates})
        return fmt(user_rates), fmt(provider_rates), "/".join(f"{v:g}" for v in profits)

    def _rate_keys_for_country(self, country: str) -> list[str]:
        group = self._country_rate_groups().get(country) or {"ranges": []}
        keys = [country.upper()]
        prefixes = {"".join(ch for ch in self._bare_range(c) if ch.isdigit())
                    for c in group["ranges"]}
        if prefixes:
            common = os.path.commonprefix(sorted(prefixes))
            if len(common) >= 2:
                keys.append(common)
        for code in group["ranges"]:
            bare = self._bare_range(code).upper()
            keys += [bare, f"MS:{bare}", f"SX:{bare}", f"VX:{bare}"]
        return list(dict.fromkeys(keys))

    def _apply_country_user_rate(self, country: str, rate: float | None) -> None:
        for k in self._rate_keys_for_country(country):
            self.db.set_custom_user_rate(k, rate)
        self.db.set_country_price(country, rate)

    async def _send_rate_list(self, chat_id, user_id, message_id=None, page=0, note=""):
        groups = self._country_rate_groups()
        countries = sorted(groups)
        per = 20
        pages = max(1, (len(countries) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        self._tools.setdefault(user_id, {})["rate_countries"] = countries
        self._tools[user_id]["rate_page"] = page
        custom = self.db.get_custom_user_rates()
        lines = ["💱 <b>Country-wise User Rate (per OTP code)</b>",
                 "Tap a country to see its detail, or type "
                 "<code>Nigeria 1.5</code> / <code>Nigeria reset</code>.", ""]
        for country in countries[page * per:(page + 1) * per]:
            lines.append(self._country_rate_line(country, groups[country], custom))
        if not countries:
            lines.append("No country range is available yet.")
        kb, row = [], []
        for i, cty in enumerate(countries[page * per:(page + 1) * per],
                                start=page * per):
            row.append({"text": groups[cty]["label"][:40],
                        "callback_data": f"rate_detail:{i}", "style": "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        if pages > 1:
            kb.append([
                {"text": "⬅️ Prev", "callback_data": "rate_page:-1", "style": "primary"},
                {"text": f"📄 {page + 1}/{pages}", "callback_data": "noop",
                 "style": "primary"},
                {"text": "Next ➡️", "callback_data": "rate_page:1", "style": "primary"},
            ])
        kb.append([
            {"text": "💰 Service Pricing", "callback_data": "price_service_menu",
             "style": "success"},
            {"text": "🌍 Country Pricing", "callback_data": "price_country_menu",
             "style": "primary"},
        ])
        kb.append([{"text": "🔙 Back", "callback_data": "rate_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if len(text) > 3900:
            text = text[:3900]
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_rate_detail(self, chat_id, user_id, idx, message_id=None, note=""):
        countries = (self._tools.get(user_id) or {}).get("rate_countries") \
            or sorted(self._country_rate_groups())
        if not (0 <= idx < len(countries)):
            await self._send_rate_list(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        country = countries[idx]
        group = self._country_rate_groups().get(country) or {"label": country}
        user_r, prov_r, profit = self._rate_values(country)
        text = (f"💱 <b>{html.escape(str(group['label']))}</b>\n"
                f"User: <b>{user_r} tk</b>\n"
                f"Provider: {prov_r} tk\n"
                f"Profit: <b>{profit} tk/code</b>")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "✏️ Edit Rate", "callback_data": f"rate_edit:{idx}",
              "style": "success"},
             {"text": "♻️ Reset", "callback_data": f"rate_reset:{idx}",
              "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": "rate_list", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 14 Stats detail
    async def _send_stats_detail(self, chat_id, user_id, message_id=None, note=""):
        stats = self.db.get_stats()
        now_bdt = datetime.datetime.now(BDT_TZ)
        day_start = int(now_bdt.replace(hour=0, minute=0, second=0,
                                        microsecond=0).timestamp())
        rep = self.db.get_daily_summary_report(day_start, int(time.time()) + 1)
        totals = self.db.get_withdraw_totals()
        if getattr(self.db, "sync_pending", False):
            sync_str = "⏳ Syncing to Supabase..."
        elif getattr(self.db, "last_sync_at", 0):
            sync_str = "✅ Supabase Saved " + datetime.datetime.fromtimestamp(
                self.db.last_sync_at, tz=BDT_TZ).strftime("%I:%M:%S %p BDT")
        else:
            sync_str = "✅ Supabase Connected"
        text = ("📊 <b>Stats</b>\n"
                f"Today OTP: <b>{rep['total_otps']}</b>\n"
                f"Users: <b>{stats['total_users']}</b>\n"
                f"Paid Today: <b>{totals['today_paid_bdt']:.2f} tk</b> | "
                f"All-Time Paid: <b>{totals['all_paid_bdt']:.2f} tk</b>\n"
                f"Pending Withdraw: <b>{totals['pending_count']}</b> "
                f"({totals['pending_bdt']:.2f} tk)\n"
                f"Profit Today: <b>{rep['profit_bdt']:.2f} tk</b>\n"
                f"Total SMS: <b>{stats['total_messages']}</b>\n"
                f"{sync_str}\n"
                f"Updated: {now_bdt.strftime('%I:%M:%S %p BDT')}")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔄 Refresh", "callback_data": "stats_refresh",
              "style": "success"}],
            [{"text": "🔙 Back", "callback_data": "stats_back", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 15 Support Tickets (settings JSON, existing relay preserved)
    def _tickets(self) -> list[dict[str, Any]]:
        try:
            data = json.loads(self.db.get_setting("support_tickets", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        return [t for t in data if isinstance(t, dict)] if isinstance(data, list) else []

    def _save_tickets(self, tickets: list[dict[str, Any]]) -> None:
        self.db.set_setting("support_tickets", json.dumps(tickets[-200:]))

    def _create_ticket(self, user_id, name, username, text) -> dict[str, Any]:
        try:
            next_id = int(self.db.get_setting("support_ticket_next_id", "1") or 1)
        except ValueError:
            next_id = 1
        tickets = self._tickets()
        if tickets:
            next_id = max(next_id, max(int(t.get("id") or 0) for t in tickets) + 1)
        ticket = {
            "id": next_id, "user_id": int(user_id), "name": str(name or "User"),
            "username": str(username or ""), "text": str(text)[:2000],
            "status": "open", "created_at": int(time.time()), "replies": [],
        }
        tickets.append(ticket)
        self._save_tickets(tickets)
        self.db.set_setting("support_ticket_next_id", str(next_id + 1))
        return ticket

    def _get_ticket(self, ticket_id: int) -> dict[str, Any] | None:
        for t in self._tickets():
            if int(t.get("id") or 0) == int(ticket_id):
                return t
        return None

    def _update_ticket(self, ticket_id: int, **changes) -> dict[str, Any] | None:
        tickets = self._tickets()
        found = None
        for t in tickets:
            if int(t.get("id") or 0) == int(ticket_id):
                t.update(changes)
                found = t
        if found is not None:
            self._save_tickets(tickets)
        return found

    def _ticket_text(self, t: dict[str, Any]) -> str:
        uname = f"@{t['username']}" if t.get("username") else "no username"
        when = datetime.datetime.fromtimestamp(
            int(t.get("created_at") or 0), tz=BDT_TZ).strftime("%d %b %Y %I:%M %p BDT")
        lines = [f"🎫 <b>Ticket #{t['id']}</b>",
                 f"Status: {'🟢 Open' if t.get('status') == 'open' else '🔴 Closed'}",
                 f"👤 {html.escape(str(t.get('name') or 'User'))} ({html.escape(uname)})",
                 f"🆔 <code>{t.get('user_id')}</code>",
                 f"🕒 {when}", "",
                 html.escape(str(t.get("text") or ""))]
        for r in t.get("replies") or []:
            who = "Admin" if r.get("from") == "admin" else "User"
            lines.append(f"\n💬 <b>{who}:</b>\n{html.escape(str(r.get('text') or ''))}")
        return "\n".join(lines)[:3900]

    async def _send_ticket_list(self, chat_id, user_id, message_id=None, note=""):
        tickets = sorted(self._tickets(), key=lambda t: int(t.get("id") or 0),
                         reverse=True)
        open_n = sum(1 for t in tickets if t.get("status") == "open")
        lines = ["🎫 <b>Support Tickets</b>",
                 f"Open: <b>{open_n}</b> | Total: <b>{len(tickets)}</b>", ""]
        kb = []
        for t in tickets[:20]:
            icon = "🟢" if t.get("status") == "open" else "🔴"
            label = (f"{icon} #{t['id']} {t.get('name') or 'User'} — "
                     f"{str(t.get('text') or '')[:30]}")
            kb.append([{"text": label[:64],
                        "callback_data": f"ticket_detail:{t['id']}",
                        "style": "success" if t.get("status") == "open" else "primary"}])
        if not tickets:
            lines.append("No support ticket yet.")
        kb.append([{"text": "🔙 Back", "callback_data": "ticket_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_ticket_detail(self, chat_id, user_id, ticket_id,
                                  message_id=None, note=""):
        t = self._get_ticket(ticket_id)
        if not t:
            await self._send_ticket_list(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        is_open = t.get("status") == "open"
        kb = [
            [{"text": "💬 Reply", "callback_data": f"ticket_reply:{ticket_id}",
              "style": "success"},
             {"text": "🔴 Close" if is_open else "🟢 Reopen",
              "callback_data": f"ticket_toggle:{ticket_id}",
              "style": "danger" if is_open else "success"}],
            [{"text": "🔙 Back", "callback_data": "ticket_list", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        text = self._ticket_text(t)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    # 16 User List / 17 Banned Users / 18 Pending Withdraw
    def _users_with_balance(self) -> list[dict[str, Any]]:
        users = self.db.list_all_users_basic()
        for u in users:
            u["balance_bdt"] = self.db.get_user_balance(int(u["user_id"]))
        return users

    async def _send_user_list(self, chat_id, user_id, message_id=None, page=0, note=""):
        users = self._users_with_balance()
        per = 10
        pages = max(1, (len(users) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        self._tools.setdefault(user_id, {})["user_page"] = page
        lines = ["👥 <b>User List</b>",
                 f"Total Users: <b>{len(users)}</b> | Page {page + 1}/{pages}",
                 "Tap a user to open the User Tab.", ""]
        kb = []
        for u in users[page * per:(page + 1) * per]:
            uname = f"@{u['username']}" if u.get("username") else ""
            ban = " 🚫" if u.get("is_banned") else ""
            label = (f"{u.get('full_name') or 'User'} {uname} • "
                     f"{float(u['balance_bdt']):g} tk{ban}")
            kb.append([{"text": label[:64],
                        "callback_data": f"ulist_open:{u['user_id']}",
                        "style": "danger" if u.get("is_banned") else "primary"}])
        if not users:
            lines.append("No users have started the bot yet.")
        if pages > 1:
            kb.append([
                {"text": "⬅️ Prev", "callback_data": "ulist_page:-1", "style": "primary"},
                {"text": f"📄 {page + 1}/{pages}", "callback_data": "noop",
                 "style": "primary"},
                {"text": "Next ➡️", "callback_data": "ulist_page:1", "style": "primary"},
            ])
        kb.append([{"text": "🔙 Back", "callback_data": "ulist_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_banned_list(self, chat_id, user_id, message_id=None, note=""):
        banned = [u for u in self._users_with_balance() if u.get("is_banned")]
        lines = ["🚫 <b>Banned Users</b>", f"Total Banned: <b>{len(banned)}</b>", ""]
        kb = []
        for u in banned[:20]:
            uname = f"@{u['username']}" if u.get("username") else ""
            lines.append(f"• <b>{html.escape(str(u.get('full_name') or 'User'))}</b> "
                         f"{html.escape(uname)} — <code>{u['user_id']}</code> • "
                         f"{float(u['balance_bdt']):g} tk")
            kb.append([{"text": f"✅ Unban {u.get('full_name') or u['user_id']}"[:64],
                        "callback_data": f"banned_unban:{u['user_id']}",
                        "style": "success"}])
        if not banned:
            lines.append("No banned user. ✅")
        kb.append([{"text": "🔙 Back", "callback_data": "banned_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_pending_withdraw_list(self, chat_id, user_id, message_id=None,
                                          note=""):
        pending = self.db.list_withdraw_requests(status="pending", limit=50)
        totals = self.db.get_withdraw_totals()
        lines = ["💸 <b>Pending Withdraw</b>",
                 f"Pending: <b>{totals['pending_count']}</b> "
                 f"({totals['pending_bdt']:.2f} tk)", ""]
        kb = []
        for r in pending[:20]:
            label = (f"#{r['id']} {r.get('full_name') or r['user_id']} • "
                     f"{r['method']} • {float(r['amount_bdt']):g} tk")
            kb.append([{"text": label[:64],
                        "callback_data": f"pwithdraw_detail:{r['id']}",
                        "style": "primary"}])
        if not pending:
            lines.append("No pending withdraw request. ✅")
        kb.append([{"text": "🔙 Back", "callback_data": "pwithdraw_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_pending_withdraw_detail(self, chat_id, user_id, wd_id,
                                            message_id=None, note=""):
        req = self.db.get_withdraw_request(wd_id)
        if not req:
            await self._send_pending_withdraw_list(
                chat_id, user_id, message_id=message_id)
            return
        uid = int(req["user_id"])
        amt = float(req["amount_bdt"])
        uname = f"@{req['username']}" if req.get("username") else "no username"
        when = datetime.datetime.fromtimestamp(
            int(req.get("created_at") or 0), tz=BDT_TZ).strftime("%d %b %Y %I:%M %p BDT")
        text = (f"💸 <b>Withdraw Request #{wd_id}</b>\n"
                f"Status: <b>{html.escape(str(req.get('status') or ''))}</b>\n"
                f"👤 {html.escape(str(req.get('full_name') or 'User'))} "
                f"({html.escape(uname)})\n"
                f"🆔 <code>{uid}</code>\n"
                f"💳 Method: <b>{html.escape(str(req['method']))}</b>\n"
                f"💵 Amount: <code>{amt:.2f} ৳</code>\n"
                f"📱 Account: <code>{html.escape(str(req.get('account') or ''))}</code>\n"
                f"💰 Balance: <code>{self.db.get_user_balance(uid):.2f} ৳</code>\n"
                f"🕒 {when}")
        if note:
            text = note + "\n\n" + text
        kb = []
        if req.get("status") == "pending":
            kb.append([
                {"text": "✅ Approve", "callback_data": f"pwithdraw_approve:{wd_id}",
                 "style": "success"},
                {"text": "❌ Reject", "callback_data": f"pwithdraw_reject:{wd_id}",
                 "style": "danger"},
            ])
        kb.append([{"text": "🔙 Back", "callback_data": "pwithdraw_list",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _resolve_pending_withdraw(self, chat_id, user_id, wd_id, action,
                                        message_id=None) -> str:
        """Atomic existing logic: resolve_withdraw_request only wins once."""
        req = self.db.get_withdraw_request(wd_id)
        if not req or req.get("status") != "pending":
            return "⚠️ Already processed."
        uid = int(req["user_id"])
        amt = float(req["amount_bdt"])
        method = str(req["method"])
        amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
        if action == "approve":
            if round(self.db.get_user_balance(uid), 2) < amt:
                return "⚠️ User balance is lower than the amount."
            if not self.db.resolve_withdraw_request(wd_id, "approved"):
                return "⚠️ Already processed."
            new_bal = self.db.adjust_user_balance(uid, "add", -amt)
            rem = round(new_bal or 0.0, 2)
            rem_str = f"{rem:.2f}" if round(rem, 2) != round(rem, 1) else f"{rem:.1f}"
            await self.send_message(uid, (
                self._text_header("withdraw_approved", method=method, amount=amt_str) + "\n"
                f"💳 <b>Method:</b> {html.escape(method)}\n"
                f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                f"💰 <b>Remaining Balance:</b> <code>{rem_str} ৳</code>"))
            return "✅ Approved & deducted."
        if not self.db.resolve_withdraw_request(wd_id, "rejected"):
            return "⚠️ Already processed."
        await self.send_message(uid, (
            self._text_header("withdraw_rejected", method=method, amount=amt_str) + "\n"
            f"💳 <b>Method:</b> {html.escape(method)}\n"
            f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
            "💬 Please contact <b>Support</b> if you have questions."))
        return "❌ Rejected."

    # 19 Hot Country edit (manual override over auto hot)
    def _hot_overrides(self) -> dict[str, bool]:
        try:
            data = json.loads(self.db.get_setting("hot_country_overrides", "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        if not isinstance(data, dict):
            return {}
        return {str(k).lower(): bool(v) for k, v in data.items()}

    def _hot_override(self, service_name: str, key: str) -> bool | None:
        overrides = self._hot_overrides()
        full = f"{service_name}|{key}".lower()
        if full in overrides:
            return overrides[full]
        return None

    async def _send_hot_services(self, chat_id, user_id, message_id=None, note=""):
        services = [s for s in self._all_services() if self._service_visible(s)]
        if not services:
            services = self._all_services()[:10]
        self._tools.setdefault(user_id, {})["hot_services"] = services
        kb, row = [], []
        for i, svc in enumerate(services):
            row.append({"text": f"🔥 {svc}"[:40],
                        "callback_data": f"hot_svc:{i}", "style": "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🔙 Back", "callback_data": "hot_back",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = ("🔥 <b>Hot Country</b>\n"
                "Choose a service, then turn Hot ON/OFF for each country. "
                "Users will see 🔥 and the hot colour on ON countries.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_hot_countries(self, chat_id, user_id, service_name,
                                  message_id=None, note=""):
        hot = await self._get_hot_ranges(service_name)
        btns = self._collect_country_buttons(service_name, hot)
        self._tools.setdefault(user_id, {})["hot_service"] = service_name
        self._tools[user_id]["hot_keys"] = [b["key"] for b in btns]
        lines = [f"🔥 <b>Hot Country — {html.escape(service_name)}</b>",
                 "Tap a country to turn Hot ON/OFF.", ""]
        kb = []
        for i, b in enumerate(btns[:40]):
            label = b["text"].replace(" 🔥", "")
            is_hot = bool(b.get("hot"))
            lines.append(f"{'🔥' if is_hot else '▫️'} {html.escape(label)} — "
                         f"{'ON' if is_hot else 'OFF'}")
            kb.append([{"text": f"{'🔥' if is_hot else '▫️'} {label} • "
                                f"{'✅ ON' if is_hot else '🚫 OFF'}"[:64],
                        "callback_data": f"hot_toggle:{i}",
                        "style": "success" if is_hot else "primary"}])
        if not btns:
            lines.append("No ON country for this service — turn one ON in Hide / Show.")
        kb.append([{"text": "🔙 Back", "callback_data": "hot_list",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text[:3900], {"inline_keyboard": kb}, message_id)


    # -- Button Sajano (admin format + country order, realtime) ----------
    _SAJANO_FORMATS = {
        1: "Proti line e 2 ta", 2: "Proti line e 1 ta boro",
        3: "Proti line e 3 ta", 4: "Prothom ta boro, baki 2 ta kore",
        5: "🔥 Hot upore boro, baki 2 ta kore", 6: "Page page (10 ta kore)",
        7: "2-1-2-1 ultapalta", 8: "Range shoho 2 ta kore",
    }

    def _sajano_format(self) -> int:
        try:
            fmt = int(self.db.get_setting("button_sajano_format", "4") or 4)
        except ValueError:
            fmt = 4
        return fmt if fmt in self._SAJANO_FORMATS else 4

    def _sajano_order_keys(self, service_name: str) -> list[str]:
        try:
            data = json.loads(self.db.get_setting(f"button_order:{service_name}", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        return [str(x).lower() for x in data] if isinstance(data, list) else []

    def _save_sajano_order(self, service_name: str, keys: list[str]) -> None:
        # settings table Supabase sync hoy, tai order restart eo thakbe
        self.db.set_setting(f"button_order:{service_name}", json.dumps(keys))

    # -- Button Rong (country button colour, admin) ----------------------
    _RONG_MODES = {
        "hot": "🔥 Hot green, baki blue",
        "green": "🟢 Shob green",
        "blue": "🔵 Shob blue",
        "red": "🔴 Shob red",
        "mix": "🟢🔵 Mix (ekta green, ekta blue)",
    }
    _RONG_STYLES = {"green": "success", "blue": "primary", "red": "danger"}
    _RONG_DOT = {"success": "🟢", "primary": "🔵", "danger": "🔴"}

    def _rong_mode(self) -> str:
        mode = (self.db.get_setting("button_color_mode", "hot") or "hot").strip().lower()
        return mode if mode in self._RONG_MODES else "hot"

    def _rong_custom(self) -> dict:
        try:
            data = json.loads(self.db.get_setting("button_color_custom", "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        if not isinstance(data, dict):
            return {}
        return {str(k).lower(): v for k, v in data.items() if v in self._RONG_STYLES.values()}

    def _apply_rong(self, service_name: str, btns: list) -> list:
        mode = self._rong_mode()
        custom = self._rong_custom()
        for i, b in enumerate(btns):
            if mode == "green":
                b["style"] = "success"
            elif mode == "blue":
                b["style"] = "primary"
            elif mode == "red":
                b["style"] = "danger"
            elif mode == "mix":
                b["style"] = "success" if i % 2 == 0 else "primary"
            # hot mode: collect e bosano style tai thakbe
            key = f"{service_name}|{b['key']}".lower()
            if key in custom:
                b["style"] = custom[key]
        return btns

    # -- Text Edit (admin editable texts, realtime) ----------------------
    _TEXT_ITEMS = {
        "welcome": ("👋 Welcome Message",
                    "👑 𝗠𝗥 𝗣𝗥𝗜𝗠𝗘 𝗡𝗨𝗠𝗕𝗘𝗥 👑\n"
                    "━━━━━━━━━━━━━━\n"
                    "👋 𝗪𝗲𝗹𝗰𝗼𝗺𝗲, {username}!\n"
                    "━━━━━━━━━━━━━━\n"
                    "🚀 Super Fast OTP Delivery\n"
                    "🔐 100% Secure & Trusted\n"
                    "🌍 24/7 Support",
                    "{name} = user er name, {username} = @username"),
        "service": ("📱 Select a Service Text",
                    "👑 <b>Select Service</b> 👑\n━━━━━━━━━━━━━━\n📱 Choose which service you want to receive OTP for:",
                    "{name} = user er name"),
        "country": ("🌍 Select a Country Text",
                    "👑 𝗦𝗲𝗹𝗲𝗰𝘁 𝗖𝗼𝘂𝗻𝘁𝗿𝘆 👑\n"
                    "━━━━━━━━━━━━━━\n"
                    "{icon} {service}\n"
                    "🔥 = Active live OTPs\n"
                    "━━━━━━━━━━━━━━",
                    "{service} = service er name (Instagram/Facebook), {icon} = service icon"),
        "number_card": ("⏰ Number Card Validity Line",
                        "⏰ Number validity: {minutes} minutes. All OTPs received within "
                        "{minutes} minutes will be sent to your inbox.",
                        "{minutes} = Number Timer, {service} = service name"),
        "support": ("💬 Support Message",
                    "👑 <b>Support</b> 👑\n━━━━━━━━━━━━━━\n✍️ Write your problem below.\nAdmin will reply here soon.",
                    "{name} = user name"),
        "profile": ("👤 Profile Header",
                    "👑 <b>My Profile</b> 👑\n━━━━━━━━━━━━━━",
                    "{name} = user name, {balance} = balance, {today_otp} = today OTP"),
        "pin_set": ("🔐 PIN Set Text",
                    "👑 <b>Set Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n"
                    "🔐 Type a <b>4-digit PIN</b>, for example <code>1234</code>.\n"
                    "Remember it — you will need it for every withdraw.\n"
                    "If you forget it, Admin can reset it.",
                    "no placeholder"),
        "pin_wrong": ("🔐 PIN Wrong Text",
                      "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n"
                      "❌ <b>Wrong PIN.</b> You have <b>{left}</b> attempt(s) left.\n"
                      "Please type your PIN again:",
                      "{left} = attempts left"),
        "pin_locked": ("🔐 PIN Locked Text",
                       "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n"
                       "🔒 Withdraw is locked for <b>{minutes} minutes</b> after wrong PIN attempts.\n"
                       "If you forgot your PIN, please contact Support.",
                       "{minutes} = lock minutes"),
        "withdraw": ("💸 Withdraw Header",
                     "👑 <b>Withdraw</b> 👑\n━━━━━━━━━━━━━━",
                     "{balance} = balance, {minimum} = minimum, {total_otp} = total OTP"),
        "fake_name": ("🎭 Fake Name Header",
                      "👑 <b>Fake Name</b> 👑\n━━━━━━━━━━━━━━",
                      "{name} = generated name, {language} = language"),
        "custom_number": ("🔢 Custom Number Header",
                          "👑 <b>Custom Number</b> 👑\n━━━━━━━━━━━━━━",
                          "no placeholder"),
        "no_number": ("❌ No Number Text",
                      "❌ <b>No number available right now</b>\nPlease try another country.",
                      "{service} = service name"),
        "otp": ("📩 OTP Header (optional)",
                "📩 <b>OTP Received</b>",
                "{service} = service name. Shown above the OTP card only if you set a custom text."),
        "expiry": ("⏰ Number Expiry Text",
                   "Session Expired ({minutes} min)",
                   "{minutes} = Number Timer minutes"),
        "banned": ("⛔ Banned Text",
                   "👑 <b>Account Banned</b> 👑\n━━━━━━━━━━━━━━\n"
                   "⛔ You have been banned from using this bot.\n"
                   "If this is a mistake, please contact Admin.",
                   "no placeholder"),
        "maintenance": ("🛠 Maintenance Text",
                        "👑 <b>Maintenance</b> 👑\n━━━━━━━━━━━━━━\n"
                        "🚧 The bot is under maintenance.\nPlease try again later.",
                        "no placeholder"),
        "force_join": ("🔒 Force Join Text",
                       "👑 <b>Join Required</b> 👑\n━━━━━━━━━━━━━━\n"
                       "🔒 Please join our <b>OTP Group</b> first to use this bot.\n"
                       "After joining, tap <b>✅ I Joined / Verify</b> below.",
                       "no placeholder"),
        "withdraw_success": ("✅ Withdraw Success Header",
                             "👑 <b>Withdraw Request</b> 👑\n━━━━━━━━━━━━━━\n"
                             "✅ <b>Request submitted successfully!</b>",
                             "{method} = method, {amount} = amount, {account} = account"),
        "withdraw_approved": ("✅ Withdraw Approved Header",
                              "👑 <b>Withdraw Approved</b> 👑\n━━━━━━━━━━━━━━\n"
                              "✅ Your withdraw request was approved.",
                              "{method} = method, {amount} = amount, {balance} = remaining balance"),
        "withdraw_rejected": ("❌ Withdraw Rejected Header",
                              "👑 <b>Withdraw Rejected</b> 👑\n━━━━━━━━━━━━━━\n"
                              "❌ Your withdraw request was rejected.",
                              "{method} = method, {amount} = amount"),
        "bonus_added": ("🎁 Bonus Added Header",
                        "👑 <b>Bonus Added</b> 👑\n━━━━━━━━━━━━━━",
                        "{amount} = added amount, {balance} = new balance"),
    }

    def _text_header(self, key: str, **values) -> str:
        """Custom header if set, else the premium default header."""
        _label, default, _ph = self._TEXT_ITEMS[key]
        return self._render_text(key, default, **values)


    def _custom_text(self, key: str) -> str:
        return self.db.get_setting(f"text_custom:{key}", "") or ""

    def _render_text(self, key: str, default_html: str, **values) -> str:
        custom = self._custom_text(key)
        if not custom:
            out = default_html
            for name, val in values.items():
                out = out.replace("{" + name + "}", html.escape(str(val)))
            return re.sub(r"\{[a-z_]+\}", "", out)
        out = html.escape(custom)
        for name, val in values.items():
            out = out.replace("{" + name + "}", html.escape(str(val)))
        # Known placeholders fill in; anything else admin typed shows
        # exactly as typed (Prime 2026-12-23).
        return out

    def _welcome_body_text(self, name: str = "", username: str = "") -> str:
        # Text Edit e custom welcome set thakle setai override korbe;
        # na thakle Prime er approved premium welcome format (exact).
        if self._custom_text("welcome"):
            return self._render_text("welcome", "", name=name, username=username)
        display = username or name
        return ("👑 𝗠𝗥 𝗣𝗥𝗜𝗠𝗘 𝗡𝗨𝗠𝗕𝗘𝗥 👑\n"
                "━━━━━━━━━━━━━━\n"
                f"👋 𝗪𝗲𝗹𝗰𝗼𝗺𝗲, {html.escape(display)}!\n"
                "━━━━━━━━━━━━━━\n"
                "🚀 Super Fast OTP Delivery\n"
                "🔐 100% Secure & Trusted\n"
                "🌍 24/7 Support")

    def _service_prompt_text(self, name: str = "") -> str:
        return self._render_text(
            "service",
            "👑 <b>Select Service</b> 👑\n━━━━━━━━━━━━━━\n📱 Choose which service you want to receive OTP for:",
            name=name)

    _SVC_ICONS = {"Instagram": "📸", "Facebook": "📘", "TikTok": "🎵",
                  "WhatsApp": "💬", "Telegram": "✈️", "Discord": "🎮",
                  "Imo": "📞", "PayPal": "💰", "LinkedIn": "💼",
                  "Viber": "📱", "All Platforms": "🌐", "Google": "🔎",
                  "Gmail": "📧", "Apple": "🍎", "Twitter": "🐦",
                  "Snapchat": "👻", "Amazon": "📦"}

    def _service_icon(self, service_name: str) -> str:
        _ov = str(self._svc_display(service_name).get("icon") or "")
        if _ov:
            return _ov
        for name, icon in self._SVC_ICONS.items():
            if name.lower() == (service_name or "").strip().lower():
                return icon
        return "📱"

    def _country_prompt_text(self, service_name: str) -> str:
        # Text Edit e custom country text set thakle setai override korbe;
        # na thakle Prime er approved premium Select Country format (exact).
        icon = self._service_icon(service_name)
        if self._custom_text("country"):
            return self._render_text("country", "", service=service_name, icon=icon)
        return ("👑 𝗦𝗲𝗹𝗲𝗰𝘁 𝗖𝗼𝘂𝗻𝘁𝗿𝘆 👑\n"
                "━━━━━━━━━━━━━━\n"
                f"{icon} {html.escape(service_name)}\n"
                "🔥 = Active live OTPs\n"
                "━━━━━━━━━━━━━━")

    def _support_prompt_text(self, name: str = "") -> str:
        return self._render_text(
            "support",
            "👑 <b>Support</b> 👑\n━━━━━━━━━━━━━━\n✍️ Write your problem below.\nAdmin will reply here soon.",
            name=name)

    def _validity_line(self, service_name: str = "") -> str:
        if not self._custom_text("number_card"):
            return (f"⏰ <b>Number validity:</b> {_NUMBER_TIMER_MINUTES} minutes. "
                    f"All OTPs received within {_NUMBER_TIMER_MINUTES} minutes "
                    "will be sent to your inbox.")
        return self._render_text("number_card", "",
                                 minutes=_NUMBER_TIMER_MINUTES, service=service_name)

    def _number_card_text(self, service_name: str, numbers, country: str = "",
                          cc_removed: bool = False) -> str:
        # Prime approved Your Number premium format (exact, no trailing 👈).
        # Prime 2026-12-21: number only in copy button, never in text.
        lines = ["👑 𝗬𝗼𝘂𝗿 𝗡𝘂𝗺𝗯𝗲𝗿 👑", "━━━━━━━━━━━━━━"]
        if self._custom_text("number_card"):
            lines.append(self._validity_line(service_name))
        else:
            svc_line = f"{self._service_icon(service_name)} {html.escape(service_name or 'All Platforms')}"
            if _NUMBER_TIMER_MINUTES and _NUMBER_TIMER_MINUTES > 0:
                svc_line += f" · ⏰ {_NUMBER_TIMER_MINUTES} minutes"
            lines.append(svc_line)
            lines.append("🚀 Super Fast OTP Delivery")
            lines.append("🔐 OTP will arrive in your inbox")
        return "\n".join(lines)

    # -- Inline select/ON-OFF screens (edit in place, Prime 2026-12-20) --
    _SWITCHES = (
        ("maintenance", "🛠 Maintenance", "maintenance_mode"),
        ("otp_group", "📢 OTP Group Forward", "otp_group_enabled"),
        ("radar_feed", "📡 Radar Feed", "radar_group_enabled"),
        ("hot_post", "🔥 Hot Post", "hot_post_enabled"),
        ("dead_guard", "🧹 Dead Guard", "dead_guard_enabled"),
        ("premium_emoji", "✨ Premium Emoji", "premium_emoji_enabled"),
        ("country_flag", "🏳️ Country Flag", "country_flag_enabled"),
        ("box_style", "📦 Box Style", "box_style_enabled"),
        ("withdraw", "💸 Withdraw", "withdraw_enabled"),
        ("old_number_delete", "🗑 Old Number Delete", "old_number_delete"),
        ("multi_num_2", "🔢 2 Numbers Per Click", "multi_num_2"),
        ("multi_num_3", "🔢 3 Numbers Per Click", "multi_num_3"),
        ("ai_reply", "🤖 AI Auto Reply", "ai_auto_reply_enabled"),
        ("live_loading", "⏳ Live Loading", "live_loading_enabled"),
        ("live_timer", "📊 Live Timer", "live_timer_enabled"),
    )

    def _switch_on(self, key: str) -> bool:
        return {
            "maintenance": self._is_maintenance,
            "otp_group": self._is_otp_group_enabled,
            "radar_feed": self._is_radar_feed_enabled,
            "hot_post": self._is_hot_post_enabled,
            "dead_guard": self._is_dead_guard_enabled,
            "premium_emoji": self._premium_emoji_on,
            "country_flag": self._country_flag_on,
            "box_style": self._box_style_on,
            "withdraw": self._withdraw_on,
            "old_number_delete": self._old_number_delete_on,
            "multi_num_2": lambda: self.db.get_setting("multi_num_2", "off") == "on",
            "multi_num_3": lambda: self.db.get_setting("multi_num_3", "off") == "on",
            "ai_reply": self._ai_reply_on,
            "live_loading": self._live_loading_on,
            "live_timer": self._live_timer_on,
            "mini_app": self._miniapp_on,
        }[key]()

    # -- AI auto-reply (Prime 2026-12-21): NO user button. Free-text only,
    #    bot-use topics only. Admin/outside topics: silent, no AI call.
    #    Never touches number/rate/code work or any pending flow. --------
    def _ai_reply_on(self) -> bool:
        # Default OFF until Prime sets AI_API_KEY and turns it ON here.
        return self.db.get_setting("ai_auto_reply_enabled", "off") == "on"

    _AI_ADMIN_WORDS = (
        "admin", "panel", "provider", "api key", "apikey", "api_key",
        "mk", "miahsms", "miah sms", "ivas", "stex", "voltx",
        "profit", "hosting", "railway", "render", "github", "token",
        "database", "supabase", "source code", "bot code", "server",
        "deploy", "variable", "hide / show", "hide/show", "set rate",
        "bot switch", "prime hosters", "bot update", "অ্যাডমিন", "প্যানেল",
        "প্রোভাইডার", "প্রফিট", "হোস্টিং", "সার্ভার",
    )
    _AI_TOPIC_WORDS = (
        "withdraw", "balance", "code", "otp", "number", "profile",
        "custom number", "fake name", "support", "rate", "earning",
        "income", "bkash", "nagad", "rocket", "binance", "pin", "menu",
        "button", "service", "country", "taka", "tk", "tulbo", "tulte",
        "pabo", "ashe na", "ase na", "pai na", "kaj kore", "change number",
        "get number", "account", "bslance", "balence", "withdrow",
        "টাকা", "ব্যালেন্স", "কোড", "নাম্বার", "উত্তোলন",
        "আসে না", "পাই না", "রেট", "সাপোর্ট", "প্রোফাইল", "বাটন",
    )
    _AI_QUESTION_WORDS = (
        "?", "how", "why", "when", "what", "can i", "kivabe", "kemne",
        "keno", "kobe", "koto", "parbo", "hobe", "lagbe", "problem",
        "kon button", "kon kajer", "kajer", "ki kaj", "konta",
        "help", "bujhina", "ashe na", "ase na", "pai na", "kaj kore na",
        "কিভাবে", "কেন", "কত", "কবে", "পারব", "হচ্ছে না", "আসে না",
        "সমস্যা", "জানতে",
    )

    def _ai_text_allowed(self, text: str) -> bool:
        """Local pre-filter. False = silent, AI is never called."""
        raw = (text or "").strip()
        if not raw or len(raw) > 500 or raw.startswith("/"):
            return False
        norm = unicodedata.normalize("NFKC", raw).lower()
        # Numbers, OTP codes, ranges, PINs, payment numbers, rates: never AI.
        if re.search(r"[0-9০-৯]{4,}", norm):
            return False
        if re.search(r"\d+\s*[xX]{2,}", raw):
            return False
        if re.fullmatch(r"[+\d][\d\s.\-]*", norm):
            return False
        if re.fullmatch(r"(get|change)\s+number(\s+\d{1,2})?", norm):
            return False
        # Exact menu / service / country labels are button work, not questions.
        label = re.sub(r"^[^\w\u0980-\u09FF]+", "", norm).strip()
        label = re.sub(r"\s*\(\d+\)$", "", label).strip()
        labels = {"get number", "my profile", "withdraw", "custom number",
                  "fake name", "support", "admin panel", "back to menu", "🏠 main menu",
                  "main menu", "⬅️ back to services", "back to services",
                  "cancel", "back"}
        labels.update(str(s).lower() for s in _PICK_SERVICES)
        labels.update(str(c).lower() for c in COUNTRY_META)
        if label in labels:
            return False
        # Admin / provider / hosting topics: silent.
        if any(w in norm for w in self._AI_ADMIN_WORDS):
            return False
        # Must be a bot-use topic AND question/problem shaped.
        if not any(w in norm for w in self._AI_TOPIC_WORDS):
            return False
        if not any(w in norm for w in self._AI_QUESTION_WORDS):
            return False
        return True

    def _ai_user_busy(self, user_id: int) -> bool:
        """Any pending input/state/flow = AI stays out completely."""
        state = self._user_state.get(user_id)
        if state and state != "viewing_profile":
            return True
        for pending in (self._withdraw_method, self._withdraw_amount,
                        self._withdraw_account, self._pin_new,
                        self._bot_update_pending, self._addrange,
                        self._sajano, self._textedit, self._apinum,
                        self._price_pick, self._dm_target,
                        self._lookup_target, self._ai_key_pending,
                        self._var_pending, self._tools):
            if user_id in pending:
                return True
        return False

    async def _maybe_ai_reply(self, chat_id, user_id, text, *,
                              is_admin=False, chat_type="private") -> bool:
        """True only if an AI reply was sent. Every failure path is silent."""
        if is_admin or chat_type != "private" or int(chat_id) != int(user_id):
            return False
        if not self._ai_reply_on() or self._ai_user_busy(user_id):
            return False
        if not self._ai_text_allowed(text):
            return False
        api_key = os.getenv("AI_API_KEY", "").strip()
        if not api_key:
            return False
        now = time.monotonic()
        if now - self._ai_last_reply.get(user_id, 0.0) < 15.0:
            return False
        day = datetime.datetime.now(BDT_TZ).strftime("%Y-%m-%d")
        count_key = f"ai_reply_count:{user_id}:{day}"
        try:
            used = int(self.db.get_setting(count_key, "0") or 0)
        except ValueError:
            used = 0
        if used >= 20:
            return False
        base = (os.getenv("AI_BASE_URL", "").strip()
                or "https://generativelanguage.googleapis.com/v1beta/openai/")
        model = os.getenv("AI_MODEL", "").strip() or "gemini-3.5-flash-lite"
        methods = ", ".join(self._get_enabled_withdraw_methods()) or "none right now"
        timer = (f"{_NUMBER_TIMER_MINUTES} minutes" if _NUMBER_TIMER_MINUTES
                 else "no fixed timer")
        system = (
            "You are the support assistant inside the MR Prime Number Telegram bot. "
            "Answer ONLY questions about using this bot's user menu: GET NUMBER "
            "(choose a service, then a country, to get a number; OTP codes arrive "
            "in the user's inbox in this bot), MY PROFILE (balance and today's OTP "
            "count), WITHDRAW, CUSTOM NUMBER, FAKE NAME, and SUPPORT (message the "
            "admin). Facts: minimum withdraw is "
            f"{self._get_min_withdraw():g} tk and the WITHDRAW button appears in "
            f"the menu once the balance reaches it; withdraw methods currently ON: "
            f"{methods}; withdraw is currently "
            f"{'ON' if self._withdraw_on() else 'OFF'}; number validity: {timer}; "
            "if a code does not arrive, use CHANGE NUMBER on the number card and "
            "turn any VPN off or exclude Telegram from it, as VPNs delay codes. "
            "Rates vary by service and country and are shown in the bot; never "
            "invent a rate, service, country, or balance. For account-specific or "
            "payment problems, tell the user to use the SUPPORT button. Never "
            "mention or discuss admin panels, admins' settings, providers, API "
            "keys, profit, hosting, servers, or code. If the question is not "
            "about using this bot, reply with exactly: NO_REPLY. Answer briefly "
            "(1-3 short lines) in the same language and script the user wrote in."
        )
        try:
            resp = await self.client.post(
                base.rstrip("/") + "/chat/completions",
                headers={"Authorization": f"Bearer {api_key}"},
                json={"model": model, "temperature": 0.2, "max_tokens": 220,
                      "messages": [{"role": "system", "content": system},
                                   {"role": "user", "content": text[:500]}]},
                timeout=20.0,
            )
            if resp.status_code != 200:
                return False
            data = resp.json()
            answer = str(((data.get("choices") or [{}])[0].get("message") or {})
                         .get("content") or "").strip()
        except Exception:
            return False
        if not answer or answer.upper().startswith("NO_REPLY"):
            return False
        if public_safe_text(answer) != answer:
            return False  # provider/panel/host name in answer: silent
        self._ai_last_reply[user_id] = now
        self.db.set_setting(count_key, str(used + 1))
        await self.send_message(
            chat_id,
            f"🤖 <b>AI Support</b>\n\n{html.escape(answer[:900])}",
            reply_markup=self._user_menu_keyboard(user_id, is_admin=False),
        )
        return True

    async def _send_switches(self, chat_id, user_id, message_id=None, note=""):
        kb = []
        for key, label, _setting in self._SWITCHES:
            on = self._switch_on(key)
            kb.append([{"text": f"{label}: {'✅ ON' if on else '🚫 OFF'}",
                        "callback_data": f"switch_detail:{key}",
                        "style": "success" if on else "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "switch_back", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = ("🔘 <b>Bot Switches</b>\n"
                "Tap a switch to open its detail page.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_lucky(self, chat_id, user_id, message_id=None, note=""):
        on = self.db.get_setting("lucky_enabled", "off") == "on"
        chance = self.db.get_setting("lucky_chance_pct", "5")
        bonus = self.db.get_setting("lucky_bonus_tk", "2")
        kb = [
            [{"text": f"🍀 Lucky Code: {'✅ ON' if on else '🚫 OFF'}",
              "callback_data": "lucky_toggle", "style": "success" if on else "danger"}],
            [{"text": "✏️ Chance / Bonus Set Koro", "callback_data": "lucky_set", "style": "primary"}],
            [{"text": "⬅️ Back to Admin", "callback_data": "lucky_back", "style": "danger"}],
        ]
        text = ("🍀 <b>Lucky Code (Admin Control)</b>\n"
                f"Status: <b>{'ON' if on else 'OFF'}</b> | Chance: <b>{chance}%</b> | Bonus: <b>{bonus} tk</b>\n\n"
                "ON/OFF button chap dao, ba Chance/Bonus set koro.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    def _timer_keyboard(self):
        cur = _NUMBER_TIMER_MINUTES
        rows = []
        for group in ((1, 5, 10, 15), (20, 30, 45, 60)):
            rows.append([{"text": f"{'✅ ' if cur == m else ''}{m} min",
                          "callback_data": f"timer_set:{m}",
                          "style": "success" if cur == m else "primary"} for m in group])
        rows.append([{"text": f"{'✅ ' if cur == 0 else ''}❌ Timer OFF",
                      "callback_data": "timer_set:0", "style": "danger"}])
        rows.append([{"text": "⬅️ Back to Admin", "callback_data": "timer_back", "style": "danger"}])
        return {"inline_keyboard": rows}

    async def _send_timer(self, chat_id, user_id, message_id=None, note=""):
        cur = _NUMBER_TIMER_MINUTES
        text = ("⏳ <b>Number Timer (Admin Control)</b>\n"
                f"Current: <b>{cur} min</b>" + (" (OFF)" if cur == 0 else "") + "\n\n"
                "Button chap dile ekhanei select hobe. Ba <b>1–60</b> minute type kore pathao, "
                "jemon <code>25</code>. Bondho korte <code>0</code>.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, self._timer_keyboard(), message_id)

    # ------------------------------------------------------------------
    # Railway panel + cost alert + live log (Prime, 2026-12-21)
    # ------------------------------------------------------------------
    async def _railway_cost_info(self) -> dict[str, Any]:
        """Current-cycle hosting cost + credit left. Defensive: any piece
        may be None; 'error' carries an English reason for the panel."""
        env = _railway_env()
        info: dict[str, Any] = {"cost": None, "left": None, "left_exact": False, "error": ""}
        if not env["token"]:
            info["error"] = "RAILWAY_TOKEN is not set."
            return info
        # 1) Workspace billing: customer.currentUsage is dollars this cycle,
        #    creditBalance is the exact remaining credit (workspace/account
        #    token). Project tokens cannot list projects, so this may fail.
        data, err = await _railway_gql(
            self.client, "query { projects { edges { node { id name workspaceId } } } }")
        workspace_id = ""
        if data:
            edges = ((data.get("projects") or {}).get("edges")) or []
            for edge in edges:
                node = (edge or {}).get("node") or {}
                if env["project_id"] and node.get("id") == env["project_id"]:
                    workspace_id = str(node.get("workspaceId") or "")
                    break
                if not workspace_id:
                    workspace_id = str(node.get("workspaceId") or "")
        if workspace_id:
            data, err = await _railway_gql(
                self.client,
                "query($wid: String!) { workspace(workspaceId: $wid) "
                "{ customer { currentUsage creditBalance } } }",
                {"wid": workspace_id},
            )
            customer = (((data or {}).get("workspace") or {}).get("customer")) or {}
            try:
                if customer.get("currentUsage") is not None:
                    info["cost"] = float(customer["currentUsage"])
                if customer.get("creditBalance") is not None:
                    info["left"] = float(customer["creditBalance"])
                    info["left_exact"] = True
            except (TypeError, ValueError):
                pass
            if info["cost"] is not None:
                if info["left"] is None:
                    info["left"] = max(0.0, env["credit_total"] - info["cost"])
                return info
        # 2) Aggregated resource usage -> dollars via list prices. Try the
        #    argument shapes Railway has used; first one that answers wins.
        usage_queries = []
        if workspace_id:
            usage_queries.append((
                f"query($wid: String!) {{ usage(workspaceId: $wid, measurements: {_RAILWAY_MEASUREMENTS}, "
                "groupBy: [PROJECT_ID]) { measurement value } }",
                {"wid": workspace_id},
            ))
        if env["project_id"]:
            usage_queries.append((
                f"query($pid: String!) {{ usage(projectId: $pid, measurements: {_RAILWAY_MEASUREMENTS}) "
                "{ measurement value } }",
                {"pid": env["project_id"]},
            ))
        usage_queries.append((
            f"query {{ usage(measurements: {_RAILWAY_MEASUREMENTS}) {{ measurement value }} }}",
            {},
        ))
        for query, variables in usage_queries:
            data, err = await _railway_gql(self.client, query, variables)
            cost = _railway_cost_from_usage((data or {}).get("usage"))
            if cost is not None:
                info["cost"] = cost
                info["left"] = max(0.0, env["credit_total"] - cost)
                return info
        info["error"] = err or "Prime Hosters usage could not be read with this token."
        return info

    async def _railway_deployment(self) -> dict[str, Any]:
        """Latest deployment {id, status, createdAt} or {} with 'error'."""
        env = _railway_env()
        if not env["token"]:
            return {"error": "RAILWAY_TOKEN is not set."}
        if env["project_id"] and env["environment_id"] and env["service_id"]:
            data, err = await _railway_gql(
                self.client,
                "query($pid: String!, $eid: String!, $sid: String!) { deployments(first: 1, "
                "input: {projectId: $pid, environmentId: $eid, serviceId: $sid}) "
                "{ edges { node { id status createdAt } } } }",
                {"pid": env["project_id"], "eid": env["environment_id"], "sid": env["service_id"]},
            )
            edges = (((data or {}).get("deployments") or {}).get("edges")) or []
            if edges:
                return dict((edges[0] or {}).get("node") or {})
            if err:
                return {"error": err, "id": env["deployment_id"]}
        if env["deployment_id"]:
            return {"id": env["deployment_id"], "status": "SUCCESS", "createdAt": ""}
        return {"error": "Prime Hosters project/service IDs are not available."}

    def _railway_status_line(self, deployment: dict[str, Any]) -> str:
        status = str(deployment.get("status") or "").upper()
        if status == "SUCCESS":
            return "Running ✅"
        if status:
            return f"{status.title()} ⚠️"
        return "Unknown ⚠️"

    def _railway_uptime_text(self, deployment: dict[str, Any]) -> str:
        created = str(deployment.get("createdAt") or "")
        if created:
            try:
                started = datetime.datetime.fromisoformat(created.replace("Z", "+00:00"))
                seconds = (datetime.datetime.now(datetime.timezone.utc) - started).total_seconds()
                if seconds >= 0:
                    return self._format_uptime(seconds)
            except ValueError:
                pass
        return self._format_uptime(time.monotonic() - self._started_at)

    def _railway_panel_keyboard(self, token_set: bool, pending: int = 0) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        if token_set:
            rows.append([
                {"text": "🔄 Restart", "callback_data": "railway_restart", "style": "primary"},
                {"text": "📜 Live Log", "callback_data": "railway_log", "style": "primary"},
            ])
            rows.append([
                {"text": "🚀 Redeploy", "callback_data": "railway_redeploy", "style": "success"},
                {"text": "📊 Daily Report", "callback_data": "railway_daily", "style": "primary"},
            ])
            rows.append([
                {"text": "📈 RAM/CPU", "callback_data": "railway_metrics", "style": "primary"},
                {"text": "🔁 Refresh", "callback_data": "railway_home", "style": "primary"},
            ])
        rows.append([
            {"text": "🔑 All API Keys", "callback_data": "railway_keys", "style": "success"},
            {"text": "⚙️ Variables", "callback_data": "railway_vars", "style": "success"},
        ])
        rows.append([{"text": "🤖 AI API Key", "callback_data": "railway_aikey", "style": "success"}])
        if pending:
            rows.append([{"text": f"🚀 Deploy Changes ({pending})",
                          "callback_data": "railway_var_deploy", "style": "success"}])
        rows.append([{"text": "🔙 Back", "callback_data": "railway_back", "style": "danger"}])
        return {"inline_keyboard": rows}


    # ---- AI API Key inside Prime Hosters (Prime, 2026-12-21) ----
    # The key is written straight to the hosting variable AI_API_KEY via
    # the Prime Hosters GraphQL API, so Prime never opens the hosting
    # site. The key value is NEVER shown, stored in the database,
    # settings or logs; the admin's key message is deleted at once.
    def _ai_key_set(self) -> bool:
        if self._ai_key_status_override is not None:
            return self._ai_key_status_override
        return bool(os.getenv("AI_API_KEY", "").strip())

    def _ai_key_keyboard(self) -> dict[str, Any]:
        rows = [[{"text": "🔑 Set / Change Key", "callback_data": "railway_aikey_set",
                  "style": "success"}]]
        if self._ai_key_set():
            rows.append([{"text": "🗑 Remove Key", "callback_data": "railway_aikey_remove",
                          "style": "danger"}])
        rows.append([{"text": "🔙 Back", "callback_data": "railway_home", "style": "danger"}])
        return {"inline_keyboard": rows}

    async def _send_ai_key_home(self, chat_id, user_id, message_id=None, note=""):
        self._cancel_var_show(user_id)
        key_set = self._ai_key_set()
        lines = [
            "🤖 <b>AI API Key</b>",
            "━━━━━━━━━━━━━━",
            f"🔑 Key: {'✅ Key set' if key_set else '❌ Key not set'}",
            f"🤖 AI Auto Reply: {'✅ ON' if self._ai_reply_on() else '🚫 OFF'}",
            "",
            "Set or change the Gemini key here. No need to open the hosting site.",
            "After saving, the bot redeploys by itself (about 1 minute).",
            "Then turn ON: Admin Panel → 🔘 Bot Switches → 🤖 AI Auto Reply.",
        ]
        if note:
            lines = [note, ""] + lines
        await self._show(chat_id, "\n".join(lines), self._ai_key_keyboard(), message_id)

    async def _railway_redeploy_current(self) -> tuple[bool, str]:
        deployment = await self._railway_deployment()
        dep_id = str(deployment.get("id") or "")
        if not dep_id:
            return False, "deployment not found"
        _data, err = await _railway_gql(
            self.client,
            "mutation($id: String!) { deploymentRedeploy(id: $id) { id status } }",
            {"id": dep_id})
        if err:
            return False, err
        return True, ""

    async def _railway_write_ai_key(self, key: str | None) -> tuple[bool, str]:
        """key=None removes AI_API_KEY. Returns (ok, english_error).
        The key itself never appears in the error text."""
        return await self._railway_write_variable("AI_API_KEY", key)

    async def _handle_ai_key_input(self, chat_id, user_id, text, message_id):
        """Admin pasted the key. Delete the message first, then save it
        to the hosting variable. Never logged or stored anywhere else."""
        pending = self._ai_key_pending.pop(user_id, {})
        self._user_state.pop(user_id, None)
        panel_msg = pending.get("message_id")
        if message_id:
            try:
                await self.tg_call("deleteMessage",
                                   {"chat_id": chat_id, "message_id": int(message_id)})
            except Exception:
                pass
        if text.strip().lower() == "cancel":
            await self._send_ai_key_home(chat_id, user_id, message_id=panel_msg,
                                         note="❌ Cancelled. Key was not changed.")
            return
        key = text.strip()
        if not re.fullmatch(r"[A-Za-z0-9._\-]{20,300}", key):
            await self._send_ai_key_home(
                chat_id, user_id, message_id=panel_msg,
                note=("❌ <b>That does not look like a valid key.</b>\n"
                      "Your message was deleted. Tap 🔑 Set / Change Key and "
                      "paste only the key, with no spaces."))
            return
        ok, err = await self._railway_write_ai_key(key)
        key = ""  # drop our copy as soon as it is written
        if not ok:
            await self._send_ai_key_home(
                chat_id, user_id, message_id=panel_msg,
                note=("❌ <b>Key could not be saved.</b>\n"
                      f"{html.escape(err)}\n"
                      "The old key (if any) is unchanged. Nothing was stored in the bot."))
            return
        self._ai_key_status_override = True
        deployed, derr = await self._railway_redeploy_current()
        if deployed:
            note = ("✅ <b>Key saved.</b> Your key message was deleted.\n"
                    "⏳ Deploying... you will get the ✅ Deploy Successful message here.\n"
                    "After that, turn ON 🤖 AI Auto Reply in 🔘 Bot Switches.")
        else:
            note = ("✅ <b>Key saved.</b> Your key message was deleted.\n"
                    f"⚠️ Auto-deploy did not start ({html.escape(derr[:120])}). "
                    "Tap 🚀 Redeploy in 👑 Prime Hosters.")
        await self._send_ai_key_home(chat_id, user_id, message_id=panel_msg, note=note)

    # ---- All API Keys + Variables Manager inside Prime Hosters ----
    # Prime, 2026-12-21: whatever variables exist on the hosting service
    # auto-show here (names only, values ALWAYS masked), he can edit, add
    # and delete them from the bot. Writes use skipDeploys and batch until
    # he taps 🚀 Deploy Changes. Values never appear in messages, logs,
    # the database or settings; pasted values are deleted at once.
    def _var_pending_names(self) -> list[str]:
        try:
            raw = json.loads(self.db.get_setting("var_pending_changes", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        return [str(n) for n in raw if isinstance(n, str)] if isinstance(raw, list) else []

    def _var_mark_pending(self, name: str) -> int:
        names = self._var_pending_names()
        if name not in names:
            names.append(name)
            self.db.set_setting("var_pending_changes", json.dumps(names))
            self.db.set_setting("var_pending_deployment",
                                _railway_env()["deployment_id"])
        return len(names)

    def _var_clear_pending(self) -> None:
        self.db.set_setting("var_pending_changes", "[]")
        self.db.set_setting("var_pending_deployment", "")

    async def _fetch_variables_map(self) -> tuple[dict[str, str] | None, str]:
        """ALL variables on the service as name->value, or (None, error).
        Callers must drop values they do not need at once; values are
        never stored or logged."""
        env = _railway_env()
        if not env["token"]:
            return None, "Prime Hosters token is not set."
        if not (env["project_id"] and env["environment_id"] and env["service_id"]):
            return None, "Prime Hosters project/service IDs are not available."
        data, err = await _railway_gql(
            self.client,
            "query($pid: String!, $eid: String!, $sid: String!) "
            "{ variables(projectId: $pid, environmentId: $eid, serviceId: $sid) }",
            {"pid": env["project_id"], "eid": env["environment_id"],
             "sid": env["service_id"]})
        raw = (data or {}).get("variables")
        if isinstance(raw, str):
            try:
                raw = json.loads(raw)
            except ValueError:
                raw = None
        if not isinstance(raw, dict):
            return None, str(err or "Variables could not be read.")[:200]
        result = {str(k): ("" if v is None else str(v)) for k, v in raw.items()}
        del raw
        self._var_names_cache = set(result.keys())
        return result, ""

    async def _fetch_variable_names(self) -> tuple[set[str] | None, str]:
        """Names of ALL variables; values discarded at once."""
        fetched, err = await self._fetch_variables_map()
        if fetched is None:
            return None, err
        names = set(fetched.keys())
        del fetched
        return names, ""

    async def _fetch_variable_value(self, name: str) -> tuple[str | None, str]:
        """One fresh value for Show Value, or (None, english_error).
        Falls back to the bot env when the live list cannot be read."""
        if self._var_presence_override.get(name) is False:
            return None, "This variable is not set."
        fetched, err = await self._fetch_variables_map()
        if fetched is not None:
            value = fetched.get(name)
            del fetched
            if value:
                return value, ""
            env_value = os.getenv(name, "")
            if env_value:
                return env_value, ""
            return None, "This variable is not set."
        env_value = os.getenv(name, "")
        if env_value:
            return env_value, ""
        return None, err or "Value could not be read."

    def _cancel_var_show(self, user_id: int) -> None:
        """Hide any shown value: bump token + cancel the auto-hide task.
        The next screen rendered is masked, so the value leaves the
        message as soon as the admin navigates anywhere."""
        self._var_show_token[user_id] = self._var_show_token.get(user_id, 0) + 1
        task = self._var_show_tasks.pop(user_id, None)
        if task is not None and not task.done() and task is not asyncio.current_task():
            task.cancel()

    async def _var_show_autohide(self, chat_id, user_id, message_id, name,
                                 back, page, token: int) -> None:
        try:
            await asyncio.sleep(self._var_show_seconds)
            if self._var_show_token.get(user_id) != token:
                return
            self._var_show_tasks.pop(user_id, None)
            await self._send_var_detail(
                chat_id, user_id, message_id, name, back=back, page=page,
                note="🙈 <b>Value hidden automatically.</b>")
        except asyncio.CancelledError:
            pass
        except Exception:
            pass  # message deleted / edit failed: never crash the bot
        finally:
            if self._var_show_tasks.get(user_id) is asyncio.current_task():
                self._var_show_tasks.pop(user_id, None)

    async def _send_var_show(self, chat_id, user_id, message_id, name,
                             back="vars", page=0):
        """Show one value in the SAME message (admin only, caller checked).
        Auto-hides after _var_show_seconds; value is never stored."""
        self._cancel_var_show(user_id)
        self._var_detail[user_id] = {"name": name, "back": back, "page": page}
        value, err = await self._fetch_variable_value(name)
        if not value:
            await self._send_var_detail(
                chat_id, user_id, message_id, name, back=back, page=page,
                note=("❌ <b>Value could not be shown.</b>\n"
                      f"{html.escape(err)}"))
            return
        auto = _var_is_auto(name)
        shown = value[:_VAR_SHOW_MAX_CHARS]
        truncated = len(value) > _VAR_SHOW_MAX_CHARS
        label = dict(_KNOWN_API_KEYS).get(name, "")
        title = f"🔑 <b>{html.escape(name)}</b>" if label else f"⚙️ <b>{html.escape(name)}</b>"
        lines = [title, "━━━━━━━━━━━━━━"]
        if label:
            lines.append(f"🏷 {html.escape(label)}")
        lines.append("👁 <b>Value (admin only):</b>")
        lines.append(f"<code>{html.escape(shown)}</code>")
        if truncated:
            lines.append(f"⚠️ Value is long — first {_VAR_SHOW_MAX_CHARS} characters shown.")
        lines.append(f"🙈 Auto-hide in {int(self._var_show_seconds)} seconds. "
                     "Tap 🙈 Hide to hide now.")
        pending_line = self._var_pending_line()
        if pending_line:
            lines.append(pending_line)
        rows: list[list[dict[str, Any]]] = []
        row = [{"text": "🙈 Hide", "callback_data": "railway_var_hide",
                "style": "danger"}]
        if len(value) <= _VAR_COPY_MAX_CHARS:
            row.append({"text": "📋 Copy Value",
                        "copy_text": {"text": value}, "style": "success"})
        rows.append(row)
        if not auto:
            row2 = [{"text": "✏️ Edit Value", "callback_data": "railway_var_edit",
                     "style": "success"}]
            if name in _VAR_PROTECTED_DELETE:
                row2.append({"text": "🔒 Delete Blocked",
                             "callback_data": "railway_var_del", "style": "danger"})
            else:
                row2.append({"text": "🗑 Delete",
                             "callback_data": "railway_var_del", "style": "danger"})
            rows.append(row2)
        deploy = self._var_deploy_row()
        if deploy:
            rows.append(deploy)
        rows.append([{"text": "🔙 Back", "callback_data": "railway_var_back",
                      "style": "danger"}])
        value = ""  # drop our copy; it lives only in the edited message
        await self._show(chat_id, "\n".join(lines),
                         {"inline_keyboard": rows}, message_id)
        if message_id:
            token = self._var_show_token.get(user_id, 0) + 1
            self._var_show_token[user_id] = token
            self._var_show_tasks[user_id] = asyncio.create_task(
                self._var_show_autohide(chat_id, user_id, message_id, name,
                                        back, page, token))

    def _var_fallback_names(self) -> set[str]:
        names = {n for n in _VAR_KNOWN_ENV if os.getenv(n, "").strip()}
        names |= {n for n in _VAR_AUTO_NAMES if os.getenv(n, "").strip()}
        names |= {n for n in os.environ if _var_is_auto(n)}
        return names

    async def _var_names_with_source(self) -> tuple[list[str], str]:
        """Sorted variable names + error note ('' when the live list read
        fine). Auto-injected names present in env are merged in locked."""
        fetched, err = await self._fetch_variable_names()
        if fetched is None:
            names = self._var_fallback_names()
            note = (f"⚠️ Live list could not be read ({html.escape(err)}). "
                    "Showing known names from the bot only.")
        else:
            names = set(fetched)
            names |= {n for n in _VAR_AUTO_NAMES if os.getenv(n, "").strip()}
            names |= {n for n in os.environ if _var_is_auto(n)}
            note = ""
        for name, present in self._var_presence_override.items():
            if present:
                names.add(name)
            else:
                names.discard(name)
        return sorted(names), note

    def _var_is_set(self, name: str, names: set[str] | list[str] | None) -> bool:
        if name in self._var_presence_override:
            return self._var_presence_override[name]
        if name == "AI_API_KEY" and self._ai_key_status_override is not None:
            return self._ai_key_status_override
        if names is not None:
            return name in names
        return bool(os.getenv(name, "").strip())

    def _var_deploy_row(self) -> list[dict[str, Any]] | None:
        pending = len(self._var_pending_names())
        if not pending:
            return None
        return [{"text": f"🚀 Deploy Changes ({pending})",
                 "callback_data": "railway_var_deploy", "style": "success"}]

    def _var_pending_line(self) -> str:
        pending = len(self._var_pending_names())
        if not pending:
            return ""
        return (f"⚠️ {pending} change(s) saved, not deployed yet. "
                "Tap 🚀 Deploy Changes to apply.")

    async def _send_all_api_keys(self, chat_id, user_id, message_id=None, note=""):
        self._cancel_var_show(user_id)
        self._stop_railway_log(user_id)
        self._stop_railway_metrics(user_id)
        names, err_note = await self._var_names_with_source()
        name_set = set(names)
        lines = ["🔑 <b>All API Keys</b>", "━━━━━━━━━━━━━━",
                 "Tap a key to show, set, change or remove it."]
        if err_note:
            lines.append(err_note)
        pending_line = self._var_pending_line()
        if pending_line:
            lines.append(pending_line)
        if note:
            lines = [note, ""] + lines
        rows: list[list[dict[str, Any]]] = []
        for i, (name, label) in enumerate(_KNOWN_API_KEYS):
            mark = "✅" if self._var_is_set(name, name_set) else "❌"
            rows.append([{"text": f"{mark} {label} — {name}",
                          "callback_data": f"railway_key_{i}", "style": "primary"}])
        deploy = self._var_deploy_row()
        if deploy:
            rows.append(deploy)
        rows.append([
            {"text": "🔄 Refresh", "callback_data": "railway_keys_refresh",
             "style": "primary"},
            {"text": "🔙 Back", "callback_data": "railway_home",
             "style": "danger"},
        ])
        await self._show(chat_id, "\n".join(lines),
                         {"inline_keyboard": rows}, message_id)

    async def _send_variables_manager(self, chat_id, user_id, message_id=None,
                                      page: int = 0, note: str = ""):
        self._cancel_var_show(user_id)
        self._stop_railway_log(user_id)
        self._stop_railway_metrics(user_id)
        names, err_note = await self._var_names_with_source()
        pages = max(1, (len(names) + _VAR_PAGE_SIZE - 1) // _VAR_PAGE_SIZE)
        page = min(max(0, page), pages - 1)
        page_names = names[page * _VAR_PAGE_SIZE:(page + 1) * _VAR_PAGE_SIZE]
        self._var_view[user_id] = page_names
        self._var_view_page[user_id] = page
        lines = ["⚙️ <b>Variables Manager</b>", "━━━━━━━━━━━━━━",
                 f"📋 {len(names)} variable(s). Values stay hidden ({_VAR_MASK}) until you tap 👁 Show Value.",
                 "Tap a variable to show, edit or delete it."]
        if err_note:
            lines.append(err_note)
        pending_line = self._var_pending_line()
        if pending_line:
            lines.append(pending_line)
        if note:
            lines = [note, ""] + lines
        rows: list[list[dict[str, Any]]] = []
        for i, name in enumerate(page_names):
            if _var_is_auto(name):
                icon = "🔒"
            elif name in _VAR_PROTECTED_EDIT:
                icon = "⚠️"
            else:
                icon = "⚙️"
            rows.append([{"text": f"{icon} {name[:38]} {_VAR_MASK}",
                          "callback_data": f"railway_var_{i}", "style": "primary"}])
        if pages > 1:
            nav = []
            if page > 0:
                nav.append({"text": "⬅️ Prev",
                            "callback_data": f"railway_vars_p{page - 1}",
                            "style": "primary"})
            nav.append({"text": f"Page {page + 1}/{pages}", "callback_data": "noop",
                        "style": "primary"})
            if page < pages - 1:
                nav.append({"text": "➡️ Next",
                            "callback_data": f"railway_vars_p{page + 1}",
                            "style": "primary"})
            rows.append(nav)
        rows.append([
            {"text": "➕ Add Variable", "callback_data": "railway_var_add",
             "style": "success"},
            {"text": "🔁 Refresh", "callback_data": f"railway_vars_p{page}",
             "style": "primary"},
        ])
        deploy = self._var_deploy_row()
        if deploy:
            rows.append(deploy)
        rows.append([{"text": "🔙 Back", "callback_data": "railway_home",
                      "style": "danger"}])
        await self._show(chat_id, "\n".join(lines),
                         {"inline_keyboard": rows}, message_id)

    async def _send_var_detail(self, chat_id, user_id, message_id, name,
                               back: str = "vars", page: int = 0, note: str = ""):
        self._cancel_var_show(user_id)
        self._var_detail[user_id] = {"name": name, "back": back, "page": page}
        names, err_note = await self._var_names_with_source()
        is_set = self._var_is_set(name, set(names))
        auto = _var_is_auto(name)
        label = dict(_KNOWN_API_KEYS).get(name, "")
        title = f"🔑 <b>{html.escape(name)}</b>" if label else f"⚙️ <b>{html.escape(name)}</b>"
        lines = [title, "━━━━━━━━━━━━━━"]
        if label:
            lines.append(f"🏷 {html.escape(label)}")
        lines.append(f"📌 Status: {'✅ Set' if is_set else '❌ Not set'}")
        lines.append(f"🔐 Value: {_VAR_MASK} (tap 👁 Show Value to see it)")
        if auto:
            lines.append("🔒 Auto variable from Prime Hosters. It cannot be edited or deleted.")
        elif name in _VAR_PROTECTED_EDIT:
            lines.append("⚠️ Protected variable. A wrong value can stop the bot.")
            if name in _VAR_PROTECTED_DELETE:
                lines.append("🔒 Delete is blocked for this variable.")
        if err_note:
            lines.append(err_note)
        pending_line = self._var_pending_line()
        if pending_line:
            lines.append(pending_line)
        if note:
            lines = [note, ""] + lines
        rows: list[list[dict[str, Any]]] = []
        if is_set:
            rows.append([
                {"text": "👁 Show Value", "callback_data": "railway_var_show",
                 "style": "primary"},
                {"text": "🔄 Refresh", "callback_data": "railway_var_detail",
                 "style": "primary"},
            ])
        if not auto:
            edit_text = "✏️ Edit Value" if is_set else "🔑 Set Value"
            row = [{"text": edit_text, "callback_data": "railway_var_edit",
                    "style": "success"}]
            if is_set:
                if name in _VAR_PROTECTED_DELETE:
                    row.append({"text": "🔒 Delete Blocked",
                                "callback_data": "railway_var_del",
                                "style": "danger"})
                else:
                    row.append({"text": "🗑 Delete",
                                "callback_data": "railway_var_del",
                                "style": "danger"})
            rows.append(row)
        deploy = self._var_deploy_row()
        if deploy:
            rows.append(deploy)
        rows.append([{"text": "🔙 Back", "callback_data": "railway_var_back",
                      "style": "danger"}])
        await self._show(chat_id, "\n".join(lines),
                         {"inline_keyboard": rows}, message_id)

    async def _send_var_back(self, chat_id, user_id, message_id, back, page,
                             note=""):
        if back == "keys":
            await self._send_all_api_keys(chat_id, user_id, message_id, note=note)
        else:
            await self._send_variables_manager(chat_id, user_id, message_id,
                                               page=page, note=note)

    async def _prompt_var_name(self, chat_id, user_id, message_id, page=0,
                               note=""):
        self._cancel_var_show(user_id)
        self._user_state[user_id] = "awaiting_var_name"
        self._var_pending[user_id] = {
            "mode": "add_name", "back": "vars", "page": page,
            "message_id": message_id, "expires": time.monotonic() + 600.0}
        lines = ["➕ <b>Add Variable</b>", "━━━━━━━━━━━━━━",
                 "Type the variable name, for example <code>MY_API_KEY</code>.",
                 "Letters, numbers and _ only. It will be saved in CAPITAL letters."]
        if note:
            lines = [note, ""] + lines
        await self._show(
            chat_id, "\n".join(lines),
            {"inline_keyboard": [[{"text": "❌ Cancel",
                                   "callback_data": "railway_var_cancel",
                                   "style": "danger"}]]},
            message_id)

    async def _prompt_var_value(self, chat_id, user_id, message_id, name,
                                back="vars", page=0, mode="edit", note=""):
        self._cancel_var_show(user_id)
        self._user_state[user_id] = "awaiting_var_value"
        self._var_pending[user_id] = {
            "mode": mode, "name": name, "back": back, "page": page,
            "message_id": message_id, "expires": time.monotonic() + 600.0}
        lines = [f"✏️ <b>{html.escape(name)}</b>", "━━━━━━━━━━━━━━",
                 "Paste the new value here now.", "",
                 "🗑 Your value message will be deleted automatically.",
                 "The value is saved directly to Prime Hosters — "
                 "it is never stored in the bot."]
        if note:
            lines = [note, ""] + lines
        await self._show(
            chat_id, "\n".join(lines),
            {"inline_keyboard": [[{"text": "❌ Cancel",
                                   "callback_data": "railway_var_cancel",
                                   "style": "danger"}]]},
            message_id)

    async def _railway_write_variable(self, name: str,
                                      value: str | None) -> tuple[bool, str]:
        """value=None deletes the variable. Writes with skipDeploys so
        changes batch until Deploy Changes. The value never appears in
        the error text."""
        env = _railway_env()
        if not env["token"]:
            return False, ("Prime Hosters token is not set, so the change "
                           "cannot be saved from here. Set the token first "
                           "(see 👑 Prime Hosters).")
        if not (env["project_id"] and env["environment_id"] and env["service_id"]):
            return False, ("Prime Hosters project/service IDs are not "
                           "available, so the change cannot be saved from here.")
        base = {"projectId": env["project_id"],
                "environmentId": env["environment_id"],
                "serviceId": env["service_id"], "name": name}
        if value is None:
            query = ("mutation($input: VariableDeleteInput!) "
                     "{ variableDelete(input: $input) }")
            variables = {"input": base}
            field = "variableDelete"
        else:
            query = ("mutation($input: VariableUpsertInput!) "
                     "{ variableUpsert(input: $input) }")
            variables = {"input": {**base, "value": value, "skipDeploys": True}}
            field = "variableUpsert"
        data, err = await _railway_gql(self.client, query, variables)
        if err or not data or data.get(field) is not True:
            msg = str(err or "Prime Hosters API did not confirm the change.")
            if value:
                msg = msg.replace(value, "***")
            return False, msg[:200]
        return True, ""

    def _var_after_write(self, name: str, present: bool) -> int:
        self._var_presence_override[name] = present
        if self._var_names_cache is not None:
            if present:
                self._var_names_cache.add(name)
            else:
                self._var_names_cache.discard(name)
        if name == "AI_API_KEY":
            self._ai_key_status_override = present
        return self._var_mark_pending(name)

    async def _handle_var_input(self, chat_id, user_id, text, message_id):
        """Typed name/value for Variables Manager. Value pastes are
        intercepted before anything logs them and deleted at once."""
        self._cancel_var_show(user_id)
        pending = self._var_pending.pop(user_id, {})
        self._user_state.pop(user_id, None)
        panel_msg = pending.get("message_id")
        back = str(pending.get("back") or "vars")
        page = int(pending.get("page") or 0)
        mode = str(pending.get("mode") or "")
        expired = time.monotonic() > float(pending.get("expires") or 0)
        if mode in ("add_value", "edit") and message_id:
            try:
                await self.tg_call("deleteMessage",
                                   {"chat_id": chat_id,
                                    "message_id": int(message_id)})
            except Exception:
                pass
        if expired:
            await self._send_var_back(
                chat_id, user_id, panel_msg, back, page,
                note="⏰ <b>Time expired.</b> Nothing was changed. Please try again.")
            return
        if text.strip().lower() == "cancel":
            await self._send_var_back(
                chat_id, user_id, panel_msg, back, page,
                note="❌ Cancelled. Nothing was changed.")
            return
        if mode == "add_name":
            name = text.strip().upper()
            if not _VAR_NAME_RE.fullmatch(name):
                await self._prompt_var_name(
                    chat_id, user_id, panel_msg, page=page,
                    note=("❌ <b>Invalid name.</b> Use letters, numbers and _ "
                          "only, starting with a letter or _."))
                return
            if name == "PORT" or name.startswith("RAILWAY_"):
                await self._prompt_var_name(
                    chat_id, user_id, panel_msg, page=page,
                    note=("❌ <b>Reserved name.</b> PORT and RAILWAY_* variables "
                          "are auto-managed and cannot be added."))
                return
            names, _err = await self._var_names_with_source()
            if name in names:
                await self._prompt_var_name(
                    chat_id, user_id, panel_msg, page=page,
                    note=(f"❌ <b><code>{html.escape(name)}</code> already exists.</b> "
                          "Tap it in the list to edit it, or type a new name."))
                return
            await self._prompt_var_value(chat_id, user_id, panel_msg, name,
                                         back="vars", page=page, mode="add_value")
            return
        # Value paste (add_value / edit).
        name = str(pending.get("name") or "")
        value = text.strip()
        if not name or _var_is_auto(name):
            await self._send_var_back(chat_id, user_id, panel_msg, back, page,
                                      note="❌ Nothing was changed.")
            return
        if not value or len(value) > 8000:
            await self._prompt_var_value(
                chat_id, user_id, panel_msg, name, back=back, page=page,
                mode=mode,
                note="❌ <b>Invalid value.</b> Your message was deleted. Paste the value again.")
            return
        ok, err = await self._railway_write_variable(name, value)
        value = ""  # drop our copy as soon as it is written
        if not ok:
            await self._send_var_detail(
                chat_id, user_id, panel_msg, name, back=back, page=page,
                note=("❌ <b>Change could not be saved.</b>\n"
                      f"{html.escape(err)}\n"
                      "The old value (if any) is unchanged. Nothing was stored in the bot."))
            return
        pending_count = self._var_after_write(name, True)
        await self._send_var_detail(
            chat_id, user_id, panel_msg, name, back=back, page=page,
            note=(f"✅ <b><code>{html.escape(name)}</code> saved.</b> "
                  "Your value message was deleted.\n"
                  f"⚠️ Pending changes: {pending_count}. "
                  "Tap 🚀 Deploy Changes to apply."))

    async def _deploy_var_changes(self, chat_id, user_id, message_id) -> bool:
        pending = len(self._var_pending_names())
        if not pending:
            return False
        deployed, derr = await self._railway_redeploy_current()
        if not deployed:
            await self._send_railway_panel(
                chat_id, user_id, message_id=message_id,
                note=("⚠️ <b>Deploy did not start</b> "
                      f"({html.escape(derr[:120])}). Your {pending} change(s) "
                      "are saved — tap 🚀 Deploy Changes again."))
            return False
        self._var_clear_pending()
        await self._send_railway_panel(
            chat_id, user_id, message_id=message_id,
            note=("🚀 <b>Deploying your changes...</b>\n"
                  "You will get the ✅ Deploy Successful message here."))
        return True

    async def _handle_var_callback(self, cb_id, chat_id, user_id, data,
                                   message_id) -> bool:
        """All API Keys + Variables Manager callbacks (admin already checked
        by the railway_ branch). Returns True when handled."""
        detail = self._var_detail.get(user_id) or {}
        if data == "railway_keys_refresh":
            await self.answer_callback(cb_id, "🔄 Refreshing...")
            await self._send_all_api_keys(chat_id, user_id, message_id)
            return True
        if data == "railway_keys":
            await self.answer_callback(cb_id, "🔑 All API Keys")
            await self._send_all_api_keys(chat_id, user_id, message_id)
            return True
        if data == "railway_vars" or data.startswith("railway_vars_p"):
            page = 0
            if data.startswith("railway_vars_p"):
                tail = data[len("railway_vars_p"):]
                page = int(tail) if tail.isdigit() else 0
            await self.answer_callback(cb_id, "⚙️ Variables")
            await self._send_variables_manager(chat_id, user_id, message_id,
                                               page=page)
            return True
        if data.startswith("railway_key_"):
            tail = data[len("railway_key_"):]
            idx = int(tail) if tail.isdigit() else -1
            if not (0 <= idx < len(_KNOWN_API_KEYS)):
                await self.answer_callback(cb_id, "⚠️ Key not found.", show_alert=True)
                return True
            name = _KNOWN_API_KEYS[idx][0]
            await self.answer_callback(cb_id, name)
            await self._send_var_detail(chat_id, user_id, message_id, name,
                                        back="keys")
            return True
        if re.fullmatch(r"railway_var_\d+", data):
            idx = int(data.rsplit("_", 1)[1])
            view = self._var_view.get(user_id) or []
            if not (0 <= idx < len(view)):
                await self.answer_callback(cb_id, "⚠️ List changed. Refreshing...")
                await self._send_variables_manager(chat_id, user_id, message_id)
                return True
            name = view[idx]
            page = self._var_view_page.get(user_id, 0)
            await self.answer_callback(cb_id, name[:60])
            await self._send_var_detail(chat_id, user_id, message_id, name,
                                        back="vars", page=page)
            return True
        if data == "railway_var_add":
            await self.answer_callback(cb_id, "➕ Add Variable")
            await self._prompt_var_name(
                chat_id, user_id, message_id,
                page=self._var_view_page.get(user_id, 0))
            return True
        if data == "railway_var_cancel":
            pending = self._var_pending.pop(user_id, {})
            self._user_state.pop(user_id, None)
            await self.answer_callback(cb_id, "❌ Cancelled")
            await self._send_var_back(
                chat_id, user_id, message_id,
                str(pending.get("back") or detail.get("back") or "vars"),
                int(pending.get("page") or detail.get("page") or 0),
                note="❌ Cancelled. Nothing was changed.")
            return True
        if data == "railway_var_back":
            await self.answer_callback(cb_id, "🔙 Back")
            await self._send_var_back(
                chat_id, user_id, message_id,
                str(detail.get("back") or "vars"),
                int(detail.get("page") or 0))
            return True
        if data == "railway_var_detail":
            name = str(detail.get("name") or "")
            await self.answer_callback(cb_id)
            if name:
                await self._send_var_detail(
                    chat_id, user_id, message_id, name,
                    back=str(detail.get("back") or "vars"),
                    page=int(detail.get("page") or 0))
            else:
                await self._send_variables_manager(chat_id, user_id, message_id)
            return True
        if data == "railway_var_deploy":
            if not self._var_pending_names():
                await self.answer_callback(cb_id, "✅ No pending changes.",
                                           show_alert=True)
                return True
            await self.answer_callback(cb_id, "🚀 Deploying changes...")
            await self._deploy_var_changes(chat_id, user_id, message_id)
            return True
        # Everything below needs a selected variable.
        name = str(detail.get("name") or "")
        if data in ("railway_var_show", "railway_var_show_yes",
                    "railway_var_hide") and name:
            back0 = str(detail.get("back") or "vars")
            page0 = int(detail.get("page") or 0)
            if data == "railway_var_hide":
                await self.answer_callback(cb_id, "🙈 Hidden")
                await self._send_var_detail(
                    chat_id, user_id, message_id, name, back=back0, page=page0,
                    note="🙈 <b>Value hidden.</b>")
                return True
            if data == "railway_var_show" and name in _VAR_PROTECTED_EDIT:
                self._cancel_var_show(user_id)
                await self.answer_callback(cb_id, "⚠️ Protected variable")
                await self._show(
                    chat_id,
                    f"⚠️ <b>Protected variable: {html.escape(name)}</b>\n"
                    "━━━━━━━━━━━━━━\n"
                    "This value is a secret. It will show in this same "
                    "message for 30 seconds, then hide by itself.\n"
                    "Do not screenshot it.\n\nShow it?",
                    {"inline_keyboard": [
                        [{"text": "⚠️ Show anyway",
                          "callback_data": "railway_var_show_yes",
                          "style": "danger"},
                         {"text": "❌ No", "callback_data": "railway_var_detail",
                          "style": "primary"}],
                    ]},
                    message_id)
                return True
            await self.answer_callback(cb_id, "👁 Showing value")
            await self._send_var_show(chat_id, user_id, message_id, name,
                                      back=back0, page=page0)
            return True
        back = str(detail.get("back") or "vars")
        page = int(detail.get("page") or 0)
        if not name:
            await self.answer_callback(cb_id, "⚠️ Open a variable first.",
                                       show_alert=True)
            await self._send_variables_manager(chat_id, user_id, message_id)
            return True
        if data == "railway_var_edit":
            if _var_is_auto(name):
                await self.answer_callback(
                    cb_id, "🔒 Auto variable. It cannot be edited.", show_alert=True)
                return True
            if name in _VAR_PROTECTED_EDIT:
                self._cancel_var_show(user_id)
                await self.answer_callback(cb_id, "⚠️ Protected variable")
                await self._show(
                    chat_id,
                    f"⚠️ <b>Protected variable: {html.escape(name)}</b>\n"
                    "━━━━━━━━━━━━━━\n"
                    "If the new value is wrong, the bot may stop working "
                    "after deploy.\n\nAre you sure you want to edit it?",
                    {"inline_keyboard": [
                        [{"text": "⚠️ Yes, Edit Anyway",
                          "callback_data": "railway_var_edit_yes", "style": "danger"},
                         {"text": "❌ No", "callback_data": "railway_var_detail",
                          "style": "primary"}],
                    ]},
                    message_id)
                return True
            await self.answer_callback(cb_id, "✏️ Paste the new value")
            await self._prompt_var_value(chat_id, user_id, message_id, name,
                                         back=back, page=page, mode="edit")
            return True
        if data == "railway_var_edit_yes":
            if _var_is_auto(name):
                await self.answer_callback(
                    cb_id, "🔒 Auto variable. It cannot be edited.", show_alert=True)
                return True
            await self.answer_callback(cb_id, "✏️ Paste the new value")
            await self._prompt_var_value(chat_id, user_id, message_id, name,
                                         back=back, page=page, mode="edit")
            return True
        if data == "railway_var_del":
            if _var_is_auto(name):
                await self.answer_callback(
                    cb_id, "🔒 Auto variable. It cannot be deleted.", show_alert=True)
                await self._send_var_detail(
                    chat_id, user_id, message_id, name, back=back, page=page,
                    note="🔒 <b>Delete blocked.</b> Auto variables cannot be deleted.")
                return True
            if name in _VAR_PROTECTED_DELETE:
                await self.answer_callback(
                    cb_id, "🔒 Delete blocked for this variable.", show_alert=True)
                await self._send_var_detail(
                    chat_id, user_id, message_id, name, back=back, page=page,
                    note=("🔒 <b>Delete blocked.</b> The bot needs "
                          f"<code>{html.escape(name)}</code> to run, so it "
                          "cannot be deleted from here."))
                return True
            self._cancel_var_show(user_id)
            await self.answer_callback(cb_id, "⚠️ Delete this variable?")
            await self._show(
                chat_id,
                f"🗑 <b>Delete {html.escape(name)}?</b>\n━━━━━━━━━━━━━━\n"
                "The variable will be removed when you tap "
                "🚀 Deploy Changes.\n\nAre you sure?",
                {"inline_keyboard": [
                    [{"text": "✅ Yes, Delete",
                      "callback_data": "railway_var_del_yes", "style": "success"},
                     {"text": "❌ No", "callback_data": "railway_var_detail",
                      "style": "danger"}],
                ]},
                message_id)
            return True
        if data == "railway_var_del_yes":
            if _var_is_auto(name) or name in _VAR_PROTECTED_DELETE:
                await self.answer_callback(
                    cb_id, "🔒 Delete blocked for this variable.", show_alert=True)
                await self._send_var_detail(
                    chat_id, user_id, message_id, name, back=back, page=page,
                    note="🔒 <b>Delete blocked.</b> This variable cannot be deleted.")
                return True
            ok, err = await self._railway_write_variable(name, None)
            if not ok:
                await self.answer_callback(cb_id, "⚠️ Delete failed", show_alert=True)
                await self._send_var_detail(
                    chat_id, user_id, message_id, name, back=back, page=page,
                    note=("❌ <b>Variable could not be deleted.</b>\n"
                          f"{html.escape(err)}\nThe variable is unchanged."))
                return True
            pending_count = self._var_after_write(name, False)
            await self.answer_callback(cb_id, "✅ Deleted")
            await self._send_var_back(
                chat_id, user_id, message_id, back, page,
                note=(f"✅ <b><code>{html.escape(name)}</code> deleted.</b>\n"
                      f"⚠️ Pending changes: {pending_count}. "
                      "Tap 🚀 Deploy Changes to apply."))
            return True
        return False

    # ---- Bot Update via GitHub (Prime, 2026-12-21) ----
    def _bot_update_keyboard(self, confirm: bool = False) -> dict[str, Any]:
        if confirm:
            return {"inline_keyboard": [[
                {"text": "✅ Update Now", "callback_data": "botupdate_confirm", "style": "success"},
                {"text": "❌ Cancel", "callback_data": "botupdate_cancel", "style": "danger"},
            ]]}
        return {"inline_keyboard": [[
            {"text": "❌ Cancel", "callback_data": "botupdate_cancel", "style": "danger"},
            {"text": "⬅️ Back to Admin", "callback_data": "botupdate_back", "style": "primary"},
        ]]}

    async def _send_bot_update_home(self, chat_id, user_id, message_id=None):
        env = _bot_update_env()
        if not env["token"]:
            self._user_state.pop(user_id, None)
            text = (
                "📤 <b>Bot Update</b>\n━━━━━━━━━━━━━━\n"
                "⚠️ GitHub is not connected yet. One-time setup:\n\n"
                "1. GitHub → Settings → Developer settings → Personal access tokens → Fine-grained tokens → Generate new token\n"
                "2. Repository access: <b>Only select repositories</b> → choose <b>nmbt</b> only\n"
                "3. Permissions → Repository permissions → <b>Contents: Read and write</b>\n"
                "4. Generate token and copy it\n"
                "5. Railway → your bot service → Variables → add <code>GITHUB_TOKEN</code> = the token\n\n"
                "Never send the token in chat. After adding it, the bot redeploys and Bot Update will work."
            )
            await self._show(chat_id, text, self._bot_update_keyboard(), message_id)
            return
        self._user_state[user_id] = "awaiting_bot_update"
        text = (
            "📤 <b>Bot Update</b>\n━━━━━━━━━━━━━━\n"
            f"✅ GitHub connected: <code>{html.escape(env['repo'])}</code> ({html.escape(env['branch'])})\n\n"
            "Send the update <b>zip</b> file, or a single <b>.py</b> file, here.\n"
            "The bot will check it first. Nothing uploads until you tap <b>✅ Update Now</b>."
        )
        await self._show(chat_id, text, self._bot_update_keyboard(), message_id)

    async def _handle_bot_update_document(self, chat_id, user_id, document: dict[str, Any]):
        env = _bot_update_env()
        if not env["token"]:
            await self._send_bot_update_home(chat_id, user_id)
            return
        filename = str(document.get("file_name") or "")
        file_id = str(document.get("file_id") or "")
        try:
            file_size = int(document.get("file_size") or 0)
        except (TypeError, ValueError):
            file_size = 0
        cap = _BOT_UPDATE_MAX_ZIP_BYTES if filename.lower().endswith(".zip") else _BOT_UPDATE_MAX_FILE_BYTES
        if file_size > cap:
            await self.send_message(
                chat_id,
                f"❌ <b>File rejected.</b>\nMaximum size is {cap // (1024 * 1024)} MB. Send the update file again.",
                reply_markup=self._bot_update_keyboard())
            return
        if not file_id or not self.token:
            await self.send_message(chat_id, "❌ File could not be read. Please send it again.",
                                    reply_markup=self._bot_update_keyboard())
            return
        info = await self.tg_call("getFile", {"file_id": file_id})
        file_path = str((((info or {}).get("result") or {}).get("file_path")) or "")
        if not file_path:
            await self.send_message(chat_id, "❌ File could not be downloaded from Telegram. Please send it again.",
                                    reply_markup=self._bot_update_keyboard())
            return
        try:
            resp = await self.client.get(
                f"https://api.telegram.org/file/bot{self.token}/{file_path}", timeout=60.0)
            data = resp.content
            if resp.status_code != 200:
                raise ValueError("download failed")
        except Exception:
            await self.send_message(chat_id, "❌ File could not be downloaded from Telegram. Please send it again.",
                                    reply_markup=self._bot_update_keyboard())
            return
        if len(data) > cap:
            await self.send_message(chat_id, "❌ <b>File rejected.</b> File is too large.",
                                    reply_markup=self._bot_update_keyboard())
            return
        files, error = _bot_update_extract(filename, data)
        if error:
            await self.send_message(
                chat_id,
                f"❌ <b>File rejected.</b>\n{error}\n\nSend a correct update file, or tap Cancel.",
                reply_markup=self._bot_update_keyboard())
            return
        self._user_state.pop(user_id, None)
        self._bot_update_pending[user_id] = {
            "files": files,
            "expires": time.monotonic() + _BOT_UPDATE_PENDING_SECONDS,
            "committing": False,
        }
        lines = "\n".join(
            f"• <code>{html.escape(name)}</code> — {len(files[name]) / 1024:.1f} KB"
            for name in sorted(files))
        await self.send_message(
            chat_id,
            "📤 <b>Bot Update</b>\n━━━━━━━━━━━━━━\n"
            f"✅ <b>File OK</b> — {len(files)} file(s) ready:\n{lines}\n\n"
            f"Upload to GitHub <code>{html.escape(env['repo'])}</code> and deploy?",
            reply_markup=self._bot_update_keyboard(confirm=True))

    async def _bot_update_confirm(self, chat_id, user_id, message_id):
        pending = self._bot_update_pending.get(user_id)
        if not pending or time.monotonic() > float(pending.get("expires") or 0):
            self._bot_update_pending.pop(user_id, None)
            await self._show(chat_id,
                             "⏰ <b>Update expired.</b>\nPlease tap 📤 Bot Update and send the file again.",
                             self._bot_update_keyboard(), message_id)
            return False
        if pending.get("committing"):
            return False
        pending["committing"] = True
        files = pending["files"]
        env = _bot_update_env()
        await self._show(chat_id,
                         "📤 <b>Bot Update</b>\n━━━━━━━━━━━━━━\n⏳ Uploading to GitHub, please wait...",
                         {"inline_keyboard": []}, message_id)
        ok, result = await _github_commit_files(
            self.client, files, env["token"], env["repo"], env["branch"])
        if not ok:
            pending["committing"] = False
            pending["expires"] = time.monotonic() + _BOT_UPDATE_PENDING_SECONDS
            await self._show(chat_id,
                             f"❌ <b>Upload failed.</b>\n{result}\n\nTap ✅ Update Now to try again, or Cancel.",
                             self._bot_update_keyboard(confirm=True), message_id)
            return False
        self._bot_update_pending.pop(user_id, None)
        await self._show(
            chat_id,
            "📤 <b>Bot Update</b>\n━━━━━━━━━━━━━━\n"
            f"✅ Uploaded to GitHub (commit <code>{html.escape(result)}</code>)\n"
            "⏳ Deploying... you will get the ✅ Deploy Successful message here.",
            {"inline_keyboard": [[{"text": "⬅️ Back to Admin", "callback_data": "botupdate_back",
                                    "style": "primary"}]]},
            message_id)
        return True

    async def _send_railway_panel(self, chat_id, user_id, message_id=None, note=""):
        self._cancel_var_show(user_id)
        self._stop_railway_log(user_id)
        self._stop_railway_metrics(user_id)
        env = _railway_env()
        if not env["token"]:
            text = (
                "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 𝗛𝗼𝘀𝘁𝗶𝗻𝗴 👑\n"
                "━━━━━━━━━━━━━━\n"
                "⚠️ Prime Hosters token is not set yet.\n\n"
                "1. On the Railway website: Account Settings → Tokens → create a token\n"
                "   (or Project Settings → Tokens for this project)\n"
                "2. Prime Hosters service → Variables → add:\n"
                "   <code>RAILWAY_TOKEN</code> = your token\n"
                "3. Wait for the redeploy, then open this panel again.\n\n"
                "After that you will see credit left, hosting cost, live log,\n"
                "and you will get an alert every $0.50 spent, a daily report at\n"
                "11:00 PM, error alerts, and live RAM/CPU."
            )
            pending_line = self._var_pending_line()
            if pending_line:
                text = text + "\n\n" + pending_line
            if note:
                text = note + "\n\n" + text
            await self._show(chat_id, text,
                             self._railway_panel_keyboard(
                                 False, pending=len(self._var_pending_names())),
                             message_id)
            return
        cost_info, deployment, metrics = await asyncio.gather(
            self._railway_cost_info(), self._railway_deployment(),
            self._railway_metrics())
        lines = ["👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 𝗛𝗼𝘀𝘁𝗶𝗻𝗴 👑", "━━━━━━━━━━━━━━"]
        if cost_info["cost"] is not None:
            left = cost_info["left"]
            left_text = f"${left:.2f}" if cost_info["left_exact"] else f"~${left:.2f}"
            lines.append(f"💰 Credit left: {left_text}")
            lines.append(f"💸 Hosting cost: ${cost_info['cost']:.2f} used")
        else:
            lines.append("💰 Credit left: could not read ⚠️")
            if cost_info["error"]:
                lines.append(f"<i>{html.escape(str(cost_info['error'])[:160])}</i>")
                lines.append("<i>If this token is a project token, create an account token "
                             "(Account Settings → Tokens) and replace RAILWAY_TOKEN.</i>")
        lines.append(f"📦 Bot: {self._railway_status_line(deployment)}")
        lines.append(f"⏰ Uptime: {self._railway_uptime_text(deployment)}")
        lines.append(self._railway_metrics_line(metrics))
        lines.append("")
        lines.append("🔔 $0.50 alert + daily report 11:00 PM + error alert: ON.")
        # Pending variable changes: if a newer deployment is already
        # running, the changes were applied by that deploy — clear them.
        pending_names = self._var_pending_names()
        if pending_names:
            saved_dep = self.db.get_setting("var_pending_deployment", "")
            current_dep = str(deployment.get("id") or "")
            if saved_dep and current_dep and saved_dep != current_dep:
                self._var_clear_pending()
                pending_names = []
        if pending_names:
            lines.append("")
            lines.append(self._var_pending_line())
        text = "\n".join(lines)
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text,
                         self._railway_panel_keyboard(
                             True, pending=len(pending_names)),
                         message_id)

    def _railway_alert_text(self, cost: float, left: float | None, left_exact: bool,
                            deployment: dict[str, Any], low_level: int = 0) -> str:
        lines = [
            "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 👑",
            "━━━━━━━━━━━━━━",
            f"💸 Hosting cost: ${cost:.2f} used",
        ]
        if left is not None:
            left_text = f"${left:.2f}" if left_exact else f"~${left:.2f}"
            lines.append(f"💰 Credit left: {left_text}")
        lines.append(f"📦 Bot: {self._railway_status_line(deployment)}")
        if low_level >= 2:
            lines.append("")
            lines.append("🚨 <b>Credit almost finished!</b> Please add balance soon, "
                         "or the bot will stop.")
        elif low_level == 1:
            lines.append("")
            lines.append("⚠️ <b>Low credit!</b> Please add balance soon.")
        return "\n".join(lines)

    async def check_railway_cost_alert(self, info=None, deployment=None) -> None:
        """Every $0.50 of Prime Hosters hosting cost, alert admins once.
        First run sets a silent baseline (no spam for old steps)."""
        env = _railway_env()
        if not env["token"] or not self.admin_ids:
            return
        if info is None:
            info = await self._railway_cost_info()
        cost = info["cost"]
        if cost is None:
            logger.info("Prime Hosters cost check skipped: %s", info["error"])
            return
        left = info["left"]
        step = int(cost // RAILWAY_ALERT_STEP_USD)
        raw_step = self.db.get_setting("railway_alert_step", "")
        try:
            last_step = int(raw_step) if raw_step != "" else None
        except ValueError:
            last_step = None
        low_level = 0
        if left is not None:
            if left <= 0.50:
                low_level = 2
            elif left <= 1.00:
                low_level = 1
        try:
            last_low = int(self.db.get_setting("railway_low_alert", "0") or 0)
        except ValueError:
            last_low = 0
        if last_step is None:
            # Baseline: remember where we are, alert only on new crossings.
            # A low-credit warning still goes out once if already low.
            self.db.set_setting("railway_alert_step", str(step))
            if low_level > last_low:
                self.db.set_setting("railway_low_alert", str(low_level))
                deployment = deployment or await self._railway_deployment()
                await self._notify_admins(self._railway_alert_text(
                    cost, left, info["left_exact"], deployment, low_level))
            return
        if step < last_step:
            # New billing cycle: cost went down, reset silently.
            self.db.set_setting("railway_alert_step", str(step))
            if low_level == 0:
                self.db.set_setting("railway_low_alert", "0")
            return
        step_crossed = step > last_step
        low_crossed = low_level > last_low
        if low_level == 0 and last_low:
            self.db.set_setting("railway_low_alert", "0")
        if not step_crossed and not low_crossed:
            return
        self.db.set_setting("railway_alert_step", str(step))
        if low_crossed:
            self.db.set_setting("railway_low_alert", str(low_level))
        deployment = deployment or await self._railway_deployment()
        await self._notify_admins(self._railway_alert_text(
            cost, left, info["left_exact"], deployment, low_level if low_crossed else 0))


    # ---- Prime Hosters daily report + error alert + RAM/CPU (2026-12-21) ----
    def _dhaka_now(self) -> datetime.datetime:
        return datetime.datetime.now(BDT_TZ)

    def _today_otp_summary(self) -> dict[str, Any]:
        now_bdt = self._dhaka_now()
        day_start = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        try:
            return self.db.get_daily_summary_report(day_start, day_start + 86400)
        except Exception:
            return {"total_otps": 0, "user_total_bdt": 0.0, "profit_bdt": 0.0}

    def _railway_daily_report_text(self, cost_info, deployment) -> str:
        now_bdt = self._dhaka_now()
        rep = self._today_otp_summary()
        lines = [
            "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 𝗗𝗮𝗶𝗹𝘆 𝗥𝗲𝗽𝗼𝗿𝘁 👑",
            "━━━━━━━━━━━━━━",
            f"📅 Date: {now_bdt.strftime('%d %b %Y')} · {now_bdt.strftime('%I:%M %p')} (Dhaka)",
        ]
        if cost_info.get("cost") is not None:
            left = cost_info.get("left")
            left_text = (f"${left:.2f}" if cost_info.get("left_exact") else f"~${left:.2f}") if left is not None else "unknown"
            lines.append(f"💸 Hosting cost: ${cost_info['cost']:.2f} used")
            lines.append(f"💰 Credit left: {left_text}")
        else:
            lines.append("💸 Hosting cost: could not read ⚠️")
            if cost_info.get("error"):
                lines.append(f"<i>{html.escape(str(cost_info['error'])[:160])}</i>")
        lines.append(f"📦 Bot: {self._railway_status_line(deployment)}")
        lines.append(f"⏰ Uptime: {self._railway_uptime_text(deployment)}")
        lines.append("━━━━━━━━━━━━━━")
        lines.append(f"📱 Today OTP: {int(rep.get('total_otps') or 0)}")
        lines.append(f"👤 User paid today: {float(rep.get('user_total_bdt') or 0):.2f} ৳")
        lines.append(f"💵 Profit today: {float(rep.get('profit_bdt') or 0):.2f} ৳")
        return "\n".join(lines)

    async def _send_railway_daily_report(self, chat_id, user_id, message_id=None):
        self._stop_railway_log(user_id)
        self._stop_railway_metrics(user_id)
        cost_info, deployment = await asyncio.gather(
            self._railway_cost_info(), self._railway_deployment())
        await self._show(
            chat_id, self._railway_daily_report_text(cost_info, deployment),
            {"inline_keyboard": [[
                {"text": "🔁 Refresh", "callback_data": "railway_daily", "style": "primary"},
                {"text": "🔙 Back", "callback_data": "railway_home", "style": "danger"},
            ]]}, message_id)

    async def check_railway_daily_report(self, cost_info=None, deployment=None, now_bdt=None) -> bool:
        """11:00 PM Dhaka daily report, once per day. Returns True if sent."""
        env = _railway_env()
        if not env["token"] or not self.admin_ids:
            return False
        now_bdt = now_bdt or self._dhaka_now()
        if now_bdt.hour < RAILWAY_DAILY_REPORT_HOUR_BDT:
            return False
        today = str(now_bdt.date())
        if self.db.get_setting("primehosters_daily_report_date", "") == today:
            return False
        if cost_info is None:
            cost_info = await self._railway_cost_info()
        if deployment is None:
            deployment = await self._railway_deployment()
        await self._notify_admins(self._railway_daily_report_text(cost_info, deployment))
        self.db.set_setting("primehosters_daily_report_date", today)
        return True

    async def check_railway_error_alert(self, cost_info=None, deployment=None) -> None:
        """Alert once per incident (bad deployment status, or API unreachable
        on repeated checks); ✅ recovery message when it is running again."""
        env = _railway_env()
        if not env["token"] or not self.admin_ids:
            return
        if deployment is None:
            deployment = await self._railway_deployment()
        status = str(deployment.get("status") or "").upper()
        state = self.db.get_setting("primehosters_error_state", "")
        now_text = self._dhaka_now().strftime("%d %b %Y, %I:%M %p") + " (Dhaka)"
        if status in _RAILWAY_BAD_STATUSES:
            self.db.set_setting("primehosters_api_fail_count", "0")
            if state != status:
                self.db.set_setting("primehosters_error_state", status)
                await self._notify_admins(
                    "⚠️ <b>Prime Hosters Error Alert</b>\n━━━━━━━━━━━━━━\n"
                    f"📦 Bot status: {status.title()} ❌\n"
                    f"🕐 Time: {now_text}\n\n"
                    "Please open 👑 Prime Hosters in Admin Panel and check Live Log.")
            return
        if status == "SUCCESS":
            self.db.set_setting("primehosters_api_fail_count", "0")
            if state:
                self.db.set_setting("primehosters_error_state", "")
                await self._notify_admins(
                    "✅ <b>Prime Hosters is back to running!</b>\n━━━━━━━━━━━━━━\n"
                    f"📦 Bot: Running ✅\n🕐 Time: {now_text}")
            return
        # No status: API unreachable / unreadable. Alert only when repeated.
        err = str(deployment.get("error") or "")
        if cost_info is not None and cost_info.get("cost") is not None:
            self.db.set_setting("primehosters_api_fail_count", "0")
            return
        if not err or "not set" in err or "IDs are not available" in err:
            return
        try:
            fails = int(self.db.get_setting("primehosters_api_fail_count", "0") or 0) + 1
        except ValueError:
            fails = 1
        self.db.set_setting("primehosters_api_fail_count", str(fails))
        if fails >= 2 and state != "API_UNREACHABLE":
            self.db.set_setting("primehosters_error_state", "API_UNREACHABLE")
            await self._notify_admins(
                "⚠️ <b>Prime Hosters Error Alert</b>\n━━━━━━━━━━━━━━\n"
                "📦 Bot status: API unreachable ❌\n"
                f"🕐 Time: {now_text}\n"
                f"<i>{html.escape(err[:160])}</i>")

    async def check_railway_deploy_watch(self, deployment=None, now_bdt=None) -> None:
        """Deploy confirm (Prime, 2026-12-21): when a GitHub upload starts a
        new deployment, tell admins "New file uploaded"; when it succeeds,
        send the exact Deploy Successful card. Once per deployment id,
        dedupe state in settings (Supabase-synced). First sight of the
        already-running deployment is a silent baseline."""
        env = _railway_env()
        if not env["token"] or not self.admin_ids:
            return
        if deployment is None:
            deployment = await self._railway_deployment()
        dep_id = str(deployment.get("id") or "")
        status = str(deployment.get("status") or "").upper()
        if not dep_id or not status:
            return  # API error / unreadable: silent, no spam, no crash
        pending = {"BUILDING", "DEPLOYING", "INITIALIZING", "QUEUED", "WAITING"}
        try:
            state = json.loads(self.db.get_setting("primehosters_deploy_watch", "") or "{}")
            if not isinstance(state, dict):
                state = {}
        except (ValueError, TypeError):
            state = {}
        state_id = str(state.get("id") or "")
        stage = str(state.get("stage") or "")
        now_bdt = now_bdt or self._dhaka_now()
        time_text = now_bdt.strftime("%I:%M %p").lstrip("0") + " (Bangladesh)"

        def save(new_stage: str) -> None:
            self.db.set_setting(
                "primehosters_deploy_watch",
                json.dumps({"id": dep_id, "stage": new_stage}))

        if not state_id:
            if status == "SUCCESS":
                save("baseline")  # already running when first seen: silent
                return
            if status in _RAILWAY_BAD_STATUSES:
                save("failed")  # old failure: error alert owns it, stay silent
                return
            # else fall through: a deploy is in progress, announce it
        elif dep_id == state_id:
            if stage in ("success", "failed", "baseline"):
                return
            if status in pending:
                return  # upload already announced for this deployment
            # stage == "upload": fall through to success/failure below

        if status in pending:
            save("upload")
            await self._notify_admins(
                "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 👑\n"
                "━━━━━━━━━━━━━━\n"
                "📤 New file uploaded\n"
                "⏳ Deploying... please wait\n"
                f"🕐 Time: {time_text}")
            return
        if status == "SUCCESS":
            save("success")
            # Deploy success card replaces the error-alert recovery message.
            self.db.set_setting("primehosters_error_state", "")
            await self._notify_admins(
                "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 👑\n"
                "━━━━━━━━━━━━━━\n"
                "✅ Deploy Successful\n"
                "📦 Bot: Running\n"
                f"🕐 Time: {time_text}")
            return
        if status in _RAILWAY_BAD_STATUSES:
            save("failed")
            # Mark error state so the 10-min error alert does not repeat it.
            self.db.set_setting("primehosters_error_state", status)
            await self._notify_admins(
                "👑 𝗣𝗿𝗶𝗺𝗲 𝗛𝗼𝘀𝘁𝗲𝗿𝘀 👑\n"
                "━━━━━━━━━━━━━━\n"
                "❌ Deploy Failed\n"
                "📦 Bot: Old version running\n"
                f"🕐 Time: {time_text}")
            return

    async def check_railway_hosting(self) -> None:
        """One background pass: $0.50 alert + error alert + daily report,
        sharing a single cost/deployment fetch."""
        env = _railway_env()
        if not env["token"] or not self.admin_ids:
            return
        cost_info, deployment = await asyncio.gather(
            self._railway_cost_info(), self._railway_deployment())
        await self.check_railway_deploy_watch(deployment)
        await self.check_railway_cost_alert(cost_info, deployment)
        await self.check_railway_error_alert(cost_info, deployment)
        await self.check_railway_daily_report(cost_info, deployment)

    async def _railway_metrics(self) -> dict[str, Any]:
        """Current RAM (GB) + CPU (vCPU). Defensive: values may be None."""
        env = _railway_env()
        out: dict[str, Any] = {"cpu": None, "ram_gb": None, "error": ""}
        if not env["token"]:
            out["error"] = "RAILWAY_TOKEN is not set."
            return out
        end = datetime.datetime.now(datetime.timezone.utc)
        start = end - datetime.timedelta(minutes=10)
        iso = lambda d: d.strftime("%Y-%m-%dT%H:%M:%SZ")
        base_vars = {"start": iso(start), "end": iso(end)}
        queries = []
        if env["project_id"] and env["environment_id"] and env["service_id"]:
            queries.append((
                "query($pid: String!, $eid: String!, $sid: String!, $start: DateTime!, $end: DateTime!) "
                "{ metrics(projectId: $pid, environmentId: $eid, serviceId: $sid, "
                "measurements: [CPU_USAGE, MEMORY_USAGE_GB], startDate: $start, endDate: $end) "
                "{ measurement values { ts value } } }",
                {**base_vars, "pid": env["project_id"], "eid": env["environment_id"],
                 "sid": env["service_id"]}))
        if env["service_id"]:
            queries.append((
                "query($sid: String!, $start: DateTime!, $end: DateTime!) "
                "{ metrics(serviceId: $sid, measurements: [CPU_USAGE, MEMORY_USAGE_GB], "
                "startDate: $start, endDate: $end) { measurement values { ts value } } }",
                {**base_vars, "sid": env["service_id"]}))
        queries.append((
            "query($start: DateTime!, $end: DateTime!) "
            "{ metrics(measurements: [CPU_USAGE, MEMORY_USAGE_GB], startDate: $start, endDate: $end) "
            "{ measurement values { ts value } } }", dict(base_vars)))
        last_err = ""
        for query, variables in queries:
            data, err = await _railway_gql(self.client, query, variables)
            rows = (data or {}).get("metrics")
            if isinstance(rows, list) and rows:
                for row in rows:
                    if not isinstance(row, dict):
                        continue
                    values = [v for v in (row.get("values") or []) if isinstance(v, dict)]
                    if not values:
                        continue
                    try:
                        value = float(values[-1].get("value"))
                    except (TypeError, ValueError):
                        continue
                    name = str(row.get("measurement") or "")
                    if name == "CPU_USAGE":
                        out["cpu"] = value
                    elif name == "MEMORY_USAGE_GB":
                        out["ram_gb"] = value
                if out["cpu"] is not None or out["ram_gb"] is not None:
                    return out
            if err:
                last_err = err
        out["error"] = last_err or "RAM/CPU could not be read with this token."
        return out

    def _railway_metrics_line(self, metrics: dict[str, Any]) -> str:
        ram, cpu = metrics.get("ram_gb"), metrics.get("cpu")
        if ram is None and cpu is None:
            return "📈 RAM/CPU: not available"
        ram_text = f"{ram:.2f} GB" if ram is not None else "—"
        cpu_text = f"{cpu:.2f} vCPU" if cpu is not None else "—"
        return f"📈 RAM: {ram_text} · CPU: {cpu_text}"

    def _railway_metrics_keyboard(self, live: bool) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        if live:
            rows.append([{"text": "⏹ Stop Live RAM/CPU", "callback_data": "railway_metrics_stop", "style": "danger"}])
        else:
            rows.append([{"text": "📈 Live RAM/CPU Again", "callback_data": "railway_metrics", "style": "primary"}])
        rows.append([{"text": "🔙 Back", "callback_data": "railway_home", "style": "danger"}])
        return {"inline_keyboard": rows}

    def _railway_metrics_screen(self, metrics, live: bool, note: str = "") -> str:
        head = "📈 <b>Prime Hosters RAM/CPU</b>" + (" 🔴 LIVE" if live else "")
        ram, cpu = metrics.get("ram_gb"), metrics.get("cpu")
        if ram is None and cpu is None:
            body = "📈 RAM/CPU: not available"
            if metrics.get("error"):
                body += f"\n<i>{html.escape(str(metrics['error'])[:160])}</i>"
        else:
            body = (f"🧠 RAM: {ram:.2f} GB" if ram is not None else "🧠 RAM: —")
            body += "\n" + (f"⚙️ CPU: {cpu:.2f} vCPU" if cpu is not None else "⚙️ CPU: —")
        text = f"{head}\n━━━━━━━━━━━━━━\n{body}"
        if live:
            text += "\n<i>Auto-refresh every 15 seconds. Tap Stop to end.</i>"
        if note:
            text += f"\n{note}"
        return text

    def _stop_railway_metrics(self, user_id: int) -> None:
        task = self._railway_metrics_tasks.pop(user_id, None)
        if task is not None and not task.done() and task is not asyncio.current_task():
            task.cancel()

    async def _railway_metrics_loop(self, chat_id, user_id, message_id, first_text: str) -> None:
        last_text = first_text
        deadline = time.monotonic() + RAILWAY_LOG_SESSION_SECONDS
        try:
            while time.monotonic() < deadline:
                await asyncio.sleep(RAILWAY_METRICS_REFRESH_SECONDS)
                metrics = await self._railway_metrics()
                text = self._railway_metrics_screen(metrics, live=True)
                if text == last_text:
                    continue
                last_text = text
                await self._show(chat_id, text, self._railway_metrics_keyboard(live=True), message_id)
            metrics = await self._railway_metrics()
            await self._show(
                chat_id,
                self._railway_metrics_screen(
                    metrics, live=False,
                    note="<i>Live RAM/CPU stopped after 10 minutes. Tap Live RAM/CPU Again to continue.</i>"),
                self._railway_metrics_keyboard(live=False), message_id)
        except asyncio.CancelledError:
            pass
        finally:
            if self._railway_metrics_tasks.get(user_id) is asyncio.current_task():
                self._railway_metrics_tasks.pop(user_id, None)

    async def _send_railway_metrics(self, chat_id, user_id, message_id=None):
        self._stop_railway_log(user_id)
        self._stop_railway_metrics(user_id)
        metrics = await self._railway_metrics()
        text = self._railway_metrics_screen(metrics, live=True)
        await self._show(chat_id, text, self._railway_metrics_keyboard(live=True), message_id)
        if message_id:
            self._railway_metrics_tasks[user_id] = asyncio.create_task(
                self._railway_metrics_loop(chat_id, user_id, message_id, text))

    async def _railway_log_text(self) -> tuple[str, str]:
        """(log body, error). Last lines of the latest deployment."""
        deployment = await self._railway_deployment()
        dep_id = str(deployment.get("id") or "")
        if not dep_id:
            return "", str(deployment.get("error") or "Deployment not found.")
        data, err = await _railway_gql(
            self.client,
            "query($id: String!, $limit: Int!) { deploymentLogs(deploymentId: $id, limit: $limit) "
            "{ timestamp message } }",
            {"id": dep_id, "limit": RAILWAY_LOG_LINES},
        )
        rows = (data or {}).get("deploymentLogs")
        if not isinstance(rows, list):
            return "", err or "Log could not be read."
        lines = []
        for row in rows[-RAILWAY_LOG_LINES:]:
            if not isinstance(row, dict):
                continue
            stamp = str(row.get("timestamp") or "")[11:19]
            message = str(row.get("message") or "").rstrip()
            if message:
                lines.append(f"{stamp} {message}" if stamp else message)
        body = "\n".join(lines)[-3000:]
        return body or "(no log lines yet)", ""

    def _railway_log_keyboard(self, live: bool) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        if live:
            rows.append([{"text": "⏹ Stop Live Log", "callback_data": "railway_log_stop", "style": "danger"}])
        else:
            rows.append([{"text": "📜 Live Log Again", "callback_data": "railway_log", "style": "primary"}])
        rows.append([{"text": "🔙 Back", "callback_data": "railway_home", "style": "danger"}])
        return {"inline_keyboard": rows}

    def _railway_log_screen(self, body: str, live: bool, note: str = "") -> str:
        head = "📜 <b>Prime Hosters Live Log</b>" + (" 🔴 LIVE" if live else "")
        text = f"{head}\n━━━━━━━━━━━━━━\n<pre>{html.escape(body)}</pre>"
        if live:
            text += "\n<i>Auto-refresh every 5 seconds. Tap Stop to end.</i>"
        if note:
            text += f"\n{note}"
        return text

    def _stop_railway_log(self, user_id: int) -> None:
        task = self._railway_log_tasks.pop(user_id, None)
        if task is not None and not task.done() and task is not asyncio.current_task():
            task.cancel()

    async def _railway_log_loop(self, chat_id, user_id, message_id, first_body: str) -> None:
        """Edit the same message every ~5s while the log changes.
        Stops by itself after RAILWAY_LOG_SESSION_SECONDS."""
        last_body = first_body
        deadline = time.monotonic() + RAILWAY_LOG_SESSION_SECONDS
        try:
            while time.monotonic() < deadline:
                await asyncio.sleep(RAILWAY_LOG_REFRESH_SECONDS)
                body, err = await self._railway_log_text()
                if err or not body or body == last_body:
                    continue  # unchanged: no edit, no rate-limit risk
                last_body = body
                await self._show(chat_id, self._railway_log_screen(body, live=True),
                                 self._railway_log_keyboard(live=True), message_id)
            await self._show(
                chat_id,
                self._railway_log_screen(
                    last_body, live=False,
                    note="<i>Live log stopped after 10 minutes. Tap Live Log Again to continue.</i>"),
                self._railway_log_keyboard(live=False), message_id)
        except asyncio.CancelledError:
            pass
        finally:
            if self._railway_log_tasks.get(user_id) is asyncio.current_task():
                self._railway_log_tasks.pop(user_id, None)

    async def _send_railway_log(self, chat_id, user_id, message_id=None):
        self._stop_railway_log(user_id)
        body, err = await self._railway_log_text()
        if err:
            await self._show(
                chat_id,
                "📜 <b>Prime Hosters Live Log</b>\n━━━━━━━━━━━━━━\n"
                f"⚠️ {html.escape(err[:200])}",
                self._railway_log_keyboard(live=False), message_id)
            return
        await self._show(chat_id, self._railway_log_screen(body, live=True),
                         self._railway_log_keyboard(live=True), message_id)
        if message_id:
            self._railway_log_tasks[user_id] = asyncio.create_task(
                self._railway_log_loop(chat_id, user_id, message_id, body))

    async def _send_hide_services(self, chat_id, user_id, message_id=None, note=""):
        self._user_state[user_id] = "admin_hide_pick_service"
        services = self._all_services()
        self._hide[user_id] = {"services": services}
        enabled = self.db.get_enabled_services()
        hidden = self.db.get_hidden_services()
        kb, row = [], []
        for i, svc in enumerate(services):
            on = svc in enabled and svc not in hidden
            row.append({"text": f"{'✅' if on else '🚫'} {svc}",
                        "callback_data": f"hide_svc:{i}",
                        "style": "success" if on else "danger"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "⬅️ Back to Admin", "callback_data": "hide_back", "style": "danger"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        text = ("👁 <b>Hide / Show — Select Service</b>\n"
                "Everything is hidden by default. Users see only what you turn ON.\n"
                "✅ = ON | 🚫 = OFF (hidden)\nTap a service, then tap a panel:")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    def _hide_country_items(self, service_name):
        """Admin-only items grouped panel by panel (Prime 2026-12-24).

        Codes are unchanged, so every saved ON/OFF keeps its meaning;
        the same country on two panels toggles independently.
        """
        countries = get_countries_for_service(
            service_name, dynamic_rows=self.db.get_dynamic_ranges(),
            include_mk=True, include_miahsms=True, include_stex=True, include_voltx=True)
        items = []
        for c in countries:
            panel = self._panel_of(c.range_code)
            bare = re.sub(r"^(MS|SX|VX|S2|IV):", "", c.range_code)
            items.append({"label": f"{c.label} • {bare}", "code": c.range_code,
                          "custom_id": None, "panel": panel,
                          "panel_name": self._panel_name(panel)})
        if self.ivas.is_configured:
            # Prime 2026-12-25: user eki country-r sob stock ek
            # button e dekhbe, kintu admin er kache prottek range
            # alada button (SENEGAL 954 / 955) stock shoho, prottekta
            # alada ON/OFF. Ekta OFF korle onnota diye assign hobe.
            self._ivas_admin_ranges_migrate()
            for r in self.db.list_all_ranges_stock():
                if int(r.get("avail") or 0) <= 0:
                    continue  # returned/zero-stock range auto-remove
                rname = str(r["range_name"])
                country = self._ivas_country_name(rname)
                flag, _ = format_country_with_flag(country, rname)
                stock = int(r.get("avail") or 0)
                items.append({
                    "label": f"{flag} {country} ✿ • {rname} • Stock {stock}",
                    "code": f"IV:{rname}", "codes": [f"IV:{rname}"],
                    "custom_id": None, "panel": "ivas",
                    "panel_name": "IVAS", "stock": stock,
                    "country": country, "range_name": rname})
        _ivas_live = self._ivas_live_range_names()
        for r in self.db.list_custom_ranges(service_name):
            on = bool(int(r.get("enabled") or 0))
            panel = self._panel_of(provider=str(r.get("provider") or "auto"))
            if panel == "ivas" and not self._ivas_custom_range_live(r, _ivas_live):
                continue  # purono/zero-stock IVAS custom range hide, ON kept
            _clabel = self._custom_label(r)
            if panel == "ivas":
                _clabel = f"{_clabel} ✿"
            items.append({
                "label": (f"{_clabel} • {r['range_code']} • "
                          f"{'✅ ON' if on else '🚫 OFF'}"),
                "code": str(r["range_code"]), "custom_id": int(r["id"]),
                "on": on, "panel": panel,
                "panel_name": self._panel_name(panel)})
        order = {name: i for i, (name, _label) in enumerate(self._PANELS)}
        items.sort(key=lambda it: order.get(it["panel"], 99))
        return items

    async def _send_hide_countries(self, chat_id, user_id, service_name, page=0,
                                   message_id=None, note="", panel=None, _auto=False):
        """Hide/Show: service -> panel -> country/range (Prime 2026-12-24).

        panel=None shows the panel picker; a panel key shows only that
        panel's countries, each toggling independently. Saved ON/OFF
        codes are unchanged.
        """
        self._admin_hide_service[user_id] = service_name
        self._user_state[user_id] = "admin_hide_toggle_country"
        if panel == "ivas":
            _syncing = False if _auto else await self._maybe_sync_ivas_for_listing(priority=True)
            if _syncing and not _auto:
                note = ((note + "\n") if note else "") + \
                    "🔄 <b>Syncing IVAS stock…</b> page auto-update hobe."
                async def _rerender_hide(_result):
                    # User onno page e chole gele purono page firiye anbo na
                    if (self._hide.get(user_id) or {}).get("panel") == "ivas":
                        await self._send_hide_countries(
                            chat_id, user_id, service_name, page=page,
                            message_id=message_id, panel="ivas", _auto=True)
                self._ivas_sync_background(priority=True, on_done=_rerender_hide)
        items = self._hide_country_items(service_name)
        enabled = self.db.get_enabled_ranges(service_name)
        hidden = self.db.get_hidden_ranges()
        svc_on = self._service_visible(service_name)

        def item_on(it):
            if it.get("custom_id"):
                return bool(it.get("on"))
            return self._range_visible(it["code"], service_name)

        if panel not in dict(self._PANELS):
            self._hide[user_id] = {
                "services": (self._hide.get(user_id) or {}).get("services") or [],
                "items": items, "page": 0, "panel": None}
            # ONLY panel buttons here (Prime 2026-12-24): no country,
            # add/delete or all-country buttons mixed on this page.
            # Service ON/OFF is one clear separate button at the top.
            kb = [[{"text": (f"{'🚫 Turn OFF' if svc_on else '✅ Turn ON'} "
                             f"Service — {service_name}"),
                    "callback_data": "hide_service_toggle",
                    "style": "danger" if svc_on else "success"}]]
            row = []
            for key, label in self._PANELS:
                panel_items = [it for it in items if it["panel"] == key]
                if key == "auto" and not panel_items:
                    continue
                on_n = sum(1 for it in panel_items if item_on(it))
                row.append({"text": f"🔌 {label} ({on_n}/{len(panel_items)} ON)",
                            "callback_data": f"hide_panel:{key}",
                            "style": "success" if on_n else "primary"})
                if len(row) == 2:
                    kb.append(row); row = []
            if row:
                kb.append(row)
            kb.append([{"text": "⬅️ Back to Services", "callback_data": "hide_services",
                        "style": "primary"},
                       {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                        "style": "danger"}])
            text = (f"👁 <b>{html.escape(service_name)} — Select Panel</b>\n\n"
                    f"Service: <b>{'ON ✅' if svc_on else 'OFF 🚫 (hidden)'}</b>\n"
                    "Tap a panel — only that panel's countries will show.")
            if note:
                text = note + "\n\n" + text
            await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)
            return

        panel_items = [(i, it) for i, it in enumerate(items) if it["panel"] == panel]
        per = 15
        pages = max(1, (len(panel_items) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        self._hide[user_id] = {
            "services": (self._hide.get(user_id) or {}).get("services") or [],
            "items": items, "page": page, "panel": panel}
        kb = []
        if panel_items:
            # Panel-only bulk switch, clearly labelled with the panel name.
            kb.append([
                {"text": f"✅ ON All — {self._panel_name(panel)}",
                 "callback_data": "hide_all:on", "style": "success"},
                {"text": f"🚫 OFF All — {self._panel_name(panel)}",
                 "callback_data": "hide_all:off", "style": "danger"}])
        for i, item in panel_items[page * per:(page + 1) * per]:
            label, code = item["label"], item["code"]
            if item.get("custom_id"):
                kb.append([{"text": label[:64],
                            "callback_data": f"addrange_detail:hide:{item['custom_id']}",
                            "style": "success" if item.get("on") else "danger"}])
                continue
            on = item_on(item)
            kb.append([{"text": f"{'✅' if on else '🚫'} {label}"[:64],
                        "callback_data": f"hide_cty:{i}",
                        "style": "success" if on else "danger"}])
        if not panel_items:
            kb.append([{"text": "No country in this panel yet",
                        "callback_data": "noop", "style": "primary"}])
        if panel == "ivas":
            kb.append([{"text": "🔄 Resync IVAS Stock",
                        "callback_data": "hide_ivas_resync",
                        "style": "primary"}])
        if panel == "auto":
            off_n = sum(1 for r in self.db.list_custom_ranges(service_name)
                        if not int(r.get("enabled") or 0))
            kb.append([{"text": "➕ Add Country/Range", "callback_data": "hide_add",
                        "style": "success"},
                       {"text": f"🗑 Delete OFF Ranges ({off_n})",
                        "callback_data": "addrange_deloff:hide", "style": "danger"}])
        if pages > 1:
            kb.append([
                {"text": "⬅️ Prev", "callback_data": "hide_page:-1", "style": "primary"},
                {"text": f"📄 {page + 1}/{pages}", "callback_data": "noop", "style": "primary"},
                {"text": "➡️ Next", "callback_data": "hide_page:1", "style": "primary"},
            ])
        kb.append([{"text": "⬅️ Back to Panels", "callback_data": "hide_panels",
                    "style": "primary"},
                   {"text": "⬅️ Back to Services", "callback_data": "hide_services",
                    "style": "primary"}])
        kb.append([{"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        text = (f"👁 <b>{html.escape(service_name)} — "
                f"{html.escape(self._panel_name(panel))}</b>\n\n"
                "Only this panel's countries are below.\n"
                "✅ = ON, users can see it | 🚫 = OFF, hidden\n"
                "Tap a country/range to turn it ON/OFF here:")
        if panel == "ivas":
            # Admin diagnostic: Get Number e IVAS country na ashle karon
            # ekhanei dekhabe (user kichui dekhbe na).
            _stock_total = sum(int(it.get("stock") or 0) for _i, it in panel_items)
            _on_n = sum(1 for _i, it in panel_items if item_on(it))
            _num = ("ON ✅" if self._is_ivas_enabled() else
                    ("OFF 🚫" if self.ivas.is_configured else "No API key ⚠️"))
            _reasons = []
            if not svc_on:
                _reasons.append("Service OFF — upore panel page theke Service ON koro")
            if not self.ivas.is_configured:
                _reasons.append("IVAS API key nai — All API Keys e IVAS_API_KEY bosao")
            elif not self._is_ivas_enabled():
                _reasons.append("IVAS Number OFF — API Control → IVAS → Number ON koro")
            if panel_items and _stock_total <= 0:
                _reasons.append("Stock available 0 — used/blocked/assigned baad e kichu nai, IVAS e notun number nao / Clear Cache & Resync dao")
            if panel_items and _on_n == 0:
                _reasons.append("Kono IVAS range ON nai — niche range tap kore ON koro")
            if not panel_items:
                _reasons.append("IVAS stock sync hoy ni — API Control → IVAS → Clear Cache & Resync dao")
            _si = getattr(self, "_ivas_last_sync_info", {}) or {}
            _prog = getattr(self, "_ivas_sync_progress", {}) or {}
            _task = getattr(self, "_ivas_sync_task_obj", None)
            if _task is not None and not _task.done():
                _sync_line = (f"⏳ Sync cholche… page {_prog.get('page', 0)}, "
                              f"paoa {_prog.get('fetched', 0)}"
                              + (f" · {_prog.get('error')}" if _prog.get("error") else ""))
            elif _si.get("error"):
                _sync_line = (f"⚠️ Last sync failed: {_si.get('error')} "
                              f"(fetched {_si.get('fetched', 0)}, "
                              f"notun {_si.get('added', 0)}) — "
                              "🔄 Resync chap dao, auto-retry o hobe")
            elif _si:
                _sync_line = (f"🔄 Last sync: IVAS theke {_si.get('fetched', 0)} "
                              f"· notun {_si.get('added', 0)} · "
                              f"removed {_si.get('removed', 0)}")
            else:
                _sync_line = "🔄 Sync ekhono hoy ni — 🔄 Resync chap dao"
            _diag = (f"\n\n🔍 <b>IVAS Show Check (Admin Only)</b>\n"
                     f"{html.escape(_sync_line)}\n"
                     f"Service: <b>{'ON ✅' if svc_on else 'OFF 🚫'}</b> · "
                     f"IVAS Number: <b>{_num}</b>\n"
                     f"Stock available: <b>{_stock_total}</b> · "
                     f"Range ON: <b>{_on_n}/{len(panel_items)}</b>")
            if _reasons:
                _diag += "\n⚠️ Hidden karon:\n" + "\n".join(
                    f"• {html.escape(r)}" for r in _reasons)
            else:
                _diag += "\n✅ Sob thik — user Get Number → " + html.escape(service_name) + " e IVAS country dekhbe."
            # Per-range reason (this page only)
            _lines = []
            for _i, it in panel_items[page * per:(page + 1) * per]:
                if it.get("custom_id"):
                    continue
                _st = int(it.get("stock") or 0)
                if not svc_on:
                    _why = "Hidden: Service OFF"
                elif not self._is_ivas_enabled():
                    _why = "Hidden: IVAS Number OFF / No key"
                elif not item_on(it):
                    _why = "Hidden: Range OFF"
                elif _st <= 0:
                    _why = "Hidden: No stock"
                else:
                    _why = "Showing ✅"
                _lines.append(f"• {html.escape(str(it['label']))} — {_why}")
            if _lines:
                _diag += "\n" + "\n".join(_lines)
            text += _diag
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_textedit_home(self, chat_id, user_id, message_id=None, note=""):
        self._user_state.pop(user_id, None)
        self._textedit.pop(user_id, None)
        kb = []
        for key, (label, _default, _ph) in self._TEXT_ITEMS.items():
            mark = "✏️ " if self._custom_text(key) else ""
            kb.append([{"text": f"{mark}{label}", "callback_data": f"textedit_item:{key}",
                        "style": "success" if self._custom_text(key) else "primary"}])
        kb.append([{"text": "♻️ Reset All Text", "callback_data": "textedit_reset_all",
                    "style": "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "textedit_back", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        await self._show(
            chat_id,
            (note + "\n\n" if note else "") +
            "✏️ <b>Text Edit</b>\n"
            "Tap a text to edit it. Changes apply to users immediately "
            "and stay saved.\n✏️ means that text is currently custom.",
            {"inline_keyboard": kb}, message_id)

    async def _send_textedit_item(self, chat_id, user_id, key, message_id=None, note=""):
        label, default, placeholders = self._TEXT_ITEMS[key]
        current = self._custom_text(key) or default
        kb = [
            [{"text": "✏️ Edit", "callback_data": f"textedit_edit:{key}", "style": "success"},
             {"text": "♻️ Reset", "callback_data": f"textedit_reset:{key}", "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": "textedit_home", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        await self._show(
            chat_id,
            (note + "\n\n" if note else "") +
            f"✏️ <b>{html.escape(label)}</b>\n\n"
            f"<b>Current:</b>\n<pre>{html.escape(current)}</pre>\n"
            f"Placeholder: {html.escape(placeholders)}\n"
            "Placeholders are filled in automatically by the bot.",
            {"inline_keyboard": kb}, message_id)

    async def _send_rong_country(self, chat_id, user_id, service_name, message_id=None):
        btns = self._collect_country_buttons(service_name)
        self._sajano.setdefault(user_id, {})["rong_service"] = service_name
        self._sajano[user_id]["rong_keys"] = [b["key"] for b in btns]
        custom = self._rong_custom()
        lines = [f"🎨 <b>Country Button — {html.escape(service_name)}</b>",
                 "Proti country er alada rong, name ar icon set koro. "
                 "Custom rong mode er upore bosbe.",
                 "Default chaple mode onujayi rong hobe. "
                 "Name/icon bodlaleo button er kaj ekdom same thakbe.", ""]
        kb = []
        for i, b in enumerate(btns):
            label = (b.get("display") or b["text"]).replace(" 🔥", "")
            is_custom = f"{service_name}|{b['key']}".lower() in custom
            lines.append(f"{self._RONG_DOT.get(b['style'], '🔵')} {html.escape(label)}"
                         + (" (custom)" if is_custom else ""))
            kb.append([
                {"text": f"🟢 {label}", "callback_data": f"sajano_color_set:{i}:success",
                 "style": "success"},
                {"text": "🔵", "callback_data": f"sajano_color_set:{i}:primary",
                 "style": "primary"},
                {"text": "🔴", "callback_data": f"sajano_color_set:{i}:danger",
                 "style": "danger"},
                {"text": "Default", "callback_data": f"sajano_color_set:{i}:default",
                 "style": "primary"},
            ])
            kb.append([
                {"text": f"✏️ Rename {label}"[:60],
                 "callback_data": f"sajano_ctyrename:{i}", "style": "success"},
                {"text": "🎨 Icon", "callback_data": f"sajano_ctyicon:{i}",
                 "style": "primary"},
                {"text": "♻️ Reset", "callback_data": f"sajano_ctyreset:{i}",
                 "style": "danger"},
            ])
        if not btns:
            lines.append("Ei service e ekhon kono ON country nai — Hide/Show theke ON koro.")
        kb.append([{"text": "⬅️ Button Sajano", "callback_data": "sajano_home",
                    "style": "danger"}])
        await self._show(chat_id, "\n".join(lines), {"inline_keyboard": kb}, message_id)

    def _collect_country_buttons(self, service_name, hot_ranges=None, dynamic_rows=None, ivas_stock=None):
        """User country buttons: flag + country name only.

        Same country from several panels/ranges merges into ONE button;
        internally it keeps every ON range code, so assignment tries
        only those ON panel ranges (panel lock, no other country).
        Range name / stock count / provider never reach the user.
        """
        hot = hot_ranges or set()
        dyn = dynamic_rows if dynamic_rows is not None else self.db.get_dynamic_ranges()
        enabled = self.db.get_enabled_ranges(service_name)
        hidden = self.db.get_hidden_ranges()
        countries = [
            c for c in get_countries_for_service(
                service_name, dynamic_rows=dyn,
                include_mk=self._is_mk_enabled(), include_miahsms=self._is_miahsms_enabled(),
                include_stex=self._is_stex_enabled(), include_voltx=self._is_voltx_enabled(),
            ) if c.range_code in enabled and c.range_code not in hidden
        ]
        countries.sort(key=lambda c: 0 if (c.range_code in hot or c.country.lower() in hot) else 1)
        merged: dict[str, dict] = {}

        def add(country, flag, codes, is_hot=False, style="primary", stock=0, is_ivas=False):
            country = self._country_base_name(country)
            if not country or not codes:
                return
            key = country.lower()
            btn = merged.get(key)
            if btn is None:
                btn = {"text": f"{flag} {country}", "style": style,
                       "key": f"{key}|{codes[0]}", "range": codes[0],
                       "ranges": [], "country": country, "hot": False,
                       "stock": 0, "ivas": False}
                merged[key] = btn
            for code in codes:
                if code not in btn["ranges"]:
                    btn["ranges"].append(code)
            btn["hot"] = bool(btn["hot"] or is_hot)
            btn["ivas"] = bool(btn.get("ivas") or is_ivas)
            btn["stock"] = int(btn.get("stock") or 0) + int(stock or 0)
            if style == "success":
                btn["style"] = "success"

        for c in countries:
            is_hot = c.range_code in hot or c.country.lower() in hot
            flag = c.label.split(" ", 1)[0] if c.label else "🌍"
            if flag[:1].isalnum():
                flag, _ = format_country_with_flag(
                    self._country_base_name(c.country), c.range_code)
            add(c.country, flag, [c.range_code], is_hot,
                "success" if is_hot else "primary")
        # Custom ranges merge into their country button; specific-API
        # lock is kept by _custom_assign_codes (Auto = ON APIs only).
        _ivas_live = self._ivas_live_range_names() \
            if self._is_ivas_enabled() else []
        for r in self._visible_custom_ranges(service_name):
            _prov = str(r.get("provider") or "").lower()
            if _prov == "ivas" and not self._ivas_custom_range_live(r, _ivas_live):
                continue  # returned/zero-stock IVAS range user dekhbe na
            flag, _ = format_country_with_flag(
                str(r.get("country") or ""), str(r.get("range_code") or ""))
            add(str(r.get("country") or ""), flag,
                self._custom_assign_codes(r), False, "success",
                is_ivas=_prov == "ivas")
        if ivas_stock is None and self._is_ivas_enabled():
            ivas_stock = [r for r in self.db.list_all_ranges_stock()
                          if int(r.get("avail") or 0) > 0
                          and self._ivas_pool_range_on(str(r['range_name']), service_name)]
        for r in ivas_stock or []:
            rname = str(r["range_name"])
            country = self._ivas_country_name(rname)
            flag, _ = format_country_with_flag(country, rname)
            add(country, flag, [f"IV:{rname}"], False, "primary",
                stock=int(r.get("avail") or 0), is_ivas=True)
        # Stocked IVAS pool first in a merged country button: Prime's
        # already-taken IVAS numbers must be used (and count down)
        # before reserving a fresh number from another ON panel.
        for _b in merged.values():
            _b["ranges"].sort(key=lambda c: 0 if str(c).startswith("IV:") else 1)
            if _b["ranges"]:
                _b["range"] = _b["ranges"][0]
        btns = list(merged.values())
        # IVAS stocked country age: Sajano pagination (10/page) e
        # pichone pore Prime/user mone korto country show kore na.
        btns.sort(key=lambda b: 0 if any(
            str(c).startswith("IV:") for c in (b.get("ranges") or [])) else 1)
        for b in btns:
            # Prime 2026-12-24: IVAS country alada chinno — naam er
            # sheshe ✿ (onno panel only hole nai; merged hole IVAS
            # ON/stock thaklei ✿, assign IVAS agei thake).
            if b.get("ivas") and "✿" not in b["text"]:
                b["text"] = f"{b['text']} ✿"
            if b["hot"]:
                b["text"] = f"{b['text']} 🔥"
                b["style"] = "success"
            _ov = self._hot_override(service_name, b["key"])
            if _ov is not None and bool(b.get("hot")) != _ov:
                b["hot"] = _ov
                _base = b["text"].replace(" 🔥", "")
                b["text"] = f"{_base} 🔥" if _ov else _base
                b["style"] = "success" if _ov else "primary"
            _price = self.db.get_service_country_price(service_name, b["country"].lower())
            if _price is not None:
                b["text"] = f"{b['text']} · {_price:g}৳"
        order = self._sajano_order_keys(service_name)
        if order:
            pos = {k.lower(): i for i, k in enumerate(order)}
            def _pos(t):
                k = t[1]["key"].lower()
                if k in pos:
                    return (0, pos[k])
                country = k.split("|", 1)[0]
                if country in pos:
                    return (0, pos[country])
                return (1, t[0])
            btns = [b for _, b in sorted(enumerate(btns), key=_pos)]
        if not self._country_flag_on():
            for b in btns:
                b["text"] = self._strip_flag(b["text"])
        for b in btns:
            b["display"] = self._cty_display_text(service_name, b)
        return self._apply_rong(service_name, btns)

    @staticmethod
    def _sajano_layout(btns, fmt, page=0):
        def clean(b, show_range=False):
            # Range/stock/provider are admin-only (Prime 2026-12-24),
            # even in the range layout format.
            text = b.get("display") or b["text"]
            btn = {"text": text, "style": b.get("style", "primary")}
            if b.get("_idx") is not None:
                btn["callback_data"] = f"cty:{b['_idx']}"
            return btn
        def chunk(items, n, show_range=False):
            return [[clean(b, show_range) for b in items[i:i+n]] for i in range(0, len(items), n)]
        pages = 1
        if fmt == 2:
            rows = chunk(btns, 1)
        elif fmt == 3:
            rows = chunk(btns, 3)
        elif fmt == 4:
            rows = ([[clean(btns[0])]] + chunk(btns[1:], 2)) if btns else []
        elif fmt == 5:
            hot = [b for b in btns if b.get("hot")]
            rest = [b for b in btns if not b.get("hot")]
            rows = [[clean(b)] for b in hot] + chunk(rest, 2)
        elif fmt == 6:
            pages = max(1, (len(btns) + 9) // 10)
            page = max(0, min(page, pages - 1))
            rows = chunk(btns[page*10:(page+1)*10], 2)
            if pages > 1:
                rows.append([
                    {"text": "⬅️ Prev Page", "callback_data": "cty_page:-1", "style": "primary"},
                    {"text": f"📄 Page {page+1}/{pages}", "callback_data": "noop", "style": "primary"},
                    {"text": "➡️ Next Page", "callback_data": "cty_page:1", "style": "primary"},
                ])
        elif fmt == 7:
            rows, i, take = [], 0, 2
            while i < len(btns):
                rows.append([clean(b) for b in btns[i:i+take]])
                i += take
                take = 1 if take == 2 else 2
        elif fmt == 8:
            rows = chunk(btns, 2, show_range=True)
        else:
            rows = chunk(btns, 2)
        rows.append([
            {"text": "⬅️ Back to Services", "callback_data": "back_to_services", "style": "primary"},
            {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"},
        ])
        return rows, pages

    def _country_keyboard(self, service_name, hot_ranges=None, dynamic_rows=None, page=0, user_id=None):
        btns = self._collect_country_buttons(service_name, hot_ranges, dynamic_rows)
        for i, b in enumerate(btns):
            b["_idx"] = i
        if user_id is not None:
            self._cty_pick[user_id] = [
                {"text": b["text"], "country": b.get("country"),
                 "ranges": list(b.get("ranges") or [b.get("range")])}
                for b in btns]
        rows, _ = self._sajano_layout(btns, self._sajano_format(), page)
        return {"inline_keyboard": rows}

    async def _maybe_sync_ivas_for_listing(self, priority=False):
        """Prime 2026-12-24: IVAS e number add korle Hide/Show e auto
        ashte hobe. Admin page (Hide/Show IVAS / Stock List) khulle
        stock 30s er beshi purono hole priority sync shesh korei page
        render hobe (budget slot er vitore, code check age). User
        country list cached diye khule, sync background e."""
        if not self._is_ivas_enabled():
            return False
        now = time.time()
        last = float(getattr(self, "_ivas_last_sync_at", 0) or 0)
        if priority:
            if now - last < 30:
                return False
            # IVAS buttons fix (Prime 2026-12-24): never hold the page
            # hostage to the budget (was up to 90s = dead button).
            # Give a fast sync a brief chance, then render cached and
            # let the caller re-edit when the background sync lands.
            task = self._ivas_sync_task(priority=True)
            try:
                await asyncio.wait_for(asyncio.shield(task), timeout=0.3)
                return False
            except Exception:
                return not task.done()
        if now - last < 60:
            return False
        if now - float(getattr(self, "_ivas_listing_sync_try", 0) or 0) < 45:
            return False
        self._ivas_listing_sync_try = now
        self._ivas_sync_background(priority=False)
        return True

    async def _send_country_list(self, chat_id, user_id, service_name, page=0, message_id=None):
        await self._maybe_sync_ivas_for_listing()
        self._user_service[user_id] = service_name
        self._user_state[user_id] = "choosing_service_country"
        self._country_page[user_id] = page
        hot = await self._get_hot_ranges(service_name)
        await self._show(
            chat_id,
            self._country_prompt_text(service_name),
            self._country_keyboard(service_name, hot, page=page, user_id=user_id),
            message_id,
        )

    def _sajano_preview_text(self, service_name, btns, fmt):
        rows, _ = self._sajano_layout(btns, fmt)
        lines = [f"👀 <b>Preview — {html.escape(service_name)} (Sajano {fmt})</b>"]
        for row in rows[:-1]:
            lines.append(" | ".join(
                f"[ {self._RONG_DOT.get(b.get('style'), '🔵')} {html.escape(b['text'])} ]"
                for b in row))
        if len(rows) <= 1:
            lines.append("Ei service e ekhon kono ON country nai.")
        return "\n".join(lines)

    async def _send_sajano_home(self, chat_id, user_id, message_id=None, note=""):
        self._user_state.pop(user_id, None)
        fmt = self._sajano_format()
        services = [s for s in self._all_services()
                    if self._service_visible(s)]
        if not services:
            services = self._all_services()[:6]
        self._sajano[user_id] = {"services": services}
        kb, row = [], []
        for n, label in self._SAJANO_FORMATS.items():
            row.append({"text": f"{'✅ ' if n == fmt else ''}Sajano {n}: {label}",
                        "callback_data": f"sajano_fmt:{n}",
                        "style": "success" if n == fmt else "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        rong = self._rong_mode()
        kb.append([{"text": "🎨 Button Rong (colour) select koro",
                    "callback_data": "noop", "style": "primary"}])
        row = []
        for mode, label in self._RONG_MODES.items():
            row.append({"text": f"{'✅ ' if mode == rong else ''}{label}",
                        "callback_data": f"sajano_color_mode:{mode}",
                        "style": "success" if mode == rong else "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🎨 Ekta ekta country er rong (service chap dao)",
                    "callback_data": "noop", "style": "primary"}])
        row = []
        for i, svc in enumerate(services):
            row.append({"text": f"🎨 {svc}", "callback_data": f"sajano_color_svc:{i}",
                        "style": "primary"})
            if len(row) == 3:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🔢 Country Order Sajao (service chap dao)",
                    "callback_data": "noop", "style": "primary"}])
        row = []
        for i, svc in enumerate(services):
            row.append({"text": f"🔢 {svc}", "callback_data": f"sajano_svc:{i}", "style": "primary"})
            if len(row) == 3:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🎨 Service Button Colour (service chap dao)",
                    "callback_data": "noop", "style": "primary"}])
        all_svcs = self._all_services()
        self._sajano[user_id]["svc_color_services"] = all_svcs
        svc_colors = self._service_colors()
        row = []
        for i, svc in enumerate(all_svcs):
            row.append({"text": f"🎨 {svc}",
                        "callback_data": f"sajano_svccolor:{i}",
                        "style": svc_colors.get(svc.lower(), "primary")})
            if len(row) == 3:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🔢 Service Order (GET NUMBER order)", "callback_data": "sajano_svcorder", "style": "success"},
                   {"text": "🔥 Hot Country", "callback_data": "hot_list", "style": "primary"}])
        kb.append([{"text": "👑 Admin Panel Sajano", "callback_data": "adminsaj_list", "style": "primary"}])
        design = self._service_design()
        kb.append([{"text": "🎨 Service Design (GET NUMBER service list)",
                    "callback_data": "noop", "style": "primary"}])
        kb.append([
            {"text": f"{'✅ ' if design == 1 else ''}Design V1 Classic",
             "callback_data": "sajano_design:1", "style": "success" if design == 1 else "primary"},
            {"text": f"{'✅ ' if design == 2 else ''}Design V2 Icons",
             "callback_data": "sajano_design:2", "style": "success" if design == 2 else "primary"},
            {"text": f"{'✅ ' if design == 3 else ''}Design V3 Bars",
             "callback_data": "sajano_design:3", "style": "success" if design == 3 else "primary"},
        ])
        _slayout = self._service_layout()
        kb.append([{"text": "🔢 Service Layout (buttons per row)",
                    "callback_data": "noop", "style": "primary"}])
        kb.append([
            {"text": f"{'✅ ' if _slayout == n else ''}{n} per row",
             "callback_data": f"sajano_svclayout_set:{n}",
             "style": "success" if _slayout == n else "primary"}
            for n in (1, 2, 3)])
        kb.append([{"text": "🔙 Back", "callback_data": "sajano_back", "style": "primary"}, {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        preview_svc = "Instagram" if "Instagram" in services else (services[0] if services else "Instagram")
        hot = await self._get_hot_ranges(preview_svc)
        btns = self._collect_country_buttons(preview_svc, hot)
        await self._show(
            chat_id,
            (note + "\n\n" if note else "") +
            "🎨 <b>Button Sajano</b>\n"
            f"Ekhon chalu: <b>Sajano {fmt}</b> — {html.escape(self._SAJANO_FORMATS[fmt])}\n"
            f"Rong: <b>{html.escape(self._RONG_MODES[self._rong_mode()])}</b>\n"
            "Format chap dile user side e sathe sathe (realtime) bodle jabe.\n\n"
            + self._sajano_preview_text(preview_svc, btns, fmt),
            {"inline_keyboard": kb}, message_id,
        )

    async def _send_sajano_order(self, chat_id, user_id, service_name, message_id=None, note=""):
        self._sajano.setdefault(user_id, {})["service"] = service_name
        self._user_state[user_id] = "sajano_order"
        btns = self._collect_country_buttons(service_name)
        lines = [f"🔢 <b>Country Order — {html.escape(service_name)}</b>",
                 "⬆️⬇️ chap diye age/pore nao, ba likhe dao:",
                 "<code>Nigeria 1, Burundi 2</code>", ""]
        kb = []
        for i, b in enumerate(btns):
            label = b["text"].replace(" 🔥", "")
            lines.append(f"{i+1}. {html.escape(label)}")
            kb.append([
                {"text": f"⬆️ {label}", "callback_data": f"sajano_move:{i}:-1", "style": "primary"},
                {"text": f"⬇️ {label}", "callback_data": f"sajano_move:{i}:1", "style": "primary"},
            ])
        if not btns:
            lines.append("Ei service e ekhon kono ON country nai — Hide/Show theke ON koro.")
        kb.append([{"text": "⬅️ Button Sajano", "callback_data": "sajano_home", "style": "danger"}])
        await self._show(chat_id, (note + "\n\n" if note else "") + "\n".join(lines),
                         {"inline_keyboard": kb}, message_id)


    async def _send_addsrv_home(self, chat_id: int, user_id: int, message_id=None, note="") -> None:
        """One button home: Add Service + Add Range (Prime format 2026-12-21)."""
        self._user_state.pop(user_id, None)
        self._addrange.pop(user_id, None)
        kb = [
            [{"text": "➕ Add Service", "callback_data": "addsvc_new", "style": "success"},
             {"text": "➕ Add Range", "callback_data": "addrange_new", "style": "success"}],
            [{"text": "📋 My Services", "callback_data": "addsvc_list", "style": "primary"},
             {"text": "📋 My Ranges", "callback_data": "addrange_list", "style": "primary"}],
            [{"text": "🔙 Back", "callback_data": "addhome_back", "style": "danger"}],
        ]
        text = ("➕ <b>Add Service / Range</b>\n\n"
                "Add your own service manually, then add a country range under it.\n"
                "A new service stays <b>OFF (hidden)</b> until you turn it ON in "
                "Hide / Show or My Services.")
        await self._show(chat_id, (note + "\n\n" if note else "") + text,
                         {"inline_keyboard": kb}, message_id)

    async def _start_add_service(self, chat_id: int, user_id: int, message_id=None) -> None:
        self._user_state[user_id] = "addsvc_name"
        if message_id:
            self._addsvc_msg[user_id] = int(message_id)
        await self._show(
            chat_id,
            "➕ <b>Add Service</b>\n\n"
            "Type the service name, for example <code>WhatsApp</code> or <code>Roblox</code>.\n"
            "The emoji will be added automatically.\n"
            "The new service will stay <b>OFF (hidden)</b> until you turn it ON.",
            {"inline_keyboard": [[{"text": "❌ Cancel", "callback_data": "addsvc_cancel",
                                    "style": "danger"}]]},
            message_id,
        )

    async def _send_my_services(self, chat_id: int, user_id: int, message_id=None, note="") -> None:
        self._user_state.pop(user_id, None)
        names = self._manual_services()
        lines = ["📋 <b>My Services</b>",
                 "Services you added manually. Tap a service to manage it.", ""]
        kb: list[list[dict[str, Any]]] = []
        if names:
            for i, name in enumerate(names):
                on = self._service_visible(name)
                ranges = len(self.db.list_custom_ranges(name))
                kb.append([{"text": (f"{self._service_icon(name)} {name} • "
                                     f"{'✅ ON' if on else '🚫 OFF'} • {ranges} range(s)")[:64],
                            "callback_data": f"addsvc_detail:{i}",
                            "style": "success" if on else "danger"}])
        else:
            lines.append("No manual service added yet. Tap ➕ Add Service.")
        kb.append([{"text": "➕ Add Service", "callback_data": "addsvc_new", "style": "success"}])
        kb.append([{"text": "🔙 Back", "callback_data": "addhome", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}])
        await self._show(chat_id, (note + "\n\n" if note else "") + "\n".join(lines),
                         {"inline_keyboard": kb}, message_id)

    async def _send_my_service_detail(self, chat_id, user_id, idx,
                                      message_id=None, note="") -> None:
        names = self._manual_services()
        if not (0 <= idx < len(names)):
            await self._send_my_services(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        name = names[idx]
        on = self._service_visible(name)
        ranges = len(self.db.list_custom_ranges(name))
        text = (f"{self._service_icon(name)} <b>{html.escape(name)}</b>\n"
                f"Status: {'✅ ON' if on else '🚫 OFF'}\n"
                f"Ranges: {ranges}")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔴 Turn OFF" if on else "🟢 Turn ON",
              "callback_data": f"addsvc_dtoggle:{idx}",
              "style": "danger" if on else "success"}],
            [{"text": "✏️ Edit Name", "callback_data": f"addsvc_dedit:{idx}",
              "style": "primary"},
             {"text": "🗑 Delete", "callback_data": f"addsvc_ddelete:{idx}",
              "style": "danger"}],
            [{"text": "🔙 Back", "callback_data": "addsvc_list", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_my_service_delete_confirm(self, chat_id, user_id, idx,
                                              message_id=None) -> None:
        names = self._manual_services()
        if not (0 <= idx < len(names)):
            await self._send_my_services(chat_id, user_id, message_id=message_id)
            return
        name = names[idx]
        on = self._service_visible(name)
        ranges = len(self.db.list_custom_ranges(name))
        text = ("🗑 <b>Delete Service?</b>\n\n"
                f"{self._service_icon(name)} <b>{html.escape(name)}</b>\n"
                f"Status: {'✅ ON' if on else '🚫 OFF'}\n"
                f"Ranges: {ranges}\n\n"
                "⚠️ This service will be deleted. Its custom ranges stay "
                "saved but hidden — add the same service again to bring "
                "them back.")
        kb = [
            [{"text": "✅ Yes, Delete", "callback_data": f"addsvc_ddelete_yes:{idx}",
              "style": "danger"},
             {"text": "❌ Cancel", "callback_data": f"addsvc_detail:{idx}",
              "style": "primary"}],
            [{"text": "🔙 Back", "callback_data": f"addsvc_detail:{idx}",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    def _custom_range_status(self, row) -> str:
        return "✅ ON" if int(row.get("enabled") or 0) else "🚫 OFF"

    def _provider_label(self, prov: str) -> str:
        labels = {"auto": "Auto", "mk": "MK", "ivas": "IVAS",
                  "miahsms": "MiahSMS", "stex": "STEX", "voltx": "Voltx"}
        return labels.get(str(prov or "auto").lower(), "Auto")

    async def _send_custom_range_detail(self, chat_id, user_id, custom_id,
                                        message_id=None, origin="hide", note=""):
        row = self.db.get_custom_range(int(custom_id))
        if not row:
            await self._send_hide_services(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        on = bool(int(row.get("enabled") or 0))
        text = (f"{html.escape(self._custom_label(row))}\n"
                f"Service: {html.escape(str(row['service_name']))}\n"
                f"Range: {html.escape(str(row['range_code']))}\n"
                f"API: {self._provider_label(str(row.get('provider') or 'auto'))}\n"
                f"Status: {self._custom_range_status(row)}")
        if note:
            text = note + "\n\n" + text
        kb = [
            [{"text": "🔴 Turn OFF" if on else "🟢 Turn ON",
              "callback_data": f"addrange_ctoggle:{origin}:{row['id']}",
              "style": "danger" if on else "success"}],
            [{"text": "✏️ Edit Range",
              "callback_data": f"addrange_cedit:{origin}:{row['id']}", "style": "primary"},
             {"text": "🗑 Delete",
              "callback_data": f"addrange_cdelete:{origin}:{row['id']}", "style": "danger"}],
            [{"text": "✏️ Edit Name",
              "callback_data": f"addrange_cname:{origin}:{row['id']}", "style": "primary"},
             {"text": "🔌 Change API",
              "callback_data": f"addrange_capi:{origin}:{row['id']}", "style": "primary"}],
            [{"text": "📋 Copy Range",
              "callback_data": f"addrange_ccopy:{origin}:{row['id']}", "style": "success"}],
            [{"text": "🔙 Back",
              "callback_data": f"addrange_cback:{origin}:{row['id']}", "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_custom_range_api(self, chat_id, user_id, custom_id,
                                     message_id=None, origin="hide", note=""):
        row = self.db.get_custom_range(int(custom_id))
        if not row:
            await self._send_addrange_home(chat_id, user_id, message_id=message_id)
            return
        self._user_state.pop(user_id, None)
        cur = str(row.get("provider") or "auto").lower()
        text = ("🔌 <b>Change API</b>\n\n"
                f"{html.escape(self._custom_label(row))}\n"
                f"Range: <code>{html.escape(str(row['range_code']))}</code>\n"
                f"Current: <b>{self._provider_label(cur)}</b>")
        if note:
            text = note + "\n\n" + text
        opts = [("auto", "Auto"), ("mk", "MK"), ("ivas", "IVAS"),
                ("miahsms", "MiahSMS"), ("stex", "STEX"), ("voltx", "Voltx")]
        kb, rowb = [], []
        for prov, label in opts:
            rowb.append({"text": f"{'✅ ' if prov == cur else ''}{label}",
                         "callback_data": f"addrange_capi_set:{origin}:{row['id']}:{prov}",
                         "style": "success" if prov == cur else "primary"})
            if len(rowb) == 3:
                kb.append(rowb); rowb = []
        if rowb:
            kb.append(rowb)
        kb.append([{"text": "🔙 Back",
                    "callback_data": f"addrange_detail:{origin}:{row['id']}",
                    "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_custom_range_copy_confirm(self, chat_id, user_id, custom_id,
                                              message_id=None, origin="hide"):
        row = self.db.get_custom_range(int(custom_id))
        if not row:
            await self._send_addrange_home(chat_id, user_id, message_id=message_id)
            return
        text = ("📋 <b>Copy Range?</b>\n\n"
                f"{html.escape(self._custom_label(row))} • "
                f"<code>{html.escape(str(row['range_code']))}</code>\n"
                "The copy will be created in OFF state. You can turn it "
                "ON, edit or delete it separately.")
        kb = [
            [{"text": "✅ Yes, Copy",
              "callback_data": f"addrange_ccopy_yes:{origin}:{row['id']}",
              "style": "success"},
             {"text": "❌ Cancel",
              "callback_data": f"addrange_detail:{origin}:{row['id']}",
              "style": "danger"}],
            [{"text": "🔙 Back",
              "callback_data": f"addrange_detail:{origin}:{row['id']}",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_delete_off_confirm(self, chat_id, user_id, message_id=None,
                                       origin="my", service_name=None):
        rows = self.db.list_custom_ranges(service_name if origin == "hide" else None)
        total = sum(1 for r in rows if not int(r.get("enabled") or 0))
        text = ("🗑 <b>Delete OFF Ranges?</b>\n\n"
                + (f"Service: {html.escape(str(service_name))}\n"
                   if origin == "hide" and service_name else "")
                + f"Total OFF: {total}\n"
                "ON ranges will not be deleted.")
        kb = [
            [{"text": "✅ Yes, Delete",
              "callback_data": f"addrange_deloff_yes:{origin}", "style": "danger"},
             {"text": "❌ Cancel",
              "callback_data": f"addrange_deloff_cancel:{origin}",
              "style": "primary"}],
            [{"text": "🔙 Back",
              "callback_data": f"addrange_deloff_cancel:{origin}",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
              "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_custom_range_delete_confirm(self, chat_id, user_id, custom_id,
                                                message_id=None, origin="hide"):
        row = self.db.get_custom_range(int(custom_id))
        if not row:
            await self._send_hide_services(chat_id, user_id, message_id=message_id)
            return
        others = [r for r in self.db.list_custom_ranges(str(row["service_name"]))
                  if int(r["id"]) != int(row["id"])]
        stay = ""
        if others:
            stay = (f"\nThe other {html.escape(str(others[0]['country']))} "
                    "range will stay.")
        text = ("🗑 <b>Delete Range?</b>\n\n"
                f"{html.escape(self._custom_label(row))}\n"
                f"Service: {html.escape(str(row['service_name']))}\n"
                f"Range: {html.escape(str(row['range_code']))}\n"
                f"Status: {self._custom_range_status(row)}\n\n"
                "⚠️ This range will be permanently deleted." + stay)
        kb = [
            [{"text": "✅ Yes, Delete",
              "callback_data": f"addrange_cdelete_yes:{origin}:{row['id']}",
              "style": "danger"},
             {"text": "❌ Cancel",
              "callback_data": f"addrange_detail:{origin}:{row['id']}",
              "style": "primary"}],
            [{"text": "🔙 Back",
              "callback_data": f"addrange_detail:{origin}:{row['id']}",
              "style": "primary"},
             {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
        ]
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_custom_range_deleted(self, chat_id, user_id, service_name,
                                         message_id=None, origin="hide"):
        rows = (self.db.list_custom_ranges(service_name) if origin == "hide"
                else self.db.list_custom_ranges())
        kb = []
        for r in rows:
            on = bool(int(r.get("enabled") or 0))
            kb.append([{"text": (f"{self._custom_label(r)} • {r['range_code']} • "
                                 f"{'✅ ON' if on else '🚫 OFF'}")[:64],
                        "callback_data": f"addrange_detail:{origin}:{r['id']}",
                        "style": "success" if on else "danger"}])
        if origin == "hide":
            kb.append([{"text": "➕ Add Country/Range", "callback_data": "hide_add",
                        "style": "success"}])
            back = f"hide_svc_back:{service_name[:40]}"
        else:
            kb.append([{"text": "➕ Add Range", "callback_data": "addrange_new",
                        "style": "success"}])
            back = "addrange_list"
        kb.append([{"text": "🔙 Back", "callback_data": back, "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, "✅ <b>Range deleted successfully.</b>",
                         {"inline_keyboard": kb}, message_id)

    async def _send_addrange_home(self, chat_id: int, user_id: int, message_id=None, note="") -> None:
        self._user_state.pop(user_id, None)
        self._addrange.pop(user_id, None)
        rows = self.db.list_custom_ranges()
        lines = [
            "📋 <b>My Ranges</b>",
            "Country ranges you added manually. The flag is added automatically,",
            "users see them in realtime, and they stay saved after restart",
            "until you turn them OFF or delete them.",
            "",
        ]
        kb: list[list[dict[str, Any]]] = []
        if rows:
            lines.append("<b>Your added ranges:</b>")
            for r in rows:
                on = bool(int(r.get("enabled") or 0))
                kb.append([{"text": (f"{self._custom_label(r)} • {r['range_code']} • "
                                     f"{'✅ ON' if on else '🚫 OFF'}")[:64],
                            "callback_data": f"addrange_detail:my:{r['id']}",
                            "style": "success" if on else "danger"}])
        else:
            lines.append("No custom range added yet.")
        off_n = sum(1 for r in rows if not int(r.get("enabled") or 0))
        kb.append([{"text": "➕ Add Range", "callback_data": "addrange_new",
                    "style": "success"},
                   {"text": f"🗑 Delete OFF Ranges ({off_n})",
                    "callback_data": "addrange_deloff:my", "style": "danger"}])
        kb.append([{"text": "🔙 Back", "callback_data": "addhome", "style": "primary"},
                   {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                    "style": "danger"}])
        await self._show(chat_id, (note + "\n\n" if note else "") + "\n".join(lines),
                         {"inline_keyboard": kb}, message_id)

    async def _start_addrange(self, chat_id: int, user_id: int, service_name: str | None = None, message_id=None) -> None:
        self._addrange[user_id] = {}
        if service_name:
            self._addrange[user_id]["service"] = service_name
            self._user_state[user_id] = "addrange_country"
            await self._show(
                chat_id,
                f"➕ <b>Add Country/Range — {html.escape(service_name)}</b>\n\n"
                "Country name likho, jemon <code>Nigeria</code> — flag auto bosbe 🇳🇬",
                {"inline_keyboard": [[{"text": "❌ Cancel", "callback_data": "addrange_cancel", "style": "danger"}]]},
                message_id,
            )
            return
        self._user_state[user_id] = "addrange_service"
        services = self._all_services()
        self._addrange[user_id] = {"services": services}
        kb, row = [], []
        for i, svc in enumerate(services):
            row.append({"text": f"{self._service_icon(svc)} {svc}",
                        "callback_data": f"addrange_svc:{i}", "style": "primary"})
            if len(row) == 3:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "❌ Cancel", "callback_data": "addrange_cancel", "style": "danger"}])
        await self._show(
            chat_id,
            "➕ <b>Add Range</b>\n\nStep 1: Which service do you want to add it to?",
            {"inline_keyboard": kb}, message_id,
        )

    async def _addrange_ask_api(self, chat_id: int, user_id: int) -> None:
        sess = self._addrange.get(user_id) or {}
        self._user_state[user_id] = "addrange_api"
        kb = [[{"text": label, "callback_data": f"addrange_api:{key}",
                "style": "success" if key == "auto" else "primary"}]
              for key, label in self._ADDRANGE_PROVIDERS]
        kb.append([{"text": "❌ Cancel", "callback_data": "addrange_cancel", "style": "danger"}])
        await self.send_message(
            chat_id,
            f"➕ <b>{html.escape(str(sess.get('service')))} — "
            f"{html.escape(self._custom_label(sess))} · "
            f"<code>{html.escape(str(sess.get('range_code')))}</code></b>\n\n"
            "Step 4: Kon API theke number jabe?\n"
            "<i>Auto dile API Number e ON API thekei jabe. "
            "Specific API OFF thakle number jabe na.</i>",
            reply_markup={"inline_keyboard": kb},
        )

    def _nigeria_range_candidates(self) -> list[str]:
        """All live Nigeria ranges from every enabled API, newest update first.

        Only real synced/custom ranges admin turned ON for Instagram;
        no seeded pattern fallback (Prime 2026-12-23).
        """
        scored: list[tuple[int, int, str]] = []
        for row in self.db.get_dynamic_ranges():
            if not row.get("is_active", 1):
                continue
            code = str(row.get("range_code") or "").strip()
            if not code:
                continue
            if code.startswith("MS:"):
                if not self._is_miahsms_enabled():
                    continue
                bare = code[3:]
            elif code.startswith("SX:"):
                if not self._is_stex_enabled():
                    continue
                bare = code[3:]
            elif code.startswith("VX:"):
                if not self._is_voltx_enabled():
                    continue
                bare = code[3:]
            else:
                if not self._is_mk_enabled():
                    continue
                bare = code
            if not self._range_visible(code, "Instagram"):
                continue
            country = str(row.get("country") or "").strip().lower()
            bare_digits = "".join(ch for ch in bare if ch.isdigit())
            if country != "nigeria" and not bare_digits.startswith("234"):
                continue
            excellent = 1 if "excellent" in str(row.get("health") or "").lower() else 0
            updated = int(row.get("updated_at") or 0)
            scored.append((excellent, updated, code))
        scored.sort(reverse=True)
        candidates = [code for _, _, code in scored]
        if self._is_ivas_enabled():
            for r in self.db.list_all_ranges_stock():
                rname = str(r["range_name"])
                if int(r.get("avail") or 0) > 0 and (
                    "nigeria" in rname.lower() or "234" in rname
                ) and self._range_visible(f"IV:{rname}", "Instagram"):
                    candidates.append(f"IV:{rname}")
        for r in self._visible_custom_ranges("Instagram"):
            if str(r.get("country") or "").strip().lower() == "nigeria":
                candidates.extend(self._custom_assign_codes(r))
        # De-duplicate, keep order.
        seen: set[str] = set()
        out: list[str] = []
        for c in candidates:
            if c not in seen:
                seen.add(c)
                out.append(c)
        return out

    async def notify_withdraw_unlocked(
        self, user_id: int, added_tk: float
    ) -> None:
        """If this code just pushed the user's balance to 205+ tk, tell them
        and refresh their menu so the WITHDRAW button appears right away.
        Telegram only updates a reply keyboard when the bot sends a message
        carrying the new keyboard, so this message is what makes it appear."""
        if added_tk <= 0 or self._is_admin(user_id):
            return
        balance = await asyncio.to_thread(self.db.get_user_balance, user_id)
        if balance < WITHDRAW_UNLOCK_BALANCE:
            return
        if balance - added_tk >= WITHDRAW_UNLOCK_BALANCE:
            return  # already unlocked before this code
        bal_str = f"{balance:.2f}" if round(balance, 2) != round(balance, 1) else f"{balance:.1f}"
        await self.send_message(
            user_id,
            (
                "🎉 <b>Withdraw Unlocked!</b>\n\n"
                f"💰 Your balance is now <code>{bal_str} ৳</code>.\n"
                "The <b>𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪</b> button is now available in your menu below 👇"
            ),
            reply_markup=self._user_menu_keyboard(user_id),
        )

    def _get_min_withdraw(self) -> float:
        raw = self.db.get_setting("min_withdraw_bdt", "200")
        try:
            val = float(raw)
            return val if val > 0 else 200.0
        except ValueError:
            return 200.0

    def _get_bot_notice(self) -> str:
        if not self._notice_on():
            return ""
        return self._notice_text_raw()

    def _get_global_rate_pct(self) -> float | None:
        raw = self.db.get_setting("global_rate_pct", "off").strip().lower()
        if not raw or raw == "off":
            return None
        try:
            val = float(raw)
            return val if val >= 0 else None
        except ValueError:
            return None

    def _admin_kb(self) -> dict[str, Any]:
        return admin_panel_keyboard(
            self._is_maintenance(),
            self._is_otp_group_enabled(),
            self._is_radar_feed_enabled(),
            self._is_hot_post_enabled(),
            self._is_dead_guard_enabled(),
            order=self._admin_panel_order(),
        )

    def build_hot_countries_card(self) -> tuple[str, dict[str, Any] | None] | None:
        """Build a single combined 'HOT COUNTRIES NOW' card grouped by service with flags & ranges."""
        svc_emojis = {
            "facebook": "📘",
            "instagram": "📸",
            "whatsapp": "💬",
            "telegram": "✈️",
            "tiktok": "🎵",
            "discord": "🎮",
            "google": "🔍",
            "gmail": "🔍",
            "imo": "📞",
            "paypal": "💳",
            "twitter": "🐦",
            "linkedin": "💼",
            "viber": "🟣",
        }
        dyn_rows = self.db.get_dynamic_ranges()
        country_to_range: dict[str, str] = {}
        for dr in dyn_rows:
            if dr.get("is_active"):
                cty_key = str(dr.get("country") or "").strip().lower()
                rng_val = str(dr.get("range_code") or "").strip()
                if cty_key and rng_val and cty_key not in country_to_range:
                    country_to_range[cty_key] = rng_val

        traffic = self.db.get_live_traffic(minutes=30)
        services = traffic.get("services") or []
        blocks: list[str] = []

        for svc_entry in services[:6]:
            src = str(svc_entry.get("source") or "Service").strip()
            top_ranges = svc_entry.get("top_ranges") or []
            if not top_ranges:
                continue
            emoji = svc_emojis.get(src.lower(), "✨")
            lines = [f"{emoji} <b>{html.escape(src)}</b>"]
            for r in top_ranges[:3]:
                rname = str(r.get("range_name") or "Unknown").strip()
                cnt = int(r.get("sms_count") or 0)
                rng_code = country_to_range.get(rname.lower(), "")
                if not rng_code:
                    cat = find_country_by_label(rname, dynamic_rows=dyn_rows)
                    rng_code = cat.range_code if cat else ""
                flag, c_disp = format_country_with_flag(rname, rng_code or rname)
                rng_disp = strip_range_prefix(rng_code)
                rng_part = f" (<code>{html.escape(rng_disp)}</code>)" if rng_disp else ""
                lines.append(f"• {flag} {html.escape(c_disp)}{rng_part} — <b>{cnt} OTP</b>")
            blocks.append("\n".join(lines))

        if not blocks:
            return None

        text = "\n".join([
            "╔══════════════════════╗",
            "  🔥 <b>HOT COUNTRIES NOW</b>",
            "╚══════════════════════╝",
            "<i>⚡ Live OTP traffic (Last 30 min)</i>",
            "",
            "\n\n".join(blocks),
            "",
            "──────────────────────",
            "👇 <i>Tap below to grab a fresh number!</i>",
        ])
        markup: dict[str, Any] | None = None
        if self.bot_username:
            markup = {
                "inline_keyboard": [[
                    {"text": "📞 Get Number", "url": f"https://t.me/{self.bot_username}", "style": "success"}
                ]]
            }
        return text, markup

    async def _notify_admins(
        self,
        text: str,
        reply_markup: dict[str, Any] | None = None,
    ) -> list[tuple[int, int]]:
        sent_refs: list[tuple[int, int]] = []
        for aid in self.admin_ids:
            res = await self.send_message(aid, text, reply_markup=reply_markup)
            msg_id = (res or {}).get("result", {}).get("message_id")
            if msg_id:
                sent_refs.append((aid, int(msg_id)))
        return sent_refs

    async def _handle_country_choice(self, chat_id, user_id, svc, text, is_admin, edit_message_id=None):
        svc = self._user_service.get(user_id) or "All Platforms"
        if text in ("➡️ Next Page", "⬅️ Prev Page") or text.startswith("📄 Page "):
            page = self._country_page.get(user_id, 0)
            if text.startswith("➡️"):
                page += 1
            elif text.startswith("⬅️"):
                page = max(0, page - 1)
            btns = self._collect_country_buttons(svc)
            _, pages = self._sajano_layout(btns, self._sajano_format(), page)
            page = max(0, min(page, pages - 1))
            await self._send_country_list(chat_id, user_id, svc, page=page, message_id=edit_message_id)
            return
        dyn_rows = self.db.get_dynamic_ranges()
        text = re.sub(r"\s*·\s*[0-9.]+৳$", "", text).strip()
        req_count = self._effective_count(self._user_number_count.get(user_id))
        # Merged user country button (flag + name only): recollect so
        # only currently-ON panel ranges are tried, in order, with no
        # other-country/provider substitution. Exact custom #id picks
        # keep their old single-range path below.
        if "#" not in text and self._service_visible(svc):
            _want = self._country_base_name(text).lower()
            _btn = next((b for b in self._collect_country_buttons(svc)
                         if str(b.get("country") or "").lower() == _want), None)
            if _btn and _btn.get("ranges"):
                _codes = list(_btn["ranges"])
                self._user_state.pop(user_id, None)
                self._user_number_count.pop(user_id, None)
                await self._assign_and_reply(
                    chat_id, user_id, range_name=_codes[0], service_name=svc,
                    changed=True, requested_count=req_count,
                    fallback_ranges=_codes[1:],
                    edit_message_id=edit_message_id, _live_country=text)
                return
        custom_row = self._find_custom_by_button(svc, text)
        _synced_item = find_country_by_label(text, dynamic_rows=dyn_rows, service_name=svc)
        if (custom_row and _synced_item and text == _synced_item.label
                and f"#{custom_row['id']}" not in text
                and self._range_visible(_synced_item.range_code, svc)):
            # Plain button is the visible synced country (custom duplicate
            # button would carry code #id): never substitute custom API.
            # If synced range is not ON/visible, the plain button is custom.
            custom_row = None
        if custom_row and self._service_visible(svc):
            codes = self._custom_assign_codes(custom_row)
            self._user_state.pop(user_id, None)
            self._user_number_count.pop(user_id, None)
            if not codes:
                await self._send_assign_fail(
                    chat_id, user_id,
                    prov=str(custom_row.get("provider") or "auto"),
                    svc=svc, country=text, range_code=custom_row.get("range_code"),
                    err="Selected API Number is OFF or no API is ON",
                    edit_message_id=edit_message_id)
                return
            await self._assign_and_reply(
                chat_id, user_id, range_name=codes[0], service_name=svc,
                changed=True, requested_count=req_count, fallback_ranges=codes[1:], edit_message_id=edit_message_id,
                _live_country=text,
            )
            return
        if svc == "Instagram" and "Nigeria" in text and self._service_visible(svc):
            candidates = self._nigeria_range_candidates()
            if not candidates:
                # Refresh provider ranges once, then check again.
                syncs = []
                if self._is_miahsms_enabled():
                    syncs.append(self.sync_miahsms_ranges())
                if self._is_stex_enabled():
                    syncs.append(self.sync_stex_ranges())
                if self._is_voltx_enabled():
                    syncs.append(self.sync_voltx_ranges())
                if self._is_ivas_enabled():
                    syncs.append(self.sync_ivas_numbers())
                if syncs:
                    await asyncio.gather(*syncs, return_exceptions=True)
                    candidates = self._nigeria_range_candidates()
            if not candidates:
                await self._send_assign_fail(
                    chat_id, user_id, prov="auto", svc=svc, country=text,
                    range_code="Nigeria",
                    err="No ON synced/custom Nigeria range in any ON API catalog",
                    edit_message_id=edit_message_id)
                self._user_state.pop(user_id, None)
                return
            self._user_state.pop(user_id, None)
            self._user_number_count.pop(user_id, None)
            await self._assign_and_reply(
                chat_id,
                user_id,
                range_name=candidates[0],
                service_name=svc,
                changed=True,
                requested_count=req_count,
                fallback_ranges=candidates[1:], edit_message_id=edit_message_id,
                _live_country=text,
            )
            return
        country_item = find_country_by_label(text, dynamic_rows=dyn_rows, service_name=svc)
        if not country_item:
            stripped = re.sub(r"\s*\([^)]*[Xx][^)]*\)$", "", text.replace("🔥", "")).strip()
            if stripped != text:
                country_item = find_country_by_label(stripped, dynamic_rows=dyn_rows, service_name=svc)
        if (
            country_item
            and self._service_visible(svc)
            and self._range_visible(country_item.range_code, svc)
        ):
            self._user_state.pop(user_id, None)
            self._user_number_count.pop(user_id, None)
            await self._assign_and_reply(
                chat_id,
                user_id,
                range_name=country_item.range_code,
                service_name=svc,
                changed=True,
                requested_count=req_count,
                edit_message_id=edit_message_id,
                _live_country=text,
            )
            return
        m_pool = _RANGE_BTN_PATTERN.match(text)
        if m_pool and self._is_ivas_enabled():
            iv_range = m_pool.group(1).replace("🔸", "").strip()
            if self._service_visible(svc) and self._range_visible(f"IV:{iv_range}", svc):
                self._user_state.pop(user_id, None)
                self._user_number_count.pop(user_id, None)
                await self._assign_and_reply(
                    chat_id,
                    user_id,
                    range_name=f"IV:{iv_range}",
                    service_name=svc,
                    changed=True,
                    requested_count=req_count,
                    edit_message_id=edit_message_id,
                    _live_country=text,
                )
                return
        await self._send_country_list(chat_id, user_id, svc, page=self._country_page.get(user_id, 0), message_id=edit_message_id)
        return


    async def handle_update(self, update: dict[str, Any]) -> None:
        _u = ((update.get("callback_query") or {}).get("from")
              or (update.get("message") or {}).get("from") or {})
        try:
            self._current_user_ctx.set(int(_u.get("id")))
        except (TypeError, ValueError):
            self._current_user_ctx.set(None)
        if "callback_query" in update:
            try:
                await self._handle_callback(update["callback_query"])
            except Exception:
                # Dead-click guard: handler error holeo popup ashbe,
                # button chupchap more thakbe na.
                logger.exception("callback handler failed")
                try:
                    await self.answer_callback(
                        update["callback_query"].get("id", ""),
                        "⚠️ Something went wrong. Abar tap koro.",
                        show_alert=True)
                except Exception:
                    pass
            return

        message = update.get("message")
        if not message:
            return

        chat_id = message["chat"]["id"]

        # Auto-welcome new members joining the OTP Group
        new_members = message.get("new_chat_members")
        log_chat = os.getenv("TELEGRAM_LOG_CHAT_ID", "").strip()
        if new_members and (str(chat_id) == log_chat or str(chat_id) == self.force_join_chat_id):
            bot_uname = self.bot_username or "mkpronumberbot"
            for m in new_members:
                if m.get("is_bot"):
                    continue
                m_uname = m.get("username")
                m_name = m.get("first_name") or "User"
                disp = f"@{html.escape(m_uname)}" if m_uname else html.escape(m_name)
                welcome_msg = (
                    f"🎉 <b>Welcome {disp}!</b> You're now in <b>MR PRIME OTP Group</b>.\n\n"
                    f"🤖 <b>Bot:</b> @{html.escape(bot_uname)}\n"
                    "⚡ Instant Numbers • Real-Time OTP • 24/7 Live\n\n"
                    f"Tap @{html.escape(bot_uname)} &amp; hit /start to get your number! 🚀"
                )
                await self.send_message(
                    chat_id,
                    welcome_msg,
                    reply_markup={
                        "inline_keyboard": [[
                            {"text": "🚀 Start Bot", "url": f"https://t.me/{bot_uname}?start=menu", "style": "primary"}
                        ]]
                    },
                )
            return

        user = message.get("from") or {}
        user_id = int(user.get("id", chat_id))
        full_name = " ".join(
            p for p in [user.get("first_name", ""), user.get("last_name", "")] if p
        ).strip() or "User"
        username = user.get("username")
        raw_text = message.get("text") or ""
        text = raw_text.strip()
        document = message.get("document")
        if document:
            doc_user = message.get("from") or {}
            doc_user_id = int(doc_user.get("id", chat_id))
            if self._is_admin(doc_user_id) and self._user_state.get(doc_user_id) == "awaiting_bot_update":
                await self._handle_bot_update_document(chat_id, doc_user_id, document)
            elif self._is_admin(doc_user_id):
                await self.send_message(
                    chat_id,
                    "📤 To update the bot, open <b>Admin Panel → 📤 Bot Update</b> first, then send the file.")
            # Non-admin documents are ignored (Bot Update is admin only).
            return
        if not text:
            return
        # Emoji-prefixed menu buttons -> canonical labels for handlers
        # (old cached keyboards without emoji keep working too).
        text = {
            "📞 𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥": "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥",
            "👤 𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘": "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘",
            "💸 𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪": "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪",
            "🔢 𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥": "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
            "🎭 𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘": "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘",
            "💬 𝗦𝗨𝗣𝗣𝗢𝗥𝗧": "𝗦𝗨𝗣𝗣𝗢𝗥𝗧",
            "⚙️ Admin Panel": "Admin Panel",
        }.get(text, text)
        # Menu Customize: renamed button labels map to canonical handlers.
        _cust_now = self._menu_customize()
        for _k in _MENU_CANONICAL:
            if text == self._menu_button_label(_k, _cust_now):
                text = _MENU_CANONICAL[_k]
                break
        # A2Z renamed reply buttons keep their exact function.
        for _ak, _canon in (("cancel_btn", "Cancel"),
                            ("main_menu", "🏠 Main Menu"),
                            ("back_services", "⬅️ Back to Services")):
            if text == self._a2z_label(_ak) and text != _canon:
                text = _canon
                break

        # AI key paste (admin only): handled before anything logs the text.
        if self._user_state.get(user_id) == "awaiting_ai_api_key":
            if text in ("Admin Panel", "Back to Menu", "👑 Prime Hosters",
                        "🚂 Railway", "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘",
                        "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
                        "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "🏠 Main Menu") \
                    or text.startswith("/start") or _GET_NUMBER_PATTERN.match(text):
                # Admin navigated away instead of pasting: cancel quietly.
                self._user_state.pop(user_id, None)
                self._ai_key_pending.pop(user_id, None)
            elif self._is_admin(user_id):
                await self._handle_ai_key_input(
                    chat_id, user_id, text, message.get("message_id"))
                return
            else:
                self._user_state.pop(user_id, None)
                self._ai_key_pending.pop(user_id, None)
                return

        # Variables Manager name/value paste (admin only): handled before
        # anything logs the text; values are deleted inside the handler.
        if self._user_state.get(user_id) in ("awaiting_var_name",
                                              "awaiting_var_value"):
            if text in ("Admin Panel", "Back to Menu", "👑 Prime Hosters",
                        "🚂 Railway", "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘",
                        "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
                        "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "🏠 Main Menu") \
                    or text.startswith("/start") or _GET_NUMBER_PATTERN.match(text):
                # Admin navigated away instead of typing: cancel quietly.
                self._user_state.pop(user_id, None)
                self._var_pending.pop(user_id, None)
            elif self._is_admin(user_id):
                await self._handle_var_input(
                    chat_id, user_id, text, message.get("message_id"))
                return
            else:
                self._user_state.pop(user_id, None)
                self._var_pending.pop(user_id, None)
                return

        is_new_user = self.db.upsert_user(user_id, full_name, username)
        is_admin = self._is_admin(user_id)
        asyncio.create_task(asyncio.to_thread(self.db.log_action, user_id, full_name, username, text[:80]))

        if is_new_user and not is_admin and self.admin_ids:
            uname_str = f"@{html.escape(username)}" if username else "no username"
            started_at = datetime.datetime.now(BDT_TZ).strftime("%Y-%m-%d %H:%M BDT")
            await self._notify_admins(
                f"🆕 <b>New User Started Bot</b>\n"
                f"• <b>Name:</b> {html.escape(full_name)} ({uname_str})\n"
                f"• <b>ID:</b> <code>{user_id}</code>\n"
                f"• <b>Time:</b> <code>{started_at}</code>"
            )

        if not is_admin:
            if self.db.is_user_banned(user_id):
                await self.send_message(chat_id, self._text_header("banned"))
                return
            # Menu/start navigation is never flood-blocked (20 taps/min
            # silently killed every button for active users, 2026-12-22).
            _is_nav = text.startswith("/start") or bool(_GET_NUMBER_PATTERN.match(text)) or text in (
                "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
                "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Admin Panel",
                "🏠 Main Menu", "Main Menu", "Back to Menu", "Cancel") or text in {
                b["label"] for b in self._menu_customize()["custom"] if b["on"]}
            if not _is_nav and self._is_flooding(user_id, limit=60):
                return
            if self._is_maintenance():
                await self.send_message(
                    chat_id,
                    self._text_header("maintenance"),
                )
                return
            if not text.startswith("/myid") and not await self._is_group_member(user_id):
                await self._send_force_join_prompt(chat_id)
                return

        # Admin replying directly to a forwarded user message
        reply_to = message.get("reply_to_message")
        if is_admin and reply_to:
            target_uid = self._relay_map.get((int(chat_id), int(reply_to.get("message_id", 0))))
            if target_uid:
                ok = await self.send_message(
                    target_uid,
                    f"💬 <b>Admin Reply:</b>\n\n{html.escape(text)}",
                )
                status_msg = (
                    f"✅ Reply sent to <code>{target_uid}</code>."
                    if ok
                    else f"❌ Failed to send reply to <code>{target_uid}</code>."
                )
                await self.send_message(chat_id, status_msg)
                return

        # Stop any active live-traffic auto-updater when user navigates elsewhere
        if text not in _TRAFFIC_SERVICES and text not in ("Live Traffic", "𝗟𝗜𝗩𝗘 𝗥𝗔𝗗𝗔𝗥", "/traffic", "All Services"):
            self._stop_traffic_task(user_id)
        # Main-menu navigation also stops Prime Hosters Live Log / RAM
        # auto-refresh, so its edits never fight the user's buttons.
        if text.startswith("/start") or _GET_NUMBER_PATTERN.match(text) or text in (
            "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥",
            "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Admin Panel",
            "🏠 Main Menu", "Main Menu", "Back to Menu",
        ):
            self._stop_railway_log(user_id)
            _mt = self._railway_metrics_tasks.pop(user_id, None)
            if _mt is not None and not _mt.done():
                _mt.cancel()

        # Global navigation / cancel
        if text == "Cancel":
            prev_state = self._user_state.pop(user_id, None)
            self._stop_traffic_task(user_id)
            if is_admin and prev_state in (
                "awaiting_numbers",
                "awaiting_broadcast",
                "awaiting_ban_id",
                "awaiting_set_limit",
                "awaiting_set_rate",
                "awaiting_price_input",
                "awaiting_min_withdraw",
                "awaiting_lucky_code",
                "awaiting_number_timer",
                "awaiting_pin_reset",
                "awaiting_global_rate",
                "awaiting_user_rate",
                "awaiting_bot_notice",
                "awaiting_user_balance",
                "awaiting_user_lookup",
                "awaiting_dm_target",
                "awaiting_dm_text",
                "awaiting_delete_range",
                "awaiting_mk_url",
                "admin_hide_pick_service",
                "admin_hide_toggle_country",
                "addsvc_name",
                "addrange_service",
                "addrange_country",
                "addrange_range",
                "addrange_api",
                "addrange_confirm",
                "addrange_edit_range",
                "addrange_edit_confirm",
                "addrange_edit_name",
                "addrange_name_confirm",
                "addsvc_edit_name",
                "addsvc_name_confirm",
                "sajano_order",
                "text_edit_input",
                "wm_add_name","wm_edit_name","wm_add_confirm","wm_edit_confirm",
                "notice_edit","notice_edit_confirm","rate_edit","rate_edit_confirm",
                "ticket_reply","textedit_confirm_input","textedit_edit_confirm",
                "menucust_input",
                "awaiting_lookup_balance",
                "awaiting_lookup_message",
                "awaiting_bot_update",
            ):
                self._bot_update_pending.pop(user_id, None)
                await self.send_message(
                    chat_id,
                    "⚙️ <b>Admin Panel</b>\nCancelled.",
                    reply_markup=self._admin_kb(),
                )
                return
            if prev_state in ("awaiting_pin_new", "awaiting_pin_confirm"):
                await self._send_profile(chat_id, user_id, full_name, username, is_admin=is_admin)
                return
            if prev_state == "choosing_service_country":
                self._user_state[user_id] = "choosing_service"
                await self.send_message(
                    chat_id,
                    self._service_prompt_text(full_name),
                    reply_markup=self._user_service_keyboard(user_id=user_id),
                )
                return
            await self.send_message(
                chat_id,
                "🏠 <b>Main Menu</b>",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        if text in ("⬅️ Back to Services", "Back to Services"):
            self._user_state[user_id] = "choosing_service"
            prompt = self._service_prompt_text(full_name)
            req = self._user_number_count.get(user_id)
            if req:
                prompt = f"🔢 You will get <b>{req}</b> number(s).\n\n" + prompt
            await self.send_message(
                chat_id, prompt,
                reply_markup=self._user_service_keyboard(user_id=user_id),
            )
            return

        if text.startswith("/start") or text in ("Back to Menu", "🏠 Main Menu", "Main Menu"):
            self._user_state.pop(user_id, None)
            welcome_body = self._welcome_body_text(
                full_name, f"@{username}" if username else full_name)
            notice = self._get_bot_notice()
            if notice:
                welcome_body += f"\n\n📢 <b>Notice:</b>\n{html.escape(notice)}"
            if is_admin and self._miniapp_on() and not self.miniapp_url():
                welcome_body += ("\n\n📱 <b>Mini App:</b> public domain is not set, "
                                 "so OPEN APP is hidden. Generate a domain in "
                                 "hosting Settings → Networking, redeploy, then /start.")
            await self.send_message(
                chat_id,
                welcome_body,
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            self._schedule_miniapp_menu_button()
            inline_rows = self._welcome_inline_rows()
            mini_kb = self._miniapp_inline_keyboard()
            if mini_kb:
                inline_rows = inline_rows + mini_kb["inline_keyboard"]
            if inline_rows:
                await self.send_message(
                    chat_id,
                    "👑 <b>MR Prime Number</b> 👑\n━━━━━━━━━━━━━━\nTap a button below:",
                    reply_markup={"inline_keyboard": inline_rows},
                )
            return

        if text.startswith("/myid"):
            await self.send_message(
                chat_id,
                f"Your Telegram User ID: <code>{user_id}</code>",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        # Custom menu button tap (Menu Customize): link or text.
        _custom_btn = next((b for b in self._menu_customize()["custom"]
                            if b["on"] and text == b["label"]), None)
        if _custom_btn:
            self._user_state.pop(user_id, None)
            if _custom_btn["kind"] == "link":
                await self.send_message(
                    chat_id, f"🔗 <b>{html.escape(_custom_btn['label'])}</b>",
                    reply_markup={"inline_keyboard": [[
                        {"text": _custom_btn["label"], "url": _custom_btn["value"],
                         "style": _custom_btn.get("style") or "primary"}]]})
            else:
                await self.send_message(chat_id, html.escape(_custom_btn["value"]))
            return

        # Main-menu buttons always win over any pending flow (custom range,
        # support, PIN, admin typed input...). Otherwise a stale state can
        # swallow GET NUMBER and keep asking for custom input.
        if _GET_NUMBER_PATTERN.match(text) or text in (
            "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "My Profile", "/profile",
            "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "Withdraw", "/withdraw",
            "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "Custom Number", "/custom_number", "/search",
            "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "Fake Name", "/fakename",
            "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Support", "/support", "Admin Panel",
        ):
            self._user_state.pop(user_id, None)
            self._pin_new.pop(user_id, None)
            self._withdraw_method.pop(user_id, None)
            self._withdraw_amount.pop(user_id, None)
            self._withdraw_account.pop(user_id, None)

        # Multi-step state handling
        state = self._user_state.get(user_id)
        if state == "awaiting_numbers" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_bulk_add(chat_id, text, reply_markup=self._admin_kb())
            return

        if state == "awaiting_user_numbers":
            self._user_state.pop(user_id, None)
            await self._process_bulk_add(chat_id, text, reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin))
            return

        if state in ("awaiting_ivas_block_add",
                     "awaiting_ivas_block_remove") and is_admin:
            self._user_state.pop(user_id, None)
            await self._handle_ivas_block_input(
                chat_id, user_id, raw_text,
                "add" if state.endswith("_add") else "remove")
            return

        if state == "awaiting_broadcast" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_broadcast(chat_id, raw_text)
            return

        if state == "awaiting_ban_id" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_ban_toggle(chat_id, text)
            return

        if state == "awaiting_set_limit" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_set_limit(chat_id, text)
            return

        if state == "awaiting_set_rate" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_set_rate(chat_id, text)
            return

        if state == "awaiting_price_input" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_price_input(chat_id, user_id, text)
            return

        if state == "awaiting_min_withdraw" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_min_withdraw(chat_id, text)
            return

        if state == "awaiting_lucky_code" and is_admin and text not in ("Admin Panel", "Hide / Show", "🔘 Bot Switches", "Bot Switches",
                     "Lucky Code", "Number Timer", "🎨 Button Sajano", "✏️ Text Edit",
                     "➕ Add Range", "➕ Add Service / Range", "API Number", "API Providers", "Withdraw Methods",
                     "Stats", "Back to Menu", "👑 Prime Hosters", "🚂 Railway"):
            self._user_state.pop(user_id, None)
            await self._process_lucky_code(chat_id, text)
            return

        if state == "awaiting_number_timer" and is_admin and text not in ("Admin Panel", "Hide / Show", "🔘 Bot Switches", "Bot Switches",
                     "Lucky Code", "Number Timer", "🎨 Button Sajano", "✏️ Text Edit",
                     "➕ Add Range", "➕ Add Service / Range", "API Number", "API Providers", "Withdraw Methods",
                     "Stats", "Back to Menu", "👑 Prime Hosters", "🚂 Railway"):
            self._user_state.pop(user_id, None)
            await self._process_number_timer(chat_id, text)
            return

        if state == "awaiting_global_rate" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_global_rate(chat_id, text)
            return

        if state == "awaiting_user_rate" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_user_rate(chat_id, text)
            return

        if state == "awaiting_mk_url" and is_admin:
            self._user_state.pop(user_id, None)
            new_url = self.mk.set_base_url(text)
            self.mk_api_base = new_url
            self.db.set_setting("mk_api_base_url", new_url)
            self._mk_consecutive_failures = 0
            await self.send_message(
                chat_id,
                f"✅ <b>MK Base URL updated:</b>\n<code>{html.escape(new_url)}</code>",
                reply_markup=self._admin_kb(),
            )
            return

        if state == "awaiting_bot_notice" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_bot_notice(chat_id, text)
            return

        if state == "awaiting_user_balance" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_user_balance(chat_id, text)
            return

        if state == "awaiting_user_lookup" and is_admin:
            self._user_state.pop(user_id, None)
            await self._process_user_lookup(chat_id, text)
            return

        if state == "awaiting_lookup_balance" and is_admin:
            target_uid = self._lookup_target.get(user_id, 0)
            expr = text.strip().replace(" ", "")
            try:
                if expr.startswith("="):
                    mode, amount = "set", float(expr[1:])
                elif expr[:1] in ("+", "-"):
                    mode, amount = "add", float(expr)
                else:
                    raise ValueError
            except ValueError:
                await self.send_message(
                    chat_id,
                    "⚠️ Format: <code>+10</code> add, <code>-5</code> remove, <code>=50</code> set exact. Abar dao:",
                    reply_markup=cancel_keyboard(),
                )
                return
            self._user_state.pop(user_id, None)
            old_bal = self.db.get_user_balance(target_uid)
            new_bal = self.db.adjust_user_balance(target_uid, mode, amount)
            if new_bal is None:
                await self.send_message(chat_id, "⚠️ User pawa gelo na.", reply_markup=self._admin_kb())
                return
            bal_str = f"{new_bal:g}" if round(new_bal, 2) == round(new_bal, 1) else f"{new_bal:.2f}"
            await self.send_message(
                chat_id,
                f"✅ Balance updated. 💰 New Balance: <b>{bal_str} tk</b>",
                reply_markup=self._admin_kb(),
            )
            if mode == "add" and amount > 0:
                amt_str = f"{amount:g}" if round(amount, 2) == round(amount, 1) else f"{amount:.2f}"
                unlock_line = ""
                if old_bal < WITHDRAW_UNLOCK_BALANCE <= new_bal:
                    unlock_line = "\n━━━━━━━━━━━━━━\n🎉 <b>Withdraw Unlocked!</b>\nThe WITHDRAW button is now in your menu below 👇"
                await self.send_message(
                    target_uid,
                    self._text_header("bonus_added", amount=amt_str, balance=bal_str) + f"\n🎁 Admin added <b>+{amt_str} tk</b> to your balance.\n💰 <b>Balance:</b> <code>{bal_str} tk</code>{unlock_line}",
                    reply_markup=self._user_menu_keyboard(target_uid),
                )
            await self._send_user_tab(chat_id, target_uid, "action")
            return

        if state == "awaiting_lookup_message" and is_admin:
            self._user_state.pop(user_id, None)
            target_uid = self._lookup_target.get(user_id, 0)
            ok = await self.send_message(
                target_uid,
                f"💬 <b>Message from Admin:</b>\n\n{html.escape(raw_text)}",
            ) if target_uid else None
            await self.send_message(
                chat_id,
                f"✅ Message sent to <code>{target_uid}</code>." if ok else f"❌ Failed to send to <code>{target_uid}</code>.",
                reply_markup=self._admin_kb(),
            )
            if target_uid:
                await self._send_user_tab(chat_id, target_uid, "action")
            return

        if state == "awaiting_dm_target" and is_admin:
            if not text.lstrip("-").isdigit():
                await self.send_message(
                    chat_id,
                    "⚠️ Invalid User ID. Send a numeric User ID (e.g. <code>123456789</code>) or tap <b>Cancel</b>:",
                    reply_markup=cancel_keyboard(),
                )
                return
            self._dm_target[user_id] = int(text)
            self._user_state[user_id] = "awaiting_dm_text"
            await self.send_message(
                chat_id,
                f"✉️ Now send the message for user <code>{text}</code>:",
                reply_markup=cancel_keyboard(),
            )
            return

        if state == "awaiting_dm_text" and is_admin:
            self._user_state.pop(user_id, None)
            target_uid = self._dm_target.pop(user_id, 0)
            if target_uid:
                ok = await self.send_message(
                    target_uid,
                    f"💬 <b>Message from Admin:</b>\n\n{html.escape(text)}",
                )
                await self.send_message(
                    chat_id,
                    f"✅ Message sent to <code>{target_uid}</code>." if ok else f"❌ Failed to send to <code>{target_uid}</code>.",
                    reply_markup=self._admin_kb(),
                )
            return

        if state == "awaiting_delete_range" and is_admin:
            self._user_state.pop(user_id, None)
            deleted = self.db.delete_range(text)
            await self.send_message(
                chat_id,
                f"🗑 Deleted <b>{deleted}</b> numbers from range <b>{html.escape(text)}</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        if state == "awaiting_support_msg":
            self._user_state.pop(user_id, None)
            if self.admin_ids:
                uname_str = f"@{html.escape(username)}" if username else "no username"
                ticket = self._create_ticket(user_id, full_name, username, raw_text)
                refs = await self._notify_admins(
                    f"🎫 <b>Support Ticket #{ticket['id']}</b>\n"
                    f"👤 {html.escape(full_name)} ({uname_str})\n"
                    f"🆔 <code>{user_id}</code>\n\n"
                    f"{html.escape(text)}\n\n"
                    f"<i>↩️ Reply to this message, or tap Open Ticket.</i>",
                    reply_markup={"inline_keyboard": [[{"text": f"🎫 Open Ticket #{ticket['id']}", "callback_data": f"ticket_detail:{ticket['id']}", "style": "success"}]]},
                )
                for aid, mid in refs:
                    self._relay_map[(aid, mid)] = user_id
                await self.send_message(
                    chat_id,
                    f"✅ <b>Support Ticket #{ticket['id']} created.</b>\nStatus: 🟢 Open\nAdmin will reply here soon.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            else:
                await self.send_message(
                    chat_id,
                    "⚠️ Support is currently unavailable.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            return

        if state == "awaiting_pin_new":
            pin = text.strip()
            if not (pin.isdigit() and len(pin) == 4):
                await self.send_message(
                    chat_id,
                    "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n⚠️ PIN must be <b>4 digits</b>, for example <code>1234</code>. Please type it again:",
                    reply_markup=cancel_keyboard(),
                )
                return
            self._pin_new[user_id] = pin
            self._user_state[user_id] = "awaiting_pin_confirm"
            await self.send_message(
                chat_id,
                "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n🔐 Type the same PIN again to confirm:",
                reply_markup=cancel_keyboard(),
            )
            return

        if state == "awaiting_pin_confirm":
            pin = text.strip()
            if pin != self._pin_new.pop(user_id, ""):
                self._user_state.pop(user_id, None)
                await self.send_message(
                    chat_id,
                    "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n❌ PIN did not match. Please try again from My Profile.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
                return
            self._user_state.pop(user_id, None)
            self.db.set_withdraw_pin(user_id, pin)
            await self.send_message(
                chat_id,
                "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n✅ <b>PIN set successfully!</b>\nYour PIN will be required for every withdraw request.",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        if state == "awaiting_pin_reset" and is_admin:
            self._user_state.pop(user_id, None)
            target = text.strip().lstrip("@")
            if not target.isdigit():
                await self.send_message(
                    chat_id,
                    "⚠️ User ID number pathao, jemon <code>123456789</code>",
                    reply_markup=self._admin_kb(),
                )
                return
            target_id = int(target)
            if not self.db.reset_withdraw_pin(target_id):
                await self.send_message(
                    chat_id,
                    f"⚠️ User <code>{target_id}</code> pawa gelo na.",
                    reply_markup=self._admin_kb(),
                )
                return
            await self.send_message(
                chat_id,
                f"✅ User <code>{target_id}</code> er Withdraw PIN reset kore dilam.",
                reply_markup=self._admin_kb(),
            )
            try:
                await self.send_message(
                    target_id,
                    "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n🔐 Admin has reset your Withdraw PIN.\nPlease set a new PIN from My Profile → Set / Change Withdraw PIN.",
                )
            except Exception:
                pass
            return

        if state == "awaiting_withdraw_amount":
            method = self._withdraw_method.get(user_id, "bKash")
            bal = round(self.db.get_user_balance(user_id), 2)
            min_wd = self._get_min_withdraw()
            cancel_inline = self._withdraw_step_keyboard()
            try:
                amt = round(float(text.strip()), 2)
            except ValueError:
                await self.send_message(
                    chat_id,
                    "⚠️ Invalid amount. Please enter a numeric amount (e.g. <code>200</code>):",
                    reply_markup=cancel_inline,
                )
                return
            if amt < min_wd:
                await self.send_message(
                    chat_id,
                    f"⚠️ Minimum withdraw is <code>{min_wd:.1f} ৳</code>. Enter an amount >= {min_wd:g}:",
                    reply_markup=cancel_inline,
                )
                return
            if amt > bal:
                await self.send_message(
                    chat_id,
                    f"⚠️ Insufficient balance. Your balance is <code>{bal:.2f} ৳</code>. Enter a valid amount:",
                    reply_markup=cancel_inline,
                )
                return
            self._withdraw_amount[user_id] = amt
            self._user_state[user_id] = "awaiting_withdraw_number"
            amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
            await self.send_message(
                chat_id,
                (
                    f"💳 <b>{html.escape(method)} Withdrawal</b>\n"
                    f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n\n"
                    f"📱 Enter your <b>{html.escape(method)} Number / Account ID</b>:"
                ),
                reply_markup=cancel_inline,
            )
            return

        if state == "awaiting_withdraw_number":
            account = text.strip()
            if self.db.has_withdraw_pin(user_id):
                self._withdraw_account[user_id] = account
                self._user_state[user_id] = "awaiting_withdraw_pin"
                method = self._withdraw_method.get(user_id, "bKash")
                amt = self._withdraw_amount.get(user_id, 0.0)
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                await self.send_message(
                    chat_id,
                    (
                        f"💳 <b>{html.escape(method)} Withdrawal</b>\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n\n"
                        "🔐 Please type your <b>Withdraw PIN</b>:"
                    ),
                    reply_markup=self._withdraw_step_keyboard(),
                )
                return
            self._user_state.pop(user_id, None)
            method = self._withdraw_method.pop(user_id, "bKash")
            amt = self._withdraw_amount.pop(user_id, 0.0)
            min_wd = self._get_min_withdraw()
            amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
            if self.admin_ids and amt >= min_wd:
                wd_id = self.db.create_withdraw_request(user_id, full_name, username, method, amt, account)
                uname_str = f"@{html.escape(username)}" if username else "no username"
                bal = round(self.db.get_user_balance(user_id), 2)
                bal_str = f"{bal:.2f}" if round(bal, 2) != round(bal, 1) else f"{bal:.1f}"
                admin_kb = {
                    "inline_keyboard": [
                        [
                            {
                                "text": "✅ Approve",
                                "callback_data": f"wd_approve:{wd_id}",
                                "style": "success",
                            },
                            {
                                "text": "❌ Reject",
                                "callback_data": f"wd_reject:{wd_id}",
                                "style": "danger",
                            },
                        ]
                    ]
                }
                await self._notify_admins(
                    f"💸 <b>NEW WITHDRAWAL REQUEST #{wd_id}</b>\n\n"
                    f"👤 <b>Name:</b> {html.escape(full_name)} ({uname_str})\n"
                    f"🆔 <b>User ID:</b> <code>{user_id}</code>\n"
                    f"💳 <b>Method:</b> {html.escape(method)}\n"
                    f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                    f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n"
                    f"💰 <b>Current Balance:</b> <code>{bal_str} ৳</code>",
                    reply_markup=admin_kb,
                )
                await self.send_message(
                    chat_id,
                    (
                        self._text_header("withdraw_success", method=method, amount=amt_str, account=account) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n"
                        "⏳ <b>Status:</b> Pending"
                    ),
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            else:
                await self.send_message(
                    chat_id,
                    "⚠️ Withdraw is currently unavailable.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            return

        if state == "awaiting_withdraw_pin":
            ok, reason = self.db.check_withdraw_pin(user_id, text.strip())
            if not ok:
                if reason.startswith("locked:"):
                    mins = reason.split(":", 1)[1]
                    self._user_state.pop(user_id, None)
                    self._withdraw_method.pop(user_id, None)
                    self._withdraw_amount.pop(user_id, None)
                    self._withdraw_account.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._text_header("pin_locked", minutes=mins),
                        reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                    )
                else:
                    left = reason.split(":", 1)[1] if ":" in reason else "?"
                    await self.send_message(
                        chat_id, self._text_header("pin_wrong", left=left),
                        reply_markup=self._withdraw_step_keyboard(),
                    )
                return
            # PIN ok: fall through to submit with stored details.
            self._user_state[user_id] = "awaiting_withdraw_number"
            text = self._withdraw_account.pop(user_id, "")
            # Temporarily clear PIN requirement by submitting directly below.
            method = self._withdraw_method.pop(user_id, "bKash")
            amt = self._withdraw_amount.pop(user_id, 0.0)
            account = text
            self._user_state.pop(user_id, None)
            min_wd = self._get_min_withdraw()
            amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
            if self.admin_ids and amt >= min_wd:
                wd_id = self.db.create_withdraw_request(user_id, full_name, username, method, amt, account)
                uname_str = f"@{html.escape(username)}" if username else "no username"
                bal = round(self.db.get_user_balance(user_id), 2)
                bal_str = f"{bal:.2f}" if round(bal, 2) != round(bal, 1) else f"{bal:.1f}"
                admin_kb = {"inline_keyboard": [[
                    {"text": "✅ Approve", "callback_data": f"wd_approve:{wd_id}", "style": "success"},
                    {"text": "❌ Reject", "callback_data": f"wd_reject:{wd_id}", "style": "danger"},
                ]]}
                await self._notify_admins(
                    f"💸 <b>NEW WITHDRAWAL REQUEST #{wd_id}</b>\n\n"
                    f"👤 <b>Name:</b> {html.escape(full_name)} ({uname_str})\n"
                    f"🆔 <b>User ID:</b> <code>{user_id}</code>\n"
                    f"💳 <b>Method:</b> {html.escape(method)}\n"
                    f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                    f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n"
                    f"💰 <b>Current Balance:</b> <code>{bal_str} ৳</code>",
                    reply_markup=admin_kb,
                )
                await self.send_message(
                    chat_id,
                    (
                        self._text_header("withdraw_success", method=method, amount=amt_str, account=account) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n"
                        "⏳ <b>Status:</b> Pending"
                    ),
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            else:
                await self.send_message(
                    chat_id,
                    "⚠️ Withdraw is currently unavailable.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            return

        if state == "menucust_input" and is_admin:
            sess = self._menucust.get(user_id) or {}
            action = sess.get("action")
            msg_id = sess.get("msg")
            cust = self._menu_customize()
            def _cancel_cb():
                if action == "a2z_rename":
                    return f"menubtn_a2z_detail:{sess.get('key')}"
                if action == "svc_rename":
                    return f"sajano_svccolor:{sess.get('idx', 0)}"
                if action == "cty_rename":
                    return f"sajano_color_svc:{sess.get('svc_idx', 0)}"
                if action == "rename":
                    return f"menubtn_detail:{sess.get('key')}"
                if action in ("extra_rename", "extra_edit_value"):
                    return f"menubtn_extra:{sess.get('which')}:{sess.get('idx')}"
                return f"menubtn_{sess.get('which', 'custom')}"
            async def _bad(msg):
                await self.send_message(
                    chat_id, msg,
                    reply_markup={"inline_keyboard": [[
                        {"text": "❌ Cancel", "callback_data": _cancel_cb(),
                         "style": "danger"}]]})
            if text in ("Admin Panel", "🏠 Main Menu", "Main Menu", "Cancel"):
                self._user_state.pop(user_id, None)
                self._menucust.pop(user_id, None)
                await self._send_manage_buttons(chat_id, user_id)
                return
            if action == "rename":
                name = raw_text
                if not self._valid_menu_label(name):
                    await _bad("⚠️ Please type a valid button name (1–40 characters, "
                               "no leading/trailing space). Emoji and symbols are OK.")
                    return
                key = sess["key"]
                sess.update({"action": "rename_confirm", "name": name})
                self._menucust[user_id] = sess
                _item = (cust.get("labels") or {}).get(key) or {}
                _icon = str(_item.get("icon") or "")
                _base_icon = {k: l for k, l, _s in _MENU_ALL_BUTTONS}[key].partition(" ")[0]
                _final = f"{_icon or _base_icon} {name}"
                await self._show(
                    chat_id,
                    f"✏️ <b>Rename Button</b>\n\nOld: <b>{html.escape(self._menu_button_label(key, cust))}</b>\n"
                    f"New: <b>{html.escape(_final)}</b>\n"
                    "It will show exactly like this.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm", "callback_data": "menucust_confirm",
                         "style": "success"},
                        {"text": "❌ Cancel", "callback_data": f"menubtn_detail:{key}",
                         "style": "danger"}]]}, msg_id)
                return
            if action in ("a2z_rename", "svc_rename", "cty_rename"):
                name = raw_text
                if not self._valid_exact_label(name, 40):
                    await _bad("⚠️ Please type a valid button name (1–40 characters, "
                               "no leading/trailing space). Emoji and symbols are OK.")
                    return
                if action == "a2z_rename":
                    key = sess["key"]
                    sess.update({"action": "a2z_rename_confirm", "name": name})
                    _icon = str(self._a2z_cfg(key).get("icon") or "")
                    _final = f"{_icon} {name}" if _icon else name
                    _old_label = self._a2z_label(key)
                    _cancel = f"menubtn_a2z_detail:{key}"
                elif action == "cty_rename":
                    sess.update({"action": "cty_rename_confirm", "name": name})
                    _icon = str((self._a2z().get("cty_display") or {}).get(
                        sess.get("ckey") or "", {}).get("icon") or "")
                    _final = f"{_icon} {name}" if _icon else name
                    _old_label = str(sess.get("label") or "")
                    _cancel = f"sajano_color_svc:{sess.get('svc_idx', 0)}"
                else:
                    svc = sess["service"]
                    sess.update({"action": "svc_rename_confirm", "name": name})
                    _final = f"{self._service_icon(svc)} {name}"
                    _old_label = f"{self._service_icon(svc)} {self._svc_display_name(svc)}"
                    _cancel = f"sajano_svccolor:{sess.get('idx', 0)}"
                self._menucust[user_id] = sess
                await self._show(
                    chat_id,
                    f"✏️ <b>Rename Button</b>\n\nOld: <b>{html.escape(_old_label)}</b>\n"
                    f"New: <b>{html.escape(_final)}</b>\n"
                    "It will show exactly like this. Function stays the same.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm", "callback_data": "menucust_confirm",
                         "style": "success"},
                        {"text": "❌ Cancel", "callback_data": _cancel,
                         "style": "danger"}]]}, msg_id)
                return
            if action == "extra_label":
                label = raw_text
                if not self._valid_menu_label(label):
                    await _bad("⚠️ Please type a valid button label (1–40 characters, "
                               "no leading/trailing space). Emoji and symbols are OK.")
                    return
                which = sess["which"]
                if label.lower() in {b["label"].lower() for b in cust[which]}:
                    await _bad("⚠️ This button label already exists.")
                    return
                sess["label"] = label
                self._menucust[user_id] = sess
                await self._show(
                    chat_id,
                    f"➕ <b>{html.escape(label)}</b>\n\nWhat will this button do?",
                    {"inline_keyboard": [[
                        {"text": "🔗 Open Link",
                         "callback_data": f"menubtn_extra_kind:{which}:link",
                         "style": "primary"},
                        {"text": "💬 Show Text",
                         "callback_data": f"menubtn_extra_kind:{which}:text",
                         "style": "success"}],
                        [{"text": "❌ Cancel", "callback_data": f"menubtn_{which}",
                          "style": "danger"}]]}, msg_id)
                return
            if action == "extra_value":
                value = raw_text
                if not self._valid_button_value(sess.get("kind", "text"), value):
                    await _bad("⚠️ Invalid value. Links must start with "
                               "<code>https://</code>; text must be 1–1000 characters.")
                    return
                sess.update({"action": "extra_add_confirm", "value": value})
                self._menucust[user_id] = sess
                await self._show(
                    chat_id,
                    f"➕ <b>Add Button</b>\n\nLabel: <b>{html.escape(sess['label'])}</b>\n"
                    f"Type: <b>{sess['kind']}</b>\nValue: <code>{html.escape(value)}</code>\n"
                    "Status: ✅ ON",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm", "callback_data": "menucust_confirm",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"menubtn_{sess['which']}",
                         "style": "danger"}]]}, msg_id)
                return
            if action in ("extra_rename", "extra_edit_value"):
                which, idx = sess["which"], sess["idx"]
                if not (0 <= idx < len(cust[which])):
                    self._user_state.pop(user_id, None)
                    await self._send_extra_buttons(chat_id, user_id, which)
                    return
                if action == "extra_rename":
                    label = raw_text
                    if not self._valid_menu_label(label):
                        await _bad("⚠️ Please type a valid button label (1–40 characters, "
                                   "no leading/trailing space). Emoji and symbols are OK.")
                        return
                    sess.update({"action": "extra_rename_confirm", "label": label})
                    preview = f"Old: <b>{html.escape(cust[which][idx]['label'])}</b>\nNew: <b>{html.escape(label)}</b>"
                else:
                    value = raw_text
                    if not self._valid_button_value(cust[which][idx]["kind"], value):
                        await _bad("⚠️ Invalid value. Links must start with <code>https://</code>.")
                        return
                    sess.update({"action": "extra_value_confirm", "value": value})
                    preview = f"New value: <code>{html.escape(value)}</code>"
                self._menucust[user_id] = sess
                await self._show(
                    chat_id, f"✏️ <b>Edit Button</b>\n\n{preview}",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm", "callback_data": "menucust_confirm",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"menubtn_extra:{which}:{idx}",
                         "style": "danger"}]]}, msg_id)
                return
            self._user_state.pop(user_id, None)
            await self._send_manage_buttons(chat_id, user_id)
            return

        if state == "text_edit_input" and is_admin:
            key = (self._textedit.get(user_id) or {}).get("key")
            if text in ("Admin Panel", "✏️ Text Edit") or key not in self._TEXT_ITEMS:
                self._user_state.pop(user_id, None)
                await self._send_textedit_home(chat_id, user_id)
                return
            label, default, placeholders = self._TEXT_ITEMS[key]
            if len(raw_text) > 3500:
                await self.send_message(
                    chat_id, "⚠️ Text is too long (max 3500 characters). "
                             "Nothing was changed — type a shorter text.")
                return
            self._tools[user_id] = {"text_key": key, "text_new": raw_text}
            self._user_state[user_id] = "textedit_edit_confirm"
            await self._show(chat_id,
                f"✏️ <b>{html.escape(label)}</b>\n\n"
                f"<b>New (exactly as typed):</b>\n<pre>{html.escape(raw_text)}</pre>\n"
                f"Placeholder: {html.escape(placeholders)}",
                {"inline_keyboard": [[
                    {"text": "✅ Confirm", "callback_data": f"textedit_edit_confirm:{key}", "style": "success"},
                    {"text": "❌ Cancel", "callback_data": f"textedit_item:{key}", "style": "danger"}]]})
            return
            self._user_state.pop(user_id, None)
            self.db.set_setting(f"text_custom:{key}", raw_text)
            await self._send_textedit_item(
                chat_id, user_id, key,
                note=f"✅ <b>{html.escape(self._TEXT_ITEMS[key][0])}</b> save hoye geche — "
                     "user side e ekhon thekei notun lekha dekhabe (realtime).")
            return

        if state in ("wm_add_name", "wm_edit_name", "notice_edit",
                     "rate_edit", "ticket_reply", "textedit_confirm_input") and is_admin:
            _escape = ("Admin Panel", "🏠 Main Menu", "Main Menu", "Back to Menu",
                       "Withdraw Methods", "🔌 API Control", "API Control",
                       "API Providers", "API Number", "📢 Notice", "Set Notice",
                       "🎨 Button Sajano", "Set Rate", "Stats",
                       "🎫 Support Tickets", "Support Tickets", "Users List",
                       "👑 Admin Sajano", "Admin Sajano")
            if text in _escape:
                self._user_state.pop(user_id, None)
                self._tools.pop(user_id, None)
                # fall through to the menu handlers below
            elif state in ("wm_add_name", "wm_edit_name"):
                sess = self._tools.get(user_id) or {}
                name = raw_text
                methods = self._withdraw_methods()
                idx = sess.get("wm_idx")
                cancel_cb = (f"wm_detail:{idx}" if state == "wm_edit_name"
                             and isinstance(idx, int) else "wm_list")
                if not self._valid_method_name(name):
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid method name, for example "
                        "<code>Upay</code> or <code>CellFin</code>.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel", "callback_data": cancel_cb,
                             "style": "danger"}]]})
                    return
                others = [m for j, m in enumerate(methods)
                          if not (state == "wm_edit_name" and j == idx)]
                if name.lower() in {m.lower() for m in others}:
                    await self.send_message(
                        chat_id,
                        f"⚠️ <b>{html.escape(name)}</b> already exists. "
                        "Please use a different method name.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel", "callback_data": cancel_cb,
                             "style": "danger"}]]})
                    return
                sess["wm_new_name"] = name
                self._tools[user_id] = sess
                if state == "wm_add_name":
                    self._user_state[user_id] = "wm_add_confirm"
                    await self._show(
                        chat_id,
                        "➕ <b>Add Withdraw Method</b>\n\n"
                        f"Name: <b>{html.escape(name)}</b>\n"
                        "Status: 🚫 OFF\n"
                        "Turn it ON after adding so users can see it.",
                        {"inline_keyboard": [[
                            {"text": "✅ Confirm", "callback_data": "wm_add_confirm",
                             "style": "success"},
                            {"text": "❌ Cancel", "callback_data": "wm_list",
                             "style": "danger"}]]},
                        sess.get("wm_msg"))
                else:
                    if not isinstance(idx, int) or not (0 <= idx < len(methods)):
                        self._user_state.pop(user_id, None)
                        await self._send_wm_list(chat_id, user_id)
                        return
                    self._user_state[user_id] = "wm_edit_confirm"
                    await self._show(
                        chat_id,
                        "✏️ <b>Edit Method Name</b>\n\n"
                        f"Old: <b>{html.escape(methods[idx])}</b> → "
                        f"New: <b>{html.escape(name)}</b>\n"
                        "Its ON/OFF state will stay the same.",
                        {"inline_keyboard": [[
                            {"text": "✅ Confirm",
                             "callback_data": f"wm_edit_confirm:{idx}",
                             "style": "success"},
                            {"text": "❌ Cancel",
                             "callback_data": f"wm_detail:{idx}",
                             "style": "danger"}]]},
                        sess.get("wm_msg"))
                return
            elif state == "notice_edit":
                sess = self._tools.get(user_id) or {}
                new_text = raw_text
                if len(new_text) > 1000:
                    await self.send_message(
                        chat_id, "⚠️ Notice is too long (max 1000 characters). "
                                 "Nothing was changed.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel", "callback_data": "notice_page",
                             "style": "danger"}]]})
                    return
                if not new_text.strip():
                    await self.send_message(
                        chat_id, "⚠️ Please type the notice text.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel", "callback_data": "notice_page",
                             "style": "danger"}]]})
                    return
                sess["notice_new"] = new_text
                self._tools[user_id] = sess
                self._user_state[user_id] = "notice_edit_confirm"
                old = self._notice_text_raw() or "None"
                await self._show(
                    chat_id,
                    "✏️ <b>Edit Notice</b>\n\n"
                    f"Old: {html.escape(old)}\n\n"
                    f"New: 📢 {html.escape(new_text)}\n\n"
                    "The notice will turn ON and show under the welcome message.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm", "callback_data": "notice_edit_confirm",
                         "style": "success"},
                        {"text": "❌ Cancel", "callback_data": "notice_page",
                         "style": "danger"}]]},
                    sess.get("notice_msg"))
                return
            elif state == "rate_edit":
                sess = self._tools.get(user_id) or {}
                idx = sess.get("rate_idx")
                country = sess.get("rate_country") or ""
                try:
                    rate = float(text.strip())
                    if rate < 0 or rate > 1000:
                        raise ValueError
                except ValueError:
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid rate, for example <code>1</code> "
                        "or <code>0.5</code>.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"rate_detail:{idx}",
                             "style": "danger"}]]})
                    return
                sess["rate_new"] = rate
                self._tools[user_id] = sess
                self._user_state[user_id] = "rate_edit_confirm"
                user_r, prov_r, profit = self._rate_values(country)
                await self._show(
                    chat_id,
                    f"✏️ <b>Edit Rate — {html.escape(country)}</b>\n\n"
                    f"Old: <b>{user_r} tk</b> → New: <b>{rate:g} tk</b>\n"
                    f"Provider: {prov_r} tk\n"
                    "Users will earn the new rate per OTP code.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm",
                         "callback_data": f"rate_edit_confirm:{idx}",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"rate_detail:{idx}",
                         "style": "danger"}]]},
                    sess.get("rate_msg"))
                return
            elif state == "ticket_reply":
                sess = self._tools.get(user_id) or {}
                ticket_id = sess.get("ticket_id")
                t = self._get_ticket(int(ticket_id)) if ticket_id else None
                self._user_state.pop(user_id, None)
                if not t:
                    await self._send_ticket_list(chat_id, user_id)
                    return
                reply_text = raw_text
                if len(reply_text) > 2000:
                    await self.send_message(
                        chat_id, "⚠️ Reply is too long (max 2000 characters). "
                                 "Nothing was sent.")
                    return
                replies = list(t.get("replies") or [])
                replies.append({"from": "admin", "text": reply_text,
                                "at": int(time.time())})
                self._update_ticket(int(ticket_id), replies=replies)
                ok = await self.send_message(
                    int(t["user_id"]),
                    f"🎫 <b>Support Ticket #{ticket_id} — Admin Reply:</b>\n\n"
                    f"{html.escape(reply_text)}",
                    reply_markup={"inline_keyboard": [[
                        {"text": f"🎫 View Ticket #{ticket_id}",
                         "callback_data": f"myticket:{ticket_id}",
                         "style": "primary"}]]})
                await self._send_ticket_detail(
                    chat_id, user_id, int(ticket_id),
                    message_id=sess.get("ticket_msg"),
                    note=("✅ <b>Reply sent to the user.</b>" if ok
                          else "⚠️ Reply saved, but sending to the user failed."))
                return
            elif state == "textedit_confirm_input":
                sess = self._tools.get(user_id) or {}
                key = sess.get("text_key")
                if key not in self._TEXT_ITEMS:
                    self._user_state.pop(user_id, None)
                    await self._send_textedit_home(chat_id, user_id)
                    return
                if len(raw_text) > 3500:
                    await self.send_message(
                        chat_id, "⚠️ Text is too long (max 3500 characters). "
                                 "Nothing was changed.")
                    return
                sess["text_new"] = raw_text
                self._tools[user_id] = sess
                self._user_state[user_id] = "textedit_edit_confirm"
                label, default, placeholders = self._TEXT_ITEMS[key]
                current = self._custom_text(key) or default
                await self._show(
                    chat_id,
                    f"✏️ <b>{html.escape(label)}</b>\n\n"
                    f"<b>New (exactly as typed):</b>\n<pre>{html.escape(raw_text)}</pre>\n"
                    f"Placeholder: {html.escape(placeholders)}",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm",
                         "callback_data": f"textedit_edit_confirm:{key}",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"textedit_item:{key}",
                         "style": "danger"}]]},
                    sess.get("text_msg"))
                return

        if state == "sajano_order" and is_admin:
            if text in ("Admin Panel", "Back to Admin", "🎨 Button Sajano", "Cancel"):
                self._user_state.pop(user_id, None)
                await self._send_sajano_home(chat_id, user_id)
                return
            svc = (self._sajano.get(user_id) or {}).get("service") or "Instagram"
            btns = self._collect_country_buttons(svc)
            pairs = re.findall(r"([A-Za-z][A-Za-z ]*?)\s+(\d+)", text)
            picked = []
            for name, num in sorted(pairs, key=lambda t: int(t[1])):
                key = name.strip().lower()
                for b in btns:
                    label = re.sub(r"[^A-Za-z ]", "", b["text"]).strip().lower()
                    if b["key"].split("|", 1)[0] == key or label == key or key in label:
                        if b["key"] not in picked:
                            picked.append(b["key"])
                        break
            if not picked:
                await self.send_message(
                    chat_id,
                    "⚠️ Bujhlam na. Eivabe likho: <code>Nigeria 1, Burundi 2</code>",
                )
                return
            rest = [b["key"] for b in btns if b["key"] not in picked]
            self._save_sajano_order(svc, picked + rest)
            await self._send_sajano_order(
                chat_id, user_id, svc,
                note=f"✅ <b>{html.escape(svc)}</b> order save hoye geche — user side e realtime dekhabe.")
            return

        if state == "addsvc_name" and is_admin:
            if text in ("Admin Panel", "Back to Admin", "➕ Add Range",
                        "➕ Add Service / Range"):
                self._user_state.pop(user_id, None)
                # fall through to the handlers below
            else:
                name = raw_text
                prompt_id = self._addsvc_msg.pop(user_id, None)
                if (not self._valid_exact_label(name, 40) or "|" in name):
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid service name, for example "
                        "<code>WhatsApp</code> or <code>Roblox</code>.",
                        reply_markup=cancel_keyboard(),
                    )
                    if prompt_id:
                        self._addsvc_msg[user_id] = prompt_id
                    return
                if name.lower() in ("all platforms", "all", "other") or \
                        name.lower() in {x.lower() for x in self._all_services()}:
                    self._user_state.pop(user_id, None)
                    await self._send_my_services(
                        chat_id, user_id, message_id=prompt_id,
                        note=f"⚠️ <b>{html.escape(name)}</b> already exists. "
                             "Please use a different service name.")
                    return
                names = self._manual_services()
                names.append(name)
                self._save_manual_services(names)
                self._user_state.pop(user_id, None)
                await self._send_my_services(
                    chat_id, user_id, message_id=prompt_id,
                    note=f"✅ <b>{self._service_icon(name)} {html.escape(name)}</b> added. "
                         "It is <b>OFF (hidden)</b> now — turn it ON here or in "
                         "Hide / Show, then add a range under it.")
                return

        if state == "addsvc_edit_name" and is_admin:
            sess = self._addrange.get(user_id) or {}
            idx = sess.get("svc_idx")
            names = self._manual_services()
            if text in ("Admin Panel", "Back to Admin", "🏠 Main Menu", "Main Menu"):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                # fall through to menu handlers below
            elif not isinstance(idx, int) or not (0 <= idx < len(names)):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                await self._send_my_services(chat_id, user_id)
                return
            else:
                name = raw_text
                if (not self._valid_exact_label(name, 40) or "|" in name):
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid service name, for example "
                        "<code>WhatsApp</code>.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addsvc_detail:{idx}",
                             "style": "danger"}]]},
                    )
                    return
                old = names[idx]
                others = {x.lower() for x in self._all_services()
                          if x.lower() != old.lower()}
                if name.lower() in ("all platforms", "all", "other") or \
                        name.lower() in others:
                    await self.send_message(
                        chat_id,
                        f"⚠️ <b>{html.escape(name)}</b> already exists. "
                        "Please use a different service name.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addsvc_detail:{idx}",
                             "style": "danger"}]]},
                    )
                    return
                sess["svc_new_name"] = name
                self._addrange[user_id] = sess
                self._user_state[user_id] = "addsvc_name_confirm"
                await self._show(
                    chat_id,
                    "✏️ <b>Edit Service Name</b>\n\n"
                    f"Old: <b>{html.escape(old)}</b> → "
                    f"New: <b>{html.escape(name)}</b>\n"
                    "Its ranges, ON/OFF state and settings will move "
                    "to the new name.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm",
                         "callback_data": f"addsvc_dedit_confirm:{idx}",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"addsvc_dedit_cancel:{idx}",
                         "style": "danger"},
                    ]]},
                    sess.get("svc_msg"),
                )
                return

        if state == "addrange_edit_name" and is_admin:
            sess = self._addrange.get(user_id) or {}
            edit_id = sess.get("edit_id")
            origin = sess.get("origin") or "hide"
            if text in ("Admin Panel", "Back to Admin", "🏠 Main Menu", "Main Menu"):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                # fall through to menu handlers below
            elif not edit_id or not self.db.get_custom_range(int(edit_id)):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                await self._send_addrange_home(chat_id, user_id)
                return
            else:
                name = raw_text
                row = self.db.get_custom_range(int(edit_id))
                if not self._valid_exact_label(name, 40) or "|" in name:
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid range name, for example "
                        "<code>Nigeria Fresh</code>.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addrange_detail:{origin}:{edit_id}",
                             "style": "danger"}]]},
                    )
                    return
                sess["edit_new_name"] = name
                self._addrange[user_id] = sess
                self._user_state[user_id] = "addrange_name_confirm"
                await self._show(
                    chat_id,
                    "✏️ <b>Edit Range Name</b>\n\n"
                    f"Old: <b>{html.escape(str(row['country']))}</b> → "
                    f"New: <b>{html.escape(name)}</b>\n"
                    "Service, range and API will stay the same.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm",
                         "callback_data": f"addrange_cname_confirm:{origin}:{edit_id}",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"addrange_cname_cancel:{origin}:{edit_id}",
                         "style": "danger"},
                    ]]},
                    sess.get("edit_msg"),
                )
                return

        if state == "addrange_edit_range" and is_admin:
            sess = self._addrange.get(user_id) or {}
            edit_id = sess.get("edit_id")
            origin = sess.get("origin") or "hide"
            if text in ("Admin Panel", "Back to Admin", "🏠 Main Menu", "Main Menu"):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                # fall through to menu handlers below
            elif not edit_id or not self.db.get_custom_range(int(edit_id)):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                await self._send_addrange_home(chat_id, user_id)
                return
            else:
                code = text.strip().upper().replace(" ", "")
                for pref in ("MS:", "SX:", "VX:", "IV:"):
                    if code.startswith(pref):
                        code = code[len(pref):]
                        break
                row = self.db.get_custom_range(int(edit_id))
                if not re.fullmatch(r"\+?\d{1,12}X{0,6}", code) or not any(
                        ch.isdigit() for ch in code):
                    await self.send_message(
                        chat_id,
                        "⚠️ Please type a valid range, for example <code>2348XXX</code>.",
                        reply_markup={"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addrange_detail:{origin}:{edit_id}",
                             "style": "danger"}]]},
                    )
                    return
                code = code.lstrip("+")
                sess["edit_new_code"] = code
                self._addrange[user_id] = sess
                self._user_state[user_id] = "addrange_edit_confirm"
                await self._show(
                    chat_id,
                    "✏️ <b>Edit Range</b>\n\n"
                    f"Old: <code>{html.escape(str(row['range_code']))}</code> → "
                    f"New: <code>{html.escape(code)}</code>\n"
                    "Service, country and API will stay the same.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm",
                         "callback_data": f"addrange_cedit_confirm:{origin}:{edit_id}",
                         "style": "success"},
                        {"text": "❌ Cancel",
                         "callback_data": f"addrange_cedit_cancel:{origin}:{edit_id}",
                         "style": "danger"},
                    ]]},
                    sess.get("edit_msg"),
                )
                return

        if state in ("addrange_service", "addrange_country", "addrange_range") and is_admin:
            if text in ("Admin Panel", "Back to Admin", "➕ Add Range",
                        "➕ Add Service / Range"):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                # fall through to the Admin Panel / Add Service-Range handlers below
            elif state == "addrange_service":
                if text in self._all_services():
                    self._addrange[user_id] = {"service": text}
                    self._user_state[user_id] = "addrange_country"
                    await self.send_message(
                        chat_id,
                        f"➕ <b>Add Range — {html.escape(text)}</b>\n\n"
                        "Step 2: Country name likho, jemon <code>Nigeria</code> — flag auto bosbe 🇳🇬",
                        reply_markup=cancel_keyboard(),
                    )
                else:
                    await self.send_message(chat_id, "⚠️ Service button theke beche nao.")
                return
            elif state == "addrange_country":
                country = raw_text
                if not self._valid_exact_label(country, 60) or "|" in country:
                    await self.send_message(
                        chat_id,
                        "⚠️ Thik country name likho, jemon <code>Nigeria</code> ba <code>Bangladesh</code>.",
                        reply_markup=cancel_keyboard(),
                    )
                    return
                sess = self._addrange.setdefault(user_id, {})
                sess["country"] = country
                flag, _ = format_country_with_flag(country)
                self._user_state[user_id] = "addrange_range"
                await self.send_message(
                    chat_id,
                    f"{flag} <b>{html.escape(country)}</b> — flag auto boshe geche ✅\n\n"
                    "Step 3: Range likho, jemon <code>2347XXX</code>",
                    reply_markup=cancel_keyboard(),
                )
                return
            else:  # addrange_range
                code = text.strip().upper().replace(" ", "")
                for pref in ("MS:", "SX:", "VX:", "IV:"):
                    if code.startswith(pref):
                        code = code[len(pref):]
                        break
                if not re.fullmatch(r"\+?\d{1,12}X{0,6}", code) or not any(ch.isdigit() for ch in code):
                    await self.send_message(
                        chat_id,
                        "⚠️ Thik range likho, jemon <code>2347XXX</code> ba <code>88017XXX</code>.",
                        reply_markup=cancel_keyboard(),
                    )
                    return
                sess = self._addrange.setdefault(user_id, {})
                sess["range_code"] = code.lstrip("+")
                await self._addrange_ask_api(chat_id, user_id)
                return

        if state == "choosing_range":
            match = _RANGE_BTN_PATTERN.match(text)
            raw_hint = match.group(1).strip() if match else text
            catalog_match = find_country_by_label(raw_hint)
            range_name = catalog_match.range_code if catalog_match else raw_hint
            self._user_state.pop(user_id, None)
            if not is_admin and not self._range_visible(range_name):
                await self.send_message(
                    chat_id,
                    "⚠️ That country/range is not available right now.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
                return
            await self._assign_and_reply(chat_id, user_id, range_name=range_name, _live_country=range_name)
            return

        if state == "awaiting_custom_range":
            if text in (
                "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "Get Number", "/number",
                "𝗟𝗜𝗩𝗘 𝗥𝗔𝗗𝗔𝗥", "Live Traffic", "/traffic",
                "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "My Profile", "/profile",
                "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "Withdraw", "/withdraw",
                "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "Fake Name", "/fakename",
                "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "Custom Number", "/custom_number", "/search",
                "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Support", "/support",
                "Admin Panel",
            ) or _GET_NUMBER_PATTERN.match(text):
                self._user_state.pop(user_id, None)
            else:
                raw_clean = text.strip().lstrip("+").upper()
                parts = [p for p in re.split(r"[\s/]+", raw_clean) if p]
                raw_q = parts[0] if parts else ""
                req_count: int | None = None
                if len(parts) >= 2 and parts[1].isdigit():
                    req_count = max(1, min(15, int(parts[1])))
                digits = "".join(ch for ch in raw_q if ch.isdigit())
                if not digits or len(digits) > 15:
                    await self.send_message(
                        chat_id,
                        (
                            "⚠️ Invalid input. Enter <b>1 to 15 digits</b> or a range like "
                            "<code>26136XXX</code> or <code>26136XXX 5</code> (max 15):"
                        ),
                        reply_markup={
                            "inline_keyboard": [[
                                {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}
                            ]]
                        },
                    )
                    return
                candidates = self._find_custom_range_candidates(raw_q, allow_all=is_admin)
                if not candidates:
                    await self.send_message(
                        chat_id,
                        "⚠️ That range is not available right now.",
                        reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                    )
                    self._user_state.pop(user_id, None)
                    return
                self._user_state.pop(user_id, None)
                await self._assign_and_reply(
                    chat_id,
                    user_id,
                    range_name=candidates[0],
                    service_name="All Platforms",
                    changed=True,
                    requested_count=req_count,
                    fallback_ranges=candidates[1:4],
                    _live_country=raw_q,
                )
                return

        if text == "Back to Admin" and is_admin:
            self._user_state.pop(user_id, None)
            await self.send_message(
                chat_id,
                self._admin_panel_text(),
                reply_markup=self._admin_kb(),
            )
            return

        if state == "admin_hide_pick_service" and is_admin:
            dyn_rows = self.db.get_dynamic_ranges()
            picked = text[2:].strip() if text[:1] in ("✅", "🚫") else text
            if picked in self._all_services(dyn_rows):
                await self._send_hide_countries(chat_id, user_id, picked)
                return

        if state == "admin_hide_toggle_country" and is_admin:
            svc = self._admin_hide_service.get(user_id) or "Facebook"
            if text == "➕ Add Country/Range":
                await self._start_addrange(chat_id, user_id, service_name=svc)
                return
            if text in (f"OFF All ({svc})", f"Hide All ({svc})"):
                codes = self._admin_country_codes(svc)
                self.db.set_ranges_enabled(codes, False, svc)
                for _r in self.db.list_custom_ranges(svc):
                    self.db.set_custom_range_enabled(int(_r["id"]), False)
                await self._send_hide_countries(
                    chat_id, user_id, svc,
                    note=f"🚫 All <b>{len(codes)}</b> countries for <b>{html.escape(svc)}</b> are now OFF (hidden).")
                return
            if text in (f"ON All ({svc})", f"Show All ({svc})"):
                codes = self._admin_country_codes(svc)
                self.db.set_ranges_enabled(codes, True, svc)
                for _r in self.db.list_custom_ranges(svc):
                    self.db.set_custom_range_enabled(int(_r["id"]), True)
                await self._send_hide_countries(
                    chat_id, user_id, svc,
                    note=f"✅ All <b>{len(codes)}</b> countries for <b>{html.escape(svc)}</b> are now ON.")
                return
            if text in (
                f"ON Service ({svc})", f"OFF Service ({svc})",
                f"Hide Service ({svc})", f"Show Service ({svc})",
            ):
                now_on = self.db.toggle_enabled_service(svc)
                status = "ON ✅" if now_on else "OFF 🚫 (hidden)"
                await self._send_hide_countries(
                    chat_id, user_id, svc,
                    note=f"Service <b>{html.escape(svc)}</b> is now <b>{status}</b>.")
                return
            m = _HIDE_BTN_PATTERN.match(text)
            if m:
                code = m.group(1).strip()
                now_on = self.db.toggle_enabled_range(code, svc)
                status = "ON ✅" if now_on else "OFF 🚫 (hidden)"
                await self._send_hide_countries(
                    chat_id, user_id, svc,
                    note=f"Country/range <code>{html.escape(code)}</code> is now <b>{status}</b>.")
                return

        if state == "choosing_service":
            dyn_rows = self.db.get_dynamic_ranges()
            sync_tasks: list[Any] = []
            if self._is_miahsms_enabled() and not any(str(r["range_code"]).startswith("MS:") for r in dyn_rows):
                sync_tasks.append(self.sync_miahsms_ranges())
            if self._is_stex_enabled() and not any(str(r["range_code"]).startswith("SX:") for r in dyn_rows):
                sync_tasks.append(self.sync_stex_ranges())
            if self._is_voltx_enabled() and not any(str(r["range_code"]).startswith("VX:") for r in dyn_rows):
                sync_tasks.append(self.sync_voltx_ranges())
            if sync_tasks:
                try:
                    await asyncio.wait_for(
                        asyncio.gather(*sync_tasks, return_exceptions=True), timeout=8.0)
                except asyncio.TimeoutError:
                    logger.warning("[watchdog] provider sync timeout (service list)")

                dyn_rows = self.db.get_dynamic_ranges()
            inc_mk = self._is_mk_enabled()
            inc_ms = self._is_miahsms_enabled()
            inc_sx = self._is_stex_enabled()
            inc_vx = self._is_voltx_enabled()
            if text in self._all_services(dyn_rows) and self._service_visible(text):
                enabled_ranges = self.db.get_enabled_ranges(text)
                hidden_ranges = self.db.get_hidden_ranges()
                visible = [
                    c for c in get_countries_for_service(
                        text,
                        dynamic_rows=dyn_rows,
                        include_mk=inc_mk,
                        include_voltx=inc_vx,
                        include_miahsms=inc_ms,
                        include_stex=inc_sx,
                    )
                    if c.range_code in enabled_ranges and c.range_code not in hidden_ranges
                ]
                ivas_stock: list[dict[str, Any]] = []
                if self._is_ivas_enabled():
                    ivas_stock = [
                        r for r in self.db.list_all_ranges_stock()
                        if int(r.get("avail") or 0) > 0
                        and self._ivas_pool_range_on(str(r['range_name']), text)
                    ]
                    if not visible and not ivas_stock:
                        try:
                            await asyncio.wait_for(asyncio.shield(self._ivas_sync_task(priority=True)), timeout=12.0)
                        except Exception:
                            logger.warning("[watchdog] IVAS sync timeout")
                        ivas_stock = [
                            r for r in self.db.list_all_ranges_stock()
                            if int(r.get("avail") or 0) > 0
                            and self._ivas_pool_range_on(str(r['range_name']), text)
                        ]
                if not visible and not ivas_stock and text != "Instagram" and not self._visible_custom_ranges(text):
                    await self.send_message(
                        chat_id,
                        f"⚠️ No countries are currently available for <b>{html.escape(text)}</b>.",
                        reply_markup=self._user_service_keyboard(dyn_rows, user_id=user_id),
                    )
                    return
                self._country_page[user_id] = 0
                await self._send_country_list(chat_id, user_id, text, page=0)
                return
            if text not in (
                "𝗚𝗘𝗧 𝗡𝗨𝗠𝗕𝗘𝗥", "Get Number", "/number",
                "𝗟𝗜𝗩𝗘 𝗥𝗔𝗗𝗔𝗥", "Live Traffic", "/traffic",
                "𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "My Profile", "/profile",
                "𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "Withdraw", "/withdraw",
                "𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "Fake Name", "/fakename",
                "𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "Custom Number", "/custom_number", "/search",
                "𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Support", "/support",
                "Admin Panel", "Back to Menu",
            ) and not text.startswith("/start") and not _GET_NUMBER_PATTERN.match(text):
                await self.send_message(
                    chat_id,
                    "⚠️ That service is not available right now. Please choose from the buttons below:",
                    reply_markup=self._user_service_keyboard(dyn_rows, user_id=user_id),
                )
                return

        if state == "choosing_service_country":
            svc = self._user_service.get(user_id) or "All Platforms"
            await self._handle_country_choice(chat_id, user_id, svc, text, is_admin)
            return

        if state == "viewing_traffic":
            if text == "All Services":
                await self._send_live_traffic(chat_id, user_id)
                return
            if text in _TRAFFIC_SERVICES:
                await self._send_live_traffic(chat_id, user_id, service_filter=text)
                return

        # User Menu actions
        _gn_match = _GET_NUMBER_PATTERN.match(text)
        if _gn_match:
            dyn_rows = self.db.get_dynamic_ranges()
            sync_tasks_gn: list[Any] = []
            if self._is_miahsms_enabled() and not any(str(r["range_code"]).startswith("MS:") for r in dyn_rows):
                sync_tasks_gn.append(self.sync_miahsms_ranges())
            if self._is_stex_enabled() and not any(str(r["range_code"]).startswith("SX:") for r in dyn_rows):
                sync_tasks_gn.append(self.sync_stex_ranges())
            if self._is_voltx_enabled() and not any(str(r["range_code"]).startswith("VX:") for r in dyn_rows):
                sync_tasks_gn.append(self.sync_voltx_ranges())
            if self._is_ivas_enabled():
                sync_tasks_gn.append(self._maybe_sync_ivas_for_listing())
            if sync_tasks_gn:
                try:
                    await asyncio.wait_for(
                        asyncio.gather(*sync_tasks_gn, return_exceptions=True), timeout=8.0)
                except asyncio.TimeoutError:
                    logger.warning("[watchdog] provider sync timeout (GET NUMBER)")

                dyn_rows = self.db.get_dynamic_ranges()
            # Normal GET NUMBER button = as before. Typing "Get Number 5"
            # or "Get Number 15" gives that many numbers (max 15) after
            # the usual service -> country selection.
            if _gn_match.group(1):
                self._user_number_count[user_id] = max(1, min(15, int(_gn_match.group(1))))
            else:
                self._user_number_count.pop(user_id, None)
            self._user_state[user_id] = "choosing_service"
            notice = self._get_bot_notice()
            svc_kb = self._user_service_keyboard(dyn_rows, user_id=user_id)
            has_svc_btn = any(
                str(b.get("callback_data", "")).startswith("svc:")
                for row in svc_kb.get("inline_keyboard", []) for b in row)
            if has_svc_btn:
                svc_prompt = self._service_prompt_text(full_name)
                req = self._user_number_count.get(user_id)
                if req:
                    svc_prompt = f"🔢 You will get <b>{req}</b> number(s).\n\n" + svc_prompt
            elif is_admin:
                # Service ON thakleo country/API OFF hole list khali hoy;
                # admin ke karon + soja Hide/Show button dao, custom e pathio na.
                on_svcs = [svc for svc in self._all_services(dyn_rows)
                           if self._service_visible(svc)]
                svc_prompt = (
                    "⚠️ <b>No service button to show.</b>\n"
                    + (f"ON service: <b>{html.escape(', '.join(on_svcs))}</b>, "
                       "but no country is ON for them (or API Number is OFF).\n"
                       if on_svcs else "No service is ON.\n")
                    + "Open <b>Hide / Show</b>, turn a service + country ON, "
                      "then tap GET NUMBER again.")
                svc_kb = {"inline_keyboard": [
                    [{"text": "👁 Hide / Show", "callback_data": "hide_services",
                      "style": "success"}],
                    [{"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                      "style": "danger"}]]}
                self._user_state.pop(user_id, None)
            else:
                svc_prompt = "⚠️ <b>No service is available right now.</b>\nPlease try again later."
                self._user_state.pop(user_id, None)
            if notice:
                svc_prompt = f"📢 <b>Notice:</b> {html.escape(notice)}\n\n" + svc_prompt
            await self.send_message(chat_id, svc_prompt, reply_markup=svc_kb)
            return

        if text in ("Custom Country", "/custom"):
            self._user_state.pop(user_id, None)
            await self._send_ranges_keyboard(chat_id, user_id, is_admin=is_admin)
            return

        if text in ("𝗟𝗜𝗩𝗘 𝗥𝗔𝗗𝗔𝗥", "Live Radar", "Live Traffic", "/traffic"):
            if not is_admin:
                await self.send_message(
                    chat_id,
                    "⚠️ Live Radar is available for Admin only.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
                return
            await self._send_live_traffic(chat_id, user_id)
            return

        if text in ("𝗙𝗔𝗞𝗘 𝗡𝗔𝗠𝗘", "Fake Name", "/fakename"):
            fn_text, fn_markup = _build_fake_name_card(self._text_header('fake_name'))
            await self.send_message(chat_id, fn_text, reply_markup=fn_markup)
            return

        if text == "Add Number":
            self._user_state[user_id] = "awaiting_user_numbers"
            await self.send_message(
                chat_id,
                (
                    "📥 <b>Send numbers to add</b>\n\n"
                    "Format (one per line or space-separated):\n"
                    "<code>258840000001|MOZAMBIQUE 2950</code>\n"
                    "or simply:\n"
                    "<code>258840000001 258840000002</code>"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text in ("𝗠𝗬 𝗣𝗥𝗢𝗙𝗜𝗟𝗘", "My Profile", "/profile"):
            self._user_state.pop(user_id, None)
            await self._send_profile(chat_id, user_id, full_name, username, is_admin=is_admin)
            return

        if text in ("𝗖𝗨𝗦𝗧𝗢𝗠 𝗡𝗨𝗠𝗕𝗘𝗥", "Custom Number", "/custom_number", "/search"):
            self._user_state[user_id] = "awaiting_custom_range"
            search_text = "\n".join([
                self._text_header("custom_number"),
                "✅ <b>Instruction:</b>",
                "Enter <b>1 to 15 digits</b> or a range (e.g. <code>26136XXX</code>).",
                "Add space + quantity (<b>1–15 max</b>) to grab multiple numbers at once!",
                "",
                "✏️ <b>Live Examples:</b>",
                "➥ <code>880</code>",
                "➥ <code>225070</code>",
                "➥ <code>26136XXX 5</code>",
                "➥ <code>26136XXX 15</code>",
                "",
                "━━━━━━━━━━━━━━",
                "💎 <i>Fastest Number Lookup Engine</i>",
            ])
            await self.send_message(
                chat_id,
                search_text,
                reply_markup={
                    "inline_keyboard": [[
                        {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}
                    ]]
                },
            )
            return

        if text in ("𝗪𝗜𝗧𝗛𝗗𝗥𝗔𝗪", "Withdraw", "/withdraw"):
            if not is_admin and not self._withdraw_on():
                await self.send_message(
                    chat_id,
                    "🚫 Withdraw is currently OFF. Please try again later.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
                return
            bal = round(self.db.get_user_balance(user_id), 2)
            bal_str = f"{bal:.2f}" if round(bal, 2) != round(bal, 1) else f"{bal:.1f}"
            if not is_admin and bal < WITHDRAW_UNLOCK_BALANCE:
                await self.send_message(
                    chat_id,
                    (
                        "👑 <b>Withdraw</b> 👑\n━━━━━━━━━━━━━━\n"
                        "🔒 <b>Withdraw Locked</b>\n"
                        f"💰 <b>Balance:</b> <code>{bal_str} tk</code>\n"
                        f"Withdraw will unlock automatically at <code>{WITHDRAW_UNLOCK_BALANCE:g} tk</code>.\n"
                        "Keep bringing codes!"
                    ),
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
                return
            min_wd = self._get_min_withdraw()
            total_otp = self.db.get_user_total_otp_count(user_id)
            enabled = self._get_enabled_withdraw_methods()
            msg_text = (
                self._text_header("withdraw", balance=bal_str,
                                  minimum=f"{min_wd:g}", total_otp=total_otp) + "\n"
                f"💰 <b>Balance:</b> <code>{bal_str} tk</code>\n"
                f"🔐 <b>Minimum:</b> <code>{min_wd:g} tk</code>\n"
                f"📱 <b>Total OTP:</b> <code>{total_otp}</code>\n"
                "━━━━━━━━━━━━━━\n"
                + ("👇 <b>Select Method:</b>" if enabled else "⚠️ All withdraw methods are currently OFF. Please try again later.")
            )
            await self.send_message(
                chat_id,
                msg_text,
                reply_markup=self._user_withdraw_keyboard(),
            )
            return

        if text in ("𝗦𝗨𝗣𝗣𝗢𝗥𝗧", "Support", "/support"):
            self._user_state[user_id] = "awaiting_support_msg"
            await self.send_message(
                chat_id,
                self._support_prompt_text(full_name),
                reply_markup=cancel_keyboard(),
            )
            return

        # Number sub-menu actions (fallback text commands)
        if text in ("Check SMS", "/sms"):
            await self._send_latest_sms(chat_id, user_id, is_admin=is_admin)
            return

        if text in ("Change Number", "/change"):
            _now = time.monotonic()
            _rem = 3.0 - (_now - self._change_last.get(user_id, 0.0))
            if _rem > 0 and not is_admin:
                await self.send_message(
                    chat_id, f"⏳ Please wait <b>{int(_rem) + 1}s</b> before Change Number again.")
                return
            self._change_last[user_id] = _now
            current = self.db.get_user_number(user_id)
            svc = self._user_service.get(user_id)
            rng = self._last_range.get(user_id)
            if not rng:
                _mk_req = self.db.get_latest_mk_request_for_user(user_id)
                rng = self._locked_range_code(_mk_req) if _mk_req else (
                    f"IV:{current['range_name']}" if current else None)
            self._stop_live_timers_for_user(user_id)
            await self._assign_and_reply(chat_id, user_id, range_name=rng, service_name=svc, changed=True, _live_country=(current["range_name"] if current else rng))
            return

        if text in ("Release Number", "/release"):
            released = self.db.release_user_number(user_id)
            msg = (
                f"✅ Number <code>{html.escape(released)}</code> released."
                if released
                else "ℹ️ You don't have an active number right now."
            )
            await self.send_message(chat_id, msg, reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin))
            return

        # Admin Panel actions
        if text in ("Admin Panel", "/admin"):
            self._user_state.pop(user_id, None)
            if not is_admin:
                await self.send_message(
                    chat_id,
                    "⛔ Admin only.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=False),
                )
                return
            await self.send_message(
                chat_id,
                self._admin_panel_text(),
                reply_markup=self._admin_kb(),
            )
            asyncio.create_task(self._refresh_ivas_balance())
            return

        if text.startswith("/reply ") and is_admin:
            parts = text.split(maxsplit=2)
            if len(parts) < 3 or not parts[1].lstrip("-").isdigit():
                await self.send_message(chat_id, "Usage: <code>/reply &lt;user_id&gt; &lt;message&gt;</code>")
                return
            target_uid = int(parts[1])
            ok = await self.send_message(target_uid, f"💬 <b>Admin Reply:</b>\n\n{html.escape(parts[2])}")
            await self.send_message(
                chat_id,
                f"✅ Reply sent to <code>{target_uid}</code>." if ok else f"❌ Failed to send to <code>{target_uid}</code>.",
            )
            return

        if text == "Add Numbers" and is_admin:
            self._user_state[user_id] = "awaiting_numbers"
            await self.send_message(
                chat_id,
                (
                    "📥 <b>Send numbers to add</b>\n\n"
                    "Format (one per line or space-separated):\n"
                    "<code>258840000001|MOZAMBIQUE 2950</code>\n"
                    "or simply:\n"
                    "<code>258840000001 258840000002</code>"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text.startswith("/addnumbers") and is_admin:
            body = text.partition(" ")[2].strip()
            if not body:
                self._user_state[user_id] = "awaiting_numbers"
                await self.send_message(
                    chat_id,
                    "📥 Send numbers (e.g. <code>258840000001|MOZAMBIQUE 2950</code>):",
                    reply_markup=cancel_keyboard(),
                )
            else:
                await self._process_bulk_add(chat_id, body, reply_markup=self._admin_kb())
            return

        if text in ("Sync API", "/sync") and is_admin:
            await self._handle_sync(chat_id)
            return

        if text in ("Stats", "/stats") and is_admin:
            await self._send_stats_detail(chat_id, user_id)
            return

        if text in ("💰 Panel Balance", "Panel Balance", "/panelbalance") and is_admin:
            await self._send_panel_balance(chat_id, user_id)
            return
        if text in ("💰 IVAS Balance", "IVAS Balance", "/ivasbalance") and is_admin:
            await self._send_panel_balance(chat_id, user_id, panel="ivas")
            return

        if text == "Daily OTPs" and is_admin:
            await self._handle_daily_otps(chat_id)
            return

        if text == "Today Profit" and is_admin:
            await self._handle_today_profit(chat_id)
            return

        if text == "Withdraw History" and is_admin:
            await self._handle_withdraw_history(chat_id)
            return

        if text == "User Balance" and is_admin:
            self._user_state[user_id] = "awaiting_user_balance"
            await self.send_message(
                chat_id,
                (
                    "💰 <b>Adjust User Balance / Bonus</b>\n\n"
                    "Send <code>User_ID +Amount</code> to add bonus\n"
                    "Send <code>User_ID -Amount</code> to deduct\n"
                    "Send <code>User_ID =Amount</code> to set exact balance\n\n"
                    "Examples:\n"
                    "<code>123456789 +10</code>\n"
                    "<code>123456789 -2.5</code>\n"
                    "<code>123456789 =50</code>"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "Users List" and is_admin:
            await self._send_user_list(chat_id, user_id)
            return
        if text in ("Banned Users", "🚫 Banned Users") and is_admin:
            await self._send_banned_list(chat_id, user_id)
            return
        if text in ("Pending Withdraw", "💸 Pending Withdraw") and is_admin:
            await self._send_pending_withdraw_list(chat_id, user_id)
            return
        if text in ("🎫 Support Tickets", "Support Tickets") and is_admin:
            await self._send_ticket_list(chat_id, user_id)
            return
        if text in ("👑 Admin Sajano", "Admin Sajano") and is_admin:
            await self._send_admin_sajano(chat_id, user_id)
            return
        if text in ("🔥 Hot Country", "Hot Country") and is_admin:
            await self._send_hot_services(chat_id, user_id)
            return

        if text == "Country Stock" and is_admin:
            await self._handle_country_stock(chat_id)
            return

        if text == "Access List" and is_admin:
            await self._send_mk_access_list(chat_id, user_id)
            return

        if text == "Logs" and is_admin:
            await self._send_logs(chat_id, user_id)
            return

        if text == "Delete Range" and is_admin:
            await self._handle_delete_range_prompt(chat_id, user_id)
            return

        if text == "Recent SMS" and is_admin:
            await self._handle_recent_sms(chat_id)
            return

        if text == "Broadcast" and is_admin:
            self._user_state[user_id] = "awaiting_broadcast"
            await self.send_message(
                chat_id,
                "📢 <b>Send the message you want to broadcast to all users:</b>",
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "Ban / Unban" and is_admin:
            self._user_state[user_id] = "awaiting_ban_id"
            await self.send_message(
                chat_id,
                "🚫 <b>Ban / Unban</b>\nSend a User ID to ban or unban (example: <code>123456789</code>), or open the banned list:",
                reply_markup={"inline_keyboard": [[{"text": "🚫 Banned Users", "callback_data": "banned_list", "style": "danger"}],
                                                  [{"text": "❌ Cancel", "callback_data": "back_to_menu", "style": "primary"}]]},
            )
            return

        if text == "Set Limit" and is_admin:
            self._user_state[user_id] = "awaiting_set_limit"
            await self.send_message(
                chat_id,
                (
                    "🔢 <b>Set User Number Limit (1–15)</b>\n\n"
                    "Send <code>User_ID Limit</code>:\n"
                    "Example: <code>123456789 5</code>"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "Set Rate" and is_admin:
            self._user_state[user_id] = "awaiting_set_rate"
            await self._send_rate_list(chat_id, user_id)
            return

        if text == "Global Rate %" and is_admin:
            self._user_state[user_id] = "awaiting_global_rate"
            cur_pct = self._get_global_rate_pct()
            cur_str = f"{cur_pct:g}%" if cur_pct is not None else "OFF (Using Default List)"
            await self.send_message(
                chat_id,
                (
                    f"📈 <b>Global User Rate Percentage</b>\n"
                    f"Current: <b>{cur_str}</b>\n\n"
                    "Send a percentage of MK rate (e.g. <code>50</code> or <code>60</code>)\n"
                    "Or send <code>reset</code> to restore default country rates:"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "User Rate %" and is_admin:
            self._user_state[user_id] = "awaiting_user_rate"
            await self.send_message(
                chat_id,
                (
                    "👤 <b>Per-User Rate % (Increase / Decrease)</b>\n\n"
                    "Send <code>User_ID Percent</code> (default is <code>100</code>%):\n"
                    "• <code>123456789 120</code> → 20% more per OTP\n"
                    "• <code>123456789 80</code> → 20% less per OTP\n"
                    "• <code>123456789 reset</code> → back to normal (100%)"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "Min Withdraw" and is_admin:
            self._user_state[user_id] = "awaiting_min_withdraw"
            cur_min = self._get_min_withdraw()
            await self.send_message(
                chat_id,
                (
                    f"🔐 <b>Minimum Withdraw Limit</b>\n"
                    f"Current: <b>{cur_min:.1f} ৳</b>\n\n"
                    "Send new minimum amount (e.g. <code>100</code> or <code>200</code>):"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text in ("📢 Notice", "Set Notice", "Notice") and is_admin:
            await self._send_notice_page(chat_id, user_id)
            return

        if text == "Lucky Code" and is_admin:
            self._user_state[user_id] = "awaiting_lucky_code"
            await self._send_lucky(chat_id, user_id)
            return

        if text == "Number Timer" and is_admin:
            self._user_state[user_id] = "awaiting_number_timer"
            await self._send_timer(chat_id, user_id)
            return

        if text == "Reset User PIN" and is_admin:
            self._user_state[user_id] = "awaiting_pin_reset"
            await self.send_message(
                chat_id,
                (
                    "🔐 <b>Reset User Withdraw PIN</b>\n\n"
                    "Je user PIN vule geche, tar <b>User ID</b> pathao, jemon <code>123456789</code>\n"
                    "Reset hole user ke message jabe notun PIN set korte."
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "Withdraw Methods" and is_admin:
            await self._send_wm_list(chat_id, user_id)
            return
        if text in ("🔌 API Control", "API Control", "API Providers", "API Number") and is_admin:
            await self._send_apictl_list(chat_id, user_id)
            return

        if text in ("🔘 Manage Buttons", "Manage Buttons") and is_admin:
            await self._send_manage_buttons(chat_id, user_id)
            return

        if text in ("🎨 Button Sajano", "Button Sajano") and is_admin:
            await self._send_sajano_home(chat_id, user_id)
            return

        if text in ("✏️ Text Edit", "Text Edit") and is_admin:
            await self._send_textedit_home(chat_id, user_id)
            return

        if text in ("➕ Add Service / Range", "Add Service / Range",
                    "➕ Add Range", "Add Range") and is_admin:
            await self._send_addsrv_home(chat_id, user_id)
            return

        if text == "Hide / Show" and is_admin:
            await self._send_hide_services(chat_id, user_id)
            return

        if text in ("🔘 Bot Switches", "Bot Switches") and is_admin:
            await self._send_switches(chat_id, user_id)
            return

        if text in ("📤 Bot Update", "Bot Update"):
            if not is_admin:
                await self.send_message(chat_id, "⛔ Admin only.",
                                        reply_markup=self._user_menu_keyboard(user_id, is_admin=False))
                return
            await self._send_bot_update_home(chat_id, user_id)
            return

        if text in ("👑 Prime Hosters", "Prime Hosters", "🚂 Railway", "Railway") and is_admin:
            await self._send_railway_panel(chat_id, user_id)
            return

        if text in ("Maintenance: ON", "Maintenance: OFF") and is_admin:
            new_mode = "off" if self._is_maintenance() else "on"
            self.db.set_setting("maintenance_mode", new_mode)
            await self.send_message(
                chat_id,
                f"🛠 Maintenance Mode is now <b>{new_mode.upper()}</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        if text == "Backup DB" and is_admin:
            stats = self.db.get_stats()
            caption = (
                f"💾 Prime Bot DB Backup | Users: {stats['total_users']} | SMS: {stats['total_messages']}"
            )
            ok = await self.send_document(chat_id, self.db.db_path, caption=caption)
            txt_ok = await self._send_txt_backup(chat_id)
            if not ok and not txt_ok:
                await self.send_message(
                    chat_id,
                    "❌ Failed to export database backup files.",
                    reply_markup=self._admin_kb(),
                )
            return

        if text == "Full Report" and is_admin:
            await self.send_full_report(reason="Manual Report", target_chat_ids=[int(chat_id)])
            return

        if text in ("Prime Whoami", "MK Whoami") and is_admin:
            await self._handle_mk_whoami(chat_id)
            return

        if text == "Active Orders" and is_admin:
            await self._handle_active_orders(chat_id)
            return

        if text == "Top Users" and is_admin:
            await self._handle_top_users(chat_id)
            return

        if text in ("UserID Lookup", "User Lookup") and is_admin:
            self._user_state[user_id] = "awaiting_user_lookup"
            await self.send_message(
                chat_id,
                (
                    "🔍 <b>UserID Lookup</b>\n\n"
                    "User er <code>User_ID</code> ba <code>@username</code> pathao:\n"
                    "Dekhte parba kiser code eneche, 1 number e koyta, "
                    "last 10 SMS + full SMS."
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if text == "All User IDs" and is_admin:
            await self._handle_all_user_ids(chat_id)
            return

        if text == "Send Message" and is_admin:
            self._user_state[user_id] = "awaiting_dm_target"
            await self.send_message(
                chat_id,
                "✉️ <b>Send Message to User</b>\n\nSend the <code>User_ID</code> you want to message:",
                reply_markup=cancel_keyboard(),
            )
            return

        if text in ("OTP Group: ON", "OTP Group: OFF") and is_admin:
            new_val = "off" if self._is_otp_group_enabled() else "on"
            self.db.set_setting("otp_group_enabled", new_val)
            await self.send_message(
                chat_id,
                f"📢 OTP Group forwarding is now <b>{new_val.upper()}</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        if text in ("Radar Feed: ON", "Radar Feed: OFF") and is_admin:
            new_val = "off" if self._is_radar_feed_enabled() else "on"
            self.db.set_setting("radar_group_enabled", new_val)
            await self.send_message(
                chat_id,
                f"📡 Live Radar Feed to OTP Group is now <b>{new_val.upper()}</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        if text in ("Hot Post: ON", "Hot Post: OFF") and is_admin:
            new_val = "off" if self._is_hot_post_enabled() else "on"
            self.db.set_setting("hot_post_enabled", new_val)
            await self.send_message(
                chat_id,
                f"🔥 Auto 30-min Hot Countries Post is now <b>{new_val.upper()}</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        if text in ("Dead Guard: ON", "Dead Guard: OFF") and is_admin:
            new_val = "off" if self._is_dead_guard_enabled() else "on"
            self.db.set_setting("dead_guard_enabled", new_val)
            await self.send_message(
                chat_id,
                f"🧹 Dead Range Auto-Hide is now <b>{new_val.upper()}</b> (auto-hides ranges with 35+ numbers &amp; 0 OTPs).",
                reply_markup=self._admin_kb(),
            )
            return

        if text == "Success Rate %" and is_admin:
            await self._handle_success_rates(chat_id)
            return

        if text == "Restart Bot" and is_admin:
            await self.send_message(
                chat_id,
                "🔄 <b>Restarting bot...</b> Back online in ~5 seconds.",
                reply_markup=self._admin_kb(),
            )
            signal.raise_signal(signal.SIGINT)
            return

        if text == "Reset Used" and is_admin:
            count = self.db.reset_used_numbers()
            await self.send_message(
                chat_id,
                f"♻️ Reset <b>{count}</b> used numbers back to available.",
                reply_markup=self._admin_kb(),
            )
            return

        if text == "Clear Available" and is_admin:
            count = self.db.clear_available_numbers()
            await self.send_message(
                chat_id,
                f"🗑 Removed <b>{count}</b> unused available numbers from pool.",
                reply_markup=self._admin_kb(),
            )
            return

        # AI auto-reply (no button): only free text that reached here, i.e.
        # no command/menu/flow handled it. When the switch is ON, bot-topic
        # questions get an AI answer and everything else stays silent (no
        # relay, no reply). Switch OFF keeps the old support relay below.
        if not is_admin and self._ai_reply_on():
            await self._maybe_ai_reply(
                chat_id, user_id, text, is_admin=is_admin,
                chat_type=str((message.get("chat") or {}).get("type") or "private"),
            )
            return

        # Any other free-text message from a non-admin user -> relay to admins for reply
        if not is_admin and self.admin_ids:
            uname_str = f"@{html.escape(username)}" if username else "no username"
            ticket = self._create_ticket(user_id, full_name, username, text)
            refs = await self._notify_admins(
                f"🎫 <b>Support Ticket #{ticket['id']}</b>\n"
                f"👤 {html.escape(full_name)} ({uname_str})\n"
                f"🆔 <code>{user_id}</code>\n\n"
                f"{html.escape(text)}\n\n"
                f"<i>↩️ Reply to this message, or tap Open Ticket.</i>",
                reply_markup={"inline_keyboard": [[{"text": f"🎫 Open Ticket #{ticket['id']}", "callback_data": f"ticket_detail:{ticket['id']}", "style": "success"}]]},
            )
            for aid, mid in refs:
                self._relay_map[(aid, mid)] = user_id
            await self.send_message(
                chat_id,
                f"✅ <b>Support Ticket #{ticket['id']} created.</b>\nStatus: 🟢 Open\nAdmin will reply here soon.",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=False),
            )

    async def _handle_callback(self, cb: dict[str, Any]) -> None:
        cb_id = cb["id"]
        user = cb.get("from") or {}
        user_id = int(user["id"])
        self._current_user_ctx.set(user_id)
        full_name = " ".join(p for p in [user.get("first_name", ""), user.get("last_name", "")] if p).strip() or "User"
        username = user.get("username")
        msg = cb.get("message") or {}
        chat_id = msg.get("chat", {}).get("id", user_id)
        message_id = msg.get("message_id")
        data = cb.get("data") or ""
        if data and data != "noop":
            asyncio.create_task(asyncio.to_thread(self.db.log_action, user_id, full_name, username, f"[btn] {data}"))

        if data == "verify_join":
            if await self._is_group_member(user_id):
                await self.answer_callback(cb_id, "✅ Verified!")
                is_admin = self._is_admin(user_id)
                await self.send_message(
                    chat_id,
                    "✅ <b>Verified!</b> Welcome — choose an option below:",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            else:
                await self.answer_callback(cb_id, "❌ Please join the OTP Group first!", show_alert=True)
            return

        if not self._is_admin(user_id):
            if self.db.is_user_banned(user_id):
                await self.answer_callback(cb_id, "⛔ You are banned.", show_alert=True)
                return
            if data not in ("back_to_menu", "back_to_services", "back_to_countries", "noop") \
                    and self._is_flooding(user_id, limit=120):
                await self.answer_callback(cb_id, "⏳ Slow down!", show_alert=False)
                return
            if self._is_maintenance():
                await self.answer_callback(cb_id, "🚧 Under maintenance.", show_alert=True)
                return
            if not await self._is_group_member(user_id):
                await self.answer_callback(cb_id, "🔒 Join OTP Group first!", show_alert=True)
                await self._send_force_join_prompt(chat_id)
                return

        if data == "noop":
            await self.answer_callback(cb_id)
            return

        _ADMIN_CB = ("sajano_", "textedit_", "addrange_", "addsvc_", "addhome", "apinum_", "timer_", "menubtn", "menucust_", "price_",
                     "utab:", "lookup_", "api_toggle:", "api_test:", "api_mk",
                     "api_providers_back", "api_back_admin", "wm_", "wd_",
                     "hide_", "switch", "lucky_", "delrange", "railway_", "botupdate_",
                     "apictl_", "notice_", "adminsaj_", "rate_", "stats_",
                     "ticket_", "ulist_", "banned_", "pwithdraw_", "hot_", "ivasbal_", "panelbal", "ivas_block", "ivas_cache_clear", "ivas_group_test", "ivas_stock")
        if data.startswith(_ADMIN_CB) and not self._is_admin(user_id):
            await self.answer_callback(cb_id, "⚠️ Admin only.", show_alert=True)
            return

        if data.startswith("svc:"):
            services = self._svc_pick.get(user_id) or []
            idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
            if not (0 <= idx < len(services)) or not self._service_visible(services[idx]):
                await self.answer_callback(cb_id, "🔄 Service list refreshed")
                self._user_state[user_id] = "choosing_service"
                kb = self._user_service_keyboard(user_id=user_id)
                if message_id:
                    await self.edit_message_text(chat_id, int(message_id),
                        self._service_prompt_text(full_name), reply_markup=kb)
                else:
                    await self.send_message(chat_id, self._service_prompt_text(full_name),
                                            reply_markup=kb)
                return
            svc = services[idx]
            if svc != "Instagram" and not self._collect_country_buttons(svc):
                await self.answer_callback(cb_id, f"⚠️ No countries are currently available for {svc}.", show_alert=True)
                return
            await self.answer_callback(cb_id, svc)
            self._country_page[user_id] = 0
            await self._send_country_list(chat_id, user_id, svc, page=0, message_id=message_id)
            return

        if data.startswith("cty_page:"):
            svc = self._user_service.get(user_id) or "All Platforms"
            try:
                delta = int(data.split(":", 1)[1])
            except ValueError:
                delta = 0
            page = max(0, self._country_page.get(user_id, 0) + delta)
            btns = self._collect_country_buttons(svc)
            _, pages = self._sajano_layout(btns, self._sajano_format(), page)
            page = max(0, min(page, pages - 1))
            await self.answer_callback(cb_id, f"📄 Page {page + 1}/{pages}")
            await self._send_country_list(chat_id, user_id, svc, page=page, message_id=message_id)
            return

        if data.startswith("cty:"):
            picks = self._cty_pick.get(user_id) or []
            idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
            if not (0 <= idx < len(picks)):
                await self.answer_callback(cb_id, "🔄 Country list refreshed")
                svc0 = self._user_service.get(user_id) or "All Platforms"
                await self._send_country_list(chat_id, user_id, svc0, page=0,
                    message_id=int(message_id) if message_id else None)
                return
            _pick = picks[idx]
            _pick_text = _pick["text"] if isinstance(_pick, dict) else _pick
            await self.answer_callback(cb_id, _pick_text.replace(" 🔥", "")[:60])
            svc = self._user_service.get(user_id) or "All Platforms"
            await self._handle_country_choice(
                chat_id, user_id, svc, _pick_text, self._is_admin(user_id),
                edit_message_id=int(message_id) if message_id else None)
            return

        if data.startswith("delrange"):
            if data == "delrange_cancel":
                await self.answer_callback(cb_id, "Cancelled")
                self._user_state.pop(user_id, None)
                await self._show(chat_id, "❌ <b>Delete Range cancelled.</b>",
                                 {"inline_keyboard": [[{"text": "⬅️ Back to Admin",
                                                         "callback_data": "hide_back", "style": "danger"}]]},
                                 message_id)
            else:
                names = self._delrange.get(user_id) or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(names):
                    deleted = self.db.delete_range(names[idx])
                    self._user_state.pop(user_id, None)
                    await self.answer_callback(cb_id, f"🗑 {names[idx]} deleted")
                    await self._show(
                        chat_id,
                        f"🗑 Deleted <b>{deleted}</b> numbers from range <b>{html.escape(names[idx])}</b>.",
                        {"inline_keyboard": [[{"text": "⬅️ Back to Admin",
                                                "callback_data": "hide_back", "style": "danger"}]]},
                        message_id)
                else:
                    await self.answer_callback(cb_id, "⚠️ Abar Delete Range kholo.", show_alert=True)
            return

        if data.startswith("hide_"):
            svc = self._admin_hide_service.get(user_id) or "Facebook"
            page = (self._hide.get(user_id) or {}).get("page", 0)
            _panel = (self._hide.get(user_id) or {}).get("panel")
            if data == "hide_panels":
                await self.answer_callback(cb_id)
                await self._send_hide_countries(chat_id, user_id, svc, message_id=message_id)
            elif data.startswith("hide_panel:"):
                await self.answer_callback(cb_id, self._panel_name(data.split(":", 1)[1]))
                await self._send_hide_countries(
                    chat_id, user_id, svc, message_id=message_id,
                    panel=data.split(":", 1)[1])
            elif data == "hide_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data == "hide_services":
                await self.answer_callback(cb_id)
                await self._send_hide_services(chat_id, user_id, message_id=message_id)
            elif data.startswith("hide_svc:"):
                services = (self._hide.get(user_id) or {}).get("services") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    await self.answer_callback(cb_id, services[idx])
                    await self._send_hide_countries(chat_id, user_id, services[idx], message_id=message_id)
                else:
                    await self.answer_callback(cb_id, "⚠️ Abar Hide / Show kholo.", show_alert=True)
                    await self._send_hide_services(chat_id, user_id, message_id=message_id)
            elif data == "hide_service_toggle":
                now_on = self.db.toggle_enabled_service(svc)
                await self.answer_callback(cb_id, f"{svc}: {'ON ✅' if now_on else 'OFF 🚫'}")
                await self._send_hide_countries(chat_id, user_id, svc, page=page, message_id=message_id, panel=_panel)
            elif data.startswith("hide_svc_back:"):
                await self.answer_callback(cb_id)
                await self._send_hide_countries(
                    chat_id, user_id, data.split(":", 1)[1] or svc,
                    page=page, message_id=message_id, panel=_panel)
            elif data in ("hide_all:on", "hide_all:off"):
                on = data.endswith(":on")
                # Panel page bulk switch touches ONLY that panel.
                _items = [it for it in self._hide_country_items(svc)
                          if _panel and it["panel"] == _panel]
                codes = [c for it in _items if not it.get("custom_id")
                         for c in (it.get("codes") or [it["code"]])]
                if _panel == "ivas" and not on:
                    codes += [c for c in self.db.get_enabled_ranges(svc)
                              if str(c).startswith("IV:")]
                self.db.set_ranges_enabled(codes, on, svc)
                if _panel == "ivas":
                    self._set_ivas_explicit_off(
                        svc, [c for c in codes if str(c).startswith("IV:")], not on)
                for it in _items:
                    if it.get("custom_id"):
                        self.db.set_custom_range_enabled(int(it["custom_id"]), on)
                await self.answer_callback(
                    cb_id, f"{'✅ ON' if on else '🚫 OFF'} All — "
                           f"{self._panel_name(_panel or '')} ({len(_items)})")
                await self._send_hide_countries(chat_id, user_id, svc, page=page, message_id=message_id, panel=_panel)
            elif data.startswith("hide_cty:"):
                items = (self._hide.get(user_id) or {}).get("items") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(items) and items[idx].get("custom_id"):
                    await self.answer_callback(cb_id)
                    await self._send_custom_range_detail(
                        chat_id, user_id, items[idx]["custom_id"],
                        message_id=message_id, origin="hide")
                    return
                if 0 <= idx < len(items):
                    code = items[idx]["code"]
                    if str(code).startswith("IV:"):
                        # Admin range alada ON/OFF (Prime 2026-12-25):
                        # shudhu ei range tai toggle, same country-r
                        # onno range er state bodlabe na.
                        now_on = not self._range_visible(code, svc)
                        self.db.set_ranges_enabled([code], now_on, svc)
                        self._set_ivas_explicit_off(svc, [code], not now_on)
                        _label = items[idx].get("range_name") or str(code)[3:]
                        await self.answer_callback(
                            cb_id, f"{_label}: {'ON ✅' if now_on else 'OFF 🚫'}")
                    else:
                        now_on = self.db.toggle_enabled_range(code, svc)
                        await self.answer_callback(cb_id, f"{code}: {'ON ✅' if now_on else 'OFF 🚫'}")
                else:
                    await self.answer_callback(cb_id, "⚠️ List bodle geche, abar chap dao.", show_alert=True)
                await self._send_hide_countries(chat_id, user_id, svc, page=page, message_id=message_id, panel=_panel)
            elif data.startswith("hide_page:"):
                try:
                    delta = int(data.split(":", 1)[1])
                except ValueError:
                    delta = 0
                await self.answer_callback(cb_id)
                await self._send_hide_countries(chat_id, user_id, svc, page=page + delta,
                                                message_id=message_id, panel=_panel)
            elif data == "hide_ivas_resync":
                await self.answer_callback(cb_id, "🔄 Resyncing IVAS stock...")
                await self._send_hide_countries(
                    chat_id, user_id, svc, page=page, message_id=message_id,
                    panel="ivas", _auto=True,
                    note="🔄 <b>Resync cholche…</b> shesh hole page auto-update hobe.")
                async def _hide_resync_done(_result):
                    if (self._hide.get(user_id) or {}).get("panel") == "ivas":
                        _err = getattr(self, "_ivas_last_sync_error", "")
                        _si2 = getattr(self, "_ivas_last_sync_info", {}) or {}
                        await self._send_hide_countries(
                            chat_id, user_id, svc, page=page,
                            message_id=message_id, panel="ivas", _auto=True,
                            note=("⚠️ <b>Sync failed:</b> " + html.escape(_err)
                                  if _err else
                                  "🔄 <b>Resync done.</b> IVAS theke paoa "
                                  f"<b>{_si2.get('fetched', 0)}</b> · notun "
                                  f"{_si2.get('added', 0)} · removed "
                                  f"{_si2.get('removed', 0)}"))
                self._ivas_sync_background(priority=True,
                                           on_done=_hide_resync_done)
            elif data == "hide_add":
                await self.answer_callback(cb_id)
                await self._start_addrange(chat_id, user_id, service_name=svc, message_id=message_id)
            return

        if data == "switch_back" or data == "lucky_back" or data == "timer_back":
            await self.answer_callback(cb_id)
            self._user_state.pop(user_id, None)
            await self.send_message(chat_id, self._admin_panel_text(),
                                    reply_markup=self._admin_kb())
            return

        if data.startswith("switch:"):
            key = data.split(":", 1)[1]
            label = next((lb for k, lb, _s in self._SWITCHES if k == key), key)
            new_val = await self._toggle_switch(key)
            await self.answer_callback(cb_id, f"{label}: {new_val.upper()}" if new_val else "")
            await self._send_switches(chat_id, user_id, message_id=message_id)
            return

        if data == "lucky_toggle":
            on = self.db.get_setting("lucky_enabled", "off") == "on"
            self.db.set_setting("lucky_enabled", "off" if on else "on")
            await self.answer_callback(cb_id, f"🍀 Lucky Code: {'OFF' if on else 'ON'}")
            await self._send_lucky(chat_id, user_id, message_id=message_id)
            return

        if data == "lucky_set":
            await self.answer_callback(cb_id)
            self._user_state[user_id] = "awaiting_lucky_code"
            await self.send_message(
                chat_id,
                "🍀 Set korte pathao: <code>CHANCE BONUS</code>\n"
                "Example: <code>5 2</code> = 5% code e extra 2 tk\nBondho korte: <code>off</code>",
                reply_markup=cancel_keyboard())
            return


        if data.startswith("botupdate_") and self._is_admin(user_id):
            if data == "botupdate_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                self._bot_update_pending.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
                return
            if data == "botupdate_cancel":
                self._user_state.pop(user_id, None)
                self._bot_update_pending.pop(user_id, None)
                await self.answer_callback(cb_id, "❌ Cancelled")
                await self._show(chat_id, "❌ <b>Bot Update cancelled.</b> Nothing was uploaded.",
                                 {"inline_keyboard": [[{"text": "⬅️ Back to Admin",
                                                         "callback_data": "botupdate_back",
                                                         "style": "primary"}]]},
                                 message_id)
                return
            if data == "botupdate_confirm":
                pending = self._bot_update_pending.get(user_id)
                if pending and pending.get("committing"):
                    await self.answer_callback(cb_id, "⏳ Uploading, please wait...")
                    return
                await self.answer_callback(cb_id, "📤 Uploading...")
                await self._bot_update_confirm(chat_id, user_id, message_id)
                return
            await self.answer_callback(cb_id)
            return

        if data.startswith("railway_") and self._is_admin(user_id):
            if data == "railway_back":
                self._ai_key_pending.pop(user_id, None)
                self._var_pending.pop(user_id, None)
                self._stop_railway_log(user_id)
                self._stop_railway_metrics(user_id)
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
                return
            if data == "railway_home":
                self._ai_key_pending.pop(user_id, None)
                self._var_pending.pop(user_id, None)
                if self._user_state.get(user_id) in (
                        "awaiting_ai_api_key", "awaiting_var_name",
                        "awaiting_var_value"):
                    self._user_state.pop(user_id, None)
                await self.answer_callback(cb_id, "👑 Prime Hosters")
                await self._send_railway_panel(chat_id, user_id, message_id=message_id)
                return
            if data == "railway_daily":
                await self.answer_callback(cb_id, "📊 Daily Report")
                await self._send_railway_daily_report(chat_id, user_id, message_id=message_id)
                return
            if data == "railway_metrics":
                await self.answer_callback(cb_id, "📈 RAM/CPU 🔴")
                await self._send_railway_metrics(chat_id, user_id, message_id=message_id)
                return
            if data == "railway_metrics_stop":
                self._stop_railway_metrics(user_id)
                await self.answer_callback(cb_id, "⏹ Live RAM/CPU stopped")
                metrics = await self._railway_metrics()
                await self._show(
                    chat_id,
                    self._railway_metrics_screen(metrics, live=False, note="<i>Live RAM/CPU stopped.</i>"),
                    self._railway_metrics_keyboard(live=False), message_id)
                return
            if data == "railway_log":
                self._stop_railway_metrics(user_id)
                await self.answer_callback(cb_id, "📜 Live Log 🔴")
                await self._send_railway_log(chat_id, user_id, message_id=message_id)
                return
            if data == "railway_log_stop":
                self._stop_railway_log(user_id)
                await self.answer_callback(cb_id, "⏹ Live log stopped")
                body, err = await self._railway_log_text()
                await self._show(
                    chat_id,
                    self._railway_log_screen(body or err or "(no log lines yet)", live=False,
                                             note="<i>Live log stopped.</i>"),
                    self._railway_log_keyboard(live=False), message_id)
                return
            if data in ("railway_keys", "railway_keys_refresh", "railway_vars") or data.startswith(
                    ("railway_key_", "railway_vars_p", "railway_var_")):
                self._stop_railway_log(user_id)
                self._stop_railway_metrics(user_id)
                await self._handle_var_callback(cb_id, chat_id, user_id,
                                                data, message_id)
                return
            if data == "railway_aikey":
                self._stop_railway_log(user_id)
                self._stop_railway_metrics(user_id)
                await self.answer_callback(cb_id, "🤖 AI API Key")
                await self._send_ai_key_home(chat_id, user_id, message_id=message_id)
                return
            if data == "railway_aikey_set":
                self._user_state[user_id] = "awaiting_ai_api_key"
                self._ai_key_pending[user_id] = {"message_id": message_id,
                                                 "expires": time.monotonic() + 600.0}
                await self.answer_callback(cb_id, "🔑 Paste the key")
                await self._show(
                    chat_id,
                    "🔑 <b>Set AI API Key</b>\n━━━━━━━━━━━━━━\n"
                    "Paste your Gemini API key here now.\n\n"
                    "🗑 Your key message will be deleted automatically.\n"
                    "The key is saved directly to the hosting variable — "
                    "it is never shown or stored in the bot.",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel", "callback_data": "railway_aikey_cancel",
                         "style": "danger"}]]},
                    message_id)
                return
            if data == "railway_aikey_cancel":
                self._user_state.pop(user_id, None)
                self._ai_key_pending.pop(user_id, None)
                await self.answer_callback(cb_id, "❌ Cancelled")
                await self._send_ai_key_home(
                    chat_id, user_id, message_id=message_id,
                    note="❌ Cancelled. Key was not changed.")
                return
            if data == "railway_aikey_remove":
                await self.answer_callback(cb_id, "⚠️ Remove the key?")
                await self._show(
                    chat_id,
                    "🗑 <b>Remove AI API Key</b>\n━━━━━━━━━━━━━━\n"
                    "The AI key will be removed and the bot will redeploy. "
                    "AI Auto Reply will stop answering until a new key is set.\n\n"
                    "Are you sure?",
                    {"inline_keyboard": [
                        [{"text": "✅ Yes, Remove", "callback_data": "railway_aikey_remove_yes",
                          "style": "success"},
                         {"text": "❌ No", "callback_data": "railway_aikey", "style": "danger"}],
                    ]},
                    message_id)
                return
            if data == "railway_aikey_remove_yes":
                ok, err = await self._railway_write_ai_key(None)
                if not ok:
                    await self.answer_callback(cb_id, "⚠️ Remove failed", show_alert=True)
                    await self._send_ai_key_home(
                        chat_id, user_id, message_id=message_id,
                        note=("❌ <b>Key could not be removed.</b>\n"
                              f"{html.escape(err)}\nThe key is unchanged."))
                    return
                self._ai_key_status_override = False
                deployed, derr = await self._railway_redeploy_current()
                await self.answer_callback(cb_id, "✅ Key removed")
                if deployed:
                    note = ("✅ <b>Key removed.</b>\n⏳ Deploying... you will get the "
                            "✅ Deploy Successful message here.")
                else:
                    note = ("✅ <b>Key removed.</b>\n"
                            f"⚠️ Auto-deploy did not start ({html.escape(derr[:120])}). "
                            "Tap 🚀 Redeploy in 👑 Prime Hosters.")
                await self._send_ai_key_home(chat_id, user_id, message_id=message_id, note=note)
                return
            if data in ("railway_restart", "railway_redeploy"):
                action = "Restart" if data == "railway_restart" else "Redeploy"
                await self.answer_callback(cb_id, f"⚠️ Confirm {action}?")
                detail = ("The bot will restart. It will be back in a few seconds."
                          if action == "Restart" else
                          "Prime Hosters will rebuild and redeploy the bot from GitHub. "
                          "It will be back in about a minute.")
                await self._show(
                    chat_id,
                    f"👑 <b>Prime Hosters {action}</b>\n━━━━━━━━━━━━━━\n{detail}\n\nAre you sure?",
                    {"inline_keyboard": [
                        [{"text": f"✅ Yes, {action}", "callback_data": data + "_yes", "style": "success"},
                         {"text": "❌ No", "callback_data": "railway_home", "style": "danger"}],
                    ]},
                    message_id)
                return
            if data in ("railway_restart_yes", "railway_redeploy_yes"):
                action = "Restart" if data == "railway_restart_yes" else "Redeploy"
                self._stop_railway_log(user_id)
                self._stop_railway_metrics(user_id)
                deployment = await self._railway_deployment()
                dep_id = str(deployment.get("id") or "")
                if not dep_id:
                    await self.answer_callback(cb_id, "⚠️ Deployment not found.", show_alert=True)
                    await self._send_railway_panel(
                        chat_id, user_id, message_id=message_id,
                        note=f"⚠️ {action} failed: deployment not found.")
                    return
                if action == "Restart":
                    _data, err = await _railway_gql(
                        self.client,
                        "mutation($id: String!) { deploymentRestart(id: $id) }",
                        {"id": dep_id})
                else:
                    _data, err = await _railway_gql(
                        self.client,
                        "mutation($id: String!) { deploymentRedeploy(id: $id) { id status } }",
                        {"id": dep_id})
                if err:
                    await self.answer_callback(cb_id, f"⚠️ {action} failed", show_alert=True)
                    await self._send_railway_panel(
                        chat_id, user_id, message_id=message_id,
                        note=f"⚠️ {action} failed: {html.escape(err[:160])}")
                else:
                    await self.answer_callback(cb_id, f"✅ {action} started")
                    await self._show(
                        chat_id,
                        f"👑 <b>Prime Hosters {action}</b>\n━━━━━━━━━━━━━━\n"
                        f"✅ {action} started. The bot will be back shortly.",
                        {"inline_keyboard": [[
                            {"text": "🔙 Back", "callback_data": "railway_home", "style": "danger"}]]},
                        message_id)
                return
            await self.answer_callback(cb_id)
            return

        if data.startswith("welcomebtn:"):
            bid = data.split(":", 1)[1]
            btn = next((b for b in self._menu_customize()["welcome"]
                        if b["id"] == bid and b["on"]), None)
            if not btn:
                await self.answer_callback(cb_id, "⚠️ Button not available.", show_alert=True)
                return
            await self.answer_callback(cb_id)
            if btn["kind"] == "link":
                await self.send_message(
                    chat_id, f"🔗 <b>{html.escape(btn['label'])}</b>",
                    reply_markup={"inline_keyboard": [[
                        {"text": btn["label"], "url": btn["value"],
                         "style": btn.get("style") or "primary"}]]})
            else:
                await self.send_message(chat_id, html.escape(btn["value"]))
            return

        if data.startswith(("menubtn", "menucust_confirm")) and self._is_admin(user_id):
            cust = self._menu_customize()
            parts = data.split(":")
            if data == "menubtn_back":
                await self.answer_callback(cb_id)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data in ("menubtn_home", "menubtn:home"):
                await self.answer_callback(cb_id)
                await self._send_manage_buttons(chat_id, user_id, message_id=message_id)
            elif data == "menubtn_layout":
                await self.answer_callback(cb_id)
                await self._send_menubtn_layout(chat_id, user_id, message_id)
            elif data.startswith("menubtn_layout_set:"):
                cust["layout"] = parts[1]
                self._save_menu_customize(cust)
                await self.answer_callback(cb_id, "✅ Layout saved")
                await self._send_menubtn_layout(chat_id, user_id, message_id,
                                                note="✅ <b>Layout saved.</b>")
            elif data in ("menubtn_custom", "menubtn_welcome"):
                await self.answer_callback(cb_id)
                await self._send_extra_buttons(chat_id, user_id, parts[0].split("_")[1],
                                               message_id)
            elif data.startswith("menubtn:") and len(parts) > 1 and parts[1] in _MENU_CANONICAL and parts[1] != "withdraw":
                # Legacy Manage Buttons callback (pre-MenuCustomize message):
                # tapping it toggled ON/OFF. Keep that meaning.
                now_on = self._toggle_menu_button(parts[1])
                await self.answer_callback(
                    cb_id, "User: ON ✅" if now_on else "User: OFF ❌")
                await self._send_manage_buttons(chat_id, user_id, message_id=message_id)
            elif data.startswith("menubtn_detail:"):
                await self.answer_callback(cb_id)
                await self._send_menubtn_detail(chat_id, user_id, parts[1], message_id)
            elif data.startswith("menubtn_color:"):
                key, style = parts[1], parts[2]
                if key in _MENU_CANONICAL and style in (
                        "success", "primary", "danger", "default"):
                    item = cust["labels"].setdefault(key, {})
                    if style == "default":
                        item.pop("style", None)
                    else:
                        item["style"] = style
                    self._save_menu_customize(cust)
                    await self.answer_callback(
                        cb_id, "✅ Colour: " + self._COLOR_NAMES.get(
                            style, "⚪ Default"))
                else:
                    await self.answer_callback(cb_id)
                await self._send_menubtn_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_extra_color:"):
                which, idx, style = parts[1], int(parts[2]), parts[3]
                if which in ("custom", "welcome") and 0 <= idx < len(cust[which]) \
                        and style in ("success", "primary", "danger", "default"):
                    cust[which][idx]["style"] = (
                        "primary" if style == "default" else style)
                    self._save_menu_customize(cust)
                    await self.answer_callback(
                        cb_id, "✅ Colour: " + self._COLOR_NAMES.get(
                            style, "⚪ Default"))
                else:
                    await self.answer_callback(cb_id)
                await self._send_extra_detail(chat_id, user_id, which, idx,
                                              message_id)
            elif data.startswith("menubtn_toggle:"):
                key = parts[1]
                now_on = self._toggle_menu_button(key)
                await self.answer_callback(
                    cb_id, "User: ON ✅" if now_on else "User: OFF ❌")
                await self._send_menubtn_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_move:"):
                key, direction = parts[1], parts[2]
                order = cust["order"]
                i = order.index(key)
                j = i - 1 if direction == "up" else i + 1
                if 0 <= j < len(order):
                    order[i], order[j] = order[j], order[i]
                    cust["order"] = order
                    self._save_menu_customize(cust)
                    await self.answer_callback(cb_id, "✅ Moved")
                else:
                    await self.answer_callback(cb_id, "Already at the edge")
                await self._send_menubtn_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_reset:"):
                key = parts[1]
                cust["labels"].pop(key, None)
                self._save_menu_customize(cust)
                await self.answer_callback(cb_id, "♻️ Reset done")
                await self._send_menubtn_detail(chat_id, user_id, key, message_id,
                                                note="♻️ <b>Name/icon reset to default.</b>")
            elif data.startswith("menubtn_icon:"):
                key = parts[1]
                await self.answer_callback(cb_id)
                kb, row = [], []
                for icon in self._MENU_ICONS:
                    row.append({"text": icon, "callback_data": f"menubtn_icon_set:{key}:{icon}"})
                    if len(row) == 6:
                        kb.append(row); row = []
                if row:
                    kb.append(row)
                kb.append([{"text": "🔙 Back", "callback_data": f"menubtn_detail:{key}",
                            "style": "primary"},
                           {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                            "style": "danger"}])
                await self._show(
                    chat_id,
                    f"🎨 <b>Choose Icon — {html.escape(self._menu_button_label(key, cust))}</b>",
                    {"inline_keyboard": kb}, message_id)
            elif data.startswith("menubtn_icon_set:"):
                key, icon = parts[1], parts[2]
                cust["labels"].setdefault(key, {})["icon"] = icon
                self._save_menu_customize(cust)
                await self.answer_callback(cb_id, f"✅ Icon {icon}")
                await self._send_menubtn_detail(chat_id, user_id, key, message_id,
                                                note=f"✅ <b>Icon set to {icon}.</b>")
            elif data.startswith("menubtn_rename:"):
                key = parts[1]
                await self.answer_callback(cb_id)
                self._menucust[user_id] = {"action": "rename", "key": key,
                                           "msg": message_id}
                self._user_state[user_id] = "menucust_input"
                await self._show(
                    chat_id,
                    f"✏️ <b>Rename Button</b>\n\nCurrent: <b>{html.escape(self._menu_button_label(key, cust))}</b>\n"
                    "Type the new button name (2–40 characters):",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel", "callback_data": f"menubtn_detail:{key}",
                         "style": "danger"}]]}, message_id)
            elif data.startswith("menubtn_extra_add:"):
                which = parts[1]
                await self.answer_callback(cb_id)
                if len(cust[which]) >= 10:
                    await self._send_extra_buttons(chat_id, user_id, which, message_id,
                                                   note="⚠️ <b>Maximum 10 buttons.</b>")
                    return
                self._menucust[user_id] = {"action": "extra_label", "which": which,
                                           "msg": message_id}
                self._user_state[user_id] = "menucust_input"
                await self._show(
                    chat_id,
                    "➕ <b>Add Button</b>\n\nType the button label, for example "
                    "<code>📢 Channel</code>:",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel", "callback_data": f"menubtn_{which}",
                         "style": "danger"}]]}, message_id)
            elif data.startswith("menubtn_extra_kind:"):
                which, kind = parts[1], parts[2]
                sess = self._menucust.get(user_id) or {}
                sess.update({"action": "extra_value", "which": which, "kind": kind,
                             "msg": message_id})
                self._menucust[user_id] = sess
                self._user_state[user_id] = "menucust_input"
                await self.answer_callback(cb_id)
                prompt = ("Type the link (must start with <code>https://</code>):"
                          if kind == "link" else "Type the text users will see:")
                await self._show(
                    chat_id, f"➕ <b>{html.escape(sess.get('label', ''))}</b>\n\n{prompt}",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel", "callback_data": f"menubtn_{which}",
                         "style": "danger"}]]}, message_id)
            elif data.startswith("menubtn_extra:"):
                await self.answer_callback(cb_id)
                await self._send_extra_detail(chat_id, user_id, parts[1], int(parts[2]),
                                              message_id)
            elif data.startswith("menubtn_extra_toggle:"):
                which, idx = parts[1], int(parts[2])
                if 0 <= idx < len(cust[which]):
                    cust[which][idx]["on"] = not cust[which][idx]["on"]
                    self._save_menu_customize(cust)
                    await self.answer_callback(
                        cb_id, "ON ✅" if cust[which][idx]["on"] else "OFF ❌")
                await self._send_extra_detail(chat_id, user_id, which, idx, message_id)
            elif data.startswith("menubtn_extra_move:"):
                which, idx, direction = parts[1], int(parts[2]), parts[3]
                items = cust[which]
                j = idx - 1 if direction == "up" else idx + 1
                if 0 <= idx < len(items) and 0 <= j < len(items):
                    items[idx], items[j] = items[j], items[idx]
                    self._save_menu_customize(cust)
                    await self.answer_callback(cb_id, "✅ Moved")
                    idx = j
                else:
                    await self.answer_callback(cb_id, "Already at the edge")
                await self._send_extra_detail(chat_id, user_id, which, idx, message_id)
            elif data.startswith(("menubtn_extra_rename:", "menubtn_extra_value:")):
                which, idx = parts[1], int(parts[2])
                action = "extra_rename" if "rename" in data else "extra_edit_value"
                self._menucust[user_id] = {"action": action, "which": which,
                                           "idx": idx, "msg": message_id}
                self._user_state[user_id] = "menucust_input"
                await self.answer_callback(cb_id)
                prompt = ("Type the new button label:" if action == "extra_rename"
                          else "Type the new value:")
                await self._show(
                    chat_id, f"✏️ <b>Edit Button</b>\n\n{prompt}",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel",
                         "callback_data": f"menubtn_extra:{which}:{idx}",
                         "style": "danger"}]]}, message_id)
            elif data.startswith("menubtn_extra_delete_yes:"):
                which, idx = parts[1], int(parts[2])
                if 0 <= idx < len(cust[which]):
                    cust[which].pop(idx)
                    self._save_menu_customize(cust)
                await self.answer_callback(cb_id, "🗑 Deleted")
                await self._send_extra_buttons(chat_id, user_id, which, message_id,
                                               note="🗑 <b>Button deleted.</b>")
            elif data.startswith("menubtn_extra_delete:"):
                which, idx = parts[1], int(parts[2])
                await self.answer_callback(cb_id)
                label = cust[which][idx]["label"] if 0 <= idx < len(cust[which]) else ""
                await self._show(
                    chat_id,
                    f"🗑 <b>Delete Button?</b>\n\n<b>{html.escape(label)}</b>\n"
                    "This button will be permanently deleted.",
                    {"inline_keyboard": [[
                        {"text": "✅ Yes, Delete",
                         "callback_data": f"menubtn_extra_delete_yes:{which}:{idx}",
                         "style": "danger"},
                        {"text": "❌ Cancel",
                         "callback_data": f"menubtn_extra:{which}:{idx}",
                         "style": "primary"}]]}, message_id)
            elif data.startswith("menubtn_welcome_layout:"):
                _v = data.split(":", 1)[1]
                if _v in ("1", "2", "3"):
                    cust["welcome_layout"] = _v
                    self._save_menu_customize(cust)
                await self.answer_callback(cb_id, "✅ Layout saved")
                await self._send_extra_buttons(chat_id, user_id, "welcome",
                                               message_id)
            elif data == "menubtn_a2z":
                await self.answer_callback(cb_id)
                await self._send_a2z_home(chat_id, user_id, message_id)
            elif data.startswith("menubtn_a2z_group:"):
                await self.answer_callback(cb_id)
                await self._send_a2z_group(chat_id, user_id, parts[1], message_id)
            elif data.startswith("menubtn_a2z_detail:"):
                await self.answer_callback(cb_id)
                await self._send_a2z_detail(chat_id, user_id, parts[1], message_id)
            elif data.startswith("menubtn_a2z_layout_set:"):
                group, layout = parts[1], parts[2]
                _d = self._a2z()
                if layout == "default":
                    _d["layouts"].pop(group, None)
                elif layout in ("1", "2", "3"):
                    _d["layouts"][group] = layout
                self._save_a2z(_d)
                await self.answer_callback(cb_id, "✅ Layout saved")
                await self._send_a2z_group(chat_id, user_id, group, message_id,
                                            note="✅ <b>Layout saved.</b>")
            elif data.startswith("menubtn_a2z_layout:"):
                group = parts[1]
                await self.answer_callback(cb_id)
                _cur = self._a2z()["layouts"].get(group, "default")
                kb = [[{"text": ("✅ " if _cur == v else "") + label,
                        "callback_data": f"menubtn_a2z_layout_set:{group}:{v}",
                        "style": "success" if _cur == v else "primary"}]
                      for v, label in (("default", "Default layout"),
                                       ("1", "1 per row"), ("2", "2 per row"),
                                       ("3", "3 per row"))]
                kb.append([{"text": "🔙 Back",
                            "callback_data": f"menubtn_a2z_group:{group}",
                            "style": "primary"},
                           {"text": "🏠 Main Menu",
                            "callback_data": "back_to_menu", "style": "danger"}])
                await self._show(chat_id,
                                 "👑 <b>Button Layout</b> 👑\n━━━━━━━━━━━━━━\n"
                                 "Choose how these buttons are arranged.",
                                 {"inline_keyboard": kb}, message_id)
            elif data.startswith("menubtn_a2z_toggle:"):
                key = parts[1]
                _d = self._a2z()
                cfg = _d["buttons"].setdefault(key, {})
                cfg["on"] = cfg.get("on") is False
                self._save_a2z(_d)
                await self.answer_callback(
                    cb_id, "User: ON ✅" if cfg["on"] else "User: OFF ❌")
                if key == "open_app":
                    self._schedule_miniapp_menu_button(force=True)
                await self._send_a2z_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_a2z_color:"):
                key, style = parts[1], parts[2]
                _d = self._a2z()
                cfg = _d["buttons"].setdefault(key, {})
                if style == "default":
                    cfg.pop("style", None)
                elif style in ("success", "primary", "danger"):
                    cfg["style"] = style
                self._save_a2z(_d)
                await self.answer_callback(
                    cb_id, "✅ Colour: " + self._COLOR_NAMES.get(style, "⚪ Default"))
                await self._send_a2z_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_a2z_move:"):
                key, direction = parts[1], parts[2]
                group = self._A2Z_INFO[key][0]
                items = [it[0] for g, _t, its in self._A2Z_GROUPS
                         if g == group for it in its]
                _d = self._a2z()
                def _p(k):
                    v = (_d["buttons"].get(k) or {}).get("pos")
                    return v if isinstance(v, (int, float)) else self._A2Z_FLAT.index(k)
                ordered = sorted(items, key=_p)
                i = ordered.index(key)
                j = i - 1 if direction == "up" else i + 1
                if 0 <= j < len(ordered):
                    other = ordered[j]
                    _d["buttons"].setdefault(key, {})["pos"] = _p(other)
                    _d["buttons"].setdefault(other, {})["pos"] = _p(key)
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "✅ Moved")
                else:
                    await self.answer_callback(cb_id, "Already at the edge")
                await self._send_a2z_detail(chat_id, user_id, key, message_id)
            elif data.startswith("menubtn_a2z_reset:"):
                key = parts[1]
                _d = self._a2z()
                _d["buttons"].pop(key, None)
                self._save_a2z(_d)
                await self.answer_callback(cb_id, "♻️ Reset done")
                if key == "open_app":
                    self._schedule_miniapp_menu_button(force=True)
                await self._send_a2z_detail(
                    chat_id, user_id, key, message_id,
                    note="♻️ <b>Reset to default.</b>")
            elif data.startswith("menubtn_a2z_icon_set:"):
                key, icon = parts[1], parts[2]
                _d = self._a2z()
                _d["buttons"].setdefault(key, {})["icon"] = icon
                self._save_a2z(_d)
                await self.answer_callback(cb_id, f"✅ Icon {icon}")
                if key == "open_app":
                    self._schedule_miniapp_menu_button(force=True)
                await self._send_a2z_detail(chat_id, user_id, key, message_id,
                                            note=f"✅ <b>Icon set to {icon}.</b>")
            elif data.startswith("menubtn_a2z_icon:"):
                key = parts[1]
                await self.answer_callback(cb_id)
                kb, row = [], []
                for icon in self._MENU_ICONS:
                    row.append({"text": icon,
                                "callback_data": f"menubtn_a2z_icon_set:{key}:{icon}"})
                    if len(row) == 6:
                        kb.append(row); row = []
                if row:
                    kb.append(row)
                kb.append([{"text": "🔙 Back",
                            "callback_data": f"menubtn_a2z_detail:{key}",
                            "style": "primary"},
                           {"text": "🏠 Main Menu",
                            "callback_data": "back_to_menu", "style": "danger"}])
                await self._show(
                    chat_id,
                    f"🎨 <b>Choose Icon — {html.escape(self._a2z_label(key))}</b>",
                    {"inline_keyboard": kb}, message_id)
            elif data.startswith("menubtn_a2z_rename:"):
                key = parts[1]
                await self.answer_callback(cb_id)
                self._menucust[user_id] = {"action": "a2z_rename", "key": key,
                                           "msg": message_id}
                self._user_state[user_id] = "menucust_input"
                await self._show(
                    chat_id,
                    f"✏️ <b>Rename Button</b>\n\nCurrent: <b>{html.escape(self._a2z_label(key))}</b>\n"
                    "Type the new button name (1–40 characters). "
                    "It will show exactly as typed; function stays the same:",
                    {"inline_keyboard": [[
                        {"text": "❌ Cancel",
                         "callback_data": f"menubtn_a2z_detail:{key}",
                         "style": "danger"}]]}, message_id)
            elif data == "menucust_confirm":
                sess = self._menucust.pop(user_id, {}) or {}
                self._user_state.pop(user_id, None)
                action = sess.get("action")
                if action == "rename_confirm":
                    key = sess["key"]
                    cust["labels"].setdefault(key, {})["name"] = sess["name"]
                    self._save_menu_customize(cust)
                    await self.answer_callback(cb_id, "✅ Renamed")
                    await self._send_menubtn_detail(chat_id, user_id, key, message_id,
                                                    note="✅ <b>Button renamed.</b>")
                elif action == "extra_add_confirm":
                    which = sess["which"]
                    cust[which].append({
                        "id": secrets.token_hex(4), "label": sess["label"],
                        "kind": sess["kind"], "value": sess["value"], "on": True})
                    self._save_menu_customize(cust)
                    await self.answer_callback(cb_id, "✅ Button added")
                    await self._send_extra_buttons(chat_id, user_id, which, message_id,
                                                   note="✅ <b>Button added (ON).</b>")
                elif action == "a2z_rename_confirm":
                    key = sess["key"]
                    _d = self._a2z()
                    _d["buttons"].setdefault(key, {})["name"] = sess["name"]
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "✅ Renamed")
                    if key == "open_app":
                        self._schedule_miniapp_menu_button(force=True)
                    await self._send_a2z_detail(chat_id, user_id, key, message_id,
                                                note="✅ <b>Button renamed.</b>")
                elif action == "cty_rename_confirm":
                    _d = self._a2z()
                    _d["cty_display"].setdefault(
                        sess.get("ckey") or "", {})["name"] = sess["name"]
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "✅ Renamed")
                    await self._send_rong_country(
                        chat_id, user_id, sess.get("service") or "Instagram",
                        message_id=message_id)
                elif action == "svc_rename_confirm":
                    svc = sess["service"]
                    _d = self._a2z()
                    _d["svc_display"].setdefault(svc.lower(), {})["name"] = sess["name"]
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "✅ Renamed")
                    await self._send_service_colour(
                        chat_id, user_id, svc, message_id,
                        note="✅ <b>Service button renamed.</b> Function stays the same.")
                elif action in ("extra_rename_confirm", "extra_value_confirm"):
                    which, idx = sess["which"], sess["idx"]
                    if 0 <= idx < len(cust[which]):
                        if action == "extra_rename_confirm":
                            cust[which][idx]["label"] = sess["label"]
                        else:
                            cust[which][idx]["value"] = sess["value"]
                        self._save_menu_customize(cust)
                    await self.answer_callback(cb_id, "✅ Saved")
                    await self._send_extra_detail(chat_id, user_id, which, idx, message_id,
                                                  note="✅ <b>Saved.</b>")
                else:
                    await self.answer_callback(cb_id)
                    await self._send_manage_buttons(chat_id, user_id, message_id=message_id)
            else:
                await self.answer_callback(cb_id)
                await self._send_manage_buttons(chat_id, user_id, message_id=message_id)
            return

        if data.startswith("price_") and self._is_admin(user_id):
            await self._handle_price_callback(cb_id, chat_id, user_id, data, message_id)
            return

        if data.startswith("myticket:"):
            tid = data.split(":", 1)[1]
            t = self._get_ticket(int(tid)) if tid.isdigit() else None
            if not t or int(t.get("user_id") or 0) != user_id:
                await self.answer_callback(cb_id, "⚠️ Ticket not found.",
                                           show_alert=True)
                return
            await self.answer_callback(cb_id)
            kb = {"inline_keyboard": [[
                {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                 "style": "danger"}]]}
            if message_id:
                await self.edit_message_text(chat_id, int(message_id),
                                             self._ticket_text(t), reply_markup=kb)
            else:
                await self.send_message(chat_id, self._ticket_text(t),
                                        reply_markup=kb)
            return

        if data.startswith(("wm_", "apictl_", "notice_", "adminsaj_",
                            "switch_detail:", "switch_toggle:", "switch_list",
                            "rate_", "stats_", "ticket_", "ulist_", "banned_",
                            "pwithdraw_", "hot_", "ivasbal_", "panelbal", "ivas_block", "ivas_cache_clear", "ivas_group_test", "ivas_stock")) and self._is_admin(user_id):
            # ---- 6 Withdraw Methods ----
            if data == "wm_list":
                await self.answer_callback(cb_id)
                await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data == "wm_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data.startswith("wm_detail:"):
                await self.answer_callback(cb_id)
                idx = data.split(":", 1)[1]
                await self._send_wm_detail(chat_id, user_id,
                                           int(idx) if idx.isdigit() else -1,
                                           message_id=message_id)
            elif data.startswith("wm_color:"):
                _p = data.split(":")
                idx = int(_p[1]) if _p[1].isdigit() else -1
                style = _p[2] if len(_p) > 2 else ""
                methods = self._withdraw_methods()
                if 0 <= idx < len(methods) and style in (
                        "success", "primary", "danger", "default"):
                    _d = self._a2z()
                    _wm = _d.setdefault("wm", {})
                    _mcfg = _wm.setdefault("methods", {}).setdefault(methods[idx], {})
                    if style == "default":
                        _mcfg.pop("style", None)
                    else:
                        _mcfg["style"] = style
                    self._save_a2z(_d)
                    await self.answer_callback(
                        cb_id, "✅ Colour: " + self._COLOR_NAMES.get(style, "⚪ Default"))
                else:
                    await self.answer_callback(cb_id)
                await self._send_wm_detail(chat_id, user_id, idx,
                                           message_id=message_id)
            elif data.startswith("wm_move:"):
                _p = data.split(":")
                idx = int(_p[1]) if _p[1].isdigit() else -1
                direction = _p[2] if len(_p) > 2 else ""
                methods = self._withdraw_methods()
                _d = self._a2z()
                _wm = _d.setdefault("wm", {})
                _order = [m for m in (_wm.get("order") or []) if m in methods]
                _order += [m for m in methods if m not in _order]
                if 0 <= idx < len(methods):
                    i = _order.index(methods[idx])
                    j = i - 1 if direction == "up" else i + 1
                    if 0 <= j < len(_order):
                        _order[i], _order[j] = _order[j], _order[i]
                        _wm["order"] = _order
                        self._save_a2z(_d)
                        await self.answer_callback(cb_id, "✅ Moved")
                    else:
                        await self.answer_callback(cb_id, "Already at the edge")
                else:
                    await self.answer_callback(cb_id)
                await self._send_wm_detail(chat_id, user_id, idx,
                                           message_id=message_id)
            elif data.startswith("wm_icon_set:"):
                _p = data.split(":")
                idx = int(_p[1]) if _p[1].isdigit() else -1
                icon = _p[2] if len(_p) > 2 else ""
                methods = self._withdraw_methods()
                if 0 <= idx < len(methods) and icon:
                    _d = self._a2z()
                    _d.setdefault("wm", {}).setdefault("methods", {}) \
                        .setdefault(methods[idx], {})["icon"] = icon
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, f"✅ Icon {icon}")
                else:
                    await self.answer_callback(cb_id)
                await self._send_wm_detail(chat_id, user_id, idx,
                                           message_id=message_id)
            elif data.startswith("wm_icon:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                await self.answer_callback(cb_id)
                kb, row = [], []
                for icon in self._MENU_ICONS:
                    row.append({"text": icon,
                                "callback_data": f"wm_icon_set:{idx}:{icon}"})
                    if len(row) == 6:
                        kb.append(row); row = []
                if row:
                    kb.append(row)
                kb.append([{"text": "🔙 Back", "callback_data": f"wm_detail:{idx}",
                            "style": "primary"},
                           {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                            "style": "danger"}])
                await self._show(chat_id, "🎨 <b>Choose Icon</b>",
                                 {"inline_keyboard": kb}, message_id)
            elif data.startswith("wm_toggle_idx:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                methods = self._withdraw_methods()
                if 0 <= idx < len(methods):
                    m = methods[idx]
                    new_val = "off" if self._is_withdraw_method_enabled(m) else "on"
                    self.db.set_setting(f"wm_{m}", new_val)
                    await self.answer_callback(cb_id, f"{m}: {new_val.upper()}")
                else:
                    await self.answer_callback(cb_id)
                await self._send_wm_detail(chat_id, user_id, idx,
                                           message_id=message_id)
            elif data.startswith("wm_toggle:"):
                # Old stale button (name based) still works.
                method = data.split(":", 1)[1]
                if method in self._withdraw_methods():
                    new_val = "off" if self._is_withdraw_method_enabled(method) else "on"
                    self.db.set_setting(f"wm_{method}", new_val)
                    await self.answer_callback(cb_id, f"{method}: {new_val.upper()}")
                else:
                    await self.answer_callback(cb_id)
                await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data == "wm_add":
                await self.answer_callback(cb_id)
                self._tools[user_id] = {"wm_msg": message_id}
                self._user_state[user_id] = "wm_add_name"
                await self._show(
                    chat_id,
                    "➕ <b>Add Withdraw Method</b>\n\n"
                    "Type the method name, for example <code>Upay</code>.\n"
                    "It will be added in <b>OFF</b> state.",
                    {"inline_keyboard": [[{"text": "❌ Cancel",
                                           "callback_data": "wm_list",
                                           "style": "danger"}]]},
                    message_id)
            elif data == "wm_add_confirm":
                sess = self._tools.get(user_id) or {}
                name = sess.get("wm_new_name") or ""
                methods = self._withdraw_methods()
                self._user_state.pop(user_id, None)
                if name and name.lower() not in {m.lower() for m in methods}:
                    methods.append(name)
                    self._save_withdraw_methods(methods)
                    self.db.set_setting(f"wm_{name}", "off")
                    await self.answer_callback(cb_id, f"✅ {name} added (OFF)")
                    await self._send_wm_detail(
                        chat_id, user_id, len(methods) - 1, message_id=message_id,
                        note=f"✅ <b>{html.escape(name)}</b> added. "
                             "Turn it ON so users can see it.")
                else:
                    await self.answer_callback(cb_id, "⚠️ Method already exists.",
                                               show_alert=True)
                    await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("wm_edit_confirm:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                sess = self._tools.get(user_id) or {}
                name = sess.get("wm_new_name") or ""
                methods = self._withdraw_methods()
                self._user_state.pop(user_id, None)
                if 0 <= idx < len(methods) and name and name.lower() not in {
                        m.lower() for j, m in enumerate(methods) if j != idx}:
                    old = methods[idx]
                    was_on = self._is_withdraw_method_enabled(old)
                    methods[idx] = name
                    self._save_withdraw_methods(methods)
                    self.db.set_setting(f"wm_{name}", "on" if was_on else "off")
                    if old != name:
                        self.db.set_setting(f"wm_{old}", "")
                        _d = self._a2z(); _wm = _d.get("wm") or {}
                        _meth = _wm.get("methods") or {}
                        if old in _meth:
                            _meth[name] = _meth.pop(old)
                        _wm["methods"] = _meth
                        _wm["order"] = [name if x == old else x
                                        for x in (_wm.get("order") or [])]
                        _d["wm"] = _wm; self._save_a2z(_d)
                    await self.answer_callback(cb_id, f"✅ Renamed to {name}")
                    await self._send_wm_detail(
                        chat_id, user_id, idx, message_id=message_id,
                        note=f"✅ Method renamed: <b>{html.escape(old)}</b> → "
                             f"<b>{html.escape(name)}</b>.")
                else:
                    await self.answer_callback(cb_id, "⚠️ Could not rename.",
                                               show_alert=True)
                    await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("wm_edit:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                methods = self._withdraw_methods()
                await self.answer_callback(cb_id)
                if 0 <= idx < len(methods):
                    self._tools[user_id] = {"wm_idx": idx, "wm_msg": message_id}
                    self._user_state[user_id] = "wm_edit_name"
                    await self._show(
                        chat_id,
                        f"✏️ <b>Edit Method Name</b>\n\n"
                        f"Current: <b>{html.escape(methods[idx])}</b>\n"
                        "Type the new name:",
                        {"inline_keyboard": [[{"text": "❌ Cancel",
                                               "callback_data": f"wm_detail:{idx}",
                                               "style": "danger"}]]},
                        message_id)
                else:
                    await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("wm_delete_yes:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                methods = self._withdraw_methods()
                if 0 <= idx < len(methods):
                    gone = methods.pop(idx)
                    self._save_withdraw_methods(methods)
                    self.db.set_setting(f"wm_{gone}", "")
                    _d = self._a2z(); _wm = _d.get("wm") or {}
                    (_wm.get("methods") or {}).pop(gone, None)
                    _wm["order"] = [x for x in (_wm.get("order") or [])
                                    if x != gone]
                    _d["wm"] = _wm; self._save_a2z(_d)
                    await self.answer_callback(cb_id, f"🗑 {gone} deleted")
                    await self._send_wm_list(
                        chat_id, user_id, message_id=message_id,
                        note=f"🗑 <b>{html.escape(gone)}</b> deleted.")
                else:
                    await self.answer_callback(cb_id)
                    await self._send_wm_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("wm_delete:"):
                await self.answer_callback(cb_id)
                idx = data.split(":", 1)[1]
                await self._send_wm_delete_confirm(
                    chat_id, user_id, int(idx) if idx.isdigit() else -1,
                    message_id=message_id)
            # ---- 7 API Control ----
            elif data in ("apictl_list", "apictl_back"):
                await self.answer_callback(cb_id)
                if data == "apictl_back":
                    self._user_state.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._admin_panel_text(),
                        reply_markup=self._admin_kb())
                else:
                    await self._send_apictl_list(chat_id, user_id,
                                                 message_id=message_id)
            elif data.startswith("apictl_detail:"):
                await self.answer_callback(cb_id)
                await self._send_apictl_detail(chat_id, user_id,
                                               data.split(":", 1)[1],
                                               message_id=message_id)
            elif data.startswith("apictl_toggle:"):
                parts = data.split(":")
                prov = parts[1] if len(parts) > 1 else ""
                kind = parts[2] if len(parts) > 2 else ""
                if prov in dict(self._APINUM_PROVIDERS) and kind in ("console", "number"):
                    if not self._provider_configured(prov):
                        await self.answer_callback(
                            cb_id, "⚠️ API key is not set in hosting Variables.",
                            show_alert=True)
                    else:
                        key = f"api_{prov}_{kind}_enabled"
                        cur = self.db.get_setting(key, "on") != "off"
                        new_val = "off" if cur else "on"
                        self.db.set_setting(key, new_val)
                        if prov == "mk" and kind == "console":
                            self.db.set_setting("api_failover_active", "0")
                            self._mk_consecutive_failures = 0
                        if kind == "number":
                            self._hot_ranges_cache.clear()
                        if new_val == "on" and (kind == "console" or prov == "ivas"):
                            sync_fn = {"miahsms": self.sync_miahsms_ranges,
                                       "stex": self.sync_stex_ranges,
                                       "voltx": self.sync_voltx_ranges,
                                       "ivas": self.sync_ivas_numbers}.get(prov)
                            if sync_fn:
                                asyncio.create_task(sync_fn())
                        name = dict(self._APINUM_PROVIDERS)[prov]
                        await self.answer_callback(
                            cb_id, f"{name} {kind.title()}: {new_val.upper()}")
                else:
                    await self.answer_callback(cb_id)
                await self._send_apictl_detail(chat_id, user_id, prov,
                                               message_id=message_id)
            elif data == "apictl_failover":
                if not (self.mk.is_configured and self.miahsms.is_configured):
                    await self.answer_callback(
                        cb_id, "⚠️ Both MK and MiahSMS keys are required.",
                        show_alert=True)
                else:
                    new_val = "off" if self._is_failover_enabled() else "on"
                    self.db.set_setting("api_failover_enabled", new_val)
                    if new_val == "off":
                        self.db.set_setting("api_failover_active", "0")
                    await self.answer_callback(cb_id, f"Auto-Failover: {new_val.upper()}")
                await self._send_apictl_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("apictl_check:"):
                prov = data.split(":", 1)[1]
                await self.answer_callback(cb_id, "🔄 Checking...")
                status = await self._apictl_check(prov)
                name = dict(self._APINUM_PROVIDERS).get(prov, prov)
                await self._send_apictl_detail(
                    chat_id, user_id, prov, message_id=message_id,
                    note=f"{status} <b>{html.escape(name)}</b> status checked.")
            elif data.startswith("apictl_get:"):
                prov = data.split(":", 1)[1]
                if prov not in dict(self._APINUM_PROVIDERS):
                    await self.answer_callback(cb_id)
                    await self._send_apictl_list(chat_id, user_id,
                                                 message_id=message_id)
                elif not self._provider_on(prov):
                    await self.answer_callback(
                        cb_id, "⚠️ Number is OFF for this API. Turn Number ON first.",
                        show_alert=True)
                else:
                    await self.answer_callback(cb_id)
                    await self._send_apinum_services(chat_id, user_id, prov,
                                                     message_id=message_id,
                                                     from_apictl=True)
            elif data == "ivas_cache_clear":
                _before = sum(int(r.get("avail") or 0)
                              for r in self.db.list_all_ranges_stock())
                await self.answer_callback(cb_id, "🔄 Clearing cache & resyncing...")
                await self._send_apictl_detail(
                    chat_id, user_id, "ivas", message_id=message_id,
                    note="🔄 <b>Cache clear & resync cholche…</b> "
                         "shesh hole ei page auto-update hobe.")
                async def _cache_done(_result):
                    _cnt, _info = _result
                    _after = sum(int(r.get("avail") or 0)
                                 for r in self.db.list_all_ranges_stock())
                    _last = float(getattr(self, "_ivas_last_sync_at", 0) or 0)
                    _last_txt = (datetime.datetime.fromtimestamp(
                        _last, datetime.timezone(datetime.timedelta(hours=6))
                    ).strftime("%I:%M %p") if _last else "not yet")
                    _err = getattr(self, "_ivas_last_sync_error", "")
                    await self._send_apictl_detail(
                        chat_id, user_id, "ivas", message_id=message_id,
                        note=((f"⚠️ <b>Sync failed:</b> {html.escape(_err)}")
                              if _err else
                              (f"🔄 <b>Cache cleared & resynced.</b> "
                               f"Stock {_before} → {_after} · "
                               f"Last sync {_last_txt}\n"
                               f"{html.escape(str(_info))}")))
                self._ivas_sync_background(clear_cache=True, on_done=_cache_done)
            elif data == "ivas_group_test":
                _gid = os.getenv("TELEGRAM_LOG_CHAT_ID", "").strip()
                if not _gid:
                    await self.answer_callback(
                        cb_id, "🚫 OTP Group ID set nai. Variables e TELEGRAM_LOG_CHAT_ID bosao.",
                        show_alert=True)
                elif not self._is_otp_group_enabled():
                    await self.answer_callback(
                        cb_id, "🚫 OTP Group Forward OFF ache. Bot Switches theke ON koro.",
                        show_alert=True)
                else:
                    _res = await self.send_message(
                        _gid, "📢 <b>MR PRIME OTP — Group Test</b>\n✅ IVAS console forward connected.")
                    if _res and _res.get("ok"):
                        await self.answer_callback(cb_id, "✅ Test sent to OTP group")
                    else:
                        await self.answer_callback(
                            cb_id, "⚠️ OTP group e test jayni — bot group e ache kina / permission check koro.",
                            show_alert=True)
                await self._send_apictl_detail(chat_id, user_id, "ivas",
                                               message_id=message_id)
            elif data in ("ivas_stock_list", "ivas_stock_resync") or \
                    data.startswith(("ivas_stock:", "ivas_stockc:")):
                if data == "ivas_stock_resync":
                    await self.answer_callback(cb_id, "🔄 Resyncing IVAS stock...")
                    await self._send_ivas_stock_list(
                        chat_id, user_id, message_id=message_id,
                        note="🔄 <b>Resync cholche…</b> shesh hole page auto-update hobe.",
                        _auto=True)
                    async def _resync_done(_result):
                        _cnt, _info = _result
                        _err = getattr(self, "_ivas_last_sync_error", "")
                        _si = getattr(self, "_ivas_last_sync_info", {}) or {}
                        await self._send_ivas_stock_list(
                            chat_id, user_id, message_id=message_id,
                            note=("⚠️ <b>Sync failed:</b> " + html.escape(_err)
                                  if _err else
                                  "🔄 <b>Resync done.</b> IVAS theke paoa "
                                  f"<b>{_si.get('fetched', _cnt)}</b> · notun "
                                  f"{_si.get('added', 0)} · removed "
                                  f"{_si.get('removed', 0)}"),
                            _auto=True)
                    # Plain Resync must not clear the pool first:
                    # authoritative sync already reconciles, and a
                    # partial/429 fetch after a clear would shrink
                    # stock (Prime: Resync koreo asena / 6ta->4ta).
                    # Clear Cache & Resync stays the separate button.
                    self._ivas_sync_background(clear_cache=False, on_done=_resync_done)
                elif data == "ivas_stock_list":
                    await self.answer_callback(cb_id)
                    await self._send_ivas_stock_list(chat_id, user_id, message_id=message_id)
                else:
                    await self.answer_callback(cb_id)
                    _p = data.split(":")
                    _key = _p[1] if len(_p) > 1 else ""
                    await self._send_ivas_stock_country(
                        chat_id, user_id,
                        int(_key) if _key.isdigit() else _key,
                        int(_p[2]) if len(_p) > 2 and _p[2].lstrip("-").isdigit() else 0,
                        message_id=message_id)
            elif data in ("ivas_blocked_page", "ivas_block_list",
                          "ivas_block_add", "ivas_block_remove",
                          "ivas_block_clear", "ivas_block_clear_yes"):
                if not self._is_admin(user_id):
                    await self.answer_callback(cb_id)
                elif data == "ivas_blocked_page":
                    await self.answer_callback(cb_id)
                    await self._send_ivas_blocked_page(
                        chat_id, user_id, message_id=message_id)
                elif data == "ivas_block_list":
                    await self.answer_callback(cb_id, "📋 Blocked list")
                    await self._send_ivas_blocked_page(
                        chat_id, user_id, message_id=message_id, show_list=True)
                elif data in ("ivas_block_add", "ivas_block_remove"):
                    mode = "add" if data == "ivas_block_add" else "remove"
                    self._user_state[user_id] = f"awaiting_ivas_block_{mode}"
                    await self.answer_callback(
                        cb_id, "➕ Paste numbers" if mode == "add" else "♻️ Paste numbers")
                    await self._show(
                        chat_id,
                        ("🚫 <b>Block Used Numbers</b>\n"
                         "Paste numbers, one per line (any format, "
                         "with or without country code):"
                         if mode == "add" else
                         "♻️ <b>Unblock Numbers</b>\n"
                         "Paste numbers to unblock, one per line:"),
                        {"inline_keyboard": [
                            [{"text": "🔙 Back",
                              "callback_data": "ivas_blocked_page",
                              "style": "primary"},
                             {"text": "🏠 Main Menu",
                              "callback_data": "back_to_menu",
                              "style": "danger"}]]},
                        message_id)
                elif data == "ivas_block_clear":
                    await self.answer_callback(cb_id)
                    await self._show(
                        chat_id,
                        "🗑 <b>Clear all blocked numbers?</b>\n"
                        "They can go to users again after next stock sync.",
                        {"inline_keyboard": [
                            [{"text": "✅ Yes, Clear All",
                              "callback_data": "ivas_block_clear_yes",
                              "style": "danger"},
                             {"text": "❌ Cancel",
                              "callback_data": "ivas_blocked_page",
                              "style": "primary"}],
                            [{"text": "🔙 Back",
                              "callback_data": "ivas_blocked_page",
                              "style": "primary"},
                             {"text": "🏠 Main Menu",
                              "callback_data": "back_to_menu",
                              "style": "danger"}]]},
                        message_id)
                else:  # ivas_block_clear_yes
                    cleared = await asyncio.to_thread(self.db.clear_ivas_blocked)
                    await self.answer_callback(cb_id, f"🗑 Cleared {cleared}")
                    await self._send_ivas_blocked_page(
                        chat_id, user_id, message_id=message_id,
                        note=f"🗑 <b>Cleared {cleared} blocked numbers.</b>")
            # ---- 10 Notice ----
            elif data in ("notice_page", "notice_back"):
                await self.answer_callback(cb_id)
                if data == "notice_back":
                    self._user_state.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._admin_panel_text(),
                        reply_markup=self._admin_kb())
                else:
                    await self._send_notice_page(chat_id, user_id,
                                                 message_id=message_id)
            elif data == "notice_toggle":
                new_val = "off" if self._notice_on() else "on"
                self.db.set_setting("bot_notice_enabled", new_val)
                await self.answer_callback(cb_id, f"📢 Notice: {new_val.upper()}")
                await self._send_notice_page(chat_id, user_id, message_id=message_id)
            elif data == "notice_edit":
                await self.answer_callback(cb_id)
                self._tools[user_id] = {"notice_msg": message_id}
                self._user_state[user_id] = "notice_edit"
                cur = self._notice_text_raw() or "None"
                await self._show(
                    chat_id,
                    "✏️ <b>Edit Notice</b>\n\n"
                    f"Current: {html.escape(cur)}\n\n"
                    "Type the new notice text:",
                    {"inline_keyboard": [[{"text": "❌ Cancel",
                                           "callback_data": "notice_page",
                                           "style": "danger"}]]},
                    message_id)
            elif data == "notice_edit_confirm":
                sess = self._tools.get(user_id) or {}
                new_text = sess.get("notice_new") or ""
                self._user_state.pop(user_id, None)
                if new_text:
                    self.db.set_setting("bot_notice", new_text)
                    self.db.set_setting("bot_notice_enabled", "on")
                    await self.answer_callback(cb_id, "✅ Notice saved & ON")
                else:
                    await self.answer_callback(cb_id)
                await self._send_notice_page(chat_id, user_id, message_id=message_id)
            elif data == "notice_delete":
                await self.answer_callback(cb_id)
                txt = self._notice_text_raw() or "None"
                await self._show(
                    chat_id,
                    "🗑 <b>Delete Notice?</b>\n\n"
                    f"📢 {html.escape(txt)}\n\n"
                    "Users will no longer see this notice.",
                    {"inline_keyboard": [
                        [{"text": "✅ Yes, Delete",
                          "callback_data": "notice_delete_yes", "style": "danger"},
                         {"text": "❌ Cancel", "callback_data": "notice_page",
                          "style": "primary"}],
                        [{"text": "🔙 Back", "callback_data": "notice_page",
                          "style": "primary"},
                         {"text": "🏠 Main Menu", "callback_data": "back_to_menu",
                          "style": "danger"}]]},
                    message_id)
            elif data == "notice_delete_yes":
                self.db.set_setting("bot_notice", "")
                self.db.set_setting("bot_notice_enabled", "off")
                await self.answer_callback(cb_id, "🗑 Notice deleted")
                await self._send_notice_page(
                    chat_id, user_id, message_id=message_id,
                    note="🗑 <b>Notice deleted.</b>")
            # ---- 11 Admin Sajano ----
            elif data == "adminsaj_list":
                await self.answer_callback(cb_id)
                await self._send_admin_sajano(chat_id, user_id, message_id=message_id)
            elif data == "adminsaj_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data.startswith("adminsaj_move:"):
                parts = data.split(":")
                order = self._admin_panel_order()
                try:
                    idx, direction = int(parts[1]), int(parts[2])
                except (IndexError, ValueError):
                    idx, direction = -1, 0
                j = idx + direction
                if 0 <= idx < len(order) and 0 <= j < len(order):
                    order[idx], order[j] = order[j], order[idx]
                    self.db.set_setting("admin_panel_order", json.dumps(order))
                    await self.answer_callback(cb_id, f"✅ {order[j]} moved")
                else:
                    await self.answer_callback(cb_id, "⚠️ Already at the edge.")
                await self._send_admin_sajano(chat_id, user_id, message_id=message_id)
            # ---- 12 Switch detail ----
            elif data == "switch_list":
                await self.answer_callback(cb_id)
                await self._send_switches(chat_id, user_id, message_id=message_id)
            elif data.startswith("switch_detail:"):
                await self.answer_callback(cb_id)
                await self._send_switch_detail(chat_id, user_id,
                                               data.split(":", 1)[1],
                                               message_id=message_id)
            elif data.startswith("switch_toggle:"):
                key = data.split(":", 1)[1]
                new_val = await self._toggle_switch(key)
                label = next((lb for k, lb, _s in self._SWITCHES if k == key), key)
                await self.answer_callback(
                    cb_id, f"{label}: {new_val.upper()}" if new_val else "")
                await self._send_switch_detail(chat_id, user_id, key,
                                               message_id=message_id)
            # ---- 13 Rate detail ----
            elif data == "rate_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data == "rate_list":
                await self.answer_callback(cb_id)
                page = (self._tools.get(user_id) or {}).get("rate_page", 0)
                await self._send_rate_list(chat_id, user_id,
                                           message_id=message_id, page=page)
            elif data.startswith("rate_page:"):
                page = (self._tools.get(user_id) or {}).get("rate_page", 0)
                try:
                    page += int(data.split(":", 1)[1])
                except ValueError:
                    pass
                await self.answer_callback(cb_id)
                await self._send_rate_list(chat_id, user_id,
                                           message_id=message_id, page=page)
            elif data.startswith("rate_detail:"):
                await self.answer_callback(cb_id)
                idx = data.split(":", 1)[1]
                await self._send_rate_detail(chat_id, user_id,
                                             int(idx) if idx.isdigit() else -1,
                                             message_id=message_id)
            elif data.startswith("rate_edit_confirm:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                sess = self._tools.get(user_id) or {}
                country = sess.get("rate_country") or ""
                rate = sess.get("rate_new")
                self._user_state.pop(user_id, None)
                if country and rate is not None:
                    self._apply_country_user_rate(country, float(rate))
                    await self.answer_callback(cb_id, f"✅ {country} rate {float(rate):g} tk")
                    await self._send_rate_detail(
                        chat_id, user_id, idx, message_id=message_id,
                        note=f"✅ <b>{html.escape(country)}</b> user rate is now "
                             f"<b>{float(rate):g} tk/code</b>.")
                else:
                    await self.answer_callback(cb_id)
                    await self._send_rate_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("rate_edit:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                countries = (self._tools.get(user_id) or {}).get("rate_countries") \
                    or sorted(self._country_rate_groups())
                await self.answer_callback(cb_id)
                if 0 <= idx < len(countries):
                    country = countries[idx]
                    self._tools.setdefault(user_id, {}).update(
                        {"rate_idx": idx, "rate_country": country,
                         "rate_msg": message_id})
                    self._user_state[user_id] = "rate_edit"
                    user_r, prov_r, profit = self._rate_values(country)
                    await self._show(
                        chat_id,
                        f"✏️ <b>Edit Rate — {html.escape(country)}</b>\n\n"
                        f"User: <b>{user_r} tk</b> | Provider: {prov_r} tk | "
                        f"Profit: <b>{profit} tk/code</b>\n\n"
                        "Type the new user rate (tk per code), "
                        "for example <code>1</code> or <code>0.5</code>:",
                        {"inline_keyboard": [[{"text": "❌ Cancel",
                                               "callback_data": f"rate_detail:{idx}",
                                               "style": "danger"}]]},
                        message_id)
                else:
                    await self._send_rate_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("rate_reset_yes:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                countries = (self._tools.get(user_id) or {}).get("rate_countries") \
                    or sorted(self._country_rate_groups())
                if 0 <= idx < len(countries):
                    country = countries[idx]
                    self._apply_country_user_rate(country, None)
                    await self.answer_callback(cb_id, f"♻️ {country} rate reset")
                    await self._send_rate_detail(
                        chat_id, user_id, idx, message_id=message_id,
                        note=f"♻️ <b>{html.escape(country)}</b> rate is back to default.")
                else:
                    await self.answer_callback(cb_id)
                    await self._send_rate_list(chat_id, user_id, message_id=message_id)
            elif data.startswith("rate_reset:"):
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                countries = (self._tools.get(user_id) or {}).get("rate_countries") \
                    or sorted(self._country_rate_groups())
                await self.answer_callback(cb_id)
                if 0 <= idx < len(countries):
                    country = countries[idx]
                    user_r, prov_r, profit = self._rate_values(country)
                    await self._show(
                        chat_id,
                        f"♻️ <b>Reset Rate — {html.escape(country)}?</b>\n\n"
                        f"User: <b>{user_r} tk</b> | Provider: {prov_r} tk | "
                        f"Profit: <b>{profit} tk/code</b>\n\n"
                        "The custom rate will be removed and the default "
                        "rate will apply again.",
                        {"inline_keyboard": [
                            [{"text": "✅ Yes, Reset",
                              "callback_data": f"rate_reset_yes:{idx}",
                              "style": "danger"},
                             {"text": "❌ Cancel",
                              "callback_data": f"rate_detail:{idx}",
                              "style": "primary"}],
                            [{"text": "🔙 Back",
                              "callback_data": f"rate_detail:{idx}",
                              "style": "primary"},
                             {"text": "🏠 Main Menu",
                              "callback_data": "back_to_menu", "style": "danger"}]]},
                        message_id)
                else:
                    await self._send_rate_list(chat_id, user_id, message_id=message_id)
            elif data=="panelbal_list" or data=="panelbal_refresh":
                await self.answer_callback(cb_id, "🔄 Refreshing...")
                await self._send_panel_balance(chat_id,user_id,message_id=message_id)
            elif data=="panelbal_back":
                await self.answer_callback(cb_id)
                await self.send_message(chat_id,self._admin_panel_text(),reply_markup=self._admin_kb())
            elif data.startswith("panelbal_refresh:"):
                await self.answer_callback(cb_id, "🔄 Refreshing...")
                await self._send_panel_balance(chat_id,user_id,message_id=message_id,panel=data.split(":",1)[1])
            elif data.startswith("panelbal:"):
                await self.answer_callback(cb_id, "🔄 Refreshing...")
                await self._send_panel_balance(chat_id,user_id,message_id=message_id,panel=data.split(":",1)[1])
            elif data in ("ivasbal_page", "ivasbal_refresh"):
                await self.answer_callback(cb_id, "🔄 Refreshing...")
                await self._send_panel_balance(
                    chat_id, user_id, message_id=message_id, panel="ivas")
            # ---- 14 Stats ----
            elif data == "stats_refresh":
                await self.answer_callback(cb_id, "🔄 Refreshed")
                await self._send_stats_detail(chat_id, user_id, message_id=message_id)
            elif data == "stats_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            # ---- 15 Tickets ----
            elif data in ("ticket_list", "ticket_back"):
                await self.answer_callback(cb_id)
                if data == "ticket_back":
                    self._user_state.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._admin_panel_text(),
                        reply_markup=self._admin_kb())
                else:
                    await self._send_ticket_list(chat_id, user_id,
                                                 message_id=message_id)
            elif data.startswith("ticket_detail:"):
                await self.answer_callback(cb_id)
                tid = data.split(":", 1)[1]
                await self._send_ticket_detail(
                    chat_id, user_id, int(tid) if tid.isdigit() else -1,
                    message_id=message_id)
            elif data.startswith("ticket_reply:"):
                tid = data.split(":", 1)[1]
                await self.answer_callback(cb_id)
                if tid.isdigit() and self._get_ticket(int(tid)):
                    self._tools[user_id] = {"ticket_id": int(tid),
                                            "ticket_msg": message_id}
                    self._user_state[user_id] = "ticket_reply"
                    await self._show(
                        chat_id,
                        f"💬 <b>Reply to Ticket #{tid}</b>\n\n"
                        "Type your reply — it will be sent to the user exactly "
                        "as you write it.",
                        {"inline_keyboard": [[{"text": "❌ Cancel",
                                               "callback_data": f"ticket_detail:{tid}",
                                               "style": "danger"}]]},
                        message_id)
                else:
                    await self._send_ticket_list(chat_id, user_id,
                                                 message_id=message_id)
            elif data.startswith("ticket_toggle:"):
                tid = data.split(":", 1)[1]
                t = self._get_ticket(int(tid)) if tid.isdigit() else None
                if t:
                    new_status = "closed" if t.get("status") == "open" else "open"
                    self._update_ticket(int(tid), status=new_status)
                    await self.answer_callback(
                        cb_id, f"🎫 Ticket #{tid}: {new_status.title()}")
                    await self._send_ticket_detail(chat_id, user_id, int(tid),
                                                   message_id=message_id)
                else:
                    await self.answer_callback(cb_id)
                    await self._send_ticket_list(chat_id, user_id,
                                                 message_id=message_id)
            # ---- 16 User List ----
            elif data == "ulist_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data.startswith("ulist_page:"):
                page = (self._tools.get(user_id) or {}).get("user_page", 0)
                try:
                    page += int(data.split(":", 1)[1])
                except ValueError:
                    pass
                await self.answer_callback(cb_id)
                await self._send_user_list(chat_id, user_id,
                                           message_id=message_id, page=page)
            elif data.startswith("ulist_open:"):
                uid_s = data.split(":", 1)[1]
                await self.answer_callback(cb_id)
                if uid_s.isdigit():
                    self._lookup_target[user_id] = int(uid_s)
                    await self._send_user_tab(chat_id, int(uid_s), "profile",
                                              message_id=message_id)
                else:
                    await self._send_user_list(chat_id, user_id,
                                               message_id=message_id)
            # ---- 17 Banned ----
            elif data == "banned_list":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self._send_banned_list(chat_id, user_id, message_id=message_id)
            elif data == "banned_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data.startswith("banned_unban:"):
                uid_s = data.split(":", 1)[1]
                if uid_s.isdigit() and self.db.set_user_banned(int(uid_s), False):
                    await self.answer_callback(cb_id, f"✅ User {uid_s} unbanned")
                    await self._send_banned_list(
                        chat_id, user_id, message_id=message_id,
                        note=f"✅ User <code>{uid_s}</code> is now unbanned.")
                else:
                    await self.answer_callback(cb_id, "⚠️ User not found.",
                                               show_alert=True)
                    await self._send_banned_list(chat_id, user_id,
                                                 message_id=message_id)
            # ---- 18 Pending Withdraw ----
            elif data in ("pwithdraw_list", "pwithdraw_back"):
                await self.answer_callback(cb_id)
                if data == "pwithdraw_back":
                    self._user_state.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._admin_panel_text(),
                        reply_markup=self._admin_kb())
                else:
                    await self._send_pending_withdraw_list(
                        chat_id, user_id, message_id=message_id)
            elif data.startswith("pwithdraw_detail:"):
                await self.answer_callback(cb_id)
                wid = data.split(":", 1)[1]
                await self._send_pending_withdraw_detail(
                    chat_id, user_id, int(wid) if wid.isdigit() else -1,
                    message_id=message_id)
            elif data.startswith(("pwithdraw_approve:", "pwithdraw_reject:")):
                action = "approve" if data.startswith("pwithdraw_approve:") else "reject"
                wid = data.split(":", 1)[1]
                if wid.isdigit():
                    result = await self._resolve_pending_withdraw(
                        chat_id, user_id, int(wid), action, message_id=message_id)
                    await self.answer_callback(cb_id, result)
                    await self._send_pending_withdraw_list(
                        chat_id, user_id, message_id=message_id,
                        note=f"<b>{html.escape(result)}</b>")
                else:
                    await self.answer_callback(cb_id)
                    await self._send_pending_withdraw_list(
                        chat_id, user_id, message_id=message_id)
            # ---- 19 Hot Country ----
            elif data in ("hot_list", "hot_back"):
                await self.answer_callback(cb_id)
                if data == "hot_back":
                    self._user_state.pop(user_id, None)
                    await self.send_message(
                        chat_id, self._admin_panel_text(),
                        reply_markup=self._admin_kb())
                else:
                    await self._send_hot_services(chat_id, user_id,
                                                  message_id=message_id)
            elif data.startswith("hot_svc:"):
                idx = data.split(":", 1)[1]
                services = (self._tools.get(user_id) or {}).get("hot_services") or []
                await self.answer_callback(cb_id)
                if idx.isdigit() and 0 <= int(idx) < len(services):
                    await self._send_hot_countries(chat_id, user_id,
                                                   services[int(idx)],
                                                   message_id=message_id)
                else:
                    await self._send_hot_services(chat_id, user_id,
                                                  message_id=message_id)
            elif data.startswith("hot_toggle:"):
                idx = data.split(":", 1)[1]
                sess = self._tools.get(user_id) or {}
                svc = sess.get("hot_service") or ""
                keys = sess.get("hot_keys") or []
                if svc and idx.isdigit() and 0 <= int(idx) < len(keys):
                    key = keys[int(idx)]
                    hot = await self._get_hot_ranges(svc)
                    btns = self._collect_country_buttons(svc, hot)
                    cur = next((bool(b.get("hot")) for b in btns
                                if b["key"] == key), False)
                    overrides = self._hot_overrides()
                    overrides[f"{svc}|{key}".lower()] = not cur
                    self.db.set_setting("hot_country_overrides",
                                        json.dumps(overrides))
                    label = key.split("|", 1)[0].title()
                    await self.answer_callback(
                        cb_id, f"🔥 {label}: {'ON' if not cur else 'OFF'}")
                    await self._send_hot_countries(chat_id, user_id, svc,
                                                   message_id=message_id)
                else:
                    await self.answer_callback(cb_id)
                    await self._send_hot_services(chat_id, user_id,
                                                  message_id=message_id)
            else:
                await self.answer_callback(cb_id)
            return

        if data.startswith("sajano_") and self._is_admin(user_id):
            _popup = ""
            if data.startswith("sajano_svcmove:"):
                _popup = "✅ Service order updated"
            elif data.startswith("sajano_svccolor_set:"):
                _st = data.rsplit(":", 1)[-1]
                _popup = "✅ Colour: " + self._COLOR_NAMES.get(_st, "⚪ Default")
            elif data.startswith("sajano_svclayout_set:"):
                _popup = "✅ Layout saved"
            await self.answer_callback(cb_id, _popup)
            if data == "sajano_back":
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data == "sajano_home":
                await self._send_sajano_home(chat_id, user_id, message_id=message_id)
            elif data == "sajano_svcorder":
                await self._send_svc_order(chat_id, user_id, message_id=message_id)
            elif data.startswith("sajano_svcmove:"):
                parts = data.split(":")
                services = list((self._sajano.get(user_id) or {}).get("svc_order") or self._svc_order_list())
                try:
                    idx, direction = int(parts[1]), int(parts[2])
                except (IndexError, ValueError):
                    idx, direction = -1, 0
                j = idx + direction
                if 0 <= idx < len(services) and 0 <= j < len(services):
                    services[idx], services[j] = services[j], services[idx]
                    self.db.set_setting("service_order", json.dumps(services))
                await self._send_svc_order(chat_id, user_id, message_id=message_id)
            elif data.startswith("sajano_fmt:"):
                fmt = int(data.split(":", 1)[1])
                note = ""
                if fmt in self._SAJANO_FORMATS:
                    self.db.set_setting("button_sajano_format", str(fmt))
                    note = (f"✅ <b>Sajano {fmt} chalu</b> — {html.escape(self._SAJANO_FORMATS[fmt])}. "
                            "User side e ekhon thekei emon dekhabe (realtime).")
                await self._send_sajano_home(chat_id, user_id, message_id=message_id, note=note)
            elif data.startswith("sajano_design:"):
                try:
                    dv = int(data.split(":", 1)[1])
                except ValueError:
                    dv = 1
                note = ""
                if dv in (1, 2, 3):
                    self.db.set_setting("service_design", str(dv))
                    note = f"✅ <b>Service Design V{dv} chalu</b> — GET NUMBER e service list ekhon emon dekhabe."
                await self._send_sajano_home(chat_id, user_id, message_id=message_id, note=note)
            elif data.startswith("sajano_svclayout_set:"):
                _lv = data.split(":", 1)[1]
                note = ""
                if _lv in ("1", "2", "3"):
                    self.db.set_setting("service_layout", _lv)
                    note = (f"✅ <b>Service Layout {_lv} per row</b> — "
                            "GET NUMBER service list ekhon emon dekhabe "
                            "(realtime, Mini App eo).")
                await self._send_sajano_home(chat_id, user_id,
                                             message_id=message_id, note=note)
            elif data.startswith("sajano_svc:"):
                services = (self._sajano.get(user_id) or {}).get("services") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    await self._send_sajano_order(chat_id, user_id, services[idx], message_id=message_id)
                else:
                    await self._send_sajano_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("sajano_move:"):
                svc = (self._sajano.get(user_id) or {}).get("service") or "Instagram"
                parts = data.split(":")
                btns = self._collect_country_buttons(svc)
                keys = [b["key"] for b in btns]
                try:
                    idx, direction = int(parts[1]), int(parts[2])
                except (IndexError, ValueError):
                    idx, direction = -1, 0
                j = idx + direction
                if 0 <= idx < len(keys) and 0 <= j < len(keys):
                    keys[idx], keys[j] = keys[j], keys[idx]
                    self._save_sajano_order(svc, keys)
                await self._send_sajano_order(chat_id, user_id, svc, message_id=message_id)
            elif data.startswith("sajano_color_mode:"):
                mode = data.split(":", 1)[1]
                note = ""
                if mode in self._RONG_MODES:
                    self.db.set_setting("button_color_mode", mode)
                    note = (f"✅ <b>Button Rong:</b> {html.escape(self._RONG_MODES[mode])} — "
                            "user side e ekhon thekei emon dekhabe (realtime).")
                await self._send_sajano_home(chat_id, user_id, message_id=message_id, note=note)
            elif data.startswith("sajano_svccolor_set:"):
                parts = data.split(":")
                services = list((self._sajano.get(user_id) or {}).get(
                    "svc_color_services") or self._all_services())
                try:
                    idx, style = int(parts[1]), parts[2]
                except (IndexError, ValueError):
                    idx, style = -1, ""
                if 0 <= idx < len(services) and style in (
                        "success", "primary", "danger", "default"):
                    colors = self._service_colors()
                    if style == "default":
                        colors.pop(services[idx].lower(), None)
                    else:
                        colors[services[idx].lower()] = style
                    self.db.set_setting("service_button_colors",
                                        json.dumps(colors))
                    await self._send_service_colour(
                        chat_id, user_id, services[idx], message_id,
                        note="✅ <b>Colour saved.</b> Users see it on the "
                             "next GET NUMBER service list.")
                else:
                    await self._send_sajano_home(chat_id, user_id,
                                                 message_id=message_id)
            elif data.startswith(("sajano_svcrename:", "sajano_svcicon:",
                                  "sajano_svcicon_set:", "sajano_svcreset:")):
                _parts = data.split(":")
                services = list((self._sajano.get(user_id) or {}).get(
                    "svc_color_services") or self._all_services())
                idx = int(_parts[1]) if len(_parts) > 1 and _parts[1].isdigit() else -1
                if not (0 <= idx < len(services)):
                    await self.answer_callback(cb_id)
                    await self._send_sajano_home(chat_id, user_id,
                                                 message_id=message_id)
                    return
                svc = services[idx]
                if data.startswith("sajano_svcrename:"):
                    await self.answer_callback(cb_id)
                    self._menucust[user_id] = {"action": "svc_rename",
                                               "service": svc, "idx": idx,
                                               "msg": message_id}
                    self._user_state[user_id] = "menucust_input"
                    await self._show(
                        chat_id,
                        f"✏️ <b>Rename Service Button</b>\n\nCurrent: <b>{html.escape(self._svc_display_name(svc))}</b>\n"
                        "Type the new display name (1–40 characters). "
                        "Function stays the same:",
                        {"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"sajano_svccolor:{idx}",
                             "style": "danger"}]]}, message_id)
                elif data.startswith("sajano_svcicon_set:"):
                    icon = _parts[2] if len(_parts) > 2 else ""
                    _d = self._a2z()
                    _d["svc_display"].setdefault(svc.lower(), {})["icon"] = icon
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, f"✅ Icon {icon}")
                    await self._send_service_colour(
                        chat_id, user_id, svc, message_id,
                        note=f"✅ <b>Icon set to {icon}.</b>")
                elif data.startswith("sajano_svcicon:"):
                    await self.answer_callback(cb_id)
                    kb, row = [], []
                    for icon in self._MENU_ICONS:
                        row.append({"text": icon,
                                    "callback_data": f"sajano_svcicon_set:{idx}:{icon}"})
                        if len(row) == 6:
                            kb.append(row); row = []
                    if row:
                        kb.append(row)
                    kb.append([{"text": "🔙 Back",
                                "callback_data": f"sajano_svccolor:{idx}",
                                "style": "primary"},
                               {"text": "🏠 Main Menu",
                                "callback_data": "back_to_menu",
                                "style": "danger"}])
                    await self._show(
                        chat_id,
                        f"🎨 <b>Choose Icon — {html.escape(self._svc_display_name(svc))}</b>",
                        {"inline_keyboard": kb}, message_id)
                else:  # reset display name/icon
                    _d = self._a2z()
                    _d["svc_display"].pop(svc.lower(), None)
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "♻️ Reset done")
                    await self._send_service_colour(
                        chat_id, user_id, svc, message_id,
                        note="♻️ <b>Name/icon reset to default.</b>")
            elif data.startswith("sajano_svccolor:"):
                services = list((self._sajano.get(user_id) or {}).get(
                    "svc_color_services") or self._all_services())
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    await self._send_service_colour(chat_id, user_id,
                                                    services[idx], message_id)
                else:
                    await self._send_sajano_home(chat_id, user_id,
                                                 message_id=message_id)
            elif data.startswith("sajano_color_svc:"):
                services = (self._sajano.get(user_id) or {}).get("services") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    await self._send_rong_country(chat_id, user_id, services[idx], message_id=message_id)
                else:
                    await self._send_sajano_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("sajano_color_set:"):
                sess = self._sajano.get(user_id) or {}
                svc = sess.get("rong_service") or "Instagram"
                keys = sess.get("rong_keys") or []
                parts = data.split(":")
                try:
                    idx, style = int(parts[1]), parts[2]
                except (IndexError, ValueError):
                    idx, style = -1, ""
                if 0 <= idx < len(keys) and style in ("success", "primary", "danger", "default"):
                    custom = self._rong_custom()
                    ckey = f"{svc}|{keys[idx]}".lower()
                    if style == "default":
                        custom.pop(ckey, None)
                    else:
                        custom[ckey] = style
                    self.db.set_setting("button_color_custom", json.dumps(custom))
                await self._send_rong_country(chat_id, user_id, svc, message_id=message_id)
            elif data.startswith(("sajano_ctyrename:", "sajano_ctyicon:",
                                  "sajano_ctyicon_set:", "sajano_ctyreset:")):
                sess = self._sajano.get(user_id) or {}
                svc = sess.get("rong_service") or "Instagram"
                keys = sess.get("rong_keys") or []
                _parts = data.split(":")
                idx = int(_parts[1]) if len(_parts) > 1 and _parts[1].isdigit() else -1
                if not (0 <= idx < len(keys)):
                    await self.answer_callback(cb_id)
                    await self._send_rong_country(chat_id, user_id, svc,
                                                  message_id=message_id)
                    return
                _ckey = f"{svc}|{keys[idx]}".lower()
                _btns = self._collect_country_buttons(svc)
                _cur = next((b for b in _btns if b["key"] == keys[idx]), None)
                _label = ((_cur.get("display") or _cur["text"])
                          if _cur else keys[idx]).replace(" 🔥", "")
                if data.startswith("sajano_ctyrename:"):
                    await self.answer_callback(cb_id)
                    _svcs = sess.get("services") or []
                    self._menucust[user_id] = {
                        "action": "cty_rename", "service": svc,
                        "ckey": _ckey, "label": _label, "msg": message_id,
                        "svc_idx": _svcs.index(svc) if svc in _svcs else 0}
                    self._user_state[user_id] = "menucust_input"
                    await self._show(
                        chat_id,
                        f"✏️ <b>Rename Country Button</b>\n\nCurrent: "
                        f"<b>{html.escape(_label)}</b>\n"
                        "Type the new display name (1–40 characters). "
                        "Function stays the same:",
                        {"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"sajano_color_svc:{(sess.get('services') or []).index(svc) if svc in (sess.get('services') or []) else 0}",
                             "style": "danger"}]]}, message_id)
                elif data.startswith("sajano_ctyicon_set:"):
                    icon = _parts[2] if len(_parts) > 2 else ""
                    _d = self._a2z()
                    _d["cty_display"].setdefault(_ckey, {})["icon"] = icon
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, f"✅ Icon {icon}")
                    await self._send_rong_country(
                        chat_id, user_id, svc, message_id=message_id)
                elif data.startswith("sajano_ctyicon:"):
                    await self.answer_callback(cb_id)
                    kb, row = [], []
                    for icon in self._MENU_ICONS:
                        row.append({"text": icon,
                                    "callback_data": f"sajano_ctyicon_set:{idx}:{icon}"})
                        if len(row) == 6:
                            kb.append(row); row = []
                    if row:
                        kb.append(row)
                    kb.append([{"text": "🔙 Back",
                                "callback_data": f"sajano_color_svc:{(sess.get('services') or []).index(svc) if svc in (sess.get('services') or []) else 0}",
                                "style": "primary"},
                               {"text": "🏠 Main Menu",
                                "callback_data": "back_to_menu",
                                "style": "danger"}])
                    await self._show(
                        chat_id,
                        f"🎨 <b>Choose Icon — {html.escape(_label)}</b>",
                        {"inline_keyboard": kb}, message_id)
                else:  # reset country name/icon
                    _d = self._a2z()
                    _d["cty_display"].pop(_ckey, None)
                    self._save_a2z(_d)
                    await self.answer_callback(cb_id, "♻️ Reset done")
                    await self._send_rong_country(
                        chat_id, user_id, svc, message_id=message_id)
            return

        if data.startswith("textedit_") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            if data == "textedit_back":
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(), reply_markup=self._admin_kb())
            elif data == "textedit_home":
                await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            elif data == "textedit_reset_all":
                await self._show(chat_id, "♻️ <b>Reset All Text?</b>\n\nAll custom texts will go back to default.",
                    {"inline_keyboard": [[{"text": "✅ Yes, Reset All", "callback_data": "textedit_reset_all_yes", "style": "danger"},
                                          {"text": "❌ Cancel", "callback_data": "textedit_home", "style": "primary"}]]}, message_id)
            elif data == "textedit_reset_all_yes":
                for key in self._TEXT_ITEMS:
                    self.db.set_setting(f"text_custom:{key}", "")
                await self._send_textedit_home(chat_id, user_id, message_id=message_id, note="♻️ <b>All texts reset to default.</b>")
            elif data.startswith("textedit_edit_confirm:"):
                key = data.split(":", 1)[1]
                sess = self._tools.get(user_id) or {}
                self._user_state.pop(user_id, None)
                if key in self._TEXT_ITEMS and sess.get("text_new") is not None:
                    self.db.set_setting(f"text_custom:{key}", str(sess["text_new"])[:3500])
                    await self._send_textedit_item(chat_id, user_id, key, message_id=message_id,
                        note=f"✅ <b>{html.escape(self._TEXT_ITEMS[key][0])}</b> saved — users see the new text now.")
                else:
                    await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("textedit_reset_yes:"):
                key = data.split(":", 1)[1]
                if key in self._TEXT_ITEMS:
                    self.db.set_setting(f"text_custom:{key}", "")
                    await self._send_textedit_item(chat_id, user_id, key, message_id=message_id,
                        note=f"♻️ <b>{html.escape(self._TEXT_ITEMS[key][0])}</b> reset to default.")
                else:
                    await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("textedit_item:"):
                key = data.split(":", 1)[1]
                self._user_state.pop(user_id, None)
                if key in self._TEXT_ITEMS:
                    await self._send_textedit_item(chat_id, user_id, key, message_id=message_id)
                else:
                    await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("textedit_reset:"):
                key = data.split(":", 1)[1]
                if key in self._TEXT_ITEMS:
                    label = self._TEXT_ITEMS[key][0]
                    await self._show(chat_id,
                        f"♻️ <b>Reset {html.escape(label)}?</b>\n\nCurrent custom text will be removed and the default will apply again.",
                        {"inline_keyboard": [[{"text": "✅ Yes, Reset", "callback_data": f"textedit_reset_yes:{key}", "style": "danger"},
                                              {"text": "❌ Cancel", "callback_data": f"textedit_item:{key}", "style": "primary"}],
                                             [{"text": "🔙 Back", "callback_data": f"textedit_item:{key}", "style": "primary"},
                                              {"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}]]}, message_id)
                else:
                    await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("textedit_edit:"):
                key = data.split(":", 1)[1]
                if key in self._TEXT_ITEMS:
                    label, default, placeholders = self._TEXT_ITEMS[key]
                    self._textedit[user_id] = {"key": key}
                    self._tools[user_id] = {"text_key": key, "text_msg": message_id}
                    self._user_state[user_id] = "textedit_confirm_input"
                    await self._show(chat_id,
                        f"✏️ <b>{html.escape(label)}</b>\n\nType the new text and send it.\n"
                        f"Placeholder: {html.escape(placeholders)}\n\n"
                        f"<b>Current:</b>\n<pre>{html.escape(self._custom_text(key) or default)}</pre>",
                        {"inline_keyboard": [[{"text": "❌ Cancel", "callback_data": f"textedit_item:{key}", "style": "danger"}]]}, message_id)
                else:
                    await self._send_textedit_home(chat_id, user_id, message_id=message_id)
            return

        if data.startswith(("addsvc_", "addhome")) and self._is_admin(user_id):
            if data == "addhome":
                await self.answer_callback(cb_id)
                await self._send_addsrv_home(chat_id, user_id, message_id=message_id)
            elif data == "addhome_back":
                await self.answer_callback(cb_id)
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data == "addsvc_new":
                await self.answer_callback(cb_id)
                await self._start_add_service(chat_id, user_id, message_id=message_id)
            elif data == "addsvc_cancel":
                await self.answer_callback(cb_id, "Cancelled")
                self._user_state.pop(user_id, None)
                self._addsvc_msg.pop(user_id, None)
                await self._send_addsrv_home(chat_id, user_id, message_id=message_id)
            elif data == "addsvc_list":
                await self.answer_callback(cb_id)
                await self._send_my_services(chat_id, user_id, message_id=message_id)
            elif data.startswith(("addsvc_detail:", "addsvc_dtoggle:",
                                   "addsvc_dedit:", "addsvc_ddelete:",
                                   "addsvc_ddelete_yes:", "addsvc_dedit_confirm:",
                                   "addsvc_dedit_cancel:",
                                   "addsvc_toggle:", "addsvc_delete:")):
                action, _, idx_s = data.partition(":")
                names = self._manual_services()
                idx = int(idx_s) if idx_s.isdigit() else -1
                if not (0 <= idx < len(names)):
                    await self.answer_callback(cb_id, "⚠️ List changed, please tap again.",
                                               show_alert=True)
                    await self._send_my_services(chat_id, user_id, message_id=message_id)
                    return
                name = names[idx]
                if action == "addsvc_detail":
                    await self.answer_callback(cb_id)
                    await self._send_my_service_detail(
                        chat_id, user_id, idx, message_id=message_id)
                elif action in ("addsvc_dtoggle", "addsvc_toggle"):
                    now_on = self.db.toggle_enabled_service(name)
                    await self.answer_callback(
                        cb_id, f"{name}: {'ON ✅' if now_on else 'OFF 🚫'}")
                    await self._send_my_service_detail(
                        chat_id, user_id, idx, message_id=message_id,
                        note=(f"{'✅ ON' if now_on else '🚫 OFF'} — "
                              f"<b>{self._service_icon(name)} {html.escape(name)}</b>"
                              + (" Users can see it now (with its ON ranges)."
                                 if now_on else " It is hidden from users now.")))
                elif action == "addsvc_dedit":
                    await self.answer_callback(cb_id)
                    self._addrange[user_id] = {"svc_idx": idx, "svc_msg": message_id}
                    self._user_state[user_id] = "addsvc_edit_name"
                    await self._show(
                        chat_id,
                        "✏️ <b>Edit Service Name</b>\n\n"
                        f"Old name: <b>{html.escape(name)}</b>\n\n"
                        "Type the new service name, for example "
                        "<code>WhatsApp</code>.",
                        {"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addsvc_detail:{idx}",
                             "style": "danger"}]]},
                        message_id)
                elif action == "addsvc_dedit_cancel":
                    await self.answer_callback(cb_id, "Cancelled")
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    await self._send_my_service_detail(
                        chat_id, user_id, idx, message_id=message_id)
                elif action == "addsvc_dedit_confirm":
                    sess = self._addrange.get(user_id) or {}
                    new_name = str(sess.get("svc_new_name") or "")
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    if not new_name or new_name == name:
                        await self.answer_callback(cb_id)
                        await self._send_my_service_detail(
                            chat_id, user_id, idx, message_id=message_id)
                        return
                    names[idx] = new_name
                    self._save_manual_services(names)
                    self.db.rename_service_rows(name, new_name)
                    # Move any service price to the new name too.
                    try:
                        prices = json.loads(
                            self.db.get_setting("service_prices", "{}") or "{}")
                    except (ValueError, TypeError):
                        prices = {}
                    if isinstance(prices, dict) and name in prices:
                        prices[new_name] = prices.pop(name)
                        self.db.set_setting("service_prices", json.dumps(prices))
                    await self.answer_callback(cb_id, "✅ Service renamed")
                    await self._send_my_service_detail(
                        chat_id, user_id, idx, message_id=message_id,
                        note="✅ <b>Service name updated successfully.</b>")
                elif action in ("addsvc_ddelete", "addsvc_delete"):
                    await self.answer_callback(cb_id)
                    await self._send_my_service_delete_confirm(
                        chat_id, user_id, idx, message_id=message_id)
                elif action == "addsvc_ddelete_yes":
                    names.pop(idx)
                    self._save_manual_services(names)
                    if name in self.db.get_enabled_services():
                        self.db.toggle_enabled_service(name)
                    kept = len(self.db.list_custom_ranges(name))
                    await self.answer_callback(cb_id, f"🗑 {name} deleted")
                    note = (f"🗑 <b>{html.escape(name)}</b> deleted."
                            + (f" Its {kept} custom range(s) are kept but hidden — "
                               "add the same service again to bring them back."
                               if kept else ""))
                    await self._send_my_services(
                        chat_id, user_id, message_id=message_id, note=note)
            return

        if data.startswith("addrange_") and self._is_admin(user_id):
            if data == "addrange_list":
                await self.answer_callback(cb_id)
                await self._send_addrange_home(chat_id, user_id, message_id=message_id)
                return
            if not data.startswith(("addrange_ctoggle:", "addrange_cdelete_yes:",
                                    "addrange_cedit_confirm:", "addrange_cname_confirm:",
                                    "addrange_capi_set:", "addrange_ccopy_yes:",
                                    "addrange_deloff_yes:")):
                await self.answer_callback(cb_id)
            if data == "addrange_new":
                await self._start_addrange(chat_id, user_id, message_id=message_id)
            elif data.startswith("addrange_svc:"):
                services = (self._addrange.get(user_id) or {}).get("services") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    svc = services[idx]
                    self._addrange[user_id] = {"service": svc}
                    self._user_state[user_id] = "addrange_country"
                    await self._show(
                        chat_id,
                        f"➕ <b>Add Range — {html.escape(svc)}</b>\n\n"
                        "Step 2: Country name likho, jemon <code>Nigeria</code> — flag auto bosbe 🇳🇬",
                        {"inline_keyboard": [[{"text": "❌ Cancel", "callback_data": "addrange_cancel", "style": "danger"}]]},
                        message_id)
                else:
                    await self._start_addrange(chat_id, user_id, message_id=message_id)
            elif data in ("addrange_back", "addrange_cancel"):
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                await self._send_addsrv_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("addrange_api:"):
                prov = data.split(":", 1)[1]
                sess = self._addrange.get(user_id) or {}
                if prov not in dict(self._ADDRANGE_PROVIDERS) or not sess.get("range_code"):
                    await self.send_message(chat_id, "⚠️ Age ➕ Add Range theke notun kore shuru koro.")
                    return
                sess["provider"] = prov
                self._user_state[user_id] = "addrange_confirm"
                prov_label = dict(self._ADDRANGE_PROVIDERS)[prov]
                await self._show(
                    chat_id,
                    "➕ <b>Confirm Add Range</b>\n\n"
                    f"🧩 Service: <b>{html.escape(str(sess['service']))}</b>\n"
                    f"🌍 Country: <b>{html.escape(self._custom_label(sess))}</b>\n"
                    f"📱 Range: <code>{html.escape(str(sess['range_code']))}</code>\n"
                    f"🔌 API: <b>{html.escape(prov_label)}</b>\n\n"
                    "Add korle user sathe sathe dekhbe (service ON thakle), "
                    "database + Supabase e save thakbe.",
                    {"inline_keyboard": [[
                        {"text": "✅ Confirm Add", "callback_data": "addrange_confirm", "style": "success"},
                        {"text": "❌ Cancel", "callback_data": "addrange_cancel", "style": "danger"},
                    ]]}, message_id,
                )
            elif data == "addrange_confirm":
                sess = self._addrange.get(user_id) or {}
                if not sess.get("range_code") or not sess.get("service"):
                    await self.send_message(chat_id, "⚠️ Age ➕ Add Range theke notun kore shuru koro.")
                    return
                row = self.db.add_custom_range(
                    str(sess["service"]), str(sess["country"]),
                    str(sess["range_code"]), str(sess.get("provider") or "auto"),
                )
                self._user_state.pop(user_id, None)
                self._addrange.pop(user_id, None)
                svc_on = self._service_visible(str(row["service_name"]))
                note = (f"✅ <b>Add hoye geche!</b> {html.escape(self._custom_label(row))} — "
                        f"<b>{html.escape(str(row['service_name']))}</b> · "
                        f"<code>{html.escape(str(row['range_code']))}</code>\n"
                        + ("User ekhon Get Number e dekhte parbe. 🎉" if svc_on else
                           "⚠️ Service ekhon OFF ache — Hide/Show theke service ON korlei user dekhbe."))
                await self._send_addrange_home(chat_id, user_id, message_id=message_id, note=note)
            elif data.startswith(("addrange_deloff:", "addrange_deloff_yes:",
                                   "addrange_deloff_cancel:")):
                action, _, origin = data.partition(":")
                origin = origin if origin in ("hide", "my") else "my"
                svc_name = (self._admin_hide_service.get(user_id)
                            if origin == "hide" else None)
                if action == "addrange_deloff":
                    if origin == "hide" and not svc_name:
                        await self._send_hide_services(
                            chat_id, user_id, message_id=message_id)
                    else:
                        await self._send_delete_off_confirm(
                            chat_id, user_id, message_id=message_id,
                            origin=origin, service_name=svc_name)
                elif action == "addrange_deloff_cancel":
                    if origin == "hide" and svc_name:
                        page = (self._hide.get(user_id) or {}).get("page", 0)
                        await self._send_hide_countries(
                            chat_id, user_id, svc_name, page=page,
                            message_id=message_id)
                    else:
                        await self._send_addrange_home(
                            chat_id, user_id, message_id=message_id)
                else:
                    deleted = self.db.delete_off_custom_ranges(
                        svc_name if origin == "hide" else None)
                    await self.answer_callback(
                        cb_id, f"🗑 Deleted {deleted} OFF range(s)")
                    note = f"✅ <b>Deleted {deleted} OFF range(s).</b>"
                    if origin == "hide" and svc_name:
                        page = (self._hide.get(user_id) or {}).get("page", 0)
                        await self._send_hide_countries(
                            chat_id, user_id, svc_name, page=page,
                            message_id=message_id, note=note)
                    else:
                        await self._send_addrange_home(
                            chat_id, user_id, message_id=message_id, note=note)
            elif data.startswith(("addrange_detail:", "addrange_ctoggle:",
                                  "addrange_cedit:", "addrange_cdelete:",
                                  "addrange_cdelete_yes:", "addrange_cback:",
                                  "addrange_cedit_confirm:", "addrange_cedit_cancel:",
                                  "addrange_cname:", "addrange_cname_confirm:",
                                  "addrange_cname_cancel:", "addrange_capi:",
                                  "addrange_capi_set:", "addrange_ccopy:",
                                  "addrange_ccopy_yes:")):
                parts = data.split(":")
                action = parts[0]
                origin = parts[1] if len(parts) > 1 and parts[1] in ("hide", "my") else "hide"
                cid = parts[2] if len(parts) > 2 else ""
                row = self.db.get_custom_range(int(cid)) if cid.isdigit() else None
                if not row:
                    await self._send_addrange_home(chat_id, user_id, message_id=message_id)
                elif action == "addrange_detail":
                    await self._send_custom_range_detail(
                        chat_id, user_id, int(cid), message_id=message_id, origin=origin)
                elif action == "addrange_ctoggle":
                    now_on = not bool(int(row.get("enabled") or 0))
                    self.db.set_custom_range_enabled(int(cid), now_on)
                    await self.answer_callback(
                        cb_id, f"{row['range_code']}: {'ON ✅' if now_on else 'OFF 🚫'}")
                    await self._send_custom_range_detail(
                        chat_id, user_id, int(cid), message_id=message_id, origin=origin)
                elif action == "addrange_cback":
                    if origin == "my":
                        await self._send_addrange_home(
                            chat_id, user_id, message_id=message_id)
                    else:
                        page = (self._hide.get(user_id) or {}).get("page", 0)
                        await self._send_hide_countries(
                            chat_id, user_id, str(row["service_name"]),
                            page=page, message_id=message_id)
                elif action == "addrange_cdelete":
                    await self._send_custom_range_delete_confirm(
                        chat_id, user_id, int(cid), message_id=message_id, origin=origin)
                elif action == "addrange_cdelete_yes":
                    svc_name = str(row["service_name"])
                    self.db.delete_custom_range(int(cid))
                    await self.answer_callback(cb_id, "✅ Range deleted")
                    await self._send_custom_range_deleted(
                        chat_id, user_id, svc_name, message_id=message_id, origin=origin)
                elif action == "addrange_cedit":
                    self._addrange[user_id] = {"edit_id": int(cid), "origin": origin,
                                               "edit_msg": message_id}
                    self._user_state[user_id] = "addrange_edit_range"
                    await self._show(
                        chat_id,
                        "✏️ <b>Edit Range</b>\n\n"
                        f"{html.escape(self._custom_label(row))}\n"
                        f"Old range: <code>{html.escape(str(row['range_code']))}</code>\n\n"
                        "Type the new range, for example <code>2348XXX</code>.",
                        {"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addrange_detail:{origin}:{cid}",
                             "style": "danger"}]]},
                        message_id)
                elif action == "addrange_cedit_cancel":
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    await self._send_custom_range_detail(
                        chat_id, user_id, int(cid), message_id=message_id, origin=origin)
                elif action == "addrange_cedit_confirm":
                    sess = self._addrange.get(user_id) or {}
                    new_code = str(sess.get("edit_new_code") or "")
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    if not new_code:
                        await self._send_custom_range_detail(
                            chat_id, user_id, int(cid), message_id=message_id,
                            origin=origin)
                    else:
                        try:
                            updated = self.db.update_custom_range_code(int(cid), new_code)
                        except ValueError:
                            updated = None
                            await self._send_custom_range_detail(
                                chat_id, user_id, int(cid), message_id=message_id,
                                origin=origin,
                                note="⚠️ That exact range already exists.")
                        if updated:
                            await self.answer_callback(cb_id, "✅ Range updated")
                            await self._send_custom_range_detail(
                                chat_id, user_id, int(cid), message_id=message_id,
                                origin=origin, note="✅ <b>Range updated successfully.</b>")
                elif action == "addrange_cname":
                    self._addrange[user_id] = {"edit_id": int(cid), "origin": origin,
                                               "edit_msg": message_id}
                    self._user_state[user_id] = "addrange_edit_name"
                    await self._show(
                        chat_id,
                        "✏️ <b>Edit Range Name</b>\n\n"
                        f"Old name: <b>{html.escape(str(row['country']))}</b>\n\n"
                        "Type the new range name, for example "
                        "<code>Nigeria Fresh</code>.",
                        {"inline_keyboard": [[
                            {"text": "❌ Cancel",
                             "callback_data": f"addrange_detail:{origin}:{cid}",
                             "style": "danger"}]]},
                        message_id)
                elif action == "addrange_cname_cancel":
                    await self.answer_callback(cb_id, "Cancelled")
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    await self._send_custom_range_detail(
                        chat_id, user_id, int(cid), message_id=message_id,
                        origin=origin)
                elif action == "addrange_cname_confirm":
                    sess = self._addrange.get(user_id) or {}
                    new_name = str(sess.get("edit_new_name") or "")
                    self._user_state.pop(user_id, None)
                    self._addrange.pop(user_id, None)
                    if not new_name:
                        await self.answer_callback(cb_id)
                        await self._send_custom_range_detail(
                            chat_id, user_id, int(cid), message_id=message_id,
                            origin=origin)
                    else:
                        try:
                            updated = self.db.update_custom_range_name(
                                int(cid), new_name)
                        except ValueError:
                            updated = None
                            await self.answer_callback(
                                cb_id, "⚠️ That exact range already exists.",
                                show_alert=True)
                            await self._send_custom_range_detail(
                                chat_id, user_id, int(cid),
                                message_id=message_id, origin=origin,
                                note="⚠️ That exact range already exists.")
                        if updated:
                            await self.answer_callback(cb_id, "✅ Name updated")
                            await self._send_custom_range_detail(
                                chat_id, user_id, int(cid),
                                message_id=message_id, origin=origin,
                                note="✅ <b>Range name updated successfully.</b>")
                elif action == "addrange_capi":
                    await self._send_custom_range_api(
                        chat_id, user_id, int(cid), message_id=message_id,
                        origin=origin)
                elif action == "addrange_capi_set":
                    prov = parts[3] if len(parts) > 3 else ""
                    if prov not in ("auto", "mk", "ivas", "miahsms",
                                    "stex", "voltx"):
                        await self.answer_callback(cb_id, "⚠️ Invalid API.",
                                                   show_alert=True)
                        await self._send_custom_range_api(
                            chat_id, user_id, int(cid),
                            message_id=message_id, origin=origin)
                    else:
                        try:
                            updated = self.db.update_custom_range_provider(
                                int(cid), prov)
                        except ValueError:
                            updated = None
                            await self.answer_callback(
                                cb_id, "⚠️ That exact range already exists.",
                                show_alert=True)
                            await self._send_custom_range_api(
                                chat_id, user_id, int(cid),
                                message_id=message_id, origin=origin,
                                note="⚠️ That exact range already exists "
                                     "with this API.")
                        if updated:
                            await self.answer_callback(
                                cb_id,
                                f"✅ API: {self._provider_label(prov)}")
                            await self._send_custom_range_detail(
                                chat_id, user_id, int(cid),
                                message_id=message_id, origin=origin,
                                note=(f"✅ <b>API changed to "
                                      f"{self._provider_label(prov)}.</b>"))
                elif action == "addrange_ccopy":
                    await self._send_custom_range_copy_confirm(
                        chat_id, user_id, int(cid), message_id=message_id,
                        origin=origin)
                elif action == "addrange_ccopy_yes":
                    copied = self.db.copy_custom_range(int(cid))
                    if copied:
                        await self.answer_callback(cb_id, "✅ Range copied (OFF)")
                        await self._send_custom_range_detail(
                            chat_id, user_id, int(copied["id"]),
                            message_id=message_id, origin=origin,
                            note=("✅ <b>Range copied successfully.</b> "
                                  "The copy is OFF — turn it ON when ready."))
                    else:
                        await self.answer_callback(cb_id, "⚠️ Range not found.",
                                                   show_alert=True)
                        await self._send_addrange_home(
                            chat_id, user_id, message_id=message_id)
            elif data.startswith("addrange_toggle:"):
                cid = data.split(":", 1)[1]
                if cid.isdigit():
                    await self._send_custom_range_detail(
                        chat_id, user_id, int(cid), message_id=message_id, origin="my")
                else:
                    await self._send_addrange_home(chat_id, user_id, message_id=message_id)
            elif data.startswith("addrange_delete:"):
                cid = data.split(":", 1)[1]
                if cid.isdigit():
                    await self._send_custom_range_delete_confirm(
                        chat_id, user_id, int(cid), message_id=message_id, origin="my")
                else:
                    await self._send_addrange_home(chat_id, user_id, message_id=message_id)
            return

        if data.startswith("apinum_") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            if data == "apinum_back_api":
                prov = (self._apinum.get(user_id) or {}).get("prov")
                if prov:
                    await self._send_apictl_detail(chat_id, user_id, prov, message_id=message_id)
                else:
                    await self._send_apictl_list(chat_id, user_id, message_id=message_id)
            elif data == "apinum_back_admin":
                self._user_state.pop(user_id, None)
                await self.send_message(chat_id, self._admin_panel_text(),
                                        reply_markup=self._admin_kb())
            elif data == "apinum_back_svc":
                sess = self._apinum.get(user_id) or {}
                prov = sess.get("prov") or "mk"
                await self._send_apinum_services(chat_id, user_id, prov, message_id=message_id, from_apictl=bool(sess.get("from_apictl")))
            elif data.startswith("apinum_toggle:"):
                prov = data.split(":", 1)[1]
                if prov in dict(self._APINUM_PROVIDERS):
                    key = f"api_{prov}_number_enabled"
                    new_val = "off" if self._provider_on(prov) else "on"
                    self.db.set_setting(key, new_val)
                    self._hot_ranges_cache.clear()
                    name = dict(self._APINUM_PROVIDERS)[prov]
                    await self._send_apictl_detail(chat_id, user_id, prov, message_id=message_id, note=f"<b>{name} Number: {new_val.upper()}</b>")
            elif data.startswith("apinum_api:"):
                prov = data.split(":", 1)[1]
                if prov not in dict(self._APINUM_PROVIDERS) or not self._provider_on(prov):
                    await self.send_message(chat_id, "⚠️ This API Number is OFF. Turn Number ON from 🔌 API Control first.")
                else:
                    await self._send_apinum_services(chat_id, user_id, prov, message_id=message_id)
            elif data.startswith("apinum_svc:"):
                sess = self._apinum.get(user_id) or {}
                services = sess.get("services") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                if 0 <= idx < len(services):
                    await self._send_apinum_ranges(chat_id, user_id, services[idx], message_id=message_id)
            elif data.startswith("apinum_range:"):
                sess = self._apinum.get(user_id) or {}
                ranges = sess.get("ranges") or []
                idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
                prov = sess.get("prov") or "mk"
                if 0 <= idx < len(ranges):
                    if not self._provider_on(prov):
                        await self.send_message(chat_id, "⚠️ This API Number is OFF. Turn Number ON from 🔌 API Control first.")
                    else:
                        self._user_service[user_id] = sess.get("svc") or "Any Service"
                        await self._assign_and_reply(
                            chat_id, user_id,
                            range_name=ranges[idx][1],
                            service_name=sess.get("svc"),
                            edit_message_id=int(message_id) if message_id else None,
                            _live_country=ranges[idx][0],
                        )
            return

        if data.startswith("timer_set:") and self._is_admin(user_id):
            raw = data.split(":", 1)[1]
            try:
                minutes = int(float(raw.strip()))
                if minutes < 0 or minutes > 60:
                    raise ValueError
            except ValueError:
                await self.answer_callback(cb_id, "⚠️ 1–60 minute dao.", show_alert=True)
                return
            global _NUMBER_TIMER_MINUTES
            _NUMBER_TIMER_MINUTES = minutes
            self.db.set_setting("number_timer_minutes", str(minutes))
            self._user_state[user_id] = "awaiting_number_timer"
            await self.answer_callback(
                cb_id, "⏳ Timer OFF" if minutes == 0 else f"⏳ Timer {minutes} min")
            note = ("⏳ Number Timer <b>OFF</b> — number auto-expire hobe na."
                    if minutes == 0 else
                    f"✅ ⏳ <b>Number Timer {minutes} min</b> — code na ashle {minutes} min por "
                    "number auto-release hobe, user card eo dekhabe.")
            await self._send_timer(chat_id, user_id, message_id=message_id, note=note)
            return

        if data.startswith("utab:") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            parts = data.split(":")
            # utab:<tab>:<uid>[:offset] | utab:act:<action>:<uid> | utab:wd:<approve|reject>:<wd_id>:<uid>
            if len(parts) >= 4 and parts[1] == "act" and parts[3].isdigit():
                action, target_uid = parts[2], int(parts[3])
                self._lookup_target[user_id] = target_uid
                if action == "balance":
                    self._user_state[user_id] = "awaiting_lookup_balance"
                    await self.send_message(
                        chat_id,
                        "💰 <b>Balance Add / Remove / Set</b>\n\n"
                        "Likho: <code>+10</code> add · <code>-5</code> remove · <code>=50</code> set exact",
                        reply_markup=cancel_keyboard(),
                    )
                elif action == "message":
                    self._user_state[user_id] = "awaiting_lookup_message"
                    await self.send_message(
                        chat_id,
                        "✉️ <b>User ke Message</b>\n\nMessage ta likhe pathao:",
                        reply_markup=cancel_keyboard(),
                    )
                elif action == "ban":
                    currently = self.db.is_user_banned(target_uid)
                    self.db.set_user_banned(target_uid, not currently)
                    await self._send_user_tab(chat_id, target_uid, "action", message_id=message_id)
                elif action == "pin":
                    if self.db.reset_withdraw_pin(target_uid):
                        try:
                            await self.send_message(
                                target_uid,
                                "👑 <b>Withdraw PIN</b> 👑\n━━━━━━━━━━━━━━\n🔐 Admin has reset your Withdraw PIN.\nPlease set a new PIN from My Profile → Set / Change Withdraw PIN.",
                            )
                        except Exception:
                            pass
                    await self._send_user_tab(chat_id, target_uid, "action", message_id=message_id)
                return
            if len(parts) >= 5 and parts[1] == "wd" and parts[3].isdigit() and parts[4].isdigit():
                await self._resolve_withdraw_from_tab(
                    chat_id, message_id, parts[2], int(parts[3]), int(parts[4])
                )
                return
            if len(parts) >= 3 and parts[2].isdigit():
                offset = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
                await self._send_user_tab(chat_id, int(parts[2]), parts[1], message_id=message_id, offset=offset)
            return

        if data.startswith("lookup_sms:") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            parts = data.split(":")
            try:
                msg_id = int(parts[1])
            except (IndexError, ValueError):
                return
            back_uid = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else 0
            back_off = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
            m = self.db.get_message_by_id(msg_id)
            if not m:
                await self.send_message(chat_id, "⚠️ SMS pawa gelo na.")
                return
            bdt = datetime.timezone(datetime.timedelta(hours=6))
            when = datetime.datetime.fromtimestamp(
                int(m.get("created_at") or 0), tz=bdt
            ).strftime("%d %b %Y %I:%M %p")
            text_out = (
                "📩 <b>Full SMS</b>\n\n"
                f"🧩 <b>Service:</b> {html.escape(str(m.get('source') or 'Unknown'))}\n"
                f"📱 <b>Number:</b> <code>+{html.escape(str(m.get('number') or ''))}</code>\n"
                f"🔑 <b>Code:</b> <code>{html.escape(str(m.get('otp') or '-'))}</code>\n"
                f"🆔 <b>User ID:</b> <code>{m.get('user_id') or '-'}</code> | "
                f"💰 +{float(m.get('user_earned_bdt') or 0):g} ৳\n"
                f"🕒 {when}\n\n"
                f"<blockquote>{html.escape(str(m.get('message') or ''))}</blockquote>"
            )
            markup = None
            if back_uid:
                markup = {"inline_keyboard": [[{
                    "text": "⬅️ Back to SMS",
                    "callback_data": f"utab:sms:{back_uid}:{back_off}",
                    "style": "primary",
                }]]}
            if message_id:
                await self.edit_message_text(chat_id, int(message_id), text_out, reply_markup=markup)
            else:
                await self.send_message(chat_id, text_out, reply_markup=markup)
            return

        if data.startswith("lookup_more:") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            parts = data.split(":")
            if len(parts) != 3 or not parts[1].isdigit() or not parts[2].isdigit():
                return
            await self._send_user_tab(
                chat_id, int(parts[1]), "sms", message_id=message_id, offset=int(parts[2])
            )
            return

        if data == "set_withdraw_pin":
            await self.answer_callback(cb_id)
            self._stop_profile_task(user_id)
            self._user_state[user_id] = "awaiting_pin_new"
            await self.send_message(
                chat_id,
                self._text_header("pin_set"),
                reply_markup=cancel_keyboard(),
            )
            return

        if data == "work_history":
            await self.answer_callback(cb_id, "📊 Generating Work History...")
            await self._send_work_history_xlsx(chat_id, user_id, full_name)
            return

        if data.startswith("api_toggle:") and self._is_admin(user_id):
            prov = data.split(":", 1)[1]
            if prov == "mk":
                if not self.mk.is_configured:
                    await self.answer_callback(cb_id, "⚠️ Set MK_API_KEY in Render Environment first!", show_alert=True)
                    return
                new_val = "off" if self._is_mk_console_enabled() else "on"
                self.db.set_setting("api_mk_console_enabled", new_val)
                self.db.set_setting("api_failover_active", "0")
                self._mk_consecutive_failures = 0
                await self.answer_callback(cb_id, f"MK Network: {new_val.upper()}")
            elif prov == "failover":
                if not (self.mk.is_configured and self.miahsms.is_configured):
                    await self.answer_callback(cb_id, "⚠️ Both MK_API_KEY and MIAHSMS_API_KEY are required!", show_alert=True)
                    return
                new_val = "off" if self._is_failover_enabled() else "on"
                self.db.set_setting("api_failover_enabled", new_val)
                if new_val == "off":
                    self.db.set_setting("api_failover_active", "0")
                await self.answer_callback(cb_id, f"Auto-Failover: {new_val.upper()}")
            elif prov == "miahsms":
                if not self.miahsms.is_configured:
                    await self.answer_callback(cb_id, "⚠️ Set MIAHSMS_API_KEY in Render Environment first!", show_alert=True)
                    return
                new_val = "off" if self._is_miahsms_console_enabled() else "on"
                self.db.set_setting("api_miahsms_console_enabled", new_val)
                await self.answer_callback(cb_id, f"MiahSMS: {new_val.upper()}")
                if new_val == "on":
                    asyncio.create_task(self.sync_miahsms_ranges())
            elif prov == "stex":
                if not self.stex.is_configured:
                    await self.answer_callback(cb_id, "⚠️ Set STEX_API_KEY in Render Environment first!", show_alert=True)
                    return
                new_val = "off" if self._is_stex_console_enabled() else "on"
                self.db.set_setting("api_stex_console_enabled", new_val)
                await self.answer_callback(cb_id, f"StexSMS: {new_val.upper()}")
                if new_val == "on":
                    asyncio.create_task(self.sync_stex_ranges())
            elif prov == "voltx":
                if not self.voltx.is_configured:
                    await self.answer_callback(cb_id, "⚠️ Set VOLTX_API_KEY in Render Environment first!", show_alert=True)
                    return
                new_val = "off" if self._is_voltx_console_enabled() else "on"
                self.db.set_setting("api_voltx_console_enabled", new_val)
                await self.answer_callback(cb_id, f"VoltxSMS: {new_val.upper()}")
                if new_val == "on":
                    asyncio.create_task(self.sync_voltx_ranges())
            elif prov == "ivas":
                if not self.ivas.is_configured:
                    await self.answer_callback(cb_id, "⚠️ Set IVAS_API_KEY in Render Environment first!", show_alert=True)
                    return
                new_val = "off" if self._is_ivas_console_enabled() else "on"
                self.db.set_setting("api_ivas_console_enabled", new_val)
                await self.answer_callback(cb_id, f"IVAS SMS: {new_val.upper()}")
                if new_val == "on":
                    asyncio.create_task(self.sync_ivas_numbers())
            else:
                await self.answer_callback(cb_id)
                return
            self._hot_ranges_cache.clear()
            if message_id:
                await self.edit_message_text(
                    chat_id,
                    message_id,
                    (
                        "🔌 <b>API Providers Control</b>\n"
                        "Tap any provider to turn it <b>ON</b> or <b>OFF</b>."
                    ),
                    reply_markup={"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]},
                )
            return

        if data == "api_test:ivas" and self._is_admin(user_id):
            await self.answer_callback(cb_id, "🔄 Syncing IVAS...")
            await self._show(chat_id, "🔄 <b>Syncing IVAS…</b> shesh hole ei page auto-update hobe.\n\n🔌 <b>API Providers Control</b>",
                             {"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]}, message_id)
            async def _test_done(_result):
                cnt, info_msg = _result
                msg_out = f"✅ <b>IVAS OK!</b> {html.escape(str(info_msg))}" if cnt > 0 else f"❌ <b>IVAS Error:</b> {html.escape(str(info_msg))}"
                await self._show(chat_id, msg_out + "\n\n🔌 <b>API Providers Control</b>",
                                 {"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]}, message_id)
            self._ivas_sync_background(on_done=_test_done)
            return

        if data == "api_test:miahsms" and self._is_admin(user_id):
            await self.answer_callback(cb_id, "🔄 Syncing MiahSMS...")
            cnt, info_msg = await self.sync_miahsms_ranges()
            msg_out = f"✅ <b>MiahSMS OK!</b> {html.escape(info_msg)}" if cnt > 0 else f"❌ <b>MiahSMS Error:</b> {html.escape(info_msg)}"
            await self._show(chat_id, msg_out + "\n\n🔌 <b>API Providers Control</b>",
                             {"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]}, message_id)
            return

        if data == "api_test:stex" and self._is_admin(user_id):
            await self.answer_callback(cb_id, "🔄 Syncing StexSMS...")
            cnt, info_msg = await self.sync_stex_ranges()
            msg_out = f"✅ <b>StexSMS OK!</b> {html.escape(info_msg)}" if cnt > 0 else f"❌ <b>StexSMS Error:</b> {html.escape(info_msg)}"
            await self._show(chat_id, msg_out + "\n\n🔌 <b>API Providers Control</b>",
                             {"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]}, message_id)
            return

        if data == "api_test:voltx" and self._is_admin(user_id):
            await self.answer_callback(cb_id, "🔄 Syncing VoltxSMS...")
            cnt, info_msg = await self.sync_voltx_ranges()
            msg_out = f"✅ <b>VoltxSMS OK!</b> {html.escape(info_msg)}" if cnt > 0 else f"❌ <b>VoltxSMS Error:</b> {html.escape(info_msg)}"
            await self._show(chat_id, msg_out + "\n\n🔌 <b>API Providers Control</b>",
                             {"inline_keyboard": [[{"text": "🔌 API Control", "callback_data": "apictl_list", "style": "success"}]]}, message_id)
            return

        if data == "api_mk_url" and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            if message_id:
                await self.edit_message_text(
                    chat_id,
                    message_id,
                    f"🌐 <b>Switch MK Network URL</b>\nCurrent: <code>{html.escape(self.mk.base_url)}</code>",
                    reply_markup=self._admin_mk_url_keyboard(),
                )
            return

        if data.startswith("api_mk_preset:") and self._is_admin(user_id):
            dom = data.split(":", 1)[1]
            new_url = self.mk.set_base_url(f"https://{dom}/api/v3/public")
            self.mk_api_base = new_url
            self.db.set_setting("mk_api_base_url", new_url)
            self._mk_consecutive_failures = 0
            await self.answer_callback(cb_id, f"✅ Switched to {dom}")
            if message_id:
                await self.edit_message_text(
                    chat_id,
                    message_id,
                    f"🌐 <b>Switch MK Network URL</b>\nCurrent: <code>{html.escape(new_url)}</code>",
                    reply_markup=self._admin_mk_url_keyboard(),
                )
            return

        if data == "api_mk_custom" and self._is_admin(user_id):
            self._user_state[user_id] = "awaiting_mk_url"
            await self.answer_callback(cb_id)
            await self.send_message(
                chat_id,
                (
                    "✏️ <b>Enter Custom MK Network URL</b>\n\n"
                    f"Current: <code>{html.escape(self.mk.base_url)}</code>\n"
                    "Send new domain or URL (e.g. <code>https://v1mknetwork.com</code>):"
                ),
                reply_markup=cancel_keyboard(),
            )
            return

        if data == "api_providers_back" and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            await self._send_apictl_list(chat_id, user_id, message_id=message_id)
            return

        if data.startswith("radar_") and not self._is_admin(user_id):
            await self.answer_callback(cb_id, "⚠️ Live Radar is for Admin only.", show_alert=True)
            return

        if data in ("radar_main", "radar_refresh"):
            text, markup = self._render_radar_main()
            await self.answer_callback(cb_id, "🔄 Refreshed!" if data == "radar_refresh" else "")
            if message_id:
                await self.edit_message_text(chat_id, message_id, text, reply_markup=markup)
            return

        if data == "radar_close":
            await self.answer_callback(cb_id)
            if message_id:
                res = await self.tg_call("deleteMessage", {"chat_id": chat_id, "message_id": message_id})
                if not res or not res.get("ok"):
                    await self.edit_message_text(chat_id, message_id, "❌ <b>Network Traffic closed.</b>")
            return

        if data.startswith("radar_svc:"):
            svc_q = data.split(":", 1)[1]
            text, markup = self._render_radar_service(svc_q)
            await self.answer_callback(cb_id)
            if message_id:
                await self.edit_message_text(chat_id, message_id, text, reply_markup=markup)
            return

        if data.startswith("radar_cty:"):
            payload = data.split(":", 1)[1]
            if "|" in payload:
                svc_q, cty_k = payload.split("|", 1)
                text, markup = self._render_radar_country(svc_q, cty_k)
                await self.answer_callback(cb_id)
                if message_id:
                    await self.edit_message_text(chat_id, message_id, text, reply_markup=markup)
            else:
                await self.answer_callback(cb_id)
            return

        if data.startswith("radar_get:"):
            payload = data.split(":", 1)[1]
            parts = payload.split("|", 2)
            prov = parts[0].strip().lower() if len(parts) >= 1 else ""
            rng_code = parts[1].strip() if len(parts) >= 2 else ""
            svc_q = parts[2].strip() if len(parts) >= 3 else "All Platforms"
            await self.answer_callback(cb_id, "⏳ Getting 2 numbers...")
            if not rng_code:
                return
            pref_map = {"voltx": "VX:", "stex": "SX:", "miahsms": "MS:"}
            panel_on = {
                "voltx": self._is_voltx_enabled,
                "stex": self._is_stex_enabled,
                "miahsms": self._is_miahsms_enabled,
                "mk": self._is_mk_enabled,
            }
            if prov in panel_on and not panel_on[prov]():
                await self.send_message(
                    chat_id,
                    "⚠️ This panel is turned <b>OFF</b> right now. Try another range from Live Radar.",
                )
                return
            cands = self._find_custom_range_candidates(rng_code, allow_all=self._is_admin(user_id))

            def _cand_panel(c: str) -> str:
                for k, pfx in pref_map.items():
                    if c.startswith(pfx):
                        return k
                return "mk"

            if prov in pref_map:
                # Panel-locked: only this same panel's ranges, never another panel
                target_rng = f"{pref_map[prov]}{rng_code}"
                fallbacks = [c for c in cands if c != target_rng and _cand_panel(c) == prov]
            elif prov == "mk":
                target_rng = rng_code
                fallbacks = [c for c in cands if c != target_rng and _cand_panel(c) == "mk"]
            else:
                target_rng = cands[0] if cands else rng_code
                fallbacks = cands[1:] if len(cands) > 1 else []
            if not self._is_admin(user_id) and (
                not self._service_visible(svc_q or "All Platforms")
                or not self._range_visible(target_rng)
            ):
                await self.send_message(
                    chat_id,
                    "⚠️ This service/range is not available right now. Try another range from Live Radar.",
                )
                return
            fallbacks = [c for c in fallbacks
                         if self._range_visible(c)
                         and re.sub(r"^(MS|SX|VX|IV):", "", c).upper() == rng_code.upper()]
            await self._assign_and_reply(
                chat_id,
                user_id,
                range_name=target_rng,
                service_name=svc_q or "All Platforms",
                changed=True,
                requested_count=2,
                fallback_ranges=fallbacks[:3],
                _live_country=rng_code,
            )
            return

        if data in ("wm_back", "api_back_admin") and self._is_admin(user_id):
            await self.answer_callback(cb_id)
            await self.send_message(chat_id, self._admin_panel_text(),
                                    reply_markup=self._admin_kb())
            return

        if data.startswith("wm_toggle:") and self._is_admin(user_id):
            method = data.split(":", 1)[1]
            if method in _WITHDRAW_METHODS:
                cur = self._is_withdraw_method_enabled(method)
                new_val = "off" if cur else "on"
                self.db.set_setting(f"wm_{method}", new_val)
                await self.answer_callback(cb_id, f"{method}: {new_val.upper()}")
                if message_id:
                    await self.edit_message_text(
                        chat_id,
                        message_id,
                        "💳 <b>Withdraw Payment Methods</b>\nTap any method below to turn it <b>ON</b> or <b>OFF</b>:",
                        reply_markup=self._admin_withdraw_methods_keyboard(),
                    )
            else:
                await self.answer_callback(cb_id)
            return

        if data == "withdraw_cancel":
            self._user_state.pop(user_id, None)
            self._withdraw_method.pop(user_id, None)
            self._withdraw_amount.pop(user_id, None)
            self._withdraw_account.pop(user_id, None)
            if self._user_state.get(user_id) == "awaiting_withdraw_pin":
                self._user_state.pop(user_id, None)
            await self.answer_callback(cb_id, "Cancelled")
            if message_id:
                await self.edit_message_text(chat_id, message_id, "❌ Withdrawal cancelled.")
            await self.send_message(
                chat_id, "🏠 <b>Main Menu</b>",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=self._is_admin(user_id)),
            )
            return

        if data == "withdraw_back":
            await self.answer_callback(cb_id)
            state = self._user_state.get(user_id)
            method = self._withdraw_method.get(user_id, "bKash")
            bal = round(self.db.get_user_balance(user_id), 2)
            min_wd = self._get_min_withdraw()
            bal_str = f"{bal:.2f}" if round(bal, 2) != round(bal, 1) else f"{bal:.1f}"
            if state == "awaiting_withdraw_pin":
                self._user_state[user_id] = "awaiting_withdraw_number"
                amt = self._withdraw_amount.get(user_id, 0.0)
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                text_out = (f"💳 <b>{html.escape(method)} Withdrawal</b>\n"
                            f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n\n"
                            f"📱 Enter your <b>{html.escape(method)} Number / Account ID</b>:")
                markup = self._withdraw_step_keyboard()
            elif state == "awaiting_withdraw_number":
                self._user_state[user_id] = "awaiting_withdraw_amount"
                text_out = (f"💳 <b>{html.escape(method)} Withdrawal</b>\n\n"
                            f"💰 <b>Available Balance:</b> <code>{bal_str} ৳</code>\n"
                            f"🔐 <b>Minimum Withdraw:</b> <code>{min_wd:.1f} ৳</code>\n\n"
                            "✏️ Enter the <b>Amount</b> you want to withdraw (e.g. <code>200</code>):")
                markup = self._withdraw_step_keyboard()
            else:
                self._user_state.pop(user_id, None)
                self._withdraw_method.pop(user_id, None)
                self._withdraw_amount.pop(user_id, None)
                total_otp = self.db.get_user_total_otp_count(user_id)
                enabled = self._get_enabled_withdraw_methods()
                text_out = (
                    self._text_header("withdraw", balance=bal_str,
                                      minimum=f"{min_wd:g}", total_otp=total_otp) + "\n"
                    f"💰 <b>Balance:</b> <code>{bal_str} tk</code>\n"
                    f"🔐 <b>Minimum:</b> <code>{min_wd:g} tk</code>\n"
                    f"📱 <b>Total OTP:</b> <code>{total_otp}</code>\n"
                    "━━━━━━━━━━━━━━\n"
                    + ("👇 <b>Select Method:</b>" if enabled else "⚠️ All withdraw methods are currently OFF. Please try again later."))
                markup = self._user_withdraw_keyboard()
            if message_id:
                await self.edit_message_text(chat_id, message_id, text_out, reply_markup=markup)
            else:
                await self.send_message(chat_id, text_out, reply_markup=markup)
            return

        if data.startswith("withdraw_method:"):
            if not self._is_admin(user_id) and not self._withdraw_on():
                await self.answer_callback(
                    cb_id, "🚫 Withdraw is currently OFF. Please try again later.", show_alert=True)
                return
            method = data.split(":", 1)[1]
            if not self._is_withdraw_method_enabled(method):
                await self.answer_callback(
                    cb_id,
                    f"⚠️ {method} is currently turned OFF by Admin.",
                    show_alert=True,
                )
                return
            bal = round(self.db.get_user_balance(user_id), 2)
            min_wd = self._get_min_withdraw()
            if bal < min_wd:
                await self.answer_callback(
                    cb_id,
                    f"⚠️ Minimum withdraw is {min_wd:.1f} ৳. Your balance: {bal:.1f} ৳",
                    show_alert=True,
                )
                return
            self._withdraw_method[user_id] = method
            self._user_state[user_id] = "awaiting_withdraw_amount"
            await self.answer_callback(cb_id)
            bal_str = f"{bal:.2f}" if round(bal, 2) != round(bal, 1) else f"{bal:.1f}"
            cancel_inline = self._withdraw_step_keyboard()
            prompt_text = (
                f"💳 <b>{html.escape(method)} Withdrawal</b>\n\n"
                f"💰 <b>Available Balance:</b> <code>{bal_str} ৳</code>\n"
                f"🔐 <b>Minimum Withdraw:</b> <code>{min_wd:.1f} ৳</code>\n\n"
                "✏️ Enter the <b>Amount</b> you want to withdraw (e.g. <code>200</code>):"
            )
            if message_id:
                await self.edit_message_text(chat_id, message_id, prompt_text, reply_markup=cancel_inline)
            else:
                await self.send_message(chat_id, prompt_text, reply_markup=cancel_inline)
            return

        if data.startswith("wd_approve:") and self._is_admin(user_id):
            parts = data.split(":")
            if len(parts) == 2 and parts[1].isdigit():
                wd_id = int(parts[1])
                req = self.db.get_withdraw_request(wd_id)
                if not req:
                    await self.answer_callback(cb_id, "⚠️ Request not found.", show_alert=True)
                    return
                if req["status"] != "pending":
                    await self.answer_callback(cb_id, f"⚠️ Already {req['status']}!", show_alert=True)
                    return
                target_uid = int(req["user_id"])
                amt = float(req["amount_bdt"])
                method = str(req["method"])
                cur_bal = round(self.db.get_user_balance(target_uid), 2)
                if cur_bal < amt:
                    await self.answer_callback(
                        cb_id,
                        f"⚠️ User balance ({cur_bal:.2f} ৳) is lower than {amt:.2f} ৳!",
                        show_alert=True,
                    )
                    return
                if not self.db.resolve_withdraw_request(wd_id, "approved"):
                    await self.answer_callback(cb_id, "⚠️ Already processed!", show_alert=True)
                    return
                new_bal = self.db.adjust_user_balance(target_uid, "add", -amt)
                rem = round(new_bal or 0.0, 2)
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                rem_str = f"{rem:.2f}" if round(rem, 2) != round(rem, 1) else f"{rem:.1f}"
                await self.answer_callback(cb_id, "✅ Approved & deducted!")
                orig_text = msg.get("text") or f"💸 Withdrawal Request #{wd_id}"
                if message_id:
                    await self.edit_message_text(
                        chat_id,
                        message_id,
                        f"{html.escape(orig_text)}\n\n✅ <b>APPROVED</b> (Remaining: <code>{rem_str} ৳</code>)",
                    )
                await self.send_message(
                    target_uid,
                    (
                        self._text_header("withdraw_approved", method=method, amount=amt_str) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        f"💰 <b>Remaining Balance:</b> <code>{rem_str} ৳</code>"
                    ),
                )
            elif len(parts) == 4 and parts[1].isdigit():
                target_uid = int(parts[1])
                amt = float(parts[2])
                method = parts[3]
                cur_bal = round(self.db.get_user_balance(target_uid), 2)
                if cur_bal < amt:
                    await self.answer_callback(
                        cb_id,
                        f"⚠️ User balance ({cur_bal:.2f} ৳) is lower than {amt:.2f} ৳!",
                        show_alert=True,
                    )
                    return
                new_bal = self.db.adjust_user_balance(target_uid, "add", -amt)
                rem = round(new_bal or 0.0, 2)
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                rem_str = f"{rem:.2f}" if round(rem, 2) != round(rem, 1) else f"{rem:.1f}"
                await self.answer_callback(cb_id, "✅ Approved & deducted!")
                orig_text = msg.get("text") or "💸 Withdrawal Request"
                if message_id:
                    await self.edit_message_text(
                        chat_id,
                        message_id,
                        f"{html.escape(orig_text)}\n\n✅ <b>APPROVED</b> (Remaining: <code>{rem_str} ৳</code>)",
                    )
                await self.send_message(
                    target_uid,
                    (
                        self._text_header("withdraw_approved", method=method, amount=amt_str) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        f"💰 <b>Remaining Balance:</b> <code>{rem_str} ৳</code>"
                    ),
                )
            else:
                await self.answer_callback(cb_id)
            return

        if data.startswith("wd_reject:") and self._is_admin(user_id):
            parts = data.split(":")
            if len(parts) == 2 and parts[1].isdigit():
                wd_id = int(parts[1])
                req = self.db.get_withdraw_request(wd_id)
                if not req:
                    await self.answer_callback(cb_id, "⚠️ Request not found.", show_alert=True)
                    return
                if not self.db.resolve_withdraw_request(wd_id, "rejected"):
                    await self.answer_callback(cb_id, f"⚠️ Already {req['status']}!", show_alert=True)
                    return
                target_uid = int(req["user_id"])
                amt = float(req["amount_bdt"])
                method = str(req["method"])
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                await self.answer_callback(cb_id, "❌ Rejected")
                orig_text = msg.get("text") or f"💸 Withdrawal Request #{wd_id}"
                if message_id:
                    await self.edit_message_text(
                        chat_id,
                        message_id,
                        f"{html.escape(orig_text)}\n\n❌ <b>REJECTED</b>",
                    )
                await self.send_message(
                    target_uid,
                    (
                        self._text_header("withdraw_rejected", method=method, amount=amt_str) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        "💬 Please contact <b>Support</b> if you have questions."
                    ),
                )
            elif len(parts) == 4 and parts[1].isdigit():
                target_uid = int(parts[1])
                amt = float(parts[2])
                method = parts[3]
                amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
                await self.answer_callback(cb_id, "❌ Rejected")
                orig_text = msg.get("text") or "💸 Withdrawal Request"
                if message_id:
                    await self.edit_message_text(
                        chat_id,
                        message_id,
                        f"{html.escape(orig_text)}\n\n❌ <b>REJECTED</b>",
                    )
                await self.send_message(
                    target_uid,
                    (
                        self._text_header("withdraw_rejected", method=method, amount=amt_str) + "\n"
                        f"💳 <b>Method:</b> {html.escape(method)}\n"
                        f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                        "💬 Please contact <b>Support</b> if you have questions."
                    ),
                )
            else:
                await self.answer_callback(cb_id)
            return

        if data == "change_same_range":
            _now = time.monotonic()
            _rem = 3.0 - (_now - self._change_last.get(user_id, 0.0))
            if _rem > 0 and not self._is_admin(user_id):
                await self.answer_callback(
                    cb_id, f"⏳ Wait {int(_rem) + 1}s — Please wait before tapping Change Number again.",
                    show_alert=True)
                return
            self._change_last[user_id] = _now
            await self.answer_callback(cb_id)
            rng = self._last_range.get(user_id)
            svc = self._user_service.get(user_id)
            if not rng:
                mk_req = self.db.get_latest_mk_request_for_user(user_id)
                current = None if mk_req else self.db.get_user_number(user_id)
                rng = self._locked_range_code(mk_req) if mk_req else (f"IV:{current['range_name']}" if current else None)
                svc = svc or (mk_req.get("service_name") if mk_req else None)
            if message_id:
                self._stop_live_timer(chat_id, int(message_id))
            await self._assign_and_reply(
                chat_id,
                user_id,
                range_name=rng,
                service_name=svc,
                changed=True,
                edit_message_id=int(message_id) if message_id else None,
                _live_country=rng,
            )
            return

        if data == "toggle_cc":
            await self.answer_callback(cb_id)
            if not message_id:
                return
            card_reqs = self.db.get_mk_requests_by_card(user_id, int(message_id))
            if card_reqs:
                nums = [r["number"] for r in card_reqs]
                cty = card_reqs[0].get("country", "")
                svc = self._user_service.get(user_id) or card_reqs[0].get("service_name") or "All Platforms"
            elif (self._live_cards.get((int(chat_id), int(message_id)))
                  and not self._user_cc_removed.get(user_id, False)):
                # Provider batch save may not have landed yet (multi-number
                # card): the live card still holds every full number, and
                # this tap only strips CC for display. Timer deadline is
                # preserved by edit_message_text either way.
                live = self._live_cards[(int(chat_id), int(message_id))]
                nums = list(live.get("numbers") or [])
                cty = ""
                svc = self._user_service.get(user_id) or "All Platforms"
                if not nums:
                    return
            else:
                mk_req = self.db.get_latest_mk_request_for_user(user_id)
                current = self.db.get_user_number(user_id)
                active_num = (mk_req["number"] if mk_req else None) or (current["number"] if current else None)
                if not active_num:
                    return
                nums = [active_num]
                cty = (mk_req.get("country") if mk_req else "") or (current.get("range_name") if current else "")
                svc = self._user_service.get(user_id) or (mk_req.get("service_name") if mk_req else None) or "All Platforms"

            self._country_flag_on()  # refresh flag global after admin toggle
            cc_removed = not self._user_cc_removed.get(user_id, False)
            self._user_cc_removed[user_id] = cc_removed
            await self.edit_message_text(
                chat_id,
                int(message_id),
                self._number_card_text(svc, nums, cty, cc_removed),
                reply_markup=number_card_inline_keyboard(
                    service_name=svc,
                    numbers=nums,
                    cc_removed=cc_removed,
                    otp_group_url=self.otp_group_url,
                    country=cty,
                ),
            )
            return

        if data == "fake_name_next":
            await self.answer_callback(cb_id)
            fn_text, fn_markup = _build_fake_name_card(self._text_header('fake_name'))
            if message_id:
                await self.edit_message_text(chat_id, int(message_id), fn_text, reply_markup=fn_markup)
            else:
                await self.send_message(chat_id, fn_text, reply_markup=fn_markup)
            return

        if data == "back_to_services":
            await self.answer_callback(cb_id)
            self._user_state[user_id] = "choosing_service"
            prompt = self._service_prompt_text(full_name)
            req = self._user_number_count.get(user_id)
            if req:
                prompt = f"🔢 You will get <b>{req}</b> number(s).\n\n" + prompt
            if message_id:
                await self.edit_message_text(
                    chat_id, int(message_id), prompt,
                    reply_markup=self._user_service_keyboard(user_id=user_id))
            else:
                await self.send_message(
                    chat_id, prompt,
                    reply_markup=self._user_service_keyboard(user_id=user_id))
            return

        if data == "back_to_countries":
            await self.answer_callback(cb_id)
            if message_id:
                self._stop_live_timer(chat_id, int(message_id))
            svc = self._user_service.get(user_id)
            if not svc and message_id:
                card_reqs = self.db.get_mk_requests_by_card(user_id, int(message_id))
                if card_reqs:
                    svc = card_reqs[0].get("service_name")
            if not svc:
                mk_req = self.db.get_latest_mk_request_for_user(user_id)
                svc = (mk_req.get("service_name") if mk_req else None) or "All Platforms"
            self._user_service[user_id] = svc
            await self._send_country_list(
                chat_id, user_id, svc,
                page=self._country_page.get(user_id, 0),
                message_id=int(message_id) if message_id else None)
            return

        if data == "back_to_menu":
            await self.answer_callback(cb_id)
            self._stop_live_timers_for_user(user_id)
            self._user_state.pop(user_id, None)
            self._user_number_count.pop(user_id, None)
            is_admin = self._is_admin(user_id)
            await self.send_message(
                chat_id,
                "🏠 <b>Main Menu</b>",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        await self.answer_callback(cb_id)


    # -- Number assignment identifier resolution (Prime 2026-12-23) -------
    # Panel e number dey kintu bot error: selected service/country/range/API
    # lock thakbe, kintu selected API-r nijer catalog identifier variant
    # (X count, prefix length, service naam variant) use hobe.
    @staticmethod
    def _range_digits(code: Any) -> str:
        raw = re.sub(r"^(MS|SX|VX|IV|S2):", "", str(code or "").strip().upper())
        return "".join(ch for ch in raw if ch.isdigit())

    @staticmethod
    def _norm_label(raw: Any) -> str:
        t = str(raw or "")
        t = re.sub(r"[\U0001F1E6-\U0001F1FF]{2}", " ", t)  # flag
        t = re.sub(r"[^0-9A-Za-z ]+", " ", t)
        t = re.sub(r"\s+\d+$", "", t.strip().lower())
        return re.sub(r"\s+", " ", t).strip()

    _SVC_ALIASES = {
        "ig": "instagram", "insta": "instagram", "fb": "facebook",
        "meta": "facebook", "wa": "whatsapp", "whats app": "whatsapp",
        "tg": "telegram", "x": "twitter", "x app": "twitter",
        "tt": "tiktok", "tik tok": "tiktok", "imo app": "imo",
    }

    @classmethod
    def _svc_norm(cls, raw: Any) -> str:
        t = cls._norm_label(raw)
        return cls._SVC_ALIASES.get(t, t)

    @classmethod
    def _svc_match(cls, service_name: Any, services_raw: Any) -> bool:
        want = cls._svc_norm(service_name)
        if not want or want in ("any service", "all platforms", "all", "other"):
            return True
        parts = [cls._svc_norm(x) for x in re.split(r"[,/|]", str(services_raw or ""))]
        return want in parts or "all" in parts or "all platforms" in parts

    @staticmethod
    def _provider_range_form(prov: str, digits: str) -> str:
        # MK/Miah panel range form digits+XXX; 2oo9 rid digits (client strips X,
        # kintu stored target digits+XXX thakle rate/change path consistent).
        return f"{digits}XXX" if digits else ""

    def _catalog_variants(self, prov: str, digits: str, service_name: Any = None) -> list[str]:
        """Same-API catalog ranges whose digits equal / prefix-match selected.

        Exact digits first, then service-matching, active, excellent health,
        closest length. Never another provider (prefix checked), never a
        different country family (digit prefix must overlap)."""
        if not digits or len(digits) < 3:
            return []
        prefix = {"miahsms": "MS:", "stex": "SX:", "voltx": "VX:", "ivas": "IV:"}.get(prov, "")
        scored: list[tuple[int, int, int, int, str]] = []
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip().upper()
            if prefix:
                if not code.startswith(prefix):
                    continue
                bare = code[len(prefix):]
            else:
                if ":" in code:
                    continue
                bare = code
            rd = self._range_digits(bare)
            if not rd or len(rd) < 3:
                continue
            if rd == digits:
                rank = 0
            elif rd.startswith(digits) or digits.startswith(rd):
                rank = 1
            else:
                continue
            svc_rank = 0 if self._svc_match(service_name, row.get("services")) else 1
            active_rank = 0 if row.get("is_active", 1) else 1
            health_rank = 0 if "excellent" in str(row.get("health") or "").lower() else 1
            scored.append((rank, svc_rank, active_rank, health_rank,
                           abs(len(rd) - len(digits)), self._provider_range_form(prov, rd)))
        scored.sort()
        out: list[str] = []
        for *_, form in scored:
            if form and form not in out:
                out.append(form)
        return out

    def _resolve_provider_range(self, prov: str, hint: Any, service_name: Any = None) -> str | None:
        """Digit hint -> selected API catalog form; label hint -> exact country."""
        cleaned = str(hint or "").strip()
        digits = self._range_digits(cleaned)
        # Range code hint: digits + optional X/space/+ only
        if digits and re.fullmatch(r"\+?[0-9\sXx\-]{3,}", cleaned):
            variants = self._catalog_variants(prov, digits, service_name)
            return variants[0] if variants else self._provider_range_form(prov, digits)
        # Country label hint: exact normalized country, same provider only.
        want = self._norm_label(cleaned)
        if not want:
            return None
        prefix = {"miahsms": "MS:", "stex": "SX:", "voltx": "VX:", "ivas": "IV:"}.get(prov, "")
        best: tuple[int, int, str] | None = None
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip().upper()
            if prefix:
                if not code.startswith(prefix):
                    continue
                bare = code[len(prefix):]
            elif ":" in code:
                continue
            else:
                bare = code
            if self._norm_label(row.get("country")) != want:
                continue
            rd = self._range_digits(bare)
            if not rd:
                continue
            cand = (0 if self._svc_match(service_name, row.get("services")) else 1,
                    0 if row.get("is_active", 1) else 1,
                    self._provider_range_form(prov, rd))
            if best is None or cand < best:
                best = cand
        return best[2] if best else None

    def _service_range_candidates(self, service_name: Any, exclude: str = "") -> list[str]:
        """Service-only request: first range per ON provider for that service."""
        out: list[str] = []
        for prov, prefix in (("miahsms", "MS:"), ("stex", "SX:"), ("voltx", "VX:"), ("mk", "")):
            if prov == exclude or not self._provider_on(prov):
                continue
            for row in self.db.get_dynamic_ranges():
                code = str(row.get("range_code") or "").strip().upper()
                if prefix and not code.startswith(prefix):
                    continue
                if not prefix and ":" in code:
                    continue
                if not row.get("is_active", 1):
                    continue
                if self._svc_match(service_name, row.get("services")):
                    out.append(code)
                    break
        return out

    @staticmethod
    def _liveaccess_services(acc: Any) -> list[dict[str, Any]]:
        if isinstance(acc, dict):
            data = acc.get("data")
            for cand in (acc.get("services"),
                         data.get("services") if isinstance(data, dict) else None,
                         data if isinstance(data, list) else None,
                         acc.get("items")):
                if isinstance(cand, list):
                    return [x for x in cand if isinstance(x, dict)]
                if isinstance(cand, dict):
                    return [{"sid": k, "ranges": (v.get("ranges") if isinstance(v, dict) else v)} for k, v in cand.items()]
        return []

    @staticmethod
    def _svc_obj_name(svc_obj: dict[str, Any]) -> str:
        for k in ("sid", "service", "service_name", "name", "title", "id"):
            v = str(svc_obj.get(k) or "").strip()
            if v and not (v.isdigit() and len(v) >= 6):
                return v
        return ""

    @staticmethod
    def _range_obj_code(raw_rng: Any) -> str:
        if isinstance(raw_rng, dict):
            for k in ("range", "range_code", "rid", "prefix", "code", "name", "range_name"):
                v = str(raw_rng.get(k) or "").strip().upper()
                if v and any(ch.isdigit() for ch in v):
                    return v
            return ""
        return str(raw_rng or "").strip().upper()

    def _assign_fail_text(self, *, is_admin: bool, prov: str, svc: Any,
                          country: Any, range_code: Any, err: Any = None) -> str:
        """Admin: exact provider reason + selection. User: plain English."""
        if not is_admin:
            return self._live_no_stock_text()
        prov_name = {"mk": "MK Network", "miahsms": "MiahSMS", "stex": "STEX",
                     "voltx": "VoltxSMS", "ivas": "IVAS"}.get(prov, prov or "Unknown")
        status = getattr(err, "status_code", None)
        meta = getattr(err, "meta_code", None)
        msg = str(getattr(err, "message", "") or err or "No number returned").strip()
        if prov == "ivas" and ("429" in msg or "rate limit" in msg.lower()
                               or "stale" in msg.lower() or "budget" in msg.lower()):
            msg = ("IVAS rate limit (10/min) — bot ekhon minute e max 8 "
                   "check kore, code check age. Cached stock theke number "
                   "deya hobe; stock khali hole ektu pore abar try koro.")
        # Never echo a key-like token from a provider message.
        msg = re.sub(r"\b[A-Za-z0-9_\-]{32,}\b", "***", msg)[:300]
        code_line = f"HTTP {status}" if status else "No HTTP code"
        if meta:
            code_line += f" · meta {meta}"
        logger.warning("assign fail prov=%s svc=%s country=%s range=%s %s msg=%s",
                       prov, svc, country, range_code, code_line, msg)
        return (
            "⚠️ <b>Number Assign Error (Admin Only)</b>\n"
            "━━━━━━━━━━━━━━\n"
            f"🔌 API: <b>{html.escape(prov_name)}</b>\n"
            f"📱 Service: <b>{html.escape(str(svc or '-'))}</b>\n"
            f"🌍 Country: <b>{html.escape(str(country or '-'))}</b>\n"
            f"🔢 Range: <code>{html.escape(str(range_code or '-'))}</code>\n"
            f"❌ Provider: <code>{html.escape(code_line)}</code>\n"
            f"💬 Reason: {html.escape(msg)}\n"
            "━━━━━━━━━━━━━━\n"
            "Panel e number thakle ei card er screenshot dao."
        )

    async def _send_assign_fail(self, chat_id, user_id, *, prov, svc, country,
                                range_code, err=None, edit_message_id=None) -> None:
        text = self._assign_fail_text(
            is_admin=self._is_admin(user_id), prov=prov, svc=svc,
            country=country, range_code=range_code, err=err)
        markup = self._user_menu_keyboard(user_id, is_admin=self._is_admin(user_id))
        if edit_message_id:
            res = await self.edit_message_text(chat_id, int(edit_message_id), text, reply_markup=markup)
            if res and res.get("ok"):
                return
        await self.send_message(chat_id, text, reply_markup=markup)

    @staticmethod
    def _extract_items(data: Any) -> list[dict[str, Any]]:
        if isinstance(data, list):
            return [x for x in data if isinstance(x, dict)]
        if isinstance(data, dict):
            for key in ("items", "results", "ranges", "records", "radar", "data", "list"):
                val = data.get(key)
                if isinstance(val, list):
                    return [x for x in val if isinstance(x, dict)]
        return []

    async def _pick_mk_range(self, range_hint: str | None, service_name: str | None) -> str | None:
        """Resolve MK range: catalog identifier variant, exact country lock."""
        if range_hint:
            resolved = self._resolve_provider_range("mk", range_hint, service_name)
            if resolved:
                return resolved
            # Label hint not in local catalog: ask MK access_list with the
            # clean country name (flag/badge stripped), accept only items
            # whose country exactly matches the selected country.
            want = self._norm_label(range_hint)
            if want and not self._range_digits(range_hint):
                try:
                    for kwargs in ({"country": want.title()}, {"q": want}):
                        acc = await self.mk.access_list(limit=50, **kwargs)
                        for item in self._extract_items(acc):
                            icountry = self._norm_label(
                                item.get("country") or item.get("country_name") or item.get("name"))
                            if icountry and icountry != want:
                                continue
                            rng = (item.get("range") or item.get("range_code")
                                   or item.get("prefix") or item.get("rid"))
                            rd = self._range_digits(rng)
                            if rd:
                                return self._provider_range_form("mk", rd)
                except MKNetworkError:
                    pass
            return None  # country/range lock: never substitute another range

        q_val = service_name if (service_name and service_name != "Any Service") else None
        try:
            radar_data = await self.mk.radar(q=q_val, limit=100, charts=True)
            for item in self._extract_items(radar_data):
                rd = self._range_digits(item.get("range") or item.get("range_code")
                                        or item.get("prefix") or item.get("rid"))
                if rd:
                    return self._provider_range_form("mk", rd)
        except MKNetworkError:
            pass
        # Local catalog service match (service-name variants included)
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip().upper()
            if ":" in code or not row.get("is_active", 1):
                continue
            if self._svc_match(service_name, row.get("services")):
                rd = self._range_digits(code)
                if rd:
                    return self._provider_range_form("mk", rd)
        return None

    async def _pick_miahsms_range(self, range_hint: str | None, service_name: str | None) -> str | None:
        """Resolve MiahSMS range: catalog variant, exact country lock."""
        if range_hint:
            return self._resolve_provider_range("miahsms", range_hint, service_name)
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip().upper()
            if not code.startswith("MS:") or not row.get("is_active", 1):
                continue
            if self._svc_match(service_name, row.get("services")):
                return self._provider_range_form("miahsms", self._range_digits(code))
        try:
            acc = await self.miahsms.live_access()
            for svc_obj in self._liveaccess_services(acc):
                if self._svc_match(service_name, self._svc_obj_name(svc_obj)):
                    for raw_rng in svc_obj.get("ranges") or []:
                        rd = self._range_digits(self._range_obj_code(raw_rng))
                        if rd:
                            return self._provider_range_form("miahsms", rd)
        except MiahSMSError:
            pass
        return None

    async def _pick_2oo9_range(
        self,
        api_client: StexSMSClient,
        prefix: str,
        range_hint: str | None,
        service_name: str | None,
    ) -> str | None:
        """Resolve StexSMS/VoltxSMS range: catalog variant, exact country lock."""
        prov = "voltx" if prefix == "VX:" else "stex"
        if range_hint:
            return self._resolve_provider_range(prov, range_hint, service_name)
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip().upper()
            if not code.startswith(prefix) or not row.get("is_active", 1):
                continue
            if self._svc_match(service_name, row.get("services")):
                return self._provider_range_form(prov, self._range_digits(code))
        try:
            acc = await api_client.live_access()
            for svc_obj in self._liveaccess_services(acc):
                if self._svc_match(service_name, self._svc_obj_name(svc_obj)):
                    for raw_rng in svc_obj.get("ranges") or []:
                        rd = self._range_digits(self._range_obj_code(raw_rng))
                        if rd:
                            return self._provider_range_form(prov, rd)
        except StexSMSError:
            pass
        return None

    async def _assign_2oo9_and_reply(
        self,
        *,
        chat_id: int,
        user_id: int,
        is_admin: bool,
        svc: str,
        provider_key: str,
        api_client: StexSMSClient,
        prefix: str,
        range_name: str | None = None,
        service_name: str | None = None,
        changed: bool = False,
        edit_message_id: int | None = None,
        requested_count: int | None = None,
        fallback_ranges: list[str] | None = None,
        _is_fallback: bool = False,
        _live_ctx: dict[str, Any] | None = None,
    ) -> None:
        user_limit = max(1, min(15, requested_count)) if requested_count is not None else self.db.get_user_number_limit(user_id)
        if not is_admin and not _is_fallback:
            rem = self._check_cooldown(user_id, seconds=1.0)
            if rem > 0:
                await self.send_message(
                    chat_id,
                    f"⏳ Please wait <b>{int(rem) + 1}s</b> before requesting another number.",
                )
                return

        if not changed and range_name is None and service_name is None:
            existing = self.db.get_latest_mk_request_for_user(user_id)
            if existing:
                cc_removed = self._user_cc_removed.get(user_id, False)
                _, c_disp = format_country_with_flag(existing["country"], existing["number"])
                await self.send_message(
                    chat_id,
                    self._number_card_text(svc, [existing["number"]], existing["country"], cc_removed),
                    reply_markup=number_card_inline_keyboard(
                        service_name=svc,
                        numbers=[existing["number"]],
                        cc_removed=cc_removed,
                        otp_group_url=self.otp_group_url,
                        country=existing["country"],
                    ),
                )
                return

        loading_msg_id: int | None = None
        target_range = await self._pick_2oo9_range(api_client, prefix, range_name, svc)
        loading_msg_id: int | None = None
        if not target_range and not range_name and not fallback_ranges:
            fallback_ranges = self._service_range_candidates(svc, exclude=provider_key)
        if not target_range:
            if fallback_ranges:
                await self._assign_and_reply(
                    chat_id,
                    user_id,
                    range_name=fallback_ranges[0],
                    service_name=service_name,
                    changed=changed,
                    edit_message_id=loading_msg_id or edit_message_id,
                    requested_count=requested_count,
                    fallback_ranges=fallback_ranges[1:],
                    _is_fallback=True, _live_ctx=_live_ctx,
                )
                return
            await self._send_assign_fail(
                chat_id, user_id, prov=provider_key, svc=svc,
                country=(_live_ctx or {}).get("country") or range_name,
                range_code=range_name, err="Range not found in this API catalog",
                edit_message_id=edit_message_id)
            return

        async def _reserve_one(rng: str) -> dict[str, Any] | StexSMSError:
            async with self._mk_reserve_sem:
                try:
                    return await api_client.get_number(rng)
                except StexSMSError as exc:
                    return exc

        # Same API catalog identifier variants (prefix length / X form).
        _variants = [target_range] + [v for v in self._catalog_variants(
            provider_key, self._range_digits(target_range), svc) if v != target_range]
        batch_results: list[Any] = []
        success_items: list[dict[str, Any]] = []
        for _var in _variants[:4]:
            batch_results = await asyncio.gather(
                *(_reserve_one(_var) for _ in range(user_limit)))
            success_items = [r for r in batch_results if isinstance(r, dict)]
            if success_items:
                target_range = _var
                break
        if not success_items:
            if fallback_ranges:
                await self._assign_and_reply(
                    chat_id,
                    user_id,
                    range_name=fallback_ranges[0],
                    service_name=service_name,
                    changed=changed,
                    edit_message_id=loading_msg_id or edit_message_id,
                    requested_count=requested_count,
                    fallback_ranges=fallback_ranges[1:],
                    _is_fallback=True, _live_ctx=_live_ctx,
                )
                return
            first_err = next((r for r in batch_results if isinstance(r, StexSMSError)), None)
            await self._send_assign_fail(
                chat_id, user_id, prov=provider_key, svc=svc,
                country=(_live_ctx or {}).get("country") or range_name,
                range_code=target_range, err=first_err,
                edit_message_id=edit_message_id)
            return

        base_req_id = int(time.time() * 1000) * 100
        exp_iso = (
            datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(minutes=15)
        ).strftime("%Y-%m-%dT%H:%M:%SZ")
        allocated: list[tuple[int, str, str, str]] = []
        for idx, res in enumerate(success_items):
            full_num = str(res.get("no_plus_number") or res.get("full_number") or res.get("number") or res.get("phone") or "").lstrip("+")
            cty = str(res.get("country") or target_range)
            if full_num:
                allocated.append((base_req_id + idx, full_num, cty, exp_iso))

        if not allocated:
            if loading_msg_id:
                await self.edit_message_text(chat_id, loading_msg_id, "⚠️ Could not reserve numbers right now. Please try again.")
            else:
                await self.send_message(
                    chat_id,
                    "⚠️ Could not reserve numbers right now. Please try again.",
                    reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                )
            return

        country = allocated[0][2]
        nums_only = [a[1] for a in allocated]
        cc_removed = self._user_cc_removed.get(user_id, False)
        _, c_disp = format_country_with_flag(country, nums_only[0])
        card_text = self._number_card_text(svc, nums_only, country, cc_removed)
        card_markup = number_card_inline_keyboard(
            service_name=svc,
            numbers=nums_only,
            cc_removed=cc_removed,
            otp_group_url=self.otp_group_url,
            country=country,
        )
        if edit_message_id:
            edit_res = await self.edit_message_text(chat_id, edit_message_id, card_text, reply_markup=card_markup)
            if edit_res and edit_res.get("ok"):
                card_msg_id = edit_message_id
            else:
                sent_res = await self.send_message(chat_id, card_text, reply_markup=card_markup)
                card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)
        else:
            if loading_msg_id:
                _, sent_res = await asyncio.gather(
                    self.edit_message_text(chat_id, loading_msg_id, "✅ <b>Number Ready</b>"),
                    self.send_message(chat_id, card_text, reply_markup=card_markup),
                )
            else:
                _, sent_res = await asyncio.gather(
                    self.send_message(
                        chat_id,
                        "✅ <b>Number Ready</b>",
                        reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                    ),
                    self.send_message(chat_id, card_text, reply_markup=card_markup),
                )
            card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)

        self._last_range[user_id] = f"{prefix}{target_range}"
        batch_rows = [
            (req_id, user_id, full_num, cty, target_range, svc, exp, card_msg_id, provider_key)
            for req_id, full_num, cty, exp in allocated
        ]
        await self._delete_old_card(chat_id, user_id, keep_msg_id=card_msg_id)
        self._remember_card(user_id, card_msg_id)
        await asyncio.to_thread(self.db.save_mk_requests_batch, batch_rows)


    @staticmethod
    def _locked_range_code(req: dict[str, Any] | None) -> str | None:
        if not req:
            return None
        code = str(req.get("range_code") or req.get("country") or "").strip()
        if not code:
            return None
        if code.startswith(("MS:", "SX:", "VX:", "IV:")):
            return code
        prefix = {"miahsms": "MS:", "stex": "SX:", "voltx": "VX:", "ivas": "IV:"}.get(
            str(req.get("provider") or "mk").lower(), "")
        return f"{prefix}{code}"

    async def _assign_and_reply(
        self,
        chat_id: int,
        user_id: int,
        range_name: str | None = None,
        service_name: str | None = None,
        changed: bool = False,
        edit_message_id: int | None = None,
        requested_count: int | None = None,
        fallback_ranges: list[str] | None = None,
        _is_fallback: bool = False,
        _live_ctx: dict[str, Any] | None = None,
        _live_country: str | None = None,
    ) -> None:
        """Live Loading wrapper: no artificial delay. Animation only
        appears if assignment is still running after ~1 second."""
        if _live_ctx is not None:
            await self._assign_and_reply_inner(
                chat_id, user_id, range_name=range_name,
                service_name=service_name, changed=changed,
                edit_message_id=edit_message_id,
                requested_count=requested_count,
                fallback_ranges=fallback_ranges,
                _is_fallback=_is_fallback, _live_ctx=_live_ctx)
            return
        if user_id in self._live_assign_ctx:
            return  # double-click while searching: ignore
        svc_label = service_name or self._user_service.get(user_id) or "All Platforms"
        country_label = (_live_country or "").strip()
        country_label = re.sub(r"\s*·\s*[0-9.]+৳$", "", country_label).strip()
        country_label = country_label.replace(" 🔥", "").replace(" ✿", "").strip()
        if not country_label and range_name:
            bare = re.sub(r"^(MS|SX|VX|IV):", "", str(range_name))
            country_label = country_for_range(bare) or bare
        ctx: dict[str, Any] = {
            "chat_id": int(chat_id), "user_id": int(user_id),
            "service": svc_label, "country": country_label,
            "edit_message_id": int(edit_message_id) if edit_message_id else None,
            "loading_message_id": None, "shown": False, "done": False,
            "result_card": False, "result_error": False,
            # Genuinely new/replacement number -> full live timer.
            # The only non-fresh assignment path is the existing-card
            # re-send (no range/service, not changed), which must keep
            # its original countdown.
            "fresh_number": bool(changed or range_name or service_name),
        }
        self._live_assign_ctx[user_id] = ctx
        animator = (asyncio.create_task(self._live_animator(ctx))
                    if self._live_loading_on() and user_id not in self._miniapp_capture else None)
        try:
            await self._assign_and_reply_inner(
                chat_id, user_id, range_name=range_name,
                service_name=service_name, changed=changed,
                edit_message_id=edit_message_id,
                requested_count=requested_count,
                fallback_ranges=fallback_ranges,
                _is_fallback=_is_fallback, _live_ctx=ctx)
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            logger.exception("Number assignment failed for user %s", user_id)
            _prov = {"SX:": "stex", "MS:": "miahsms", "VX:": "voltx",
                     "IV:": "ivas"}.get(str(range_name or "")[:3], "mk")
            _fail = self._assign_fail_text(
                is_admin=self._is_admin(user_id), prov=_prov, svc=svc_label,
                country=country_label, range_code=range_name,
                err=f"{type(exc).__name__}: {exc}")
            ctx["result_error"] = True
            ctx["result_text"] = _fail
            if ctx.get("shown") and ctx.get("loading_message_id"):
                ctx["result_msg"] = int(ctx["loading_message_id"])
                ctx["result_markup"] = self._live_back_markup()
                await self._edit_message_text_raw(
                    chat_id, int(ctx["loading_message_id"]),
                    _fail, reply_markup=self._live_back_markup())
            else:
                await self._send_message_raw(
                    chat_id, _fail, reply_markup=self._live_back_markup())
        finally:
            ctx["done"] = True
            if animator and not animator.done():
                animator.cancel()
                try:
                    await animator
                except (asyncio.CancelledError, Exception):
                    pass
            if ctx.get("shown") and ctx.get("loading_message_id"):
                if ctx.get("animator_editing") and ctx.get("result_text") and ctx.get("result_msg"):
                    # Animator edit may have raced the result edit; re-apply once.
                    await self._edit_message_text_raw(
                        chat_id, int(ctx["result_msg"]), ctx["result_text"],
                        reply_markup=ctx.get("result_markup"))
                elif not ctx.get("result_card") and not ctx.get("result_error"):
                    await self._edit_message_text_raw(
                        chat_id, int(ctx["loading_message_id"]),
                        self._live_no_stock_text(), reply_markup=self._live_back_markup())
            if self._live_assign_ctx.get(user_id) is ctx:
                self._live_assign_ctx.pop(user_id, None)

    async def _assign_and_reply_inner(
        self,
        chat_id: int,
        user_id: int,
        range_name: str | None = None,
        service_name: str | None = None,
        changed: bool = False,
        edit_message_id: int | None = None,
        requested_count: int | None = None,
        fallback_ranges: list[str] | None = None,
        _is_fallback: bool = False,
        _live_ctx: dict[str, Any] | None = None,
    ) -> None:
        is_admin = self._is_admin(user_id)
        svc = service_name or self._user_service.get(user_id) or "Any Service"
        if requested_count is None and not _is_fallback:
            requested_count = self._effective_count(None)
        forced_provider: str | None = None
        if range_name:
            if range_name.startswith("SX:"):
                forced_provider = "stex"
                range_name = range_name[3:]
            elif range_name.startswith("MS:"):
                forced_provider = "miahsms"
                range_name = range_name[3:]
            elif range_name.startswith("VX:"):
                forced_provider = "voltx"
                range_name = range_name[3:]
            elif range_name.startswith("IV:"):
                forced_provider = "ivas"
                range_name = range_name[3:]

        # API Number: shudhu ON API thekei number jabe (1ta ON thakle shudhu shetai)
        _prov_key = forced_provider or "mk"
        # Locked range: only its API. Service-only: first ON API may serve.
        if range_name and not self._provider_on(_prov_key):
            if fallback_ranges:
                await self._assign_and_reply(
                    chat_id, user_id, range_name=fallback_ranges[0],
                    service_name=service_name, changed=changed,
                    edit_message_id=edit_message_id, requested_count=requested_count,
                    fallback_ranges=fallback_ranges[1:], _is_fallback=True, _live_ctx=_live_ctx,
                )
            else:
                await self._send_assign_fail(
                    chat_id, user_id, prov=_prov_key, svc=svc,
                    country=(_live_ctx or {}).get("country") or range_name,
                    range_code=range_name,
                    err="Selected API Number is OFF or API key is not set",
                    edit_message_id=edit_message_id)
            return

        async def _try_fallback(edit_id: int | None = None) -> bool:
            """Try the next range/API (e.g. Nigeria on another panel)."""
            if not fallback_ranges:
                return False
            await self._assign_and_reply(
                chat_id,
                user_id,
                range_name=fallback_ranges[0],
                service_name=service_name,
                changed=changed,
                edit_message_id=edit_id or edit_message_id,
                requested_count=requested_count,
                fallback_ranges=fallback_ranges[1:],
                _is_fallback=True, _live_ctx=_live_ctx,
            )
            return True

        if self._is_mk_enabled() and forced_provider is None:
            user_limit = max(1, min(15, requested_count)) if requested_count is not None else self.db.get_user_number_limit(user_id)
            if not is_admin and not _is_fallback:
                rem = self._check_cooldown(user_id, seconds=1.0)
                if rem > 0:
                    await self.send_message(
                        chat_id,
                        f"⏳ Please wait <b>{int(rem) + 1}s</b> before requesting another number.",
                    )
                    return

            if not changed and range_name is None and service_name is None:
                existing = self.db.get_latest_mk_request_for_user(user_id)
                if existing:
                    cc_removed = self._user_cc_removed.get(user_id, False)
                    _, c_disp = format_country_with_flag(existing["country"], existing["number"])
                    await self.send_message(
                        chat_id,
                        self._number_card_text(svc, [existing["number"]], existing["country"], cc_removed),
                        reply_markup=number_card_inline_keyboard(
                            service_name=svc,
                            numbers=[existing["number"]],
                            cc_removed=cc_removed,
                            otp_group_url=self.otp_group_url,
                            country=existing["country"],
                        ),
                    )
                    return

            loading_msg_id: int | None = None
            target_range = await self._pick_mk_range(range_name, svc)
            loading_msg_id: int | None = None
            if not target_range and not range_name and not fallback_ranges:
                fallback_ranges = self._service_range_candidates(svc, exclude="mk")
            if not target_range:
                if await _try_fallback(loading_msg_id):
                    return
                await self._send_assign_fail(
                    chat_id, user_id, prov="mk", svc=svc,
                    country=(_live_ctx or {}).get("country") or range_name,
                    range_code=range_name, err="Range not found in this API catalog",
                    edit_message_id=edit_message_id)
                return

            async def _reserve_one(rng: str) -> dict[str, Any] | MKNetworkError:
                async with self._mk_reserve_sem:
                    for attempt in range(2):
                        try:
                            return await self.mk.get_number(rng)
                        except MKNetworkError as exc:
                            if exc.status_code == 429 and attempt == 0:
                                await asyncio.sleep(0.6)
                                continue
                            return exc
                return MKNetworkError(500, "Failed to reserve")

            _variants = [target_range] + [v for v in self._catalog_variants(
                "mk", self._range_digits(target_range), svc) if v != target_range]
            # Bare-digits form as last same-API variant (panel form differs).
            _bare = self._range_digits(target_range)
            if _bare and _bare not in _variants:
                _variants.append(_bare)
            batch_results: list[Any] = []
            success_items: list[dict[str, Any]] = []
            for _var in _variants[:4]:
                batch_results = await asyncio.gather(
                    *(_reserve_one(_var) for _ in range(user_limit)))
                success_items = [r for r in batch_results if isinstance(r, dict)]
                if success_items:
                    target_range = _var
                    break
            if not success_items:
                if await _try_fallback(loading_msg_id):
                    return
                first_err = next((r for r in batch_results if isinstance(r, MKNetworkError)), None)
                if first_err and first_err.status_code >= 500:
                    self._mk_consecutive_failures += 1
                    if not range_name and self._mk_consecutive_failures >= 2 and await self.trigger_mk_failover(f"HTTP {first_err.status_code}"):
                        await self._assign_and_reply(
                            chat_id,
                            user_id,
                            range_name=range_name,
                            service_name=service_name,
                            changed=changed,
                            edit_message_id=loading_msg_id or edit_message_id,
                            requested_count=requested_count,
                            fallback_ranges=fallback_ranges,
                            _is_fallback=True, _live_ctx=_live_ctx,
                        )
                        return
                    await self._send_assign_fail(
                        chat_id, user_id, prov="mk", svc=svc,
                        country=(_live_ctx or {}).get("country") or range_name,
                        range_code=target_range, err=first_err,
                        edit_message_id=edit_message_id)
                    return
                await self._send_assign_fail(
                    chat_id, user_id, prov="mk", svc=svc,
                    country=(_live_ctx or {}).get("country") or range_name,
                    range_code=target_range, err=first_err,
                    edit_message_id=edit_message_id)
                return
            self._mk_consecutive_failures = 0

            allocated: list[tuple[int, str, str, str]] = []
            for res in success_items:
                req_id = int(res.get("request_id") or res.get("requestId") or res.get("id") or 0)
                full_num = str(res.get("full_number") or res.get("number")
                               or res.get("phone") or res.get("msisdn") or "").lstrip("+")
                cty = str(res.get("country") or target_range)
                exp = str(res.get("expires_at") or "")
                if req_id and full_num:
                    allocated.append((req_id, full_num, cty, exp))

            if not allocated:
                if loading_msg_id:
                    await self.edit_message_text(chat_id, loading_msg_id, "⚠️ Could not reserve numbers right now. Please try again.")
                else:
                    await self.send_message(
                        chat_id,
                        "⚠️ Could not reserve numbers right now. Please try again.",
                        reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                    )
                return

            country = allocated[0][2]
            nums_only = [a[1] for a in allocated]
            cc_removed = self._user_cc_removed.get(user_id, False)
            _, c_disp = format_country_with_flag(country, nums_only[0])
            card_text = self._number_card_text(svc, nums_only, country, cc_removed)
            card_markup = number_card_inline_keyboard(
                service_name=svc,
                numbers=nums_only,
                cc_removed=cc_removed,
                otp_group_url=self.otp_group_url,
                country=country,
            )
            if edit_message_id:
                edit_res = await self.edit_message_text(chat_id, edit_message_id, card_text, reply_markup=card_markup)
                if edit_res and edit_res.get("ok"):
                    card_msg_id = edit_message_id
                else:
                    sent_res = await self.send_message(chat_id, card_text, reply_markup=card_markup)
                    card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)
            else:
                if loading_msg_id:
                    _, sent_res = await asyncio.gather(
                        self.edit_message_text(chat_id, loading_msg_id, "✅ <b>Number Ready</b>"),
                        self.send_message(chat_id, card_text, reply_markup=card_markup),
                    )
                else:
                    _, sent_res = await asyncio.gather(
                        self.send_message(
                            chat_id,
                            "✅ <b>Number Ready</b>",
                            reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                        ),
                        self.send_message(chat_id, card_text, reply_markup=card_markup),
                    )
                card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)

            self._last_range[user_id] = target_range
            batch_rows = [
                (req_id, user_id, full_num, cty, target_range, svc, exp, card_msg_id, "mk")
                for req_id, full_num, cty, exp in allocated
            ]
            await self._delete_old_card(chat_id, user_id, keep_msg_id=card_msg_id)
            self._remember_card(user_id, card_msg_id)
            await asyncio.to_thread(self.db.save_mk_requests_batch, batch_rows)
            return

        if self._is_miahsms_enabled() and forced_provider in (None, "miahsms"):
            user_limit = self.db.get_user_number_limit(user_id)
            if not is_admin and not _is_fallback:
                rem = self._check_cooldown(user_id, seconds=1.0)
                if rem > 0:
                    await self.send_message(
                        chat_id,
                        f"⏳ Please wait <b>{int(rem) + 1}s</b> before requesting another number.",
                    )
                    return

            if not changed and range_name is None and service_name is None:
                existing = self.db.get_latest_mk_request_for_user(user_id)
                if existing:
                    cc_removed = self._user_cc_removed.get(user_id, False)
                    _, c_disp = format_country_with_flag(existing["country"], existing["number"])
                    await self.send_message(
                        chat_id,
                        self._number_card_text(svc, [existing["number"]], existing["country"], cc_removed),
                        reply_markup=number_card_inline_keyboard(
                            service_name=svc,
                            numbers=[existing["number"]],
                            cc_removed=cc_removed,
                            otp_group_url=self.otp_group_url,
                            country=existing["country"],
                        ),
                    )
                    return

            loading_msg_id: int | None = None
            target_range = await self._pick_miahsms_range(range_name, svc)
            loading_msg_id = None
            if not target_range and not range_name and not fallback_ranges:
                fallback_ranges = self._service_range_candidates(svc, exclude="miahsms")
            if not target_range:
                if await _try_fallback(loading_msg_id):
                    return
                await self._send_assign_fail(
                    chat_id, user_id, prov="miahsms", svc=svc,
                    country=(_live_ctx or {}).get("country") or range_name,
                    range_code=range_name, err="Range not found in this API catalog",
                    edit_message_id=edit_message_id)
                return

            async def _reserve_ms(rng: str) -> dict[str, Any] | MiahSMSError:
                async with self._mk_reserve_sem:
                    try:
                        return await self.miahsms.get_number(rng)
                    except MiahSMSError as exc:
                        return exc

            _count = max(1, min(15, requested_count)) if requested_count is not None else user_limit
            _variants = [target_range] + [v for v in self._catalog_variants(
                "miahsms", self._range_digits(target_range), svc) if v != target_range]
            batch_results: list[Any] = []
            success_items: list[dict[str, Any]] = []
            for _var in _variants[:4]:
                batch_results = await asyncio.gather(
                    *(_reserve_ms(_var) for _ in range(_count)))
                success_items = [r for r in batch_results if isinstance(r, dict)]
                if success_items:
                    target_range = _var
                    break
            if not success_items:
                if await _try_fallback(loading_msg_id):
                    return
                first_err = next((r for r in batch_results if isinstance(r, MiahSMSError)), None)
                await self._send_assign_fail(
                    chat_id, user_id, prov="miahsms", svc=svc,
                    country=(_live_ctx or {}).get("country") or range_name,
                    range_code=target_range, err=first_err,
                    edit_message_id=edit_message_id)
                return

            base_req_id = int(time.time() * 1000) * 100
            exp_iso = (
                datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(minutes=15)
            ).strftime("%Y-%m-%dT%H:%M:%SZ")
            allocated_ms: list[tuple[int, str, str, str]] = []
            for idx, res in enumerate(success_items):
                full_num = str(res.get("no_plus_number") or res.get("full_number") or res.get("number") or res.get("phone") or "").lstrip("+")
                cty = str(res.get("country") or target_range)
                if full_num:
                    allocated_ms.append((base_req_id + idx, full_num, cty, exp_iso))

            if not allocated_ms:
                if loading_msg_id:
                    await self.edit_message_text(chat_id, loading_msg_id, "⚠️ Could not reserve numbers right now. Please try again.")
                else:
                    await self.send_message(
                        chat_id,
                        "⚠️ Could not reserve numbers right now. Please try again.",
                        reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                    )
                return

            country = allocated_ms[0][2]
            nums_only = [a[1] for a in allocated_ms]
            cc_removed = self._user_cc_removed.get(user_id, False)
            _, c_disp = format_country_with_flag(country, nums_only[0])
            card_text = self._number_card_text(svc, nums_only, country, cc_removed)
            card_markup = number_card_inline_keyboard(
                service_name=svc,
                numbers=nums_only,
                cc_removed=cc_removed,
                otp_group_url=self.otp_group_url,
                country=country,
            )
            if edit_message_id:
                edit_res = await self.edit_message_text(chat_id, edit_message_id, card_text, reply_markup=card_markup)
                if edit_res and edit_res.get("ok"):
                    card_msg_id = edit_message_id
                else:
                    sent_res = await self.send_message(chat_id, card_text, reply_markup=card_markup)
                    card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)
            else:
                if loading_msg_id:
                    _, sent_res = await asyncio.gather(
                        self.edit_message_text(chat_id, loading_msg_id, "✅ <b>Number Ready</b>"),
                        self.send_message(chat_id, card_text, reply_markup=card_markup),
                    )
                else:
                    _, sent_res = await asyncio.gather(
                        self.send_message(
                            chat_id,
                            "✅ <b>Number Ready</b>",
                            reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
                        ),
                        self.send_message(chat_id, card_text, reply_markup=card_markup),
                    )
                card_msg_id = int((sent_res or {}).get("result", {}).get("message_id") or 0)

            self._last_range[user_id] = f"MS:{target_range}"
            batch_rows = [
                (req_id, user_id, full_num, cty, target_range, svc, exp, card_msg_id, "miahsms")
                for req_id, full_num, cty, exp in allocated_ms
            ]
            await self._delete_old_card(chat_id, user_id, keep_msg_id=card_msg_id)
            self._remember_card(user_id, card_msg_id)
            await asyncio.to_thread(self.db.save_mk_requests_batch, batch_rows)
            return

        if self._is_stex_enabled() and forced_provider in (None, "stex"):
            await self._assign_2oo9_and_reply(
                chat_id=chat_id,
                user_id=user_id,
                is_admin=is_admin,
                svc=svc,
                provider_key="stex",
                api_client=self.stex,
                prefix="SX:",
                range_name=range_name,
                service_name=service_name,
                changed=changed,
                edit_message_id=edit_message_id,
                requested_count=requested_count,
                fallback_ranges=fallback_ranges,
                _is_fallback=_is_fallback, _live_ctx=_live_ctx,
            )
            return

        if self._is_voltx_enabled() and forced_provider in (None, "voltx"):
            await self._assign_2oo9_and_reply(
                chat_id=chat_id,
                user_id=user_id,
                is_admin=is_admin,
                svc=svc,
                provider_key="voltx",
                api_client=self.voltx,
                prefix="VX:",
                range_name=range_name,
                service_name=service_name,
                changed=changed,
                edit_message_id=edit_message_id,
                requested_count=requested_count,
                fallback_ranges=fallback_ranges,
                _is_fallback=_is_fallback, _live_ctx=_live_ctx,
            )
            return

        # IVAS: pool range_name is a panel name (e.g. "BANGLADESH 123"),
        # custom range is digits (88013XXX) — match by digit prefix / exact
        # normalized name within IVAS only, sync once if pool is stale.
        assigned = None
        assigned_list: list[dict[str, Any]] = []
        _pool_names: list[str] = []
        _ivas_stock_before = None
        # Verify against current panel stock before allocating: if the
        # last full sync is stale (>20s) resync first, so a number that
        # left the IVAS account can never be handed out and new stock
        # is included. Sync reconciles: stale available -> removed.
        if forced_provider == "ivas" and self._is_ivas_enabled():
            # 429/stale (Prime 2026-12-24): assign from known cached
            # stock instead of blocking; sync after, in background,
            # inside the budget. Only when the cache is completely
            # empty do we wait for one sync before giving up.
            _age = time.time() - float(getattr(self, "_ivas_last_sync_at", 0) or 0)
            _cached = sum(int(r.get("avail") or 0)
                          for r in self.db.list_all_ranges_stock())
            if _age > 180:
                if _cached > 0:
                    if time.time() - float(getattr(
                            self, "_ivas_listing_sync_try", 0) or 0) >= 60:
                        self._ivas_listing_sync_try = time.time()
                        asyncio.create_task(self.sync_ivas_numbers())
                else:
                    try:
                        await asyncio.wait_for(
                            asyncio.shield(self._ivas_sync_task(priority=True)), timeout=12.0)
                    except Exception:
                        pass
        if range_name:
            _want_digits = self._range_digits(range_name)
            _want_label = self._norm_label(range_name)
            # A panel label (SENEGAL 954) must match that exact pool
            # range only -- its trailing digits must not pull in another
            # range. Digit-prefix matching is only for a typed custom
            # pattern like 88013XXX.
            _digit_pattern = bool(re.fullmatch(r"[+0-9Xx ]+", str(range_name).strip()))
            for _attempt in range(2):
                _pool_names = []
                for _r in self.db.list_all_ranges_stock():
                    if int(_r.get("avail") or 0) <= 0:
                        continue
                    _rn = str(_r.get("range_name") or "")
                    _rd = self._range_digits(_rn)
                    if _rn == range_name or (_want_label and self._norm_label(_rn) == _want_label):
                        _pool_names.insert(0, _rn)
                    elif (_digit_pattern and _want_digits and _rd
                            and len(_rd) >= 4 and (
                            _rd.startswith(_want_digits)
                            or _want_digits.startswith(_rd))):
                        _pool_names.append(_rn)
                # Custom range is digits (88013XXX) while the pool range
                # name is a panel label (BANGLADESH 123): match the actual
                # stocked numbers by prefix, IVAS pool only.
                if _digit_pattern and _want_digits:
                    for _pn in self.db.pool_ranges_for_prefix(_want_digits):
                        if _pn not in _pool_names:
                            _pool_names.append(_pn)
                if _pool_names or _attempt or not self._is_ivas_enabled():
                    break
                try:
                    await asyncio.wait_for(asyncio.shield(self._ivas_sync_task(priority=True)), timeout=12.0)
                except Exception:
                    break
            # Merged country (Prime 2026-12-24): SENEGAL 954 button
            # covers every same-country IVAS range (955, 999...) --
            # all its numbers live under the one country name, so a
            # multi request draws from the whole merged pool.
            if _pool_names and not _digit_pattern:
                _cty0 = self._ivas_country_name(_pool_names[0]).lower()
                if _cty0 and _cty0 != "unknown":
                    for _r in self.db.list_all_ranges_stock():
                        _rn = str(_r.get("range_name") or "")
                        if (int(_r.get("avail") or 0) > 0 and _rn
                                and _rn not in _pool_names
                                and self._ivas_country_name(_rn).lower() == _cty0):
                            _pool_names.append(_rn)
            # Hide/Show IVAS ON only (Prime 2026-12-24): OFF IVAS
            # range never assigns, even in a merged country button.
            _pool_names = [_pn for _pn in _pool_names
                           if self._ivas_pool_range_on(_pn, svc, range_name)]
            _ivas_stock_before = sum(
                int(_r.get("avail") or 0) for _r in self.db.list_all_ranges_stock()
                if str(_r.get("range_name") or "") in _pool_names)
            # Get Number N (Prime 2026-12-24): claim N distinct IVAS
            # numbers in ONE batch (previous batch released once).
            _want_n = max(1, min(15, requested_count)) if requested_count else 1
            assigned_list = self.db.assign_numbers_to_user(
                user_id, _pool_names, _want_n)
            assigned = assigned_list[0] if assigned_list else None
        else:
            # Service-only: only Hide/Show IVAS ON ranges may assign.
            _on_pools = [str(_r.get("range_name") or "")
                         for _r in self.db.list_all_ranges_stock()
                         if int(_r.get("avail") or 0) > 0
                         and self._ivas_pool_range_on(
                             str(_r.get("range_name") or ""), svc)]
            _ivas_stock_before = sum(
                int(_r.get("avail") or 0) for _r in self.db.list_all_ranges_stock()
                if str(_r.get("range_name") or "") in _on_pools)
            _want_n = max(1, min(15, requested_count)) if requested_count else 1
            assigned_list = self.db.assign_numbers_to_user(
                user_id, _on_pools, _want_n)
            assigned = assigned_list[0] if assigned_list else None
        if not assigned:
            if await _try_fallback():
                return
            _stock = self.db.list_all_ranges_stock()
            _avail = sum(int(r.get("avail") or 0) for r in _stock)
            _sync_err = getattr(self, "_ivas_last_sync_error", "")
            await self._send_assign_fail(
                chat_id, user_id, prov=forced_provider or "ivas", svc=svc,
                country=(_live_ctx or {}).get("country") or range_name,
                range_code=range_name,
                err=(f"No stocked number for this range "
                     f"(pool available {_avail}, ranges {len(_stock)}"
                     + (f", last sync: {_sync_err}" if _sync_err else "")
                     + "). Panel e number stock kore Sync dao."),
                edit_message_id=edit_message_id)
            return

        self._last_range[user_id] = f"IV:{assigned['range_name']}"
        cc_removed = self._user_cc_removed.get(user_id, False)
        _nums = [a["number"] for a in assigned_list] or [assigned["number"]]
        card_text = self._number_card_text(svc, _nums, assigned["range_name"], cc_removed)
        card_markup = number_card_inline_keyboard(
            service_name=svc,
            numbers=_nums,
            cc_removed=cc_removed,
            otp_group_url=self.otp_group_url,
            country=assigned["range_name"],
        )
        if edit_message_id:
            await self.edit_message_text(chat_id, edit_message_id, card_text, reply_markup=card_markup)
            await self._delete_old_card(chat_id, user_id, keep_msg_id=edit_message_id)
            self._remember_card(user_id, edit_message_id)
        else:
            await self.send_message(
                chat_id,
                "✅ <b>Number Ready</b>",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            sent = await self.send_message(chat_id, card_text, reply_markup=card_markup)
            _cid = int((sent or {}).get("result", {}).get("message_id") or 0)
            await self._delete_old_card(chat_id, user_id, keep_msg_id=_cid)
            self._remember_card(user_id, _cid)
        # No Admin Source card (Prime 2026-12-24): source trace only
        # in log; admin diagnostic card only on assignment failure.
        # Exceptions: merged country stock below 20 -> one low-stock
        # alert; stock 0 (last number just taken) -> one stock-sesh
        # alert. include_empty so the zero group is still seen after
        # the final claim decrements available to 0.
        logger.info("ivas assign ok range=%s", assigned.get("range_name"))
        try:
            _groups = {g["country"].lower(): g
                       for g in self._ivas_stock_groups(include_empty=True)}
            _checked = set()
            for _a in assigned_list:
                _cty = self._ivas_country_name(str(_a.get("range_name") or ""))
                _key = _cty.lower()
                if not _cty or _key in _checked:
                    continue
                _checked.add(_key)
                _g = _groups.get(_key)
                await self._ivas_low_stock_check(
                    _cty, len(_g["available"]) if _g else 0,
                    assign_result=True,
                    flag=flag_for_number(str(_a.get("number") or "")))
        except Exception:
            pass

    async def _send_ranges_keyboard(self, chat_id: int, user_id: int, is_admin: bool) -> None:
        self._user_state[user_id] = "choosing_range"
        await self.send_message(
            chat_id,
            (
                "🌍 <b>Custom Country</b>\n\n"
                "Send or paste the country / range name (e.g. <code>INDONESIA 101</code>):"
            ),
            reply_markup=cancel_keyboard(),
        )

    @staticmethod
    def _normalize_radar_service(raw: str) -> str:
        s = str(raw or "").strip()
        if not s:
            return "Unknown"
        canon = {
            "facebook": "Facebook",
            "whatsapp": "WhatsApp",
            "telegram": "Telegram",
            "imo": "IMO",
            "tiktok": "TikTok",
            "instagram": "Instagram",
            "twilio": "Twilio",
            "authmsg": "Authmsg",
            "twverify": "Twverify",
            "x app": "X App",
            "xapp": "X App",
            "twitter": "Twitter",
            "paypal": "PayPal",
            "google": "Google",
            "gmail": "Gmail",
            "apple": "Apple",
            "ding": "Ding",
            "verify": "Verify",
            "alipay": "Alipay",
            "info": "Info",
            "didi": "Didi",
            "microsoft": "Microsoft",
            "snapchat": "Snapchat",
            "viber": "Viber",
            "line": "Line",
            "uber": "Uber",
            "amazon": "Amazon",
            "discord": "Discord",
            "indrive": "inDrive",
            "lalamove": "Lalamove",
            "plvotp": "PLVOTP",
            "bolt": "Bolt",
        }
        low = s.lower()
        if low in canon:
            return canon[low]
        return s.title() if s.isupper() or s.islower() else s

    @staticmethod
    def _radar_service_icon(svc: str) -> str:
        low = svc.lower()
        icons = {
            "facebook": "📘",
            "whatsapp": "💬",
            "telegram": "✈️",
            "imo": "💬",
            "tiktok": "🎵",
            "instagram": "📸",
            "google": "🔎",
            "gmail": "📧",
            "apple": "🍎",
            "paypal": "💳",
            "twitter": "🐦",
            "x app": "🐦",
            "discord": "🎮",
            "snapchat": "👻",
            "amazon": "📦",
        }
        return icons.get(low, "🖥")

    @staticmethod
    def _normalize_radar_range(number: str, range_name: str) -> str:
        num = str(number or "").strip().lstrip("+")
        rng = str(range_name or "").strip()
        if num.upper().endswith("X"):
            return num.upper()
        if rng.upper().endswith("X"):
            return rng.upper()
        digits = "".join(ch for ch in num if ch.isdigit())
        if len(digits) >= 7:
            return f"{digits[:5]}XXX"
        return num or rng or "-"

    @staticmethod
    def _resolve_radar_country(range_name: str, number: str) -> tuple[str, str, str]:
        """Return (flag, 'Country (ISO)', 'ISO_OR_KEY') cleanly without duplicate flags."""
        clean_num = str(number or "").strip().lstrip("+")
        resolved = country_for_range(clean_num)
        if resolved == "Unknown":
            raw = re.sub(r"[\U0001F1E6-\U0001F1FF]{2}", "", str(range_name or "")).strip()
            raw = re.sub(r"\s*\([A-Z]{2}\)\s*$", "", raw).strip()
            resolved = raw or "Unknown"
        meta = COUNTRY_META.get(resolved.lower())
        if meta:
            flag, iso = meta
            return flag, f"{resolved} ({iso})", iso
        flag = flag_for_number(clean_num) if clean_num else "🌍"
        short_key = re.sub(r"[^A-Za-z0-9]", "", resolved)[:12].upper() or "UNK"
        return flag, resolved, short_key

    def _build_radar_snapshot(self) -> dict[str, Any]:
        rows = self.db.get_recent_traffic_rows(minutes=60, limit=3000)
        svc_totals: dict[str, int] = {}
        cty_totals: dict[str, dict[str, int]] = {}
        cty_meta: dict[str, tuple[str, str]] = {}
        rng_totals: dict[tuple[str, str], dict[str, int]] = {}

        for r in rows:
            cnt = int(r.get("cnt") or 0)
            if cnt <= 0:
                continue
            svc = self._normalize_radar_service(str(r.get("source") or ""))
            num = str(r.get("number") or "")
            rname = str(r.get("range_name") or "")
            prov = str(r.get("provider") or "").strip().lower()
            flag, cty_disp, cty_key = self._resolve_radar_country(rname, num)
            rng_code = self._normalize_radar_range(num, rname)

            svc_totals[svc] = svc_totals.get(svc, 0) + cnt
            cty_meta[cty_key] = (flag, cty_disp)
            cty_map = cty_totals.setdefault(svc, {})
            cty_map[cty_key] = cty_map.get(cty_key, 0) + cnt
            rng_map = rng_totals.setdefault((svc, cty_key), {})
            rng_key = (rng_code, prov)
            rng_map[rng_key] = rng_map.get(rng_key, 0) + cnt

        sorted_svcs = sorted(svc_totals.items(), key=lambda x: x[1], reverse=True)
        return {
            "services": sorted_svcs,
            "cty_totals": cty_totals,
            "cty_meta": cty_meta,
            "rng_totals": rng_totals,
        }

    def _render_radar_main(self) -> tuple[str, dict[str, Any]]:
        snap = self._build_radar_snapshot()
        services = snap["services"][:20]
        lines = [
            "╔═══════════════╗",
            "║ 📈 <b>NETWORK TRAFFIC</b>",
            "╚═══════════════╝",
        ]
        buttons: list[list[dict[str, Any]]] = []
        if not services:
            lines.append("\n⏳ <i>No live OTP traffic recorded yet. Tap Refresh to check again.</i>")
        else:
            for svc, cnt in services:
                lines.append(f"» 🖥 <b>{html.escape(svc)}</b>")
                lines.append(f"➥ {cnt} OTP\n")
                icon = self._radar_service_icon(svc)
                buttons.append([{
                    "text": f"{icon} Explore {svc} Range",
                    "callback_data": f"radar_svc:{svc[:48]}",
                    "style": "primary",
                }])
        buttons.append([
            {"text": "🔄 Refresh", "callback_data": "radar_refresh", "style": "success"},
            {"text": "❌ Close", "callback_data": "radar_close", "style": "danger"},
        ])
        return "\n".join(lines).rstrip(), {"inline_keyboard": buttons}

    def _render_radar_service(self, svc_query: str) -> tuple[str, dict[str, Any]]:
        snap = self._build_radar_snapshot()
        svc_name = next((s for s, _ in snap["services"] if s.lower() == svc_query.lower()), svc_query)
        cty_map = snap["cty_totals"].get(svc_name, {})
        sorted_ctys = sorted(cty_map.items(), key=lambda x: x[1], reverse=True)[:15]
        lines = [
            f"👑 <b>Explore Service:</b> {html.escape(svc_name)}",
            "",
            "Select a country to view available ranges:" if sorted_ctys else "<i>No countries found for this service right now.</i>",
        ]
        buttons: list[list[dict[str, Any]]] = []
        for idx, (cty_key, cnt) in enumerate(sorted_ctys, start=1):
            flag, cty_disp = snap["cty_meta"].get(cty_key, ("🌍", cty_key))
            buttons.append([{
                "text": f"{flag} {idx}. {cty_disp} - {cnt} OTP",
                "callback_data": f"radar_cty:{svc_name[:28]}|{cty_key[:20]}",
                "style": "primary",
            }])
        buttons.append([{"text": "⬅️ Back", "callback_data": "radar_main", "style": "danger"}])
        return "\n".join(lines), {"inline_keyboard": buttons}

    def _render_radar_country(self, svc_query: str, cty_key: str) -> tuple[str, dict[str, Any]]:
        snap = self._build_radar_snapshot()
        svc_name = next((s for s, _ in snap["services"] if s.lower() == svc_query.lower()), svc_query)
        flag, cty_disp = snap["cty_meta"].get(cty_key, ("🌍", cty_key))
        rng_map = snap["rng_totals"].get((svc_name, cty_key), {})
        sorted_rngs = sorted(rng_map.items(), key=lambda x: x[1], reverse=True)[:15]
        lines = [
            f"👑 <b>Ranges for</b> {html.escape(svc_name)} - {flag} {html.escape(cty_key)}",
            "",
            (
                "Tap any range below to instantly get <b>2 numbers</b> from that <b>same live panel</b> "
                "(VX / SX / MS / MK / IVAS shown on each button)."
                if sorted_rngs
                else f"<i>No ranges found for {html.escape(cty_disp)}.</i>"
            ),
        ]
        buttons: list[list[dict[str, Any]]] = []
        panel_tags = {"voltx": "VX", "stex": "SX", "miahsms": "MS", "mk": "MK", "ivas": "IVAS"}
        for (rng_code, prov), cnt in sorted_rngs:
            tag = panel_tags.get(prov, "AUTO")
            buttons.append([{
                "text": f"📲 {rng_code} · {tag} ({cnt}) — Get Number",
                "callback_data": f"radar_get:{prov}|{rng_code}|{svc_name[:20]}",
                "style": "success",
            }])
        buttons.append([{"text": "⬅️ Back", "callback_data": f"radar_svc:{svc_name[:48]}", "style": "danger"}])
        return "\n".join(lines), {"inline_keyboard": buttons}

    def _find_custom_range_candidates(self, raw_input: str, allow_all: bool = False) -> list[str]:
        """Custom/Mini typed range with strict API+range lock.

        Exact admin-added custom range: only its selected API (Auto = ON
        APIs, same range). Exact synced range: only panel(s) that actually
        have it. Invented cross-panel fallbacks only when no exact known
        range exists. Duplicate custom ranges stay independent codes.
        """
        raw = raw_input.strip().lstrip("+").upper()
        digits = "".join(ch for ch in raw if ch.isdigit())
        if not digits:
            return []
        def _bare(code: str) -> str:
            return re.sub(r"^(MS|SX|VX|IV):", "", str(code)).upper()
        # Exact custom range lock (any service; typed Custom has no service)
        exact_custom = [r for r in self.db.list_custom_ranges()
                        if _bare(str(r["range_code"])) == raw or _bare(str(r["range_code"])) == f"{digits}XXX"]
        if exact_custom:
            out: list[str] = []
            for r in exact_custom:
                if not allow_all and not int(r.get("enabled") or 0):
                    continue
                for code in self._custom_assign_codes(r):
                    if code not in out:
                        out.append(code)
            return out
        live_prov_hits: dict[str, int] = {}
        for tr in self.db.get_recent_traffic_rows(minutes=60, limit=1500):
            prov = str(tr.get("provider") or "").strip().lower()
            tr_digits = "".join(ch for ch in str(tr.get("number") or "") if ch.isdigit())
            if prov and tr_digits and (tr_digits == digits or tr_digits.startswith(digits) or digits.startswith(tr_digits)):
                live_prov_hits[prov] = live_prov_hits.get(prov, 0) + int(tr.get("cnt") or 0)
        prov_priority = {"voltx": 0, "stex": 1, "miahsms": 2, "mk": 3}
        scored: list[tuple[int, int, int, int, int, str]] = []
        exact_known = False
        for row in self.db.get_dynamic_ranges():
            if not row.get("is_active", 1):
                continue
            rc = str(row.get("range_code") or "").strip()
            if not rc:
                continue
            if rc.startswith("VX:"):
                if not self._is_voltx_enabled(): continue
                prov_key, bare = "voltx", rc[3:]
            elif rc.startswith("SX:"):
                if not self._is_stex_enabled(): continue
                prov_key, bare = "stex", rc[3:]
            elif rc.startswith("MS:"):
                if not self._is_miahsms_enabled(): continue
                prov_key, bare = "miahsms", rc[3:]
            else:
                if not self._is_mk_enabled(): continue
                prov_key, bare = "mk", rc
            row_digits = "".join(ch for ch in bare if ch.isdigit())
            if not row_digits:
                continue
            live_rank = -live_prov_hits.get(prov_key, 0)
            pri = prov_priority.get(prov_key, 9)
            is_exc = 0 if "excellent" in str(row.get("health") or "").lower() else 1
            if row_digits == digits or bare.upper() == raw:
                exact_known = True
                scored.append((live_rank, pri, 0, is_exc, len(row_digits), rc))
            elif row_digits.startswith(digits):
                scored.append((live_rank, pri, 1, is_exc, len(row_digits), rc))
            elif digits.startswith(row_digits):
                scored.append((live_rank, pri, 2, is_exc, -len(row_digits), rc))
        scored.sort(key=lambda x: (x[0], x[1], x[2], x[3], x[4]))
        candidates = [item[5] for item in scored if allow_all or self._range_visible(item[5])]
        if exact_known:
            return candidates  # known source panel only; no invented cross-API
        rng_val = raw if raw.endswith("X") else f"{digits}XXX"
        fallbacks: list[tuple[int, str]] = []
        if self._is_voltx_enabled(): fallbacks.append((-live_prov_hits.get("voltx", 0), f"VX:{rng_val}"))
        if self._is_stex_enabled(): fallbacks.append((-live_prov_hits.get("stex", 0), f"SX:{rng_val}"))
        if self._is_miahsms_enabled(): fallbacks.append((-live_prov_hits.get("miahsms", 0), f"MS:{rng_val}"))
        if self._is_mk_enabled(): fallbacks.append((-live_prov_hits.get("mk", 0), digits))
        fallbacks.sort(key=lambda x: x[0])
        for _, fb in fallbacks:
            if fb not in candidates and (allow_all or self._range_visible(fb)):
                candidates.append(fb)
        return candidates

    async def _send_live_traffic(
        self,
        chat_id: int,
        user_id: int,
        service_filter: str | None = None,
    ) -> None:
        self._stop_traffic_task(user_id)
        self._user_state.pop(user_id, None)
        if service_filter:
            text, markup = self._render_radar_service(service_filter)
        else:
            text, markup = self._render_radar_main()
        await self.send_message(chat_id, text, reply_markup=markup)

    def _render_profile_text(
        self,
        user_id: int,
        full_name: str,
        username: str | None,
    ) -> str:
        uname_str = f"@{html.escape(username)}" if username else "-"
        balance = self.db.get_user_balance(user_id)
        today_otp = self.db.get_user_today_otp_count(user_id)

        bal_str = f"{balance:g}" if round(balance, 2) == round(balance, 1) else f"{balance:.2f}"
        # Withdraw Progress (Prime 2026-12-21): follows the admin minimum,
        # and the realtime profile updater re-renders this same text.
        min_wd = self._get_min_withdraw()
        pct = max(0, min(100, int(balance * 100 / min_wd))) if min_wd > 0 else 100
        filled = round(pct / 10)
        bar = "█" * filled + "░" * (10 - filled)
        if balance >= min_wd:
            progress_lines = [
                f"💸 <b>Withdraw Progress:</b> <code>{bal_str}/{min_wd:g} tk</code>",
                f"[{bar}] {pct}%",
                "✅ <b>WITHDRAW unlocked</b> — use the WITHDRAW button in the menu.",
            ]
        else:
            remaining = min_wd - balance
            rem_str = f"{remaining:g}" if round(remaining, 2) == round(remaining, 1) else f"{remaining:.2f}"
            progress_lines = [
                f"💸 <b>Withdraw Progress:</b> <code>{bal_str}/{min_wd:g} tk</code>",
                f"[{bar}] {pct}%",
                f"⏳ <b>{rem_str} tk</b> more to unlock WITHDRAW.",
            ]
        lines = [
            self._text_header("profile", name=full_name, balance=bal_str,
                              today_otp=today_otp),
            f"🪪 <b>Name:</b> {html.escape(full_name)}",
            f"🔗 <b>Username:</b> {uname_str}",
            f"🆔 <b>User ID:</b> <code>{user_id}</code>",
            f"💰 <b>Balance:</b> <code>{bal_str} tk</code>",
            *progress_lines,
            f"📱 <b>Today OTP:</b> <code>{today_otp}</code>",
            f"🔐 <b>Withdraw PIN:</b> {'Set ✅' if self.db.has_withdraw_pin(user_id) else 'Not set'}",
        ]
        return "\n".join(lines)

    @staticmethod
    def _profile_reply_markup() -> dict[str, Any]:
        return {
            "inline_keyboard": [
                [{"text": "📊 Work History", "callback_data": "work_history", "style": "primary"}],
                [{"text": "🔐 Set / Change Withdraw PIN", "callback_data": "set_withdraw_pin", "style": "success"}],
                [{"text": "🏠 Main Menu", "callback_data": "back_to_menu", "style": "danger"}],
            ]
        }

    async def _profile_countdown_updater(
        self,
        chat_id: int,
        user_id: int,
        message_id: int,
        full_name: str,
        username: str | None,
        initial_text: str,
    ) -> None:
        """Keep the open My Profile card live: edit it in place whenever the
        balance or today's OTP count changes (checked every 2 seconds), so
        the user sees the new balance in realtime as codes arrive."""
        last_text = initial_text
        # Stop after 30 minutes so an abandoned profile card does not poll
        # forever; reopening My Profile starts live updates again.
        deadline = time.monotonic() + 30 * 60
        try:
            while self._user_state.get(user_id) == "viewing_profile":
                if time.monotonic() >= deadline:
                    break
                await asyncio.sleep(2)
                if self._user_state.get(user_id) != "viewing_profile":
                    break
                new_text = await asyncio.to_thread(
                    self._render_profile_text, user_id, full_name, username
                )
                if new_text == last_text:
                    continue
                res = await self.edit_message_text(
                    chat_id, message_id, new_text,
                    reply_markup=self._profile_reply_markup(),
                )
                if res and res.get("ok"):
                    last_text = new_text
                elif res and res.get("error_code") == 429:
                    retry_after = int((res.get("parameters") or {}).get("retry_after", 3))
                    await asyncio.sleep(retry_after)
                elif res and res.get("error_code") == 400 and "not modified" not in str(res.get("description", "")).lower():
                    break
        except asyncio.CancelledError:
            pass
        finally:
            if self._profile_tasks.get(user_id) is asyncio.current_task():
                self._profile_tasks.pop(user_id, None)

    async def _send_profile(
        self,
        chat_id: int,
        user_id: int,
        full_name: str,
        username: str | None,
        is_admin: bool,
    ) -> None:
        self._stop_traffic_task(user_id)
        self._stop_profile_task(user_id)
        self._user_state[user_id] = "viewing_profile"
        text = self._render_profile_text(user_id, full_name, username)
        sent = await self.send_message(
            chat_id,
            text,
            reply_markup=self._profile_reply_markup(),
        )
        message_id = int(((sent or {}).get("result") or {}).get("message_id") or 0)
        if message_id:
            self._profile_tasks[user_id] = asyncio.create_task(
                self._profile_countdown_updater(
                    chat_id, user_id, message_id, full_name, username, text
                )
            )

    async def _send_work_history_xlsx(self, chat_id: int, user_id: int, full_name: str) -> None:
        try:
            from openpyxl import Workbook
            from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
        except ImportError:
            await self.send_message(chat_id, "⚠️ Excel export module (openpyxl) is not installed yet.")
            return

        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        date_str = now_bdt.strftime("%Y-%m-%d")
        rows = self.db.get_user_today_work_history(user_id)

        wb = Workbook()
        ws = wb.active
        ws.title = f"Work {date_str}"

        title_font = Font(bold=True, size=13, color="1F4E79")
        header_font = Font(bold=True, color="FFFFFF")
        header_fill = PatternFill(start_color="1F4E79", end_color="1F4E79", fill_type="solid")
        bold_font = Font(bold=True)
        note_font = Font(bold=True, italic=True, color="0369A1")
        col_fonts = (
            Font(bold=True, color="1D4ED8"),  # Number (Royal Blue)
            Font(bold=True, color="15803D"),  # OTP (Emerald Green)
            Font(bold=True, color="B45309"),  # OTP Price (Amber/Orange)
            Font(bold=True, color="6D28D9"),  # Country (Deep Purple)
        )
        total_font = Font(bold=True, color="991B1B")
        total_fill = PatternFill(start_color="FEF2F2", end_color="FEF2F2", fill_type="solid")

        ws.merge_cells("A1:D1")
        ws["A1"] = f"Daily Work History — Date: {date_str} (BDT)"
        ws["A1"].font = title_font
        ws["A1"].alignment = Alignment(horizontal="left", vertical="center")

        ws.merge_cells("A2:D2")
        ws["A2"] = f"Worker: {full_name} (ID: {user_id})"
        ws["A2"].font = Font(bold=True, color="0F5132")

        headers = ["Number", "OTP", "OTP Price", "Country"]
        ws.append([])
        ws.append(headers)
        for col_idx in range(1, 5):
            cell = ws.cell(row=4, column=col_idx)
            cell.font = header_font
            cell.fill = header_fill
            cell.alignment = Alignment(horizontal="center", vertical="center")

        total_earned = 0.0
        for r in rows:
            num = f"+{str(r.get('number') or '').lstrip('+')}"
            otp_val = str(r.get("otp") or "-")
            price = float(r.get("user_earned_bdt") or 0.0)
            total_earned += price
            price_str = f"{price:g} tk" if round(price, 2) == round(price, 1) else f"{price:.2f} tk"
            country = str(r.get("range_name") or "Unknown")
            r_idx = ws.max_row + 1
            ws.append([num, otp_val, price_str, country])
            for c_i in range(1, 5):
                cell = ws.cell(row=r_idx, column=c_i)
                cell.font = col_fonts[c_i - 1]
                cell.alignment = Alignment(
                    horizontal="left" if c_i == 1 else "center",
                    vertical="center",
                )

        if not rows:
            r_idx = ws.max_row + 1
            ws.append(["No OTPs today yet", "-", "0 tk", "-"])
            for c_i in range(1, 5):
                ws.cell(row=r_idx, column=c_i).font = col_fonts[c_i - 1]

        ws.append([])
        total_str = f"{total_earned:g} tk" if round(total_earned, 2) == round(total_earned, 1) else f"{total_earned:.2f} tk"
        total_row_idx = ws.max_row + 1
        ws.append(["TOTAL", f"{len(rows)} OTPs", total_str, ""])
        for col_idx in range(1, 5):
            tc = ws.cell(row=total_row_idx, column=col_idx)
            tc.font = total_font
            tc.fill = total_fill
            tc.alignment = Alignment(horizontal="left" if col_idx == 1 else "center", vertical="center")

        # Top 3 Rankers (Style 1: Medal Highlight Table)
        top_rankers = self.db.get_today_top_rankers(limit=3)
        ws.append([])
        rank_hdr_row = ws.max_row + 1
        ws.merge_cells(start_row=rank_hdr_row, start_column=1, end_row=rank_hdr_row, end_column=4)
        hdr_cell = ws.cell(row=rank_hdr_row, column=1, value="🏆 TODAY'S TOP 3 RANKERS")
        hdr_cell.font = header_font
        hdr_cell.fill = header_fill
        hdr_cell.alignment = Alignment(horizontal="center", vertical="center")

        medal_labels = ["🥇 1st", "🥈 2nd", "🥉 3rd"]
        medal_fills = [
            PatternFill(start_color="FFF2CC", end_color="FFF2CC", fill_type="solid"),
            PatternFill(start_color="EDEDED", end_color="EDEDED", fill_type="solid"),
            PatternFill(start_color="FCE4D6", end_color="FCE4D6", fill_type="solid"),
        ]
        thin_side = Side(style="thin", color="D9D9D9")
        rank_border = Border(left=thin_side, right=thin_side, top=thin_side, bottom=thin_side)

        if top_rankers:
            for idx, tr in enumerate(top_rankers):
                uname = f"@{tr['username']}" if tr.get("username") else (tr.get("full_name") or "User")
                otps_cnt = int(tr.get("today_otps") or 0)
                r_idx = ws.max_row + 1
                ws.merge_cells(start_row=r_idx, start_column=2, end_row=r_idx, end_column=3)
                ws.cell(row=r_idx, column=1, value=medal_labels[idx])
                ws.cell(row=r_idx, column=2, value=uname)
                ws.cell(row=r_idx, column=4, value=f"{otps_cnt} OTPs")
                fill = medal_fills[idx]
                for col_i in range(1, 5):
                    c = ws.cell(row=r_idx, column=col_i)
                    c.fill = fill
                    c.border = rank_border
                    c.font = bold_font if col_i in (1, 4) else Font(bold=False)
                    c.alignment = Alignment(
                        horizontal="center" if col_i in (1, 4) else "left",
                        vertical="center",
                    )
        else:
            r_idx = ws.max_row + 1
            ws.merge_cells(start_row=r_idx, start_column=1, end_row=r_idx, end_column=4)
            c = ws.cell(row=r_idx, column=1, value="No OTPs recorded today yet.")
            c.alignment = Alignment(horizontal="center", vertical="center")

        ws.append([])
        note_row_idx = ws.max_row + 1
        ws.merge_cells(start_row=note_row_idx, start_column=1, end_row=note_row_idx, end_column=4)
        note_cell = ws.cell(
            row=note_row_idx,
            column=1,
            value="Thank you for your patience and working with us. We truly appreciate having you by our side!",
        )
        note_cell.font = note_font
        note_cell.alignment = Alignment(horizontal="left", vertical="center", wrap_text=True)
        ws.row_dimensions[note_row_idx].height = 32

        ws.column_dimensions["A"].width = 22
        ws.column_dimensions["B"].width = 16
        ws.column_dimensions["C"].width = 16
        ws.column_dimensions["D"].width = 22

        wm_tmp_path = ""
        wm_bytes = self._build_watermark_png_bytes()
        if wm_bytes:
            try:
                from openpyxl.drawing.image import Image as XLImage

                wm_tmp_path = os.path.join(tempfile.gettempdir(), f"wm_{user_id}_{date_str}.png")
                with open(wm_tmp_path, "wb") as wfh:
                    wfh.write(wm_bytes)
                xl_img = XLImage(wm_tmp_path)
                xl_img.width = 1020
                xl_img.height = 860
                ws.add_image(xl_img, "A1")
            except Exception as exc:
                logger.warning("Failed to add inline xlsx watermark: %s", exc)

        tmp_path = os.path.join(
            tempfile.gettempdir(),
            f"work_history_{user_id}_{date_str}.xlsx",
        )
        try:
            wb.save(tmp_path)
            await self.send_document(
                chat_id,
                tmp_path,
                caption=f"📊 Work History ({date_str}) | OTPs: {len(rows)} | Earned: {total_str}",
            )
        finally:
            for p in (tmp_path, wm_tmp_path):
                if p and os.path.exists(p):
                    try:
                        os.unlink(p)
                    except OSError:
                        pass

    @staticmethod
    def _build_watermark_png_bytes() -> bytes | None:
        """Return a soft transparent RGBA PNG watermark from watermark.png/.jpg or a clean text fallback."""
        try:
            import io
            from PIL import Image, ImageDraw, ImageEnhance, ImageFont
        except ImportError:
            return None

        base_dir = os.path.dirname(os.path.abspath(__file__))
        for fname in ("watermark.png", "watermark.jpg", "watermark.jpeg", "logo.png", "logo.jpg"):
            fpath = os.path.join(base_dir, fname)
            if os.path.exists(fpath):
                try:
                    img = Image.open(fpath).convert("RGBA")
                    img.thumbnail((1020, 1020))
                    img = ImageEnhance.Brightness(img).enhance(1.3)
                    alpha = img.split()[3].point(lambda p: int(p * 0.16))
                    img.putalpha(alpha)
                    buf = io.BytesIO()
                    img.save(buf, format="PNG")
                    return buf.getvalue()
                except Exception:
                    pass

        # Fallback: clean transparent text watermark (works on both Dark & Light mode)
        canvas = Image.new("RGBA", (420, 420), (0, 0, 0, 0))
        draw = ImageDraw.Draw(canvas)
        font = ImageFont.load_default()
        draw.ellipse((30, 30, 390, 390), outline=(56, 189, 248, 120), width=5)
        draw.text((120, 185), "MR PRIME NUMBER BOT", fill=(56, 189, 248, 150), font=font)
        draw.text((155, 215), "OFFICIAL REPORT", fill=(100, 116, 139, 150), font=font)
        buf = io.BytesIO()
        canvas.save(buf, format="PNG")
        return buf.getvalue()

    def _attach_xlsx_watermark(self, xlsx_path: str) -> None:
        """Embed a true Excel sheet background watermark behind cells in sheet1.xml."""
        import zipfile
        import xml.etree.ElementTree as ET

        png_bytes = self._build_watermark_png_bytes()
        if not png_bytes:
            return

        tmp_zip = xlsx_path + ".wm.tmp"
        try:
            with zipfile.ZipFile(xlsx_path, "r") as zin, zipfile.ZipFile(tmp_zip, "w", zipfile.ZIP_DEFLATED) as zout:
                names = set(zin.namelist())
                for item in zin.infolist():
                    data = zin.read(item.filename)
                    if item.filename == "[Content_Types].xml":
                        txt = data.decode("utf-8")
                        if 'Extension="png"' not in txt:
                            txt = txt.replace(
                                "</Types>",
                                '<Default Extension="png" ContentType="image/png"/></Types>',
                            )
                        data = txt.encode("utf-8")
                    elif item.filename == "xl/worksheets/sheet1.xml":
                        txt = data.decode("utf-8")
                        if 'xmlns:r=' not in txt:
                            txt = txt.replace(
                                "<worksheet ",
                                '<worksheet xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships" ',
                                1,
                            )
                        if "<picture " not in txt:
                            txt = txt.replace("</worksheet>", '<picture r:id="rIdBg1"/></worksheet>')
                        data = txt.encode("utf-8")
                    elif item.filename == "xl/worksheets/_rels/sheet1.xml.rels":
                        txt = data.decode("utf-8")
                        if "rIdBg1" not in txt:
                            txt = txt.replace(
                                "</Relationships>",
                                '<Relationship Id="rIdBg1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/image" Target="../media/bg_watermark.png"/></Relationships>',
                            )
                        data = txt.encode("utf-8")
                    zout.writestr(item, data)

                if "xl/worksheets/_rels/sheet1.xml.rels" not in names:
                    rels_xml = (
                        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                        '<Relationship Id="rIdBg1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/image" Target="../media/bg_watermark.png"/>'
                        "</Relationships>"
                    )
                    zout.writestr("xl/worksheets/_rels/sheet1.xml.rels", rels_xml.encode("utf-8"))

                zout.writestr("xl/media/bg_watermark.png", png_bytes)

            os.replace(tmp_zip, xlsx_path)
        except Exception as exc:
            logger.warning("Failed to attach xlsx watermark: %s", exc)
            if os.path.exists(tmp_zip):
                try:
                    os.remove(tmp_zip)
                except OSError:
                    pass

    async def _send_latest_sms(self, chat_id: int, user_id: int, is_admin: bool) -> None:
        current = self.db.get_user_number(user_id)
        if not current:
            await self.send_message(
                chat_id,
                "ℹ️ You don't have a number yet. Tap <b>Get Number</b> first.",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        msgs = self.db.get_messages_for_number(current["number"], limit=5)
        if not msgs:
            await self.send_message(
                chat_id,
                f"📭 No SMS received yet for <code>{html.escape(current['number'])}</code>.",
                reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin),
            )
            return

        lines = [f"📩 <b>Latest SMS for</b> <code>{html.escape(current['number'])}</code>:"]
        for m in msgs:
            otp_part = f" | OTP: <code>{html.escape(m['otp'])}</code>" if m.get("otp") else ""
            lines.append(
                f"\n• <b>{html.escape(m.get('source') or 'Unknown')}</b>{otp_part}\n"
                f"<pre>{html.escape(m.get('message') or '')}</pre>"
            )
        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._user_menu_keyboard(user_id, is_admin=is_admin))

    async def _handle_mk_whoami(self, chat_id: int) -> None:
        if not self.mk.is_configured:
            await self.send_message(
                chat_id,
                "⚠️ Set <code>MK_API_KEY</code> in <code>.env</code> first.",
                reply_markup=self._admin_kb(),
            )
            return
        try:
            who = await self.mk.whoami()
            lines = [
                "╔══════════════════════╗",
                "  🔑 <b>PRIME NETWORK WHOAMI</b>",
                "╚══════════════════════╝",
                "",
            ]
            for k, v in who.items():
                lines.append(f"• <b>{html.escape(str(k))}:</b> <code>{html.escape(str(v))}</code>")
            await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())
        except MKNetworkError as exc:
            await self.send_message(
                chat_id,
                f"❌ MK Whoami error ({exc.status_code}): <code>{html.escape(exc.message)}</code>",
                reply_markup=self._admin_kb(),
            )

    async def _handle_top_users(self, chat_id: int) -> None:
        top = self.db.get_top_users(limit=10)
        header = (
            "╔══════════════════════╗\n"
            "  🏆 <b>TOP 10 USERS</b>\n"
            "╚══════════════════════╝"
        )
        if not top:
            await self.send_message(chat_id, f"{header}\n\nNo users yet.", reply_markup=self._admin_kb())
            return
        lines = [header, ""]
        for idx, u in enumerate(top, start=1):
            uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
            name = html.escape(u.get("full_name") or "User")
            lines.append(
                f"{idx}. <b>{name}</b> ({uname}) [<code>{u['user_id']}</code>]\n"
                f"   📩 <b>{u['codes_received']}</b> codes | 📞 {u['numbers_taken']} numbers"
            )
        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())

    async def _handle_active_orders(self, chat_id: int) -> None:
        reqs = self.db.get_active_mk_requests()
        header = (
            "╔══════════════════════╗\n"
            "  ⏳ <b>ACTIVE ORDERS</b>\n"
            "╚══════════════════════╝"
        )
        if not reqs:
            await self.send_message(
                chat_id,
                f"{header}\n\nNo active 15-minute numbers right now.",
                reply_markup=self._admin_kb(),
            )
            return
        now = int(time.time())
        lines = [header, f"\n📊 <b>Total Active Polling:</b> {len(reqs)}\n"]
        for idx, r in enumerate(reqs[:25], start=1):
            rem = max(0, 900 - (now - int(r.get("created_at") or now)))
            mm, ss = divmod(rem, 60)
            lines.append(
                f"{idx}. <code>+{html.escape(r['number'])}</code> | "
                f"{html.escape(r['service_name'])} ({html.escape(r['country'])})\n"
                f"   👤 <code>{r['user_id']}</code> | {html.escape(r['status'])} | ⏱ <code>{mm:02d}:{ss:02d}</code>"
            )
        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())

    @staticmethod
    def _lookup_sms_lines(sms_list: list[dict[str, Any]], start: int = 1) -> list[str]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        lines: list[str] = []
        for i, m in enumerate(sms_list, start=start):
            when = datetime.datetime.fromtimestamp(
                int(m.get("created_at") or 0), tz=bdt
            ).strftime("%d %b %I:%M %p")
            svc = html.escape(str(m.get("source") or "Unknown"))
            code = html.escape(str(m.get("otp") or "-"))
            earned = float(m.get("user_earned_bdt") or 0)
            lines.append(
                f"{i}. <b>{svc}</b> | <code>+{html.escape(str(m.get('number') or ''))}</code>\n"
                f"    Code: <code>{code}</code> | +{earned:g} ৳ | {when}"
            )
        return lines

    _USER_TABS = (
        ("profile", "👤 Profile"), ("sms", "📩 SMS"), ("hisab", "📊 Hisab"),
        ("withdraw", "💸 Withdraw"), ("number", "📱 Number"), ("action", "⚙️ Action"),
    )

    def _user_tab_markup(self, uid: int, tab: str, extra: list | None = None) -> dict[str, Any]:
        rows: list[list[dict[str, Any]]] = []
        for i in (0, 3):
            rows.append([{
                "text": label,
                "callback_data": f"utab:{key}:{uid}",
                "style": "success" if key == tab else "primary",
            } for key, label in self._USER_TABS[i:i + 3]])
        if extra:
            rows.extend(extra)
        return {"inline_keyboard": rows}

    @staticmethod
    def _fmt_bdt_ts(ts: Any) -> str:
        try:
            ts_i = int(ts or 0)
        except (TypeError, ValueError):
            ts_i = 0
        if not ts_i:
            return "-"
        return datetime.datetime.fromtimestamp(ts_i, tz=BDT_TZ).strftime("%d %b %Y %I:%M %p")

    def _render_user_tab(self, uid: int, tab: str, offset: int = 0):
        info = self.db.lookup_user_details(str(uid))
        if not info:
            return None
        u = info["user"]
        name = html.escape(u.get("full_name") or "User")
        bal = round(float(u.get("balance_bdt") or 0.0), 2)
        header = f"👤 <b>{name}</b> · 💰 <b>{bal:.2f} tk</b>"
        if tab not in dict(self._USER_TABS):
            tab = "profile"
        extra: list[list[dict[str, Any]]] = []
        lines = [header, ""]
        if tab == "profile":
            uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
            status = "🚫 BANNED" if u.get("is_banned") else "✅ ACTIVE"
            mult_pct = round(float(u.get("rate_multiplier") or 1.0) * 100.0, 1)
            lines += [
                "👤 <b>Profile</b>",
                f"🪪 <b>Name:</b> {name}",
                f"🔗 <b>Username:</b> {uname}",
                f"🆔 <b>User ID:</b> <code>{uid}</code>",
                f"📌 <b>Status:</b> {status}",
                f"💰 <b>Balance:</b> <code>{bal:.2f} ৳</code>",
                f"📅 <b>Join:</b> {self._fmt_bdt_ts(u.get('first_seen'))}",
                f"🕒 <b>Last Active:</b> {self._fmt_bdt_ts(u.get('last_seen'))}",
                f"🔐 <b>Withdraw PIN:</b> {'Set ✅' if self.db.has_withdraw_pin(uid) else 'Not set'}",
                f"🔢 <b>Number Limit:</b> <code>{u.get('number_limit') or 1}</code> | <b>Rate:</b> <code>{mult_pct:g}%</code>",
                f"📞 <b>Total Numbers:</b> <code>{info['total_requests']}</code> | 📩 <b>Total Codes:</b> <code>{info['total_codes']}</code>",
            ]
        elif tab == "sms":
            details = self.db.get_user_code_details(uid, limit=10, offset=offset)
            sms_list, total = details["sms"], details["total"]
            if sms_list:
                lines.append(f"📩 <b>SMS {offset + 1}–{offset + len(sms_list)}</b> (mot {total}):")
                lines.extend(self._lookup_sms_lines(sms_list, start=offset + 1))
                lines.append("\nFull SMS dekhte niche button chap dao 👇")
                row: list[dict[str, Any]] = []
                for i, m in enumerate(sms_list, start=offset + 1):
                    row.append({"text": f"📩 {i} Full SMS",
                                "callback_data": f"lookup_sms:{m['id']}:{uid}:{offset}",
                                "style": "primary"})
                    if len(row) == 2:
                        extra.append(row); row = []
                if row:
                    extra.append(row)
                nav = []
                if offset > 0:
                    nav.append({"text": "⬅️ Ager 10", "callback_data": f"utab:sms:{uid}:{max(0, offset - 10)}", "style": "primary"})
                if offset + len(sms_list) < total:
                    nav.append({"text": "⬇️ Aro 10 SMS", "callback_data": f"lookup_more:{uid}:{offset + len(sms_list)}", "style": "success"})
                if nav:
                    extra.append(nav)
            else:
                lines.append("📩 Ei user ekhono kono code ane nai." if offset == 0 else "📩 Aro SMS nai.")
        elif tab == "hisab":
            earn = self.db.get_user_earnings_breakdown(uid)
            lines += [
                "📊 <b>Hisab</b>",
                f"📅 <b>Ajke:</b> <code>{earn['today_otps']} OTP</code> · <code>{earn['today_tk']:.2f} ৳</code>",
                f"🗓 <b>Saptaha (7d):</b> <code>{earn['weekly_tk']:.2f} ৳</code>",
                f"📆 <b>Mash:</b> <code>{earn['monthly_tk']:.2f} ৳</code>",
                f"🏆 <b>Lifetime:</b> <code>{earn['lifetime_tk']:.2f} ৳</code>",
                f"💸 <b>Total Withdrawn:</b> <code>{earn['withdrawn_tk']:.2f} ৳</code>",
                f"💰 <b>Balance:</b> <code>{bal:.2f} ৳</code>",
            ]
            details = self.db.get_user_code_details(uid, limit=1, offset=0)
            if details["services"]:
                lines.append("\n🧩 <b>Service-wise Codes:</b>")
                for sv in details["services"]:
                    lines.append(f"• <b>{html.escape(str(sv['service']))}</b>: {sv['codes']} code ({float(sv['earned'] or 0):.2f} ৳)")
        elif tab == "withdraw":
            reqs = self.db.list_user_withdraw_requests(uid, limit=10)
            lines.append("💸 <b>Withdraw History</b>")
            if not reqs:
                lines.append("\nKono withdraw request nai.")
            icons = {"pending": "⏳", "approved": "✅", "rejected": "❌"}
            for r in reqs:
                lines.append(
                    f"{icons.get(str(r.get('status')), '•')} <b>#{r['id']}</b> · {html.escape(str(r.get('method') or ''))} · "
                    f"<code>{float(r.get('amount_bdt') or 0):g} ৳</code> · <code>{html.escape(str(r.get('account') or ''))}</code>\n"
                    f"    {str(r.get('status') or '').title()} · {self._fmt_bdt_ts(r.get('created_at'))}"
                )
                if str(r.get("status")) == "pending" and len(extra) < 5:
                    extra.append([
                        {"text": f"✅ Approve #{r['id']}", "callback_data": f"utab:wd:approve:{r['id']}:{uid}", "style": "success"},
                        {"text": f"❌ Reject #{r['id']}", "callback_data": f"utab:wd:reject:{r['id']}:{uid}", "style": "danger"},
                    ])
        elif tab == "number":
            lines.append("📱 <b>Number</b>")
            active = list(info["active_requests"])
            seen = {str(a.get("number")) for a in active}
            for a in self.db.get_user_assigned_numbers(uid):
                if str(a.get("number")) not in seen:
                    active.append({"number": a.get("number"), "service_name": a.get("range_name") or "Assigned"})
                    seen.add(str(a.get("number")))
            if active:
                lines.append(f"\n⏳ <b>Active Now ({len(active)}):</b>")
                for a in active[:15]:
                    lines.append(f"• <code>+{html.escape(str(a.get('number') or ''))}</code> ({html.escape(str(a.get('service_name') or ''))})")
            else:
                lines.append("\nEkhon kono active number nai.")
            details = self.db.get_user_code_details(uid, limit=1, offset=0)
            if details["numbers"]:
                lines.append("\n📱 <b>Number-wise Codes (1 number e koyta):</b>")
                for nm in details["numbers"]:
                    lines.append(
                        f"• <code>+{html.escape(str(nm['number']))}</code> — "
                        f"<b>{nm['codes']} code</b> ({html.escape(str(nm.get('services') or ''))})"
                    )
        else:  # action
            banned = bool(u.get("is_banned"))
            lines += [
                "⚙️ <b>Action</b>",
                f"💰 <b>Balance:</b> <code>{bal:.2f} ৳</code>",
                f"📌 <b>Status:</b> {'🚫 BANNED' if banned else '✅ ACTIVE'}",
                f"🔐 <b>Withdraw PIN:</b> {'Set ✅' if self.db.has_withdraw_pin(uid) else 'Not set'}",
                "\nNiche button chap dao 👇",
            ]
            extra = [
                [{"text": "💰 Balance", "callback_data": f"utab:act:balance:{uid}", "style": "success"},
                 {"text": "✉️ Message", "callback_data": f"utab:act:message:{uid}", "style": "primary"}],
                [{"text": "✅ Unban" if banned else "🚫 Ban", "callback_data": f"utab:act:ban:{uid}",
                  "style": "success" if banned else "danger"},
                 {"text": "🔐 PIN Reset", "callback_data": f"utab:act:pin:{uid}", "style": "danger"}],
            ]
        return "\n".join(lines), self._user_tab_markup(uid, tab, extra)

    async def _send_user_tab(self, chat_id: int, uid: int, tab: str,
                             message_id: int | None = None, offset: int = 0) -> None:
        rendered = self._render_user_tab(uid, tab, offset=offset)
        if not rendered:
            await self.send_message(chat_id, f"⚠️ User <code>{uid}</code> not found.", reply_markup=self._admin_kb())
            return
        text_out, markup = rendered
        if message_id:
            await self.edit_message_text(chat_id, int(message_id), text_out, reply_markup=markup)
        else:
            await self.send_message(chat_id, text_out, reply_markup=markup)

    async def _resolve_withdraw_from_tab(self, chat_id: int, message_id: int | None,
                                         action: str, wd_id: int, uid: int) -> None:
        req = self.db.get_withdraw_request(wd_id)
        if not req or int(req.get("user_id") or 0) != uid or req.get("status") != "pending":
            await self._send_user_tab(chat_id, uid, "withdraw", message_id=message_id)
            return
        amt = float(req["amount_bdt"]); method = str(req["method"])
        amt_str = f"{amt:.2f}" if round(amt, 2) != round(amt, 1) else f"{amt:.1f}"
        if action == "approve":
            if round(self.db.get_user_balance(uid), 2) < amt:
                await self.send_message(chat_id, f"⚠️ User balance {amt_str} ৳ er kom, approve hobe na.")
                await self._send_user_tab(chat_id, uid, "withdraw", message_id=message_id)
                return
            if not self.db.resolve_withdraw_request(wd_id, "approved"):
                await self._send_user_tab(chat_id, uid, "withdraw", message_id=message_id)
                return
            new_bal = self.db.adjust_user_balance(uid, "add", -amt)
            rem = round(new_bal or 0.0, 2)
            rem_str = f"{rem:.2f}" if round(rem, 2) != round(rem, 1) else f"{rem:.1f}"
            await self.send_message(uid, (
                self._text_header("withdraw_approved", method=method, amount=amt_str) + "\n"
                f"💳 <b>Method:</b> {html.escape(method)}\n"
                f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                f"💰 <b>Remaining Balance:</b> <code>{rem_str} ৳</code>"
            ))
        elif action == "reject":
            if not self.db.resolve_withdraw_request(wd_id, "rejected"):
                await self._send_user_tab(chat_id, uid, "withdraw", message_id=message_id)
                return
            await self.send_message(uid, (
                self._text_header("withdraw_rejected", method=method, amount=amt_str) + "\n"
                f"💳 <b>Method:</b> {html.escape(method)}\n"
                f"💵 <b>Amount:</b> <code>{amt_str} ৳</code>\n"
                "💬 Please contact <b>Support</b> if you have questions."
            ))
        await self._send_user_tab(chat_id, uid, "withdraw", message_id=message_id)

    async def _process_user_lookup(self, chat_id: int, query: str) -> None:
        info = self.db.lookup_user_details(query)
        if not info:
            await self.send_message(
                chat_id,
                f"⚠️ User <code>{html.escape(query)}</code> not found.",
                reply_markup=self._admin_kb(),
            )
            return
        await self._send_user_tab(chat_id, int(info["user"]["user_id"]), "profile")


    # ---- Mini App (Prime 2026-12-22): same service, chat unchanged ----
    async def _mini_capture_run(self, user_id, coro_factory):
        # Chat state alada rakho: Mini App assign jeno chat er pending
        # flow/count/service bodle na dey, ar chat message capture e na dhoke.
        saved = (self._user_state.get(user_id), self._user_service.get(user_id),
                 self._user_number_count.get(user_id))
        self._miniapp_capture[user_id] = []
        token = self._mini_capture_ctx.set(user_id)
        try:
            await coro_factory()
        finally:
            self._mini_capture_ctx.reset(token)
            msgs = self._miniapp_capture.pop(user_id, [])
            for store, val in zip((self._user_state, self._user_service,
                                   self._user_number_count), saved):
                if val is None:
                    store.pop(user_id, None)
                else:
                    store[user_id] = val
        numbers, message = [], ""
        for m in msgs:
            markup = m.get("markup") or {}
            for row in markup.get("inline_keyboard", []) if isinstance(markup, dict) else []:
                for btn in row:
                    ct = str((btn.get("copy_text") or {}).get("text") or "")
                    digits = re.sub(r"\D", "", ct)
                    if len(digits) >= 7 and digits not in numbers:
                        numbers.append(digits)
            plain = re.sub(r"<[^>]+>", "", m.get("text") or "").strip()
            if plain and "Your Number" not in plain and "Number Ready" not in plain:
                message = plain
        return {"numbers": numbers, "message": message,
                "timer_minutes": _NUMBER_TIMER_MINUTES}

    async def mini_assign(self, user_id, service, country_label, count=1):
        if not self._service_visible(service):
            return {"numbers": [], "message": "Service is OFF", "timer_minutes": _NUMBER_TIMER_MINUTES}
        self._user_service[user_id] = service
        self._user_number_count[user_id] = max(1, min(15, int(count or 1)))
        out = await self._mini_capture_run(user_id, lambda: self._handle_country_choice(
            user_id, user_id, service, country_label, self._is_admin(user_id)))
        out["service"] = service
        return out

    async def mini_custom(self, user_id, raw_range, count=1):
        raw = str(raw_range or "").strip().upper()
        if not re.fullmatch(r"[0-9]{2,15}X{0,6}", raw):
            return {"numbers": [], "message": "Invalid range. Example: 2347XXX",
                    "timer_minutes": _NUMBER_TIMER_MINUTES}
        candidates = self._find_custom_range_candidates(raw, allow_all=self._is_admin(user_id))
        if not candidates:
            return {"numbers": [], "message": "No number available for this range",
                    "timer_minutes": _NUMBER_TIMER_MINUTES}
        out = await self._mini_capture_run(user_id, lambda: self._assign_and_reply(
            user_id, user_id, range_name=candidates[0], service_name="All Platforms",
            changed=True, requested_count=max(1, min(15, int(count or 1))),
            fallback_ranges=candidates[1:]))
        out["service"] = "Custom Number"
        return out

    async def mini_change(self, user_id):
        now = time.monotonic()
        rem = 3.0 - (now - self._change_last.get(user_id, 0.0))
        if rem > 0 and not self._is_admin(user_id):
            return {"numbers": [], "message": f"Wait {int(rem)+1}s before Change Number",
                    "timer_minutes": _NUMBER_TIMER_MINUTES}
        self._change_last[user_id] = now
        rng = self._last_range.get(user_id)
        svc = self._user_service.get(user_id)
        if not rng:
            mk_req = self.db.get_latest_mk_request_for_user(user_id)
            current = None if mk_req else self.db.get_user_number(user_id)
            rng = self._locked_range_code(mk_req) if mk_req else (f"IV:{current['range_name']}" if current else None)
            svc = svc or (mk_req.get("service_name") if mk_req else None)
        if not rng:
            return {"numbers": [], "message": "No active number to change",
                    "timer_minutes": _NUMBER_TIMER_MINUTES}
        out = await self._mini_capture_run(user_id, lambda: self._assign_and_reply(
            user_id, user_id, range_name=rng, service_name=svc, changed=True))
        out["service"] = svc or ""
        return out

    async def mini_withdraw(self, user_id, full_name, username, method, amount, account, pin=""):
        if not self._withdraw_on() and not self._is_admin(user_id):
            raise ValueError("Withdraw is currently OFF. Please try again later.")
        if method not in self._get_enabled_withdraw_methods():
            raise ValueError("This withdraw method is OFF")
        amt = round(float(amount), 2)
        account = str(account or "").strip()
        if len(account) < 5 or len(account) > 64:
            raise ValueError("Enter a valid account number / ID")
        min_wd = self._get_min_withdraw()
        bal = round(self.db.get_user_balance(user_id), 2)
        if amt < min_wd:
            raise ValueError(f"Minimum withdraw is {min_wd:g} TK")
        if amt > bal:
            raise ValueError(f"Insufficient balance. Your balance is {bal:.2f} TK")
        if self.db.has_withdraw_pin(user_id):
            ok, reason = self.db.check_withdraw_pin(user_id, str(pin or "").strip())
            if not ok:
                raise ValueError("Wrong PIN" if not reason.startswith("locked:")
                                 else f"Withdraw locked for {reason.split(':',1)[1]} min")
        if not self.admin_ids:
            raise ValueError("Withdraw is currently unavailable")
        wd_id = self.db.create_withdraw_request(user_id, full_name, username, method, amt, account)
        uname = f"@{html.escape(username)}" if username else "no username"
        admin_kb = {"inline_keyboard": [[
            {"text": "✅ Approve", "callback_data": f"wd_approve:{wd_id}", "style": "success"},
            {"text": "❌ Reject", "callback_data": f"wd_reject:{wd_id}", "style": "danger"}]]}
        await self._notify_admins(
            f"💸 <b>NEW WITHDRAWAL REQUEST #{wd_id}</b> (Mini App)\n\n"
            f"👤 <b>Name:</b> {html.escape(full_name)} ({uname})\n"
            f"🆔 <b>User ID:</b> <code>{user_id}</code>\n"
            f"💳 <b>Method:</b> {html.escape(method)}\n"
            f"💵 <b>Amount:</b> <code>{amt:.2f} ৳</code>\n"
            f"📱 <b>Account:</b> <code>{html.escape(account)}</code>\n"
            f"💰 <b>Current Balance:</b> <code>{bal:.2f} ৳</code>",
            reply_markup=admin_kb)
        self.db.log_action(user_id, full_name, username, f"mini_withdraw #{wd_id} {method} {amt}")
        return {"id": wd_id, "status": "pending"}

    async def mini_resolve_withdraw(self, admin_id, wd_id, action):
        req = self.db.get_withdraw_request(int(wd_id))
        if not req or req.get("status") != "pending":
            raise ValueError("Request not pending")
        uid = int(req["user_id"]); amt = float(req["amount_bdt"]); method = str(req["method"])
        if action == "approve":
            if round(self.db.get_user_balance(uid), 2) < amt:
                raise ValueError("User balance is less than amount")
            if not self.db.resolve_withdraw_request(int(wd_id), "approved"):
                raise ValueError("Already resolved")
            new_bal = self.db.adjust_user_balance(uid, "add", -amt)
            await self.send_message(uid, self._text_header("withdraw_approved", method=method, amount=f"{amt:.2f}") + "\n"
                f"💳 <b>Method:</b> {html.escape(method)}\n💵 <b>Amount:</b> <code>{amt:.2f} ৳</code>\n"
                f"💰 <b>Remaining Balance:</b> <code>{round(new_bal or 0,2):.2f} ৳</code>")
        elif action == "reject":
            if not self.db.resolve_withdraw_request(int(wd_id), "rejected"):
                raise ValueError("Already resolved")
            await self.send_message(uid, self._text_header("withdraw_rejected", method=method, amount=f"{amt:.2f}") + "\n"
                f"💳 <b>Method:</b> {html.escape(method)}\n💵 <b>Amount:</b> <code>{amt:.2f} ৳</code>\n"
                "💬 Please contact <b>Support</b> if you have questions.")
        else:
            raise ValueError("Invalid action")
        self.db.log_action(admin_id, "Admin", None, f"mini_withdraw_resolve #{wd_id} {action}")
        return {"ok": True}

    async def send_full_report(
        self,
        reason: str = "Manual Report",
        target_chat_ids: list[int] | None = None,
        error_detail: str = "",
    ) -> None:
        """Send a formatted summary + detailed .txt report to admins."""
        recipients = target_chat_ids if target_chat_ids is not None else list(self.admin_ids)
        if not recipients or not self.token:
            return

        report = self.db.get_full_report_data()
        stats = report["stats"]
        users = report["users"]
        recent_sms = report["recent_sms"]
        now_bdt = datetime.datetime.now(BDT_TZ)
        ts_str = now_bdt.strftime("%Y-%m-%d %H:%M:%S BDT")

        summary_lines = [
            "╔══════════════════════╗",
            "  📊 <b>BOT FULL REPORT</b>",
            "╚══════════════════════╝",
            "",
            f"📌 <b>Reason:</b> {html.escape(reason)}",
            f"🕒 <b>Time:</b> <code>{ts_str}</code>",
            f"👥 <b>Total Users:</b> <b>{stats['total_users']}</b>",
            f"📞 <b>Total Numbers Taken:</b> <b>{stats['total_requests']}</b>",
            f"📩 <b>Total OTP Codes:</b> <b>{stats['total_messages']}</b>",
            f"💰 <b>Total Earnings:</b> <b>৳{stats['earned_bdt']:.2f}</b> (<code>${stats['earned_usd']:.5f}</code>)",
        ]
        if error_detail:
            summary_lines.append(f"⚠️ <b>Error:</b> <code>{html.escape(error_detail[:300])}</code>")

        if users:
            summary_lines.append("\n👤 <b>User Breakdown (Top 15):</b>")
            for idx, u in enumerate(users[:15], start=1):
                uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
                name = html.escape(u.get("full_name") or "User")
                summary_lines.append(
                    f"{idx}. <b>{name}</b> ({uname}) [<code>{u['user_id']}</code>] — "
                    f"<b>{u['numbers_taken']}</b> nums | <b>{u['codes_received']}</b> codes"
                )

        summary_text = "\n".join(summary_lines)

        # Build detailed .txt file
        txt_lines = [
            "============================================================",
            "MK NETWORK TELEGRAM BOT - FULL DETAILED REPORT",
            "============================================================",
            f"Reason            : {reason}",
            f"Generated At      : {ts_str}",
            f"Total Users       : {stats['total_users']}",
            f"Total Numbers     : {stats['total_requests']}",
            f"Total OTP Codes   : {stats['total_messages']}",
        ]
        if error_detail:
            txt_lines.append(f"Error Details     : {error_detail}")

        txt_lines.extend([
            "",
            "------------------------------------------------------------",
            "ALL USERS BREAKDOWN",
            "------------------------------------------------------------",
        ])
        if not users:
            txt_lines.append("No users recorded.")
        else:
            for idx, u in enumerate(users, start=1):
                uname = f"@{u['username']}" if u.get("username") else "-"
                status = "BANNED" if u.get("is_banned") else "ACTIVE"
                joined = datetime.datetime.fromtimestamp(int(u["first_seen"]), tz=BDT_TZ).strftime("%Y-%m-%d %H:%M")
                txt_lines.append(
                    f"{idx}. {u.get('full_name') or 'User'} ({uname}) | ID: {u['user_id']} | "
                    f"Numbers: {u['numbers_taken']} | Codes: {u['codes_received']} | "
                    f"Limit: {u.get('number_limit') or 1} | {status} | Joined: {joined} BDT"
                )

        txt_lines.extend([
            "",
            "------------------------------------------------------------",
            "RECENT 50 OTP / SMS RECORDS",
            "------------------------------------------------------------",
        ])
        if not recent_sms:
            txt_lines.append("No SMS recorded.")
        else:
            for idx, m in enumerate(recent_sms, start=1):
                # Provider received_at strings are UTC; show BDT like the rest.
                t_val = datetime.datetime.fromtimestamp(
                    int(m["created_at"]), tz=BDT_TZ
                ).strftime("%Y-%m-%d %H:%M:%S BDT")
                txt_lines.append(
                    f"{idx}. [{t_val}] {m.get('source') or 'Service'} | +{m['number']} | "
                    f"{m.get('range_name') or '-'} | OTP: {m.get('otp') or '-'}"
                )

        tmp_path = os.path.join(
            tempfile.gettempdir(),
            f"bot_report_{now_bdt.strftime('%Y%m%d_%H%M%S')}.txt",
        )
        try:
            with open(tmp_path, "w", encoding="utf-8") as fh:
                fh.write("\n".join(txt_lines))

            markup = self._admin_kb() if target_chat_ids is not None else None
            for rid in recipients:
                await self.send_message(rid, summary_text, reply_markup=markup)
                await self.send_document(rid, tmp_path, caption=f"📄 Full Report ({reason})")
        finally:
            try:
                if os.path.exists(tmp_path):
                    os.unlink(tmp_path)
            except OSError:
                pass

    def _render_logs_text(self) -> str:
        logs = self.db.get_recent_logs(limit=20)
        header = (
            "╔══════════════════════╗\n"
            "  📜 <b>BOT ACTIVITY LOGS</b>\n"
            "╚══════════════════════╝"
        )
        if not logs:
            return f"{header}\n\nNo activity recorded yet."
        lines = [header, ""]
        for row in logs:
            uname = f"@{html.escape(row['username'])}" if row.get("username") else "-"
            name = html.escape(row.get("full_name") or "User")
            ts = datetime.datetime.fromtimestamp(int(row["created_at"]), tz=BDT_TZ).strftime("%H:%M:%S")
            lines.append(
                f"• <code>{ts}</code> | <b>{name}</b> ({uname}) [<code>{row['user_id']}</code>] → "
                f"<code>{html.escape(row['action'])}</code>"
            )
        lines.append("\n──────────────────────")
        lines.append("<i>⚡ Auto-updates every 3s</i>")
        return "\n".join(lines)

    async def _logs_updater(self, chat_id: int, user_id: int, message_id: int, initial_text: str) -> None:
        last_text = initial_text
        while self._user_state.get(user_id) == "viewing_logs":
            await asyncio.sleep(3)
            if self._user_state.get(user_id) != "viewing_logs":
                break
            new_text = self._render_logs_text()
            if new_text == last_text:
                continue
            res = await self.edit_message_text(chat_id, message_id, new_text)
            if res and res.get("ok"):
                last_text = new_text
            elif res and res.get("error_code") == 429:
                retry_after = int((res.get("parameters") or {}).get("retry_after", 3))
                await asyncio.sleep(retry_after)
            elif res and res.get("error_code") == 400 and "not modified" not in str(res.get("description", "")).lower():
                break

    async def _send_logs(self, chat_id: int, user_id: int) -> None:
        self._stop_traffic_task(user_id)
        self._user_state[user_id] = "viewing_logs"
        text = self._render_logs_text()
        res = await self.send_message(
            chat_id,
            text,
            reply_markup=self._admin_kb(),
        )
        msg_id = (res or {}).get("result", {}).get("message_id")
        if msg_id:
            self._traffic_tasks[user_id] = asyncio.create_task(
                self._logs_updater(chat_id, user_id, int(msg_id), text)
            )

    async def _handle_users_list(self, chat_id: int) -> None:
        users = self.db.list_users(limit=25)
        if not users:
            await self.send_message(
                chat_id,
                "👥 No users have started the bot yet.",
                reply_markup=self._admin_kb(),
            )
            return

        lines = ["👥 <b>Recent Users (Latest 25)</b>\n"]
        for u in users:
            uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
            started = datetime.datetime.fromtimestamp(u["first_seen"], tz=BDT_TZ).strftime("%m-%d %H:%M")
            ban_tag = " 🚫" if u.get("is_banned") else ""
            lim = u.get("number_limit") or 1
            lines.append(
                f"• <b>{html.escape(u.get('full_name') or 'User')}</b> ({uname}){ban_tag}\n"
                f"  ID: <code>{u['user_id']}</code> | Limit: <b>{lim}</b> | Joined: <code>{started} BDT</code>"
            )
        await self.send_message(
            chat_id,
            "\n".join(lines),
            reply_markup=self._admin_kb(),
        )

    async def _handle_daily_otps(self, chat_id: int) -> None:
        rows = self.db.get_daily_user_otp_stats(limit=25)
        if not rows:
            await self.send_message(
                chat_id,
                "📊 No user OTP data recorded yet.",
                reply_markup=self._admin_kb(),
            )
            return

        total_today = sum(r["today_otps"] for r in rows)
        total_yest = sum(r["yesterday_otps"] for r in rows)
        lines = [
            "📊 <b>Daily User OTP Report (BDT)</b>",
            f"• Today Total: <b>{total_today}</b> | Yesterday Total: <b>{total_yest}</b>\n",
        ]
        for idx, r in enumerate(rows, start=1):
            uname = f"@{html.escape(r['username'])}" if r.get("username") else "-"
            bal = float(r.get("balance_bdt") or 0.0)
            bal_str = f"{bal:g}" if round(bal, 2) == round(bal, 1) else f"{bal:.2f}"
            lines.append(
                f"{idx}. <b>{html.escape(r.get('full_name') or 'User')}</b> ({uname}) "
                f"[<code>{r['user_id']}</code>]\n"
                f"   Today: <b>{r['today_otps']}</b> | Yest: <b>{r['yesterday_otps']}</b> | "
                f"All: <b>{r['total_otps']}</b> | Bal: <b>{bal_str} tk</b>"
            )
        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())

    async def send_midnight_daily_report(self, date_label: str, day_start: int, day_end: int) -> None:
        if not self.admin_ids:
            return
        rep = self.db.get_daily_summary_report(day_start, day_end)
        lines = [
            "╔══════════════════════╗",
            f"  📊 <b>DAILY REPORT ({html.escape(date_label)})</b>",
            "╚══════════════════════╝",
            "",
            f"📱 <b>Total OTPs:</b> <code>{rep['total_otps']}</code>",
            f"💵 <b>MK Total:</b> <code>{rep['mk_total_bdt']:.2f} ৳</code>",
            f"👤 <b>User Paid:</b> <code>{rep['user_total_bdt']:.2f} ৳</code>",
            f"💰 <b>Net Benefit:</b> <code>{rep['profit_bdt']:.2f} ৳</code>",
        ]
        users = rep.get("users") or []
        if users:
            lines.append("\n👥 <b>Per-User Breakdown:</b>")
            for idx, u in enumerate(users, start=1):
                uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
                earned = float(u.get("earned_bdt") or 0.0)
                bal = float(u.get("balance_bdt") or 0.0)
                lines.append(
                    f"{idx}. <b>{html.escape(u.get('full_name') or 'User')}</b> ({uname}) "
                    f"[<code>{u['user_id']}</code>]\n"
                    f"   OTPs: <b>{u['otps']}</b> | Earned: <b>{earned:.2f} ৳</b> | Bal: <b>{bal:.2f} ৳</b>"
                )
        else:
            lines.append("\n<i>No user OTPs recorded on this day.</i>")

        text = "\n".join(lines)
        if len(text) > 3950:
            text = text[:3900] + "\n\n<i>... (truncated)</i>"
        await self._notify_admins(text)

    async def _handle_today_profit(self, chat_id: int) -> None:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        day_start = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        day_end = int(time.time()) + 1
        rep = self.db.get_daily_summary_report(day_start, day_end)
        lines = [
            "╔══════════════════════╗",
            f"  📈 <b>TODAY PROFIT ({now_bdt.strftime('%Y-%m-%d')})</b>",
            "╚══════════════════════╝",
            "",
            f"📱 <b>Today OTPs:</b> <code>{rep['total_otps']}</code>",
            f"💵 <b>MK Total:</b> <code>{rep['mk_total_bdt']:.2f} ৳</code>",
            f"👤 <b>User Paid:</b> <code>{rep['user_total_bdt']:.2f} ৳</code>",
            f"💰 <b>Net Benefit:</b> <code>{rep['profit_bdt']:.2f} ৳</code>",
        ]
        users = rep.get("users") or []
        if users:
            lines.append("\n👥 <b>Top Users Today:</b>")
            for idx, u in enumerate(users[:10], start=1):
                uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
                earned = float(u.get("earned_bdt") or 0.0)
                lines.append(
                    f"{idx}. <b>{html.escape(u.get('full_name') or 'User')}</b> ({uname}) — "
                    f"<b>{u['otps']} OTP</b> (<b>{earned:.2f} ৳</b>)"
                )
        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())

    async def _handle_withdraw_history(self, chat_id: int) -> None:
        totals = self.db.get_withdraw_totals()
        pending = self.db.list_withdraw_requests(status="pending", limit=10)
        recent = self.db.list_withdraw_requests(limit=15)

        summary = (
            "╔══════════════════════╗\n"
            "  💳 <b>WITHDRAW HISTORY</b>\n"
            "╚══════════════════════╝\n\n"
            f"⏳ <b>Pending:</b> <code>{totals['pending_count']}</code> (<code>{totals['pending_bdt']:.2f} ৳</code>)\n"
            f"📅 <b>Today Paid:</b> <code>{totals['today_paid_bdt']:.2f} ৳</code>\n"
            f"🗓 <b>This Month Paid:</b> <code>{totals['month_paid_bdt']:.2f} ৳</code>\n"
            f"💰 <b>All-Time Paid:</b> <code>{totals['all_paid_bdt']:.2f} ৳</code>"
        )
        if recent:
            summary += "\n\n📜 <b>Recent Requests:</b>"
            for r in recent[:10]:
                icon = "⏳" if r["status"] == "pending" else ("✅" if r["status"] == "approved" else "❌")
                summary += (
                    f"\n{icon} <b>#{r['id']}</b> | <code>{r['user_id']}</code> | "
                    f"{html.escape(r['method'])} | <b>{float(r['amount_bdt']):.1f} ৳</b>"
                )
        await self.send_message(chat_id, summary, reply_markup={"inline_keyboard": [[{"text": "💸 Pending Withdraw", "callback_data": "pwithdraw_list", "style": "success"}]]})

        for r in pending[:5]:
            uname = f"@{html.escape(r['username'])}" if r.get("username") else "-"
            kb = {
                "inline_keyboard": [
                    [
                        {"text": "✅ Approve", "callback_data": f"wd_approve:{r['id']}", "style": "success"},
                        {"text": "❌ Reject", "callback_data": f"wd_reject:{r['id']}", "style": "danger"},
                    ]
                ]
            }
            await self.send_message(
                chat_id,
                (
                    f"⏳ <b>Pending Withdraw #{r['id']}</b>\n"
                    f"👤 {html.escape(r.get('full_name') or 'User')} ({uname}) [<code>{r['user_id']}</code>]\n"
                    f"💳 {html.escape(r['method'])} | 💵 <b>{float(r['amount_bdt']):.1f} ৳</b> | "
                    f"📱 <code>{html.escape(r['account'])}</code>"
                ),
                reply_markup=kb,
            )

    async def apply_lucky_code(self, user_id: int, earn: float) -> float:
        """Admin-controlled lucky bonus: random codes pay extra to the user."""
        if earn <= 0 or self.db.get_setting("lucky_enabled", "off") != "on":
            return earn
        try:
            chance = float(self.db.get_setting("lucky_chance_pct", "5") or 5)
            bonus = round(float(self.db.get_setting("lucky_bonus_tk", "2") or 2), 2)
        except ValueError:
            return earn
        if bonus <= 0 or chance <= 0 or random.random() * 100 >= min(chance, 100):
            return earn
        self.db.adjust_user_balance(user_id, "add", bonus)
        try:
            await self.send_message(
                user_id,
                f"👑 <b>Lucky Code</b> 👑\n━━━━━━━━━━━━━━\n🍀 Extra bonus added: <b>+{bonus:g} tk</b> 🎉",
            )
        except Exception:
            pass
        return round(earn + bonus, 2)

    async def _process_lucky_code(self, chat_id: int, raw: str) -> None:
        text = raw.strip().lower()
        if text == "off":
            self.db.set_setting("lucky_enabled", "off")
            await self.send_message(chat_id, "🍀 Lucky Code <b>OFF</b> kore dilam.", reply_markup=self._admin_kb())
            return
        parts = text.replace("%", "").split()
        try:
            chance = float(parts[0]); bonus = round(float(parts[1]), 2)
            if not (0 < chance <= 100) or bonus <= 0:
                raise ValueError
        except (ValueError, IndexError):
            await self.send_message(
                chat_id,
                "⚠️ Format: <code>5 2</code> (5% chance, 2 tk bonus) ba <code>off</code>",
                reply_markup=self._admin_kb(),
            )
            return
        self.db.set_setting("lucky_enabled", "on")
        self.db.set_setting("lucky_chance_pct", f"{chance:g}")
        self.db.set_setting("lucky_bonus_tk", f"{bonus:g}")
        await self.send_message(
            chat_id,
            f"✅ 🍀 <b>Lucky Code ON</b> — {chance:g}% code e user extra <b>{bonus:g} tk</b> pabe.",
            reply_markup=self._admin_kb(),
        )


    _APINUM_PROVIDERS = (
        ("mk", "MK Network"),
        ("ivas", "IVAS"),
        ("miahsms", "MiahSMS"),
        ("stex", "STEX"),
        ("voltx", "VoltxSMS"),
    )

    def _provider_on(self, prov: str) -> bool:
        return {
            "mk": self._is_mk_enabled,
            "ivas": self._is_ivas_enabled,
            "miahsms": self._is_miahsms_enabled,
            "stex": self._is_stex_enabled,
            "voltx": self._is_voltx_enabled,
        }[prov]()

    def _apinum_ranges(self, prov: str, svc: str) -> list[tuple[str, str]]:
        """(label, range_code) list for one provider + service. Admin bypasses Hide/Show."""
        if prov == "ivas":
            out = [
                (f"{r['range_name']} ({int(r.get('avail') or 0)})", f"IV:{r['range_name']}")
                for r in self.db.list_all_ranges_stock()
                if int(r.get("avail") or 0) > 0
            ]
            _live = self._ivas_live_range_names()
            for r in self.db.list_custom_ranges(svc):
                _prov = str(r.get("provider") or "auto").lower()
                if _prov in ("ivas", "auto") and \
                        self._ivas_custom_range_live(r, _live):
                    out.append((f"{self._custom_label(r)} ({r['range_code']} #{r['id']})",
                                f"IV:{r['range_code']}"))
            return out
        rows = get_countries_for_service(
            svc,
            dynamic_rows=self.db.get_dynamic_ranges(),
            include_mk=prov == "mk",
            include_miahsms=prov == "miahsms",
            include_stex=prov == "stex",
            include_voltx=prov == "voltx",
        )
        prefix = {"miahsms": "MS:", "stex": "SX:", "voltx": "VX:", "ivas": "IV:"}.get(prov, "")
        out = []
        for c in rows:
            if prefix and not c.range_code.startswith(prefix):
                continue
            if prov == "mk" and ":" in c.range_code:
                continue
            out.append((f"{c.label} {c.range_code}", c.range_code))
        # Admin-added ranges: only this API's locked ranges (+ Auto, which
        # admin explicitly takes from this API). Never another API's range.
        for r in self.db.list_custom_ranges(svc):
            rprov = str(r.get("provider") or "auto").lower()
            if rprov not in (prov, "auto"):
                continue
            code = f"{prefix}{r['range_code']}"
            label = f"{self._custom_label(r)} ({r['range_code']} #{r['id']})"
            if (label, code) not in out:
                out.append((label, code))
        return out

    async def _send_apinum_apis(self, chat_id: int, user_id: int, message_id=None, note="") -> None:
        rows = []
        for k, name in self._APINUM_PROVIDERS:
            on = self._provider_on(k)
            rows.append([{
                "text": f"{'✅' if on else '❌'} {name} — {'ON' if on else 'OFF'}",
                "callback_data": f"apinum_toggle:{k}",
                "style": "success" if on else "danger",
            }])
        rows.append([{
            "text": f"🌐 MK Link: {self._mk_domain_label()}",
            "callback_data": "api_mk_url",
            "style": "primary",
        }])
        rows.append([{"text": "⬅️ Back to Admin", "callback_data": "apinum_back_admin", "style": "danger"}])
        await self._show(
            chat_id,
            (note + "\n\n" if note else "") +
            (
                "📡 <b>API Number (Admin Only)</b>\n"
                "Default shob API <b>ON</b> thake.\n"
                "Ekta API <b>OFF</b> korle user shei API er number pabe na, ar "
                "Get Number er service/country theke shei API er range auto hide hoye jabe.\n"
                "API te chap dile ON/OFF hobe:"
            ),
            {"inline_keyboard": rows}, message_id,
        )

    async def _send_apinum_services(self, chat_id: int, user_id: int, prov: str, message_id=None, from_apictl=False) -> None:
        name = dict(self._APINUM_PROVIDERS)[prov]
        if prov == "ivas":
            services = [s for s in SERVICE_CHOICES]
        else:
            services = [s for s in self._all_services() if self._apinum_ranges(prov, s)]
        self._apinum[user_id] = {"prov": prov, "services": services, "from_apictl": from_apictl}
        if not services:
            await self._show(
                chat_id,
                f"📞 <b>Get API Number — {name}</b>\n\n⚠️ No service/range is available for this API right now.",
                {"inline_keyboard": [[{"text": "⬅️ Back", "callback_data": "apinum_back_api", "style": "danger"}]]},
                message_id,
            )
            return
        rows = []
        for i in range(0, len(services), 2):
            rows.append([
                {"text": svc, "callback_data": f"apinum_svc:{j}", "style": "primary"}
                for j, svc in enumerate(services[i:i + 2], start=i)
            ])
        rows.append([{"text": "⬅️ Back", "callback_data": "apinum_back_api", "style": "danger"}])
        await self._show(
            chat_id,
            f"📞 <b>Get API Number — {name}</b>\nSelect a service:",
            {"inline_keyboard": rows}, message_id,
        )

    async def _send_apinum_ranges(self, chat_id: int, user_id: int, svc: str, message_id=None) -> None:
        sess = self._apinum.get(user_id) or {}
        prov = sess.get("prov") or "mk"
        name = dict(self._APINUM_PROVIDERS)[prov]
        ranges = self._apinum_ranges(prov, svc)[:60]
        sess["svc"] = svc
        sess["ranges"] = ranges
        self._apinum[user_id] = sess
        if not ranges:
            await self._show(
                chat_id,
                f"📞 <b>{name} → {html.escape(svc)}</b>\n\n⚠️ No country/range is available for this service right now.",
                {"inline_keyboard": [[{"text": "⬅️ Back", "callback_data": "apinum_back_svc", "style": "danger"}]]},
                message_id,
            )
            return
        rows = [[{"text": label[:60], "callback_data": f"apinum_range:{i}", "style": "primary"}] for i, (label, _c) in enumerate(ranges)]
        rows.append([{"text": "⬅️ Back", "callback_data": "apinum_back_svc", "style": "danger"}])
        await self._show(
            chat_id,
            f"📞 <b>{name} → {html.escape(svc)}</b>\nSelect a country/range — the number will come only from {name}:",
            {"inline_keyboard": rows}, message_id,
        )

    async def _process_number_timer(self, chat_id: int, raw: str) -> None:
        global _NUMBER_TIMER_MINUTES
        try:
            minutes = int(float(raw.strip()))
            if minutes < 0 or minutes > 60:
                raise ValueError
        except ValueError:
            await self.send_message(
                chat_id,
                "⚠️ <b>1–60</b> er moddhe minute pathao, jemon <code>15</code>, <code>25</code>, <code>60</code>. Bondho korte <code>0</code>",
                reply_markup=self._admin_kb(),
            )
            return
        _NUMBER_TIMER_MINUTES = minutes
        self.db.set_setting("number_timer_minutes", str(minutes))
        msg = (
            "⏳ Number Timer <b>OFF</b> — number auto-expire hobe na."
            if minutes == 0
            else f"✅ ⏳ <b>Number Timer {minutes} min</b> — code na ashle {minutes} min por number auto-release hobe, user card eo dekhabe."
        )
        await self.send_message(chat_id, msg, reply_markup=self._admin_kb())

    async def _process_min_withdraw(self, chat_id: int, raw: str) -> None:
        try:
            val = round(float(raw.strip()), 2)
            if val <= 0:
                raise ValueError
        except ValueError:
            await self.send_message(chat_id, "⚠️ Invalid amount. Example: <code>200</code>", reply_markup=self._admin_kb())
            return
        self.db.set_setting("min_withdraw_bdt", f"{val:g}")
        await self.send_message(
            chat_id,
            f"✅ Minimum Withdraw updated to <b>{val:.1f} ৳</b>.",
            reply_markup=self._admin_kb(),
        )

    async def _process_global_rate(self, chat_id: int, raw: str) -> None:
        val_raw = raw.strip().lower()
        if val_raw in ("reset", "off"):
            self.db.set_setting("global_rate_pct", "off")
            await self.send_message(
                chat_id,
                "♻️ Global Rate % turned <b>OFF</b>. Restored default country rates.",
                reply_markup=self._admin_kb(),
            )
            return
        try:
            pct = round(float(val_raw.rstrip("%")), 2)
            if pct < 0 or pct > 100:
                raise ValueError
        except ValueError:
            await self.send_message(
                chat_id,
                "⚠️ Enter a valid percentage (0–100) or <code>reset</code>.",
                reply_markup=self._admin_kb(),
            )
            return
        self.db.set_setting("global_rate_pct", f"{pct:g}")
        await self.send_message(
            chat_id,
            f"✅ Global User Rate set to <b>{pct:g}%</b> of MK rate (custom per-range overrides still apply).",
            reply_markup=self._admin_kb(),
        )

    async def _process_user_rate(self, chat_id: int, raw: str) -> None:
        parts = raw.strip().split()
        if len(parts) != 2 or not parts[0].lstrip("-").isdigit():
            await self.send_message(
                chat_id,
                "⚠️ Format: <code>User_ID Percent</code> (e.g. <code>123456789 120</code> or <code>123456789 reset</code>)",
                reply_markup=self._admin_kb(),
            )
            return
        target_uid = int(parts[0])
        val_raw = parts[1].lower().rstrip("%")
        if val_raw == "reset":
            ok = self.db.set_user_rate_pct(target_uid, None)
            msg = (
                f"♻️ Reset rate for <code>{target_uid}</code> back to <b>100%</b>."
                if ok
                else f"❌ User <code>{target_uid}</code> not found in database."
            )
            await self.send_message(chat_id, msg, reply_markup=self._admin_kb())
            return
        try:
            pct = round(float(val_raw), 2)
            if pct < 0 or pct > 500:
                raise ValueError
        except ValueError:
            await self.send_message(
                chat_id,
                "⚠️ Invalid percentage (0–500).",
                reply_markup=self._admin_kb(),
            )
            return
        ok = self.db.set_user_rate_pct(target_uid, pct)
        msg = (
            f"✅ Per-OTP rate for <code>{target_uid}</code> set to <b>{pct:g}%</b> of normal rate."
            if ok
            else f"❌ User <code>{target_uid}</code> not found in database."
        )
        await self.send_message(chat_id, msg, reply_markup=self._admin_kb())

    async def _process_bot_notice(self, chat_id: int, raw: str) -> None:
        txt = raw
        if txt.strip().lower() in ("clear", "off", "none"):
            self.db.set_setting("bot_notice", "")
            await self.send_message(chat_id, "🗑 Bot notice cleared.", reply_markup=self._admin_kb())
            return
        self.db.set_setting("bot_notice", txt)
        await self.send_message(
            chat_id,
            f"✅ Bot notice updated:\n\n📢 {html.escape(txt)}",
            reply_markup=self._admin_kb(),
        )

    async def _send_txt_backup(self, chat_id: int) -> bool:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_str = datetime.datetime.now(bdt).strftime("%Y-%m-%d %H:%M:%S BDT")
        stats = self.db.get_stats()
        users = self.db.list_users(limit=5000)
        wd_rows = self.db.list_withdraw_requests(limit=200)
        wd_totals = self.db.get_withdraw_totals()
        custom_rates = self.db.get_custom_user_rates()

        lines = [
            "========================================",
            "MR PRIME NUMBER BOT - TEXT BACKUP",
            f"Generated: {now_str}",
            "========================================",
            f"Total Users: {stats['total_users']}",
            f"Total SMS: {stats['total_messages']}",
            f"Pending Withdraw: {wd_totals['pending_count']} ({wd_totals['pending_bdt']:.2f} BDT)",
            f"All-Time Paid: {wd_totals['all_paid_bdt']:.2f} BDT",
            f"Min Withdraw: {self._get_min_withdraw():.1f} BDT",
            f"Global Rate %: {self.db.get_setting('global_rate_pct', 'off')}",
            f"Notice: {self._get_bot_notice() or 'None'}",
            "",
            "--- USERS (ID | Name | Username | Balance BDT | Limit | Banned) ---",
        ]
        for u in users:
            uname = f"@{u['username']}" if u.get("username") else "-"
            bal = float(u.get("balance_bdt") or 0.0)
            lines.append(
                f"{u['user_id']} | {u.get('full_name') or 'User'} | {uname} | "
                f"{bal:.2f} BDT | Limit:{u.get('number_limit') or 1} | Banned:{u.get('is_banned') or 0}"
            )

        if custom_rates:
            lines.append("")
            lines.append("--- CUSTOM USER RATES ---")
            for k, v in sorted(custom_rates.items()):
                lines.append(f"{k}: {v:.2f} BDT")

        if wd_rows:
            lines.append("")
            lines.append("--- WITHDRAW REQUESTS (ID | UserID | Method | Amount | Account | Status) ---")
            for r in wd_rows:
                lines.append(
                    f"#{r['id']} | {r['user_id']} | {r['method']} | {float(r['amount_bdt']):.2f} BDT | "
                    f"{r['account']} | {r['status']}"
                )

        tmp_path = ""
        try:
            with tempfile.NamedTemporaryFile(
                mode="w",
                prefix="prime_bot_backup_",
                suffix=".txt",
                encoding="utf-8",
                delete=False,
            ) as fp:
                fp.write("\n".join(lines))
                tmp_path = fp.name
            return await self.send_document(
                chat_id,
                tmp_path,
                caption=f"📄 Prime Bot TXT Backup ({now_str})",
            )
        finally:
            if tmp_path and os.path.exists(tmp_path):
                try:
                    os.remove(tmp_path)
                except OSError:
                    pass

    async def _process_user_balance(self, chat_id: int, raw: str) -> None:
        parts = raw.strip().split()
        if len(parts) != 2 or not parts[0].isdigit():
            await self.send_message(
                chat_id,
                "⚠️ Format: <code>User_ID +10</code>, <code>User_ID -5</code>, or <code>User_ID =50</code>",
                reply_markup=self._admin_kb(),
            )
            return

        target_uid = int(parts[0])
        expr = parts[1].strip()
        try:
            if expr.startswith("="):
                mode = "set"
                amount = float(expr[1:])
            else:
                mode = "add"
                amount = float(expr)
        except ValueError:
            await self.send_message(
                chat_id,
                "⚠️ Invalid amount. Example: <code>123456789 +10</code>",
                reply_markup=self._admin_kb(),
            )
            return

        old_bal = self.db.get_user_balance(target_uid)
        new_bal = self.db.adjust_user_balance(target_uid, mode, amount)
        if new_bal is None:
            await self.send_message(
                chat_id,
                f"❌ User <code>{target_uid}</code> not found in database.",
                reply_markup=self._admin_kb(),
            )
            return

        bal_str = f"{new_bal:g}" if round(new_bal, 2) == round(new_bal, 1) else f"{new_bal:.2f}"
        await self.send_message(
            chat_id,
            f"✅ Updated balance for <code>{target_uid}</code>.\n💰 New Balance: <b>{bal_str} tk</b>",
            reply_markup=self._admin_kb(),
        )
        if mode == "add" and amount > 0:
            amt_str = f"{amount:g}" if round(amount, 2) == round(amount, 1) else f"{amount:.2f}"
            unlock_line = ""
            if old_bal < WITHDRAW_UNLOCK_BALANCE <= new_bal:
                unlock_line = "\n━━━━━━━━━━━━━━\n🎉 <b>Withdraw Unlocked!</b>\nThe WITHDRAW button is now in your menu below 👇"
            await self.send_message(
                target_uid,
                self._text_header("bonus_added", amount=amt_str, balance=bal_str) + f"\n🎁 Admin added <b>+{amt_str} tk</b> to your balance.\n💰 <b>Balance:</b> <code>{bal_str} tk</code>{unlock_line}",
                # Carry the refreshed menu so WITHDRAW appears at once if
                # this bonus pushed the user to 205+ tk.
                reply_markup=self._user_menu_keyboard(target_uid),
            )

    def _country_rate_groups(self) -> dict[str, dict[str, Any]]:
        """Country -> {label, ranges[]} from catalog + live dynamic ranges."""
        groups: dict[str, dict[str, Any]] = {}

        def add(country: str, label: str, code: str) -> None:
            country = country.strip()
            if not country or country.lower() == "unknown":
                return
            g = groups.setdefault(country, {"label": label, "ranges": []})
            if code and code not in g["ranges"]:
                g["ranges"].append(code)

        for c in MK_CATALOG:
            add(c.country, c.label, c.range_code)
        # Nigeria is always available in Instagram, so it is always settable.
        add("Nigeria", "🇳🇬 Nigeria", "234XXX")
        for row in self.db.get_dynamic_ranges():
            code = str(row.get("range_code") or "").strip()
            country = str(row.get("country") or "").strip()
            bare = code
            for pfx in ("MS:", "SX:", "VX:"):
                if bare.startswith(pfx):
                    bare = bare[len(pfx):]
                    break
            if not country or country.lower() == "unknown":
                country = country_for_range(bare)
            flag, _ = format_country_with_flag(country, bare)
            add(country, f"{flag} {country}", code)
        return groups

    @staticmethod
    def _extract_provider_rate(obj: Any) -> float:
        """Provider payout from an API object, any common field name."""
        if not isinstance(obj, dict):
            return 0.0
        for k in ("provider_rate", "rate_bdt", "payout_bdt", "earning_bdt",
                  "price_bdt", "bdt", "rate", "price", "payout", "earning", "amount"):
            v = obj.get(k)
            if v is not None:
                try:
                    r = float(str(v).replace("$", "").replace(",", "").strip() or 0)
                except ValueError:
                    r = 0.0
                if r > 0:
                    return r
        for k in ("rate_usd", "payout_usd", "earning_usd", "usd"):
            v = obj.get(k)
            if v is not None:
                try:
                    r = round(float(str(v).replace("$", "").strip() or 0) * 100, 4)
                except ValueError:
                    r = 0.0
                if r > 0:
                    return r
        return 0.0

    @staticmethod
    def _bare_range(code: str) -> str:
        for pfx in ("MS:", "SX:", "VX:", "IV:"):
            if code.startswith(pfx):
                return code[len(pfx):]
        return code

    def _country_rate_line(self, country: str, group: dict[str, Any], custom: dict[str, float]) -> str:
        # User rate: country key/prefix wins, else per-range effective.
        user_rates: list[float] = []
        provider_rates: list[float] = []
        for code in group["ranges"]:
            bare = self._bare_range(code).upper()
            user_rates.append(
                self.db.get_effective_user_rate(code, get_default_user_rate(bare))
            )
            mk_bdt = (
                self.db.get_provider_rate(code)
                or RANGE_RATES.get(bare, (0.0, 0.0))[0]
                or DEFAULT_PROVIDER_RATE_BDT
            )
            provider_rates.append(mk_bdt)
        user_str = "/".join(f"{r:g}" for r in sorted(set(user_rates))) or "0"
        custom_tag = " ✏️" if (
            country.upper() in custom
            or any(self._bare_range(c).upper() in custom or c.upper() in custom for c in group["ranges"])
        ) else ""
        if provider_rates and user_rates:
            profits = sorted({round(p - u, 2) for p in provider_rates for u in user_rates})
            profit_str = "/".join(f"{r:g}" for r in profits)
            prov_str = "/".join(f"{r:g}" for r in sorted(set(provider_rates)))
            return (
                f"{group['label']} → User <b>{user_str} tk</b>{custom_tag} | "
                f"Provider {prov_str} tk | Profit <b>{profit_str} tk/code</b>"
            )
        return f"{group['label']} → User <b>{user_str} tk</b>{custom_tag}"


    # -- Service / Country Pricing (MiahSMS format, Prime 2026-12-20) ---
    async def _send_service_pricing(self, chat_id, user_id, message_id=None, note=""):
        services = self._all_services()
        self._price_pick[user_id] = {"services": services}
        kb, row = [], []
        for i, svc in enumerate(services):
            price = self.db.get_service_price(svc)
            label = f"{svc} · {price:g}৳" if price is not None else f"{svc} · DEFAULT"
            row.append({"text": label, "callback_data": f"price_svc:{i}",
                        "style": "success" if price is not None else "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        kb.append([{"text": "🌍 Country Pricing", "callback_data": "price_country_menu", "style": "primary"}])
        kb.append([{"text": "⬅️ Back to Admin", "callback_data": "price_back", "style": "danger"}])
        text = ("💰 <b>SERVICE PRICING SETUP</b>\n"
                "Service chap diye rate likho, jemon <code>1</code> ba <code>0.5</code>. "
                "<code>0</code> / <code>reset</code> dile DEFAULT.\n"
                "Service price vs Country price — <b>jeta pore set korba setai cholbe</b> "
                "(exact range rate thakle setai age).")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _send_country_pricing(self, chat_id, user_id, page=0, message_id=None, note=""):
        groups = self._country_rate_groups()
        countries = sorted(groups)
        self._price_pick[user_id] = {"countries": countries, "page": page}
        per = 20
        pages = max(1, (len(countries) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        self._price_pick[user_id]["page"] = page
        kb, row = [], []
        for i, cty in enumerate(countries[page * per:(page + 1) * per], start=page * per):
            price = self.db.get_country_price(cty)
            label = groups[cty]["label"] + (f" · {price:g}৳" if price is not None else "")
            row.append({"text": label, "callback_data": f"price_cty:{i}",
                        "style": "success" if price is not None else "primary"})
            if len(row) == 2:
                kb.append(row); row = []
        if row:
            kb.append(row)
        if pages > 1:
            kb.append([
                {"text": "⬅️ Prev", "callback_data": "price_cty_page:-1", "style": "primary"},
                {"text": f"📄 {page + 1}/{pages}", "callback_data": "noop", "style": "primary"},
                {"text": "Next ➡️", "callback_data": "price_cty_page:1", "style": "primary"},
            ])
        kb.append([{"text": "💰 Service Pricing", "callback_data": "price_service_menu", "style": "primary"}])
        kb.append([{"text": "⬅️ Back to Admin", "callback_data": "price_back", "style": "danger"}])
        text = ("🌍 <b>COUNTRY PRICING SETUP</b>\n"
                "Country chap diye rate likho — shob service e oi country te ei rate cholbe, "
                "country button eo rate dekhabe. <code>0</code> / <code>reset</code> dile bad.\n"
                "Service price vs Country price — <b>jeta pore set korba setai cholbe</b>.")
        if note:
            text = note + "\n\n" + text
        await self._show(chat_id, text, {"inline_keyboard": kb}, message_id)

    async def _handle_price_callback(self, cb_id, chat_id, user_id, data, message_id):
        if data == "price_back":
            await self.answer_callback(cb_id)
            self._user_state.pop(user_id, None)
            await self.send_message(chat_id, self._admin_panel_text(),
                                    reply_markup=self._admin_kb())
        elif data == "price_service_menu":
            await self.answer_callback(cb_id)
            await self._send_service_pricing(chat_id, user_id, message_id=message_id)
        elif data == "price_country_menu":
            await self.answer_callback(cb_id)
            await self._send_country_pricing(chat_id, user_id, message_id=message_id)
        elif data.startswith("price_cty_page:"):
            page = (self._price_pick.get(user_id) or {}).get("page", 0)
            try:
                page += int(data.split(":", 1)[1])
            except ValueError:
                pass
            await self.answer_callback(cb_id)
            await self._send_country_pricing(chat_id, user_id, page=page, message_id=message_id)
        elif data.startswith("price_svc:") or data.startswith("price_cty:"):
            kind = "service" if data.startswith("price_svc:") else "country"
            items = (self._price_pick.get(user_id) or {}).get(
                "services" if kind == "service" else "countries") or []
            idx = int(data.split(":", 1)[1]) if data.split(":", 1)[1].isdigit() else -1
            if not (0 <= idx < len(items)):
                await self.answer_callback(cb_id, "⚠️ Abar Set Rate kholo.", show_alert=True)
                return
            name = items[idx]
            self._price_pick[user_id] = {**(self._price_pick.get(user_id) or {}),
                                         "kind": kind, "name": name}
            self._user_state[user_id] = "awaiting_price_input"
            await self.answer_callback(cb_id, name)
            await self.send_message(
                chat_id,
                f"💱 <b>{html.escape(name)}</b> er rate likho (tk/code), jemon <code>1</code> ba <code>0.5</code>.\n"
                "Bad dite <code>0</code> ba <code>reset</code>.",
                reply_markup=cancel_keyboard())
        else:
            await self.answer_callback(cb_id)

    async def _process_price_input(self, chat_id, user_id, raw):
        pick = self._price_pick.get(user_id) or {}
        kind, name = pick.get("kind"), pick.get("name")
        if not kind or not name:
            await self.send_message(chat_id, "⚠️ Abar Set Rate kholo.", reply_markup=self._admin_kb())
            return
        val = raw.strip().lower()
        rate = None
        if val not in ("0", "reset", "off"):
            try:
                rate = float(val)
                if rate <= 0 or rate > 1000:
                    raise ValueError
            except ValueError:
                await self.send_message(
                    chat_id, "⚠️ Invalid rate. Example: <code>1</code> ba <code>0.5</code>, bad dite <code>0</code>.",
                    reply_markup=self._admin_kb())
                return
        if kind == "service":
            self.db.set_service_price(name, rate)
            note = (f"✅ <b>{html.escape(name)}</b> service price: <b>{rate:g} tk/code</b>"
                    if rate else f"♻️ <b>{html.escape(name)}</b> service price DEFAULT e fire gelo.")
            await self._send_service_pricing(chat_id, user_id, note=note)
        else:
            self.db.set_country_price(name, rate)
            note = (f"✅ <b>{html.escape(name)}</b> country price: <b>{rate:g} tk/code</b> (shob service)"
                    if rate else f"♻️ <b>{html.escape(name)}</b> country price bad gelo.")
            await self._send_country_pricing(
                chat_id, user_id, page=pick.get("page", 0), note=note)

    async def _send_set_rate_prompt(self, chat_id: int) -> None:
        custom = self.db.get_custom_user_rates()
        groups = self._country_rate_groups()
        lines = [
            "💱 <b>Country-wise User Rate (per OTP code)</b>",
            "Admin je country te jot tk set korbe, user code proti tot tk pabe.",
            "Profit = Provider rate − User rate",
            "API te rate na paile default: Provider 1.53 tk, User 1 tk, Profit 0.53 tk/code\n",
        ]
        for country in sorted(groups):
            lines.append(self._country_rate_line(country, groups[country], custom))
        lines.append(
            "\nSet korte pathao: <code>CountryName RATE</code>"
            "\nExample: <code>Nigeria 1.5</code>  •  <code>Italy 0.25</code>"
            "\nRange diyeo hobe: <code>393XXX 0.25</code>"
            "\nDefault firate: <code>Nigeria reset</code>"
            "\nProvider rate set korte: <code>Nigeria provider 1.53</code>"
        )
        # Send in chunks so a long country list never breaks the limit.
        chunk = ""
        first = True
        for line in lines:
            if len(chunk) + len(line) + 1 > 3500 and chunk:
                await self.send_message(
                    chat_id, chunk,
                    reply_markup=cancel_keyboard() if first else None,
                )
                first = False
                chunk = ""
            chunk = f"{chunk}\n{line}" if chunk else line
        if chunk:
            await self.send_message(
                chat_id, chunk,
                reply_markup=cancel_keyboard() if first else None,
            )
        await self.send_message(
            chat_id,
            "💱 <b>Service / Country Price</b> — button chap diye set koro:\n"
            "Service price vs Country price, jeta pore set korba setai cholbe. "
            "Country button e rate tag dekhabe.",
            reply_markup={"inline_keyboard": [
                [{"text": "💰 Service Pricing", "callback_data": "price_service_menu", "style": "success"},
                 {"text": "🌍 Country Pricing", "callback_data": "price_country_menu", "style": "primary"}],
            ]},
        )

    async def _process_set_rate(self, chat_id: int, raw: str) -> None:
        parts = raw.strip().split()
        if len(parts) < 2:
            await self.send_message(
                chat_id,
                "⚠️ Format: <code>Nigeria 1.5</code> or <code>Italy 0.25</code> or <code>Nigeria reset</code>",
                reply_markup=self._admin_kb(),
            )
            return

        val_raw = parts[-1].lower()
        set_provider = len(parts) >= 3 and parts[-2].lower() == "provider"
        target = " ".join(parts[:-2] if set_provider else parts[:-1]).strip()
        groups = self._country_rate_groups()

        # Resolve target: country name, range code, or digit prefix.
        country: str | None = None
        for name in groups:
            if name.lower() == target.lower():
                country = name
                break
        range_only: str | None = None
        if country is None:
            t_up = target.upper()
            for name, g in groups.items():
                if any(c.upper() == t_up or self._bare_range(c).upper() == t_up for c in g["ranges"]):
                    country = name
                    range_only = t_up
                    break
            if country is None and t_up in RANGE_RATES:
                range_only = t_up
            if country is None and target.isdigit():
                for name, g in groups.items():
                    if any(
                        "".join(ch for ch in self._bare_range(c) if ch.isdigit()).startswith(target)
                        for c in g["ranges"]
                    ):
                        country = name
                        break
        if country is None and range_only is None:
            await self.send_message(
                chat_id,
                f"⚠️ Country/range <code>{html.escape(target)}</code> pawa gelo na. "
                "Set Rate list theke exact country name likho, jemon <code>Nigeria 1.5</code>.",
                reply_markup=self._admin_kb(),
            )
            return

        # Keys to write: country name + digit prefix + every range variant,
        # so the rate applies on every API (MK/MS/SX/VX/IVAS) and future ranges.
        keys: list[str] = []
        if range_only and country is None:
            keys = [range_only]
            label = range_only
        elif range_only:
            keys = [range_only]
            label = f"{groups[country]['label']} ({range_only})"
        else:
            label = groups[country]["label"]
            keys.append(country.upper())
            prefixes = {
                "".join(ch for ch in self._bare_range(c) if ch.isdigit())
                for c in groups[country]["ranges"]
            }
            # Common digit prefix of the country's ranges (Nigeria -> 234).
            if prefixes:
                common = os.path.commonprefix(sorted(prefixes))
                if len(common) >= 2:
                    keys.append(common)
            for code in groups[country]["ranges"]:
                bare = self._bare_range(code).upper()
                keys += [bare, f"MS:{bare}", f"SX:{bare}", f"VX:{bare}"]
        keys = list(dict.fromkeys(keys))

        if val_raw == "reset":
            for k in keys:
                if set_provider:
                    self.db.set_custom_provider_rate(k, None)
                else:
                    self.db.set_custom_user_rate(k, None)
            if country and not range_only and not set_provider:
                self.db.set_country_price(country, None)
            await self.send_message(
                chat_id,
                f"♻️ <b>{html.escape(label)}</b> rate default e fire gelo.",
                reply_markup=self._admin_kb(),
            )
            return

        try:
            rate_bdt = float(val_raw)
            if rate_bdt < 0:
                raise ValueError
        except ValueError:
            await self.send_message(
                chat_id,
                "⚠️ Invalid rate amount. Example: <code>Nigeria 1.5</code>",
                reply_markup=self._admin_kb(),
            )
            return

        for k in keys:
            if set_provider:
                self.db.set_custom_provider_rate(k, rate_bdt)
            else:
                self.db.set_custom_user_rate(k, rate_bdt)
        if country and not range_only and not set_provider:
            self.db.set_country_price(country, rate_bdt)

        if set_provider:
            # Show resulting profit with the current user rate.
            user_rate = self.db.get_effective_user_rate(
                groups[country]["ranges"][0] if country else (range_only or ""),
                get_default_user_rate(
                    self._bare_range(groups[country]["ranges"][0]).upper() if country else (range_only or "")
                ),
            ) if (country or range_only) else 0.0
            profit = round(rate_bdt - user_rate, 2)
            await self.send_message(
                chat_id,
                (
                    f"✅ <b>{html.escape(label)}</b> provider rate set: <b>{rate_bdt:g} tk/code</b>\n"
                    f"User rate: <b>{user_rate:g} tk</b> | Profit: <b>{profit:g} tk/code</b>"
                    f"\n100 code e profit: <b>{round(profit * 100, 2):g} tk</b>"
                ),
                reply_markup=self._admin_kb(),
            )
            return

        # Profit view for this country/range.
        provider_rates: list[float] = []
        if country:
            for code in groups[country]["ranges"]:
                mk_bdt = (
                    self.db.get_provider_rate(code)
                    or RANGE_RATES.get(self._bare_range(code).upper(), (0.0, 0.0))[0]
                    or DEFAULT_PROVIDER_RATE_BDT
                )
                provider_rates.append(mk_bdt)
        elif range_only:
            mk_bdt = (
                self.db.get_provider_rate(range_only)
                or RANGE_RATES.get(range_only, (0.0, 0.0))[0]
                or DEFAULT_PROVIDER_RATE_BDT
            )
            provider_rates.append(mk_bdt)
        if provider_rates:
            prov = max(provider_rates)
            profit = round(prov - rate_bdt, 2)
            warn = "\n⚠️ <b>User rate provider rate er cheye besi — code proti loss hobe!</b>" if profit < 0 else ""
            profit_line = (
                f"\nProvider rate: <b>{prov:g} tk</b> | Profit: <b>{profit:g} tk/code</b>"
                f"\n100 code e profit: <b>{round(profit * 100, 2):g} tk</b>{warn}"
            )
        else:
            profit_line = ""
        await self.send_message(
            chat_id,
            (
                f"✅ <b>{html.escape(label)}</b> user rate set: <b>{rate_bdt:g} tk/code</b>"
                f"{profit_line}"
            ),
            reply_markup=self._admin_kb(),
        )

    @staticmethod
    def _health_rank(health: str) -> int:
        h = health.lower()
        if "excellent" in h:
            return 0
        if "good" in h:
            return 1
        if "fair" in h or "ok" in h:
            return 2
        return 3

    async def _fetch_mk_access_list_text(self) -> str:
        if not self.mk.is_configured:
            return "⚠️ Set <code>MK_API_KEY</code> in <code>.env</code> to view MK Access List."
        try:
            acc = await self.mk.access_list(limit=500)
            items = self._extract_items(acc)
        except MKNetworkError as exc:
            return f"⚠️ Could not load MK Access List: <code>{html.escape(exc.message)}</code>"

        header = (
            "╔══════════════════════╗\n"
            "  🌐 <b>PRIME ACCESS LIST</b>\n"
            "╚══════════════════════╝"
        )
        if not items:
            return f"{header}\n\nNo active ranges returned."

        sorted_items = sorted(
            items,
            key=lambda x: self._health_rank(str(x.get("health") or x.get("status") or "")),
        )

        lines = [header, f"\n📊 <b>Total Ranges:</b> {len(sorted_items)} (Top 15 shown)\n"]
        for idx, it in enumerate(sorted_items[:15], start=1):
            country = str(it.get("country") or "Unknown")
            rng = str(it.get("range") or it.get("range_code") or "-")
            cat = find_country_by_label(rng) or find_country_by_label(country)
            country_disp = cat.label if cat else country
            health = str(it.get("health") or it.get("status") or "-")
            hl = health.lower()
            svcs = it.get("services") or it.get("platforms") or it.get("operator") or ""
            if isinstance(svcs, list):
                svcs = ", ".join(str(s) for s in svcs)
            last_act = str(it.get("last_otp") or it.get("last_activity") or it.get("updated_at") or "")
            meta_parts = [p for p in [str(svcs).strip(), health, last_act] if p and p != "-"]
            lines.append(
                f"{idx}. <b>{html.escape(country_disp)}</b> — <code>{html.escape(rng)}</code>\n"
                f"   <i>{html.escape(' | '.join(meta_parts))}</i>"
            )

        lines.append("\n──────────────────────")
        lines.append("<i>⚡ Auto-updates every 5s</i>")
        return "\n".join(lines)

    async def _access_list_updater(
        self,
        chat_id: int,
        user_id: int,
        message_id: int,
        initial_text: str,
    ) -> None:
        last_text = initial_text
        while self._user_state.get(user_id) == "viewing_access_list":
            await asyncio.sleep(5)
            if self._user_state.get(user_id) != "viewing_access_list":
                break
            new_text = await self._fetch_mk_access_list_text()
            if new_text == last_text:
                continue
            res = await self.edit_message_text(chat_id, message_id, new_text)
            if res and res.get("ok"):
                last_text = new_text
            elif res and res.get("error_code") == 429:
                retry_after = int((res.get("parameters") or {}).get("retry_after", 3))
                await asyncio.sleep(retry_after)
            elif res and res.get("error_code") == 400 and "not modified" not in str(res.get("description", "")).lower():
                break

    async def _send_mk_access_list(self, chat_id: int, user_id: int) -> None:
        self._stop_traffic_task(user_id)
        self._user_state[user_id] = "viewing_access_list"
        text = await self._fetch_mk_access_list_text()
        res = await self.send_message(
            chat_id,
            text,
            reply_markup=self._admin_kb(),
        )
        msg_id = (res or {}).get("result", {}).get("message_id")
        if msg_id:
            self._traffic_tasks[user_id] = asyncio.create_task(
                self._access_list_updater(chat_id, user_id, int(msg_id), text)
            )

    async def _handle_country_stock(self, chat_id: int) -> None:
        stock = [s for s in self.db.list_all_ranges_stock()
                 if int(s.get("avail") or 0) > 0]
        if not stock:
            await self.send_message(
                chat_id,
                "📦 No numbers in stock.",
                reply_markup=self._admin_kb(),
            )
            return

        lines = ["📦 <b>Country / Range Stock</b>\n"]
        for s in stock[:30]:
            lines.append(
                f"• <b>{html.escape(s['range_name'])}</b>: "
                f"Avail <b>{s['avail']}</b> | Assigned {s['assigned']} | Used {s['used']}"
            )
        await self.send_message(
            chat_id,
            "\n".join(lines),
            reply_markup=self._admin_kb(),
        )

    async def _handle_delete_range_prompt(self, chat_id: int, user_id: int) -> None:
        stock = self.db.list_all_ranges_stock()
        if not stock:
            await self.send_message(
                chat_id,
                "⚠️ No ranges found to delete.",
                reply_markup=self._admin_kb(),
            )
            return

        self._user_state[user_id] = "awaiting_delete_range"
        names = [str(s["range_name"]) for s in stock[:20]]
        self._delrange[user_id] = names
        rows, row = [], []
        for i, name in enumerate(names):
            row.append({"text": name, "callback_data": f"delrange:{i}", "style": "danger"})
            if len(row) == 2:
                rows.append(row); row = []
        if row:
            rows.append(row)
        rows.append([{"text": "❌ Cancel", "callback_data": "delrange_cancel", "style": "danger"}])
        await self.send_message(
            chat_id,
            "🗑 <b>Tap or send the exact Range Name to delete all its numbers:</b>",
            reply_markup={"inline_keyboard": rows},
        )

    async def _handle_recent_sms(self, chat_id: int) -> None:
        msgs = self.db.get_recent_messages(limit=10)
        if not msgs:
            await self.send_message(
                chat_id,
                "📭 No SMS received yet.",
                reply_markup=self._admin_kb(),
            )
            return

        lines = ["📩 <b>Recent 10 Incoming SMS</b>\n"]
        for m in msgs:
            otp_str = f"<code>{html.escape(m['otp'])}</code>" if m.get("otp") else "-"
            lines.append(
                f"• <b>{html.escape(m.get('source') or 'Unknown')}</b> | "
                f"<code>+{html.escape(m['number'])}</code> | OTP: {otp_str}"
            )
        await self.send_message(
            chat_id,
            "\n".join(lines),
            reply_markup=self._admin_kb(),
        )

    async def _process_set_limit(self, chat_id: int, text: str) -> None:
        parts = text.split()
        if len(parts) != 2 or not parts[0].lstrip("-").isdigit() or not parts[1].isdigit():
            await self.send_message(
                chat_id,
                "⚠️ Invalid format. Use: <code>User_ID Limit</code> (e.g. <code>123456789 5</code>)",
                reply_markup=self._admin_kb(),
            )
            return

        target_id = int(parts[0])
        limit_val = int(parts[1])
        if not 1 <= limit_val <= 15:
            await self.send_message(
                chat_id,
                "⚠️ Limit must be between <b>1</b> and <b>15</b>.",
                reply_markup=self._admin_kb(),
            )
            return

        updated = self.db.set_user_number_limit(target_id, limit_val)
        if not updated:
            await self.send_message(
                chat_id,
                f"⚠️ User <code>{target_id}</code> not found in database (user must /start the bot first).",
                reply_markup=self._admin_kb(),
            )
            return

        await self.send_message(
            chat_id,
            f"✅ Number limit for <code>{target_id}</code> set to <b>{limit_val}</b>.",
            reply_markup=self._admin_kb(),
        )

    async def _process_ban_toggle(self, chat_id: int, text: str) -> None:
        if not text.lstrip("-").isdigit():
            await self.send_message(
                chat_id,
                "⚠️ Invalid User ID.",
                reply_markup=self._admin_kb(),
            )
            return
        target_id = int(text)
        currently_banned = self.db.is_user_banned(target_id)
        updated = self.db.set_user_banned(target_id, not currently_banned)
        if not updated:
            await self.send_message(
                chat_id,
                f"⚠️ User <code>{target_id}</code> not found in database.",
                reply_markup=self._admin_kb(),
            )
            return
        status = "BANNED 🚫" if not currently_banned else "UNBANNED ✅"
        await self.send_message(
            chat_id,
            f"User <code>{target_id}</code> is now <b>{status}</b>.",
            reply_markup=self._admin_kb(),
        )

    async def _process_bulk_add(
        self,
        chat_id: int,
        body: str,
        reply_markup: dict[str, Any] | None = None,
    ) -> None:
        items: list[tuple[str, str]] = []
        for token in body.replace(",", "\n").splitlines():
            token = token.strip()
            if not token:
                continue
            if "|" in token:
                num, rname = token.split("|", 1)
                items.append((num.strip(), rname.strip()))
            else:
                for num in token.split():
                    items.append((num.strip(), "Unknown"))

        added = self.db.bulk_upsert_numbers(items)
        await self.send_message(
            chat_id,
            f"✅ Added/updated <b>{added}</b> numbers in pool.",
            reply_markup=reply_markup or self._admin_kb(),
        )

    async def _process_broadcast(self, admin_chat_id: int, text: str) -> None:
        user_ids = self.db.get_all_user_ids()
        sent = 0
        failed = 0
        for uid in user_ids:
            res = await self.send_message(uid, f"📢 <b>Announcement</b>\n\n{html.escape(text)}")
            if res and res.get("ok"):
                sent += 1
            else:
                failed += 1
        await self.send_message(
            admin_chat_id,
            f"✅ Broadcast complete: <b>{sent}</b> sent, <b>{failed}</b> failed.",
            reply_markup=self._admin_kb(),
        )

    async def _handle_all_user_ids(self, chat_id: int) -> None:
        users = self.db.list_all_users_basic()
        if not users:
            await self.send_message(chat_id, "👥 No users yet.", reply_markup=self._admin_kb())
            return

        lines = [f"🆔 <b>All User IDs ({len(users)} total)</b>\n"]
        for idx, u in enumerate(users[:60], start=1):
            uname = f"@{html.escape(u['username'])}" if u.get("username") else "-"
            name = html.escape(u.get("full_name") or "User")
            ban = " 🚫" if u.get("is_banned") else ""
            lines.append(f"{idx}. <code>{u['user_id']}</code> — {name} ({uname}){ban}")

        if len(users) > 60:
            lines.append(f"\n<i>Showing first 60 of {len(users)}. Full list attached as .txt below.</i>")

        await self.send_message(chat_id, "\n".join(lines), reply_markup=self._admin_kb())

        if len(users) > 60:
            tmp_path = os.path.join(tempfile.gettempdir(), "all_user_ids.txt")
            try:
                with open(tmp_path, "w", encoding="utf-8") as fh:
                    for idx, u in enumerate(users, start=1):
                        uname = f"@{u['username']}" if u.get("username") else "-"
                        fh.write(f"{idx}. {u['user_id']} | {u.get('full_name') or 'User'} ({uname})\n")
                await self.send_document(chat_id, tmp_path, caption=f"📄 All {len(users)} User IDs")
            finally:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass

    @staticmethod
    def _format_uptime(seconds: float) -> str:
        total = max(0, int(seconds))
        days, rem = divmod(total, 86400)
        hours, rem = divmod(rem, 3600)
        mins, secs = divmod(rem, 60)
        parts = []
        if days:
            parts.append(f"{days}d")
        if hours or days:
            parts.append(f"{hours}h")
        parts.append(f"{mins}m {secs}s")
        return " ".join(parts)

    async def _handle_success_rates(self, chat_id: int) -> None:
        rows = self.db.get_country_success_rates(hours=24, limit=25)
        if not rows:
            await self.send_message(
                chat_id,
                "📈 <b>Country Success Rate (Last 24h)</b>\n\nNo number requests recorded in the last 24 hours.",
                reply_markup=self._admin_kb(),
            )
            return
        prov_icon = {"mk": "⚡", "miahsms": "🔹", "stex": "💠", "voltx": "❇️", "ivas": "🔸"}
        lines = [
            "📈 <b>Country Success Rate (Last 24h)</b>",
            "<i>⚡MK | 🔹MiahSMS | 💠StexSMS | ❇️VoltxSMS | 🔸IVAS</i>\n",
        ]
        for r in rows:
            pct = float(r["rate_pct"])
            dot = "🟢" if pct >= 30.0 else ("🟡" if pct >= 10.0 else "🔴")
            p_ic = prov_icon.get(str(r["provider"]).lower(), "⚡")
            flag, c_disp = format_country_with_flag(r["country"], r["range_code"])
            lines.append(
                f"{dot} {p_ic} {html.escape(c_disp)} (<code>{html.escape(r['range_code'])}</code>) — "
                f"<b>{pct:g}%</b> ({r['otps']}/{r['taken']})"
            )
        await self.send_message(
            chat_id,
            "\n".join(lines),
            reply_markup=self._admin_kb(),
        )

    async def _handle_stats(self, chat_id: int) -> None:
        stats = self.db.get_stats()
        maint = "ON" if self._is_maintenance() else "OFF"
        uptime_str = self._format_uptime(time.monotonic() - self._started_at)
        if getattr(self.db, "sync_pending", False):
            sync_str = "⏳ Syncing to Supabase..."
        elif getattr(self.db, "last_sync_at", 0):
            sync_str = "✅ Supabase Saved " + datetime.datetime.fromtimestamp(self.db.last_sync_at, tz=BDT_TZ).strftime("%I:%M:%S %p BDT")
        else:
            sync_str = "✅ Supabase Connected"
        await self.send_message(
            chat_id,
            (
                "📊 <b>Bot Stats</b>\n"
                f"• Live Uptime: <code>{uptime_str}</code>\n"
                f"• {sync_str}\n"
                f"• Maintenance: <b>{maint}</b>\n"
                f"• Total Users: <b>{stats['total_users']}</b>\n"
                f"• Total Numbers: <b>{stats['total_numbers']}</b>\n"
                f"• Available: <b>{stats['available_numbers']}</b>\n"
                f"• Currently Assigned: <b>{stats['assigned_numbers']}</b>\n"
                f"• Used (Burned): <b>{stats['used_numbers']}</b>\n"
                f"• Total SMS Received: <b>{stats['total_messages']}</b>\n"
                f"• Total Earnings: <b>৳{stats['earned_bdt']:.2f}</b> (<code>${stats['earned_usd']:.5f}</code>)"
            ),
            reply_markup=self._admin_kb(),
        )

    async def _handle_sync(self, chat_id: int) -> None:
        if not self.mk.is_configured:
            await self.send_message(
                chat_id,
                "⚠️ Set <code>MK_API_KEY</code> in <code>.env</code> first.",
                reply_markup=self._admin_kb(),
            )
            return

        try:
            who = await self.mk.whoami()
            acc = await self.mk.access_list(limit=500)
            items = self._extract_items(acc)
            rate_limit = who.get("rate_limit", "-")
            await self.send_message(
                chat_id,
                (
                    "✅ <b>MK Network API Connected</b>\n"
                    f"• Rate Limit: <code>{html.escape(str(rate_limit))}</code>\n"
                    f"• Available Ranges: <b>{len(items)}</b>"
                ),
                reply_markup=self._admin_kb(),
            )
        except MKNetworkError as exc:
            await self.send_message(
                chat_id,
                f"❌ MK API error ({exc.status_code}): <code>{html.escape(exc.message)}</code>",
                reply_markup=self._admin_kb(),
            )
