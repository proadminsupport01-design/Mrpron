"""Telegram Bot runner + OTP polling + health server."""

from __future__ import annotations

import asyncio
import datetime
import logging
import os
from contextlib import asynccontextmanager
from typing import Any

import httpx
from dotenv import load_dotenv
from fastapi import FastAPI, HTTPException, Request

from bot_logic import (
    TelegramBotHandler,
    otp_group_inline_keyboard,
    radar_group_inline_keyboard,
    user_otp_inline_keyboard,
)
from db import BotDatabase
from formatter import (
    _infer_radar_service,
    extract_otp,
    format_otp_group_message,
    format_radar_feed_message,
    format_user_otp_message,
    is_masked_otp_placeholder,
    public_safe_text,
    resolve_otp_from_fields,
    strip_range_prefix,
)
from ivas_client import IVASError
from miahsms_client import MiahSMSError
from mk_catalog import country_for_range, format_country_with_flag, get_default_user_rate, get_rate_for_number
from mk_client import MKNetworkError
from stex_client import StexSMSError

load_dotenv()

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
)
# Prevent httpx from logging full Telegram Bot API URLs (which contain the bot token)
logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("httpcore").setLevel(logging.WARNING)
logger = logging.getLogger("mk-telegram-bot")

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_LOG_CHAT_ID = os.getenv("TELEGRAM_LOG_CHAT_ID", "").strip()
TELEGRAM_THREAD_ID = os.getenv("TELEGRAM_THREAD_ID", "").strip()
AUTO_REMOVE_UNUSED_MINUTES = int(os.getenv("AUTO_REMOVE_UNUSED_MINUTES", "60"))
MK_POLL_INTERVAL_SECONDS = float(os.getenv("MK_POLL_INTERVAL_SECONDS", "1.0"))
DB_PATH = os.getenv("DB_PATH", "bot.db").strip()

db = BotDatabase(DB_PATH)


def _provider_rate(range_code: str = "", number: str = "") -> tuple[float, float]:
    """Provider payout: live API-captured rate first, static table fallback."""
    live = db.get_provider_rate(range_code, number)
    if live > 0:
        return live, round(live / 100.0, 5)
    return get_rate_for_number(range_code, number)


def _user_otp_text(payload, **kw):
    """User OTP card; admin Text Edit OTP header prepended only if set."""
    text, otp = format_user_otp_message(payload, **kw)
    custom = (db.get_setting("text_custom:otp", "") or "").strip()
    if custom:
        import html as _html
        data = payload.get("data") or payload
        svc = str(data.get("source") or "")
        header = _html.escape(custom).replace("{service}", _html.escape(svc))
        text = header + "\n" + text
    return text, otp


def _digits_only(v) -> str:
    d="".join(ch for ch in str(v or "") if ch.isdigit())
    return d[2:] if d.startswith("00") and len(d)>9 else d

def _looks_like_otp_item(x) -> bool:
    """Dict carrying a number / code / SMS-ish field (any nesting)."""
    if not isinstance(x, dict) or not x:
        return False
    for k, v in x.items():
        key = "".join(ch for ch in str(k).lower() if ch.isalnum())
        if any(t in key for t in ("number", "phone", "msisdn", "mobile",
                                  "otp", "code", "sms", "message", "range")):
            if v not in (None, "", [], {}):
                return True
        if isinstance(v, dict) and _looks_like_otp_item(v):
            return True
    return False

def _2oo9_items(res, *keys):
    # Known envelope keys first (unchanged behaviour), then a generic
    # search: Prime 2027-01-01 STEX had a provider update and codes
    # stopped entirely, so a renamed envelope key must not silently
    # yield zero items. Generic fallback = first list of OTP-shaped
    # dicts found anywhere in the response (depth-capped).
    if isinstance(res, list): return [x for x in res if isinstance(x,dict)]
    if not isinstance(res,dict): return []
    pools=[res, res.get("data")]
    for pool in pools:
        if isinstance(pool,list): return [x for x in pool if isinstance(x,dict)]
        if isinstance(pool,dict):
            for k in keys+("otps","hits","items","results","data","messages"):
                v=pool.get(k)
                if isinstance(v,list): return [x for x in v if isinstance(x,dict)]
                if isinstance(v,dict):
                    for kk in keys+("otps","hits","items","results"):
                        if isinstance(v.get(kk),list): return [x for x in v[kk] if isinstance(x,dict)]
    found: list = []
    def _walk(node, depth=0):
        if found or depth > 5:
            return
        if isinstance(node, list):
            dicts = [x for x in node if isinstance(x, dict)]
            if dicts and any(_looks_like_otp_item(x) for x in dicts):
                found.extend(dicts)
                return
            for v in node:
                _walk(v, depth + 1)
        elif isinstance(node, dict):
            for v in node.values():
                _walk(v, depth + 1)
                if found:
                    return
    _walk(res)
    return found

def _first_field(item,*keys):
    # Top level first (unchanged), then nested dicts: a provider
    # update may nest number/id/time under data/request/etc.
    if not isinstance(item, dict):
        return ""
    for k in keys:
        v=item.get(k)
        if v not in (None,""): return v
    for v in item.values():
        if isinstance(v, dict):
            got = _first_field(v, *keys)
            if got not in (None, ""):
                return got
    return ""

def _item_number(item) -> str:
    """Assigned number from an item, any number-like field/nesting."""
    raw = _first_field(item, "number", "full_number", "no_plus_number",
                       "phone", "msisdn", "mobile", "phone_number",
                       "virtual_number", "assigned_number", "num")
    if _digits_only(raw):
        return _digits_only(raw)
    best = ""
    def _walk(node):
        nonlocal best
        if best or not isinstance(node, dict):
            return
        for k, v in node.items():
            key = "".join(ch for ch in str(k).lower() if ch.isalnum())
            if isinstance(v, (str, int)) and any(
                    t in key for t in ("number", "phone", "msisdn", "mobile")):
                d = _digits_only(v)
                if 7 <= len(d) <= 15:
                    best = d
                    return
            if isinstance(v, dict):
                _walk(v)
    _walk(item if isinstance(item, dict) else {})
    return best

def _item_key_paths(item, limit=40) -> list[str]:
    """Nested key paths for diagnostics (shape proof in Live Log)."""
    out: list[str] = []
    def _walk(node, prefix=""):
        if len(out) >= limit or not isinstance(node, dict):
            return
        for k, v in node.items():
            path = f"{prefix}{k}"
            out.append(path)
            if isinstance(v, dict):
                _walk(v, path + ".")
            elif isinstance(v, list) and v and isinstance(v[0], dict):
                _walk(v[0], path + "[].")
    _walk(item if isinstance(item, dict) else {})
    return out[:limit]

# Provider items may carry a masked code field (000000) in one key and the
# full SMS in another (Prime 2026-12-23 Voltx panel copy). Collect every
# code/message-shaped field, nested dicts included, and let the formatter
# prefer the full SMS; a masked placeholder alone means retry, not deliver.
# Keys are compared with punctuation removed, so smsText / sms_text /
# SMS-Text all match. VoltxFast 2027-01-01: a Voltx code took ~3 min
# because the full SMS was not found under a known key (masked 000000
# only, correctly withheld). Wider key sets + any SMS-shaped string
# value below, so an unknown/renamed field cannot hide the full SMS.
def _norm_key(k) -> str:
    return "".join(ch for ch in str(k or "").lower() if ch.isalnum())

_OTP_CODE_KEYS = {_norm_key(k) for k in (
    "otp", "otp_code", "code", "verification_code", "verify_code", "pin",
    "masked_otp", "otp_masked", "display_code", "otp_value", "real_otp",
    "actual_otp", "full_otp", "otp_digits", "security_code", "auth_code",
    "confirmation_code", "login_code", "passcode", "one_time_code",
    "otp_number", "code_value", "sms_code", "message_code")}
_OTP_MSG_KEYS = {_norm_key(k) for k in (
    "message", "sms", "text", "full_sms", "full_message", "body",
    "otp_message", "sms_text", "content", "copy", "copy_text",
    "copied_text", "raw", "raw_sms", "sms_body", "msg", "description",
    "details", "detail", "note", "remark", "full_text", "message_text",
    "sms_message", "otp_text", "text_message", "caption", "info",
    "sms_content", "message_body", "original_message", "raw_message",
    "full", "payload_text", "notification", "alert_text")}
# Never treat these values as SMS text in the any-string scan.
_OTP_SKIP_KEYS = {_norm_key(k) for k in (
    "number", "full_number", "no_plus_number", "phone", "msisdn",
    "mobile", "range", "range_code", "range_name", "service", "sid",
    "service_name", "source", "sender", "time", "timestamp", "date",
    "created_at", "received_at", "id", "otp_id", "sms_id", "message_id",
    "country", "operator", "status", "url", "link", "username", "name")}

def _looks_like_sms(text: str) -> bool:
    """SMS-shaped string: words + a real code extract_otp can read."""
    t = str(text or "").strip()
    if len(t) < 15 or " " not in t:
        return False
    if sum(ch.isalpha() for ch in t) < 8:
        return False
    return extract_otp(t) is not None

def _otp_fields(item):
    code_vals, msg_vals = [], []
    def _walk(node):
        if isinstance(node, dict):
            for k, v in node.items():
                key = _norm_key(k)
                if isinstance(v, (str, int)) and str(v).strip():
                    if key in _OTP_CODE_KEYS:
                        code_vals.append(v)
                    elif key in _OTP_MSG_KEYS:
                        msg_vals.append(v)
                    elif key not in _OTP_SKIP_KEYS and isinstance(v, str) \
                            and _looks_like_sms(v):
                        # Unknown/renamed field carrying the full SMS.
                        msg_vals.append(v)
                if isinstance(v, (dict, list)):
                    _walk(v)
        elif isinstance(node, list):
            for v in node:
                _walk(v)
    _walk(item)
    return code_vals, msg_vals

def _resolve_item_otp(item, extra_code=(), extra_msg=()):
    code_vals, msg_vals = _otp_fields(item if isinstance(item, dict) else {})
    return resolve_otp_from_fields(list(extra_code) + code_vals,
                                   list(extra_msg) + msg_vals)

def _match_request(num, reqs):
    nd=_digits_only(num)
    if not nd: return None
    exact=[r for r in reqs if _digits_only(r.get("number"))==nd]
    if exact: return exact[0]
    # Provider may return local form without country code (or assignment
    # stored that way). Suffix match only when unambiguous and long enough.
    cand=[]
    for r in reqs:
        rd=_digits_only(r.get("number"))
        if len(nd)>=7 and len(rd)>=7 and (nd.endswith(rd) or rd.endswith(nd)):
            cand.append(r)
    owners={int(r["user_id"]) for r in cand}
    return cand[0] if cand and len(owners)==1 else None

# Prime 2026-12-24: IVAS code dhuklei age user inbox, tarpor OTP group.
# Group/console send must never race or block the assigned user's code.
_otp_group_tasks: set[asyncio.Task[Any]] = set()


def _schedule_otp_group(coro) -> asyncio.Task[Any]:
    task = asyncio.create_task(coro)
    _otp_group_tasks.add(task)
    task.add_done_callback(_otp_group_tasks.discard)
    return task


async def _deliver_user_first_then_group(user_coro, group_coro=None,
                                         semaphore=None):
    """Await the user inbox send first; only then start the group send.

    The group send runs as a retained background task so a slow/429
    group post cannot block this or the next user's OTP. If the user
    send raises, the group copy is still queued afterwards and the
    original error propagates to the caller's existing handling.
    """
    group_task = None
    try:
        await user_coro
    finally:
        if group_coro is not None:
            if semaphore is None:
                group_task = _schedule_otp_group(group_coro)
            else:
                async def _group_under_semaphore():
                    async with semaphore:
                        await group_coro
                group_task = _schedule_otp_group(_group_under_semaphore())
    return group_task


def _clog_event(bot, prov, status, number="", wait_s=None, reason="",
                key=None) -> None:
    """📜 Code Log event (admin API Control page, in-memory only).

    Every provider records delivered / waiting / error events so a
    late code on any API is visible in API Control (Prime 2027-01-01).
    Never stores a full code or full number (recorder keeps last 4)."""
    try:
        fn = getattr(bot, "_code_log_record", None)
        if fn:
            fn(prov, status, number=number, wait_s=wait_s,
               reason=reason, key=key)
    except Exception:
        pass


def _clog_wait_assignment(req_info) -> float:
    """Wait seconds from assignment (request created_at) to now."""
    import time as _t
    try:
        return max(0.0, _t.time() - float(
            (req_info or {}).get("created_at") or _t.time()))
    except Exception:
        return 0.0


async def _auto_cleanup_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Periodically auto-remove unused numbers, auto-hide dead ranges, and weekly-clean logs/cache (>7 days)."""
    while not stop_event.is_set():
        try:
            timer_min = int(float(db.get_setting("number_timer_minutes", "60") or 60))
        except ValueError:
            timer_min = 60
        if timer_min > 0:
            # Prime 2026-12-21: no separate expired text messages (hijibiji).
            # The card's SESSION EXPIRED button already shows expiry; release silently.
            db.release_expired_assignments(timer_min)
        else:
            # Timer OFF: changed-away watchers still stop after 120 min.
            db.release_expired_watchers(120)
        if AUTO_REMOVE_UNUSED_MINUTES > 0:
            removed = db.cleanup_unused_numbers(AUTO_REMOVE_UNUSED_MINUTES)
            if removed:
                logger.info("Auto-removed %d unused numbers older than %d min", removed, AUTO_REMOVE_UNUSED_MINUTES)
        cleaned = db.cleanup_old_logs(days=7)
        if cleaned:
            logger.info("Weekly auto-clean removed %d old log/cache rows (>7 days)", cleaned)
        if bot._is_dead_guard_enabled():
            try:
                dead_list = await asyncio.to_thread(db.find_dead_ranges, 35, 12)
                if dead_list:
                    hide_codes = [d["hide_code"] for d in dead_list]
                    await asyncio.to_thread(db.set_ranges_hidden, hide_codes, True)
                    if bot.admin_ids:
                        lines = ["🧹 <b>Dead Range Auto-Hidden (0 OTPs / 35+ numbers)</b>\n"]
                        for d in dead_list[:10]:
                            _, c_disp = format_country_with_flag(d["country"], d["range_code"])
                            lines.append(
                                f"• <b>{c_disp}</b> (<code>{d['range_code']}</code>) — 0/{d['taken']} OTP"
                            )
                        lines.append("\n<i>Restore anytime from Admin Panel → Hide / Show.</i>")
                        await bot._notify_admins("\n".join(lines))
            except Exception as exc:
                logger.warning("Dead range guard error: %s", exc)
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=60)
        except asyncio.TimeoutError:
            pass


async def _mk_status_poll_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Poll POST /check/status every 2s in parallel batches for 1000+ active users."""
    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None
    mk_sem = asyncio.Semaphore(5)
    tg_sem = asyncio.Semaphore(25)
    _mk_masked_logged: set[str] = set()

    async def _poll_chunk(chunk: list[int]) -> list[dict[str, Any]]:
        async with mk_sem:
            data = await bot.mk.check_status(chunk)
            return data.get("results") or []

    async def _deliver_otp(req_info: dict[str, Any], item: dict[str, Any], m: dict[str, Any]) -> None:
        sms_id = str(m.get("sms_id") or "")
        # Full SMS wins over a masked code field; masked-only = retry next
        # poll (do not mark seen, never deliver 000000 as the code).
        otp, full_sms = _resolve_item_otp(m)
        if not otp and (is_masked_otp_placeholder(m.get("otp_code"))
                        or is_masked_otp_placeholder(m.get("full_sms"))):
            if sms_id and sms_id not in _mk_masked_logged:
                _mk_masked_logged.add(sms_id)
                if len(_mk_masked_logged) > 500: _mk_masked_logged.clear()
                logger.warning("mk otp masked-only, waiting for full sms keys=%s", sorted(m.keys()))
                _clog_event(bot, "mk", "masked",
                            number=str(req_info.get("number") or ""),
                            key=f"mk:{sms_id}")
            return
        if not await asyncio.to_thread(db.mark_sms_id_seen, sms_id):
            return
        num = str(item.get("full_number") or item.get("number") or req_info["number"]).lstrip("+")
        country = str(item.get("country") or req_info["country"])
        svc = str(req_info["service_name"] or "Service")

        range_code = str(req_info.get("range_code", "") or "")
        rate_bdt, rate_usd = _provider_rate(range_code, num)
        global_pct_raw = db.get_setting("global_rate_pct", "off").strip().lower()
        if global_pct_raw not in ("", "off"):
            try:
                default_user_bdt = round(rate_bdt * float(global_pct_raw) / 100.0, 2)
            except ValueError:
                default_user_bdt = get_default_user_rate(range_code, num)
        else:
            default_user_bdt = get_default_user_rate(range_code, num)
        base_earn = db.get_effective_user_rate(range_code, default_user_bdt, num, service_name=svc, country_name=country)
        user_mult = db.get_user_rate_multiplier(int(req_info["user_id"]))
        user_earn = round(base_earn * user_mult, 2)

        payload = {
            "source": svc,
            "number": num,
            "range_name": country,
            "message": full_sms or str(otp or ""),
        }
        # Save first so the circled counter (❶ ❷ ❸…) includes this code.
        code_count = await asyncio.to_thread(
            db.save_message,
            number=num,
            source=svc,
            message=full_sms or f"OTP: {otp or ''}",
            otp=otp,
            received_at=str(m.get("received_at") or ""),
            range_name=country,
            rate_bdt=rate_bdt,
            rate_usd=rate_usd,
            user_id=int(req_info["user_id"]),
            user_earned_bdt=user_earn,
            provider="mk",
        )
        user_text, user_otp = _user_otp_text(payload, code_count=code_count, show_flag=db.get_setting("country_flag_enabled", "on") != "off", box_style=db.get_setting("box_style_enabled", "off") == "on")
        final_otp = otp or user_otp

        _mk_user_ok = []
        async def _send_user() -> None:
            try:
                await bot.send_message(
                    req_info["user_id"],
                    user_text,
                    reply_markup=user_otp_inline_keyboard(final_otp, added_tk=user_earn),
                )
                _mk_user_ok.append(True)
            except Exception as exc:
                logger.warning("Failed to deliver OTP to user %s: %s", req_info["user_id"], exc)

        async def _send_group() -> None:
            if TELEGRAM_LOG_CHAT_ID and bot._is_mk_console_enabled() and db.get_setting("otp_group_enabled", "on") != "off":
                try:
                    group_text, _ = format_otp_group_message(payload)
                    group_markup = otp_group_inline_keyboard(final_otp, bot.bot_username)
                    await bot.send_message(
                        TELEGRAM_LOG_CHAT_ID,
                        group_text,
                        reply_markup=group_markup,
                        message_thread_id=thread_id,
                    )
                except Exception as exc:
                    logger.warning("Failed to deliver OTP to group %s: %s", TELEGRAM_LOG_CHAT_ID, exc)

        async with tg_sem:
            await _deliver_user_first_then_group(
                _send_user(), _send_group(), semaphore=tg_sem)
        if _mk_user_ok:
            _clog_event(bot, "mk", "delivered", number=num,
                        wait_s=_clog_wait_assignment(req_info),
                        key=f"mk:{sms_id}" if sms_id else None)
        else:
            _clog_event(bot, "mk", "error", number=num,
                        reason="user send failed")
        user_earn = await bot.apply_lucky_code(int(req_info["user_id"]), user_earn)
        await bot.notify_withdraw_unlocked(int(req_info["user_id"]), user_earn)

    while not stop_event.is_set():
        active_reqs = await asyncio.to_thread(db.get_active_mk_requests)
        if active_reqs:
            mk_reqs = [r for r in active_reqs if (r.get("provider") or "mk") == "mk"]

            if mk_reqs and bot.mk.is_configured:
                req_map = {int(r["request_id"]): r for r in mk_reqs}
                all_ids = list(req_map.keys())
                chunks = [all_ids[i : i + 100] for i in range(0, len(all_ids), 100)]
                try:
                    chunk_results = await asyncio.gather(*(_poll_chunk(c) for c in chunks))
                    results = [item for sub in chunk_results for item in sub]
                    deliver_tasks: list[asyncio.Task[None]] = []

                    for item in results:
                        req_id = int(item.get("request_id", 0))
                        req_info = req_map.get(req_id)
                        if not req_info:
                            continue

                        status = str(item.get("status") or "pending")
                        if status in ("expired", "not_found"):
                            db.update_mk_request_status(req_id, status)
                            card_msg_id = int(req_info.get("card_message_id") or 0)
                            if (
                                status == "expired"
                                and req_info["status"] != "expired"
                                and card_msg_id > 0
                                and not db.card_has_received_otp(req_info["user_id"], card_msg_id)
                            ):
                                card_reqs = db.get_mk_requests_by_card(req_info["user_id"], card_msg_id)
                                all_done = all(r["status"] in ("expired", "not_found") for r in card_reqs) if card_reqs else True
                                if all_done:
                                    nums_for_card = card_reqs or [req_info]
                                    bot._stop_live_timer(int(req_info["user_id"]), card_msg_id)
                                    deliver_tasks.append(
                                        asyncio.create_task(
                                            bot._edit_message_text_raw(
                                                req_info["user_id"],
                                                card_msg_id,
                                                bot._live_expired_text(),
                                                reply_markup=bot._live_expired_markup(
                                                    [str(cr["number"]) for cr in nums_for_card],
                                                    (bot._live_cards.get(
                                                        (int(req_info["user_id"]), card_msg_id)) or {}).get("markup")),
                                            )
                                        )
                                    )
                            continue

                        if status != req_info["status"]:
                            db.update_mk_request_status(req_id, status)

                        messages = item.get("messages") or []
                        if not messages and (item.get("otp_code") or item.get("full_sms")):
                            messages = [{
                                "sms_id": f"req:{req_id}:{item.get('otp_code') or item.get('full_sms')}",
                                "otp_code": item.get("otp_code") or "",
                                "full_sms": item.get("full_sms") or "",
                                "received_at": item.get("received_at") or "",
                            }]

                        for m in messages:
                            deliver_tasks.append(asyncio.create_task(_deliver_otp(req_info, item, m)))

                    if deliver_tasks:
                        await asyncio.gather(*deliver_tasks, return_exceptions=True)

                except MKNetworkError as exc:
                    _pend = str(mk_reqs[0].get("number") or "") if mk_reqs else ""
                    if exc.status_code == 429:
                        logger.warning("MK /check/status rate-limited (429); backing off 8s")
                        _clog_event(bot, "mk", "error", number=_pend,
                                    reason="rate limited (429)")
                        await asyncio.sleep(8)
                    else:
                        logger.warning("MK /check/status error (%s): %s", exc.status_code, exc.message)
                        _clog_event(bot, "mk", "error", number=_pend,
                                    reason=f"HTTP {exc.status_code}")
                except Exception as exc:
                    logger.exception("Unexpected MK poll error: %s", exc)
                    _clog_event(bot, "mk", "error",
                                number=str(mk_reqs[0].get("number") or "") if mk_reqs else "",
                                reason=type(exc).__name__)

        try:
            await asyncio.wait_for(stop_event.wait(), timeout=max(1.0, MK_POLL_INTERVAL_SECONDS))
        except asyncio.TimeoutError:
            pass


async def _mk_monitor_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Monitor MK /access_list every 2 min, sync live catalog, and notify ADMIN_IDS with clean cards."""
    prev_ranges: dict[str, dict[str, Any]] | None = None
    last_api_error: int | None = None

    while not stop_event.is_set():
        if bot._is_mk_console_enabled():
            try:
                acc = await bot.mk.access_list(limit=500)
                items = bot._extract_items(acc)
                if items:
                    db.sync_mk_ranges(items)

                curr_ranges: dict[str, dict[str, Any]] = {}
                for it in items:
                    rng = str(it.get("range") or it.get("range_code") or "").strip()
                    if not rng:
                        continue
                    curr_ranges[rng] = {
                        "country": str(it.get("country") or "Unknown").strip(),
                        "health": str(it.get("health") or it.get("status") or "unknown").strip(),
                        "services": it.get("services") or it.get("platforms") or "All Platforms",
                    }

                if last_api_error is not None and bot.admin_ids:
                    await bot._notify_admins("✅ <b>Prime API is back online!</b>")
                    last_api_error = None

                if prev_ranges is not None and bot.admin_ids:
                    added = [r for r in curr_ranges if r not in prev_ranges]
                    removed = [r for r in prev_ranges if r not in curr_ranges]
                    upgraded = [
                        r for r, info in curr_ranges.items()
                        if r in prev_ranges
                        and "excellent" in info["health"].lower()
                        and "excellent" not in prev_ranges[r]["health"].lower()
                    ]

                    blocks: list[str] = []
                    if added:
                        blocks.append("🆕 <b>NEW RANGE ADDED (Auto-added to User Menu & Hide/Show)</b>")
                        for r in added[:10]:
                            info = curr_ranges[r]
                            _, c_disp = format_country_with_flag(info["country"], r)
                            svcs = info["services"]
                            if isinstance(svcs, list):
                                svcs = ", ".join(str(s) for s in svcs)
                            blocks.append(
                                f"• <b>{c_disp}</b> (<code>{r}</code>)\n"
                                f"  <i>Services: {svcs} | Health: {info['health']}</i>"
                            )

                    if upgraded:
                        blocks.append("\n🔥 <b>NOW EXCELLENT (Real-Time)</b>")
                        for r in upgraded[:10]:
                            info = curr_ranges[r]
                            _, c_disp = format_country_with_flag(info["country"], r)
                            blocks.append(f"• <b>{c_disp}</b> (<code>{r}</code>)")

                    if removed:
                        blocks.append("\n❌ <b>RANGE REMOVED (Auto-removed from User Menu)</b>")
                        for r in removed[:10]:
                            old_info = prev_ranges[r]
                            _, c_disp = format_country_with_flag(old_info["country"], r)
                            blocks.append(f"• <b>{c_disp}</b> (<code>{r}</code>)")

                    if blocks:
                        msg = (
                            "╔══════════════════════╗\n"
                            "  🔔 <b>PRIME NETWORK UPDATE</b>\n"
                            "╚══════════════════════╝\n\n"
                            + "\n".join(blocks)
                        )
                        await bot._notify_admins(msg)

                prev_ranges = curr_ranges

            except MKNetworkError as exc:
                if exc.status_code >= 500:
                    bot._mk_consecutive_failures += 1
                    if bot._mk_consecutive_failures >= 2 and await bot.trigger_mk_failover(f"HTTP {exc.status_code}"):
                        last_api_error = exc.status_code
                        continue
                if exc.status_code in (401, 403, 500, 502, 503, 504) and exc.status_code != last_api_error:
                    last_api_error = exc.status_code
                    if bot.admin_ids:
                        await bot._notify_admins(
                            f"⚠️ <b>Prime API Alert ({exc.status_code})</b>\n"
                            f"<code>{exc.message}</code>"
                        )
            except Exception as exc:
                logger.warning("MK monitor loop error: %s", exc)
        elif db.get_setting("api_failover_active", "0") == "1" and bot._is_failover_enabled():
            # Probe MK periodically while in failover mode; auto-restore when MK recovers
            try:
                probe = await bot.mk.access_list(limit=10)
                if bot._extract_items(probe):
                    db.set_setting("api_mk_number_enabled", "on")
                    db.set_setting("api_failover_active", "0")
                    bot._mk_consecutive_failures = 0
                    last_api_error = None
                    if bot.admin_ids:
                        await bot._notify_admins(
                            "✅ <b>MK Network Back Online!</b>\n"
                            "Auto-switched back from MiahSMS to <b>MK Network</b>."
                        )
            except MKNetworkError:
                pass
            except Exception as exc:
                logger.debug("MK failover probe error: %s", exc)

        try:
            await asyncio.wait_for(stop_event.wait(), timeout=120)
        except asyncio.TimeoutError:
            pass


def _is_radar_item_fresh(it: dict[str, Any], max_age_seconds: int = 30) -> bool:
    """Return True unless an explicit relative age string shows the item is older than max_age_seconds."""
    import re

    for key in ("ago", "time_ago", "age"):
        val = str(it.get(key) or "").strip().lower()
        if not val:
            continue
        m_sec = re.search(r"(\d+)\s*s", val)
        if m_sec and "min" not in val:
            return int(m_sec.group(1)) <= max_age_seconds
        if any(unit in val for unit in ("m", "min", "h", "hour", "d", "day")):
            return False
    return True


async def _mk_radar_forward_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Forward only fresh (<=5s) MK /radar live OTP feed items to TELEGRAM_LOG_CHAT_ID every 5s."""
    from collections import OrderedDict
    import hashlib
    import time

    seen_radar: OrderedDict[str, None] = OrderedDict()
    recent_demo_codes: OrderedDict[str, None] = OrderedDict()
    last_sent_combo: dict[tuple[str, str], float] = {}
    seeded = False
    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None

    while not stop_event.is_set():
        if bot._is_mk_console_enabled():
            # Group forwarding is optional; Live Radar recording runs whenever MK is ON.
            forward_to_group = bool(TELEGRAM_LOG_CHAT_ID) and db.get_setting("radar_group_enabled", "on") != "off"
            try:
                radar_data = await bot.mk.radar(limit=20, charts=False)
                items = bot._extract_items(radar_data)
                new_items: list[dict[str, Any]] = []

                for it in items:
                    raw_id = str(it.get("id") or it.get("sms_id") or "").strip()
                    if not raw_id:
                        ts_val = it.get("received_at") or it.get("created_at") or it.get("timestamp") or ""
                        sig = f"{it.get('range')}|{it.get('sender') or it.get('service')}|{it.get('message') or it.get('full_sms')}|{ts_val}"
                        raw_id = hashlib.sha256(sig.encode("utf-8")).hexdigest()[:24]

                    if raw_id in seen_radar:
                        continue
                    seen_radar[raw_id] = None
                    while len(seen_radar) > 1000:
                        seen_radar.popitem(last=False)
                    if seeded and _is_radar_item_fresh(it, max_age_seconds=30):
                        new_items.append(it)

                # Record every fresh MK feed OTP for Live Radar (so e.g. Instagram codes seen in the
                # OTP group also appear in Live Radar and in Auto Smart Routing live activity).
                for it in new_items:
                    try:
                        rng_val = str(it.get("range") or it.get("range_code") or it.get("range_name") or "").strip()
                        sms_val = str(it.get("message") or it.get("full_sms") or it.get("sms") or "")
                        num_val = str(it.get("number") or it.get("masked_number") or "").strip()
                        # Prefer the range code (e.g. 26136XXX); masked numbers like 26136***12 break prefix math
                        rec_num = rng_val if any(ch.isdigit() for ch in rng_val) else num_val
                        if rec_num:
                            # EgressFix: Live Radar only, in memory of this
                            # running bot (no radar_hits row / Supabase).
                            db.add_console_hit(
                                _infer_radar_service(it, sms_val),
                                rec_num,
                                str(it.get("country") or rng_val or "Unknown"),
                                "mk",
                            )
                    except Exception as rec_exc:
                        logger.debug("radar hit record failed: %s", rec_exc)

                if not seeded:
                    seeded = True
                elif forward_to_group:
                    now_mono = time.monotonic()
                    sent_this_tick: set[tuple[str, str]] = set()
                    for it in reversed(new_items):
                        svc = str(it.get("sender") or it.get("source") or it.get("service") or "SMS").strip()
                        rng = str(it.get("range") or it.get("range_code") or "-").strip()
                        combo = (rng.lower(), svc.lower())
                        # Relaxed anti-repeat: max 1 card per (range, service) every 20s
                        if combo in sent_this_tick or (now_mono - last_sent_combo.get(combo, 0.0) < 20.0):
                            continue
                        sent_this_tick.add(combo)
                        last_sent_combo[combo] = now_mono

                        text, demo_otp = format_radar_feed_message(it, recent_codes=recent_demo_codes)
                        markup = otp_group_inline_keyboard(demo_otp or None, bot.bot_username)
                        await bot.send_message(
                            TELEGRAM_LOG_CHAT_ID,
                            text,
                            reply_markup=markup,
                            message_thread_id=thread_id,
                        )
                        await asyncio.sleep(0.3)

            except MKNetworkError as exc:
                if exc.status_code == 429:
                    await asyncio.sleep(15)
            except Exception as exc:
                logger.warning("MK radar forward error: %s", exc)

        try:
            await asyncio.wait_for(stop_event.wait(), timeout=5)
        except asyncio.TimeoutError:
            pass


async def _daily_midnight_report_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Send daily OTP, payout & profit report to Admins every night at 12:00 AM BDT (UTC+6)."""
    bdt = datetime.timezone(datetime.timedelta(hours=6))
    while not stop_event.is_set():
        try:
            now_bdt = datetime.datetime.now(bdt)
            if now_bdt.hour == 0 and now_bdt.minute < 15:
                yest_date = str((now_bdt - datetime.timedelta(days=1)).date())
                if db.get_setting("last_daily_report_bdt_date", "") != yest_date:
                    day_end = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
                    day_start = day_end - 86400
                    await bot.send_midnight_daily_report(yest_date, day_start, day_end)
                    db.set_setting("last_daily_report_bdt_date", yest_date)
        except Exception as exc:
            logger.warning("Daily midnight report error: %s", exc)
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=30)
        except asyncio.TimeoutError:
            pass



# ---- EgressFix 2026-12-27 (Prime: "console er hiseb korbe na") ----
# Console SMS = panel feed SMS on a number no bot user holds. They still go
# to the OTP group instantly, but are NOT saved/counted (no messages /
# radar_hits / deliveries / seen rows -> nothing sent to Supabase). Group
# dedupe is in memory; the last keys are handed to the next container at
# shutdown. First poll after a start: a console SMS not already forwarded
# goes to the group only if it is fresh (<=5 min), so a restart never
# re-posts an old feed.
_CONSOLE_PRIMED: dict[str, bool] = {}
_CONSOLE_FRESH_S = 300


def _console_ts_fresh(val: Any, max_age: int = _CONSOLE_FRESH_S) -> bool:
    """True if a panel timestamp is within max_age seconds of now. Naive
    times may be UTC or Bangladesh time: fresh if either reading is."""
    import time as _t
    now = _t.time()
    if val in (None, ""):
        return False
    try:
        f = float(str(val).strip())
        if f > 1e12:
            f /= 1000.0
        if f > 1e9:
            return -120 <= now - f <= max_age
    except (TypeError, ValueError):
        pass
    sv = str(val).strip().replace("T", " ").replace("Z", "+00:00")
    try:
        dt = datetime.datetime.fromisoformat(sv)
    except ValueError:
        dt = None
        for fmt in ("%Y-%m-%d %H:%M:%S", "%d-%m-%Y %H:%M:%S", "%d/%m/%Y %H:%M:%S",
                    "%Y/%m/%d %H:%M:%S", "%Y-%m-%d %I:%M:%S %p", "%d-%m-%Y %I:%M:%S %p"):
            try:
                dt = datetime.datetime.strptime(sv[:22].strip(), fmt)
                break
            except ValueError:
                continue
        if dt is None:
            return False
    if dt.tzinfo is not None:
        cands = [dt.timestamp()]
    else:
        cands = [dt.replace(tzinfo=datetime.timezone.utc).timestamp(),
                 dt.replace(tzinfo=datetime.timezone(datetime.timedelta(hours=6))).timestamp()]
    return any(-120 <= now - c <= max_age for c in cands)


def _console_should_forward(provider: str, key: str, ts_val: Any = None,
                            live: bool = False) -> bool:
    """Console dedupe (memory). Returns True exactly once per key, and only
    when the SMS is new (not an old feed item seen right after a start)."""
    if db.console_seen_has(key):
        return False
    if not live and not _CONSOLE_PRIMED.get(provider) and not _console_ts_fresh(ts_val):
        db.console_seen_add(key)  # old feed after start: remember, don't post
        return False
    return True


async def _process_ivas_message(bot, m, live: bool = False) -> str:
    """Deliver one IVAS SMS. Owner match BEFORE seen-mark (Prime
    2026-12-24: code arrived on panel, user+group got nothing — seen was
    marked before owner lookup, so a race/shape miss lost it forever).
    User delivery and group forward dedupe separately; unmatched items
    stay unseen and retry next poll."""
    if not isinstance(m, dict):
        return "skip"
    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None
    # Unwrap nested shapes: {"data": {...}}, {"message": {...}} etc.
    for _wrap in ("data", "message", "sms", "item", "result"):
        _inner = m.get(_wrap)
        if isinstance(_inner, dict) and (_inner.get("number")
                or _inner.get("phone_number") or _inner.get("msisdn")):
            m = {**_inner, **{k: v for k, v in m.items()
                              if k != _wrap and v not in (None, "")}}
            break
    def _deep(*keys):
        v = _first_field(m, *keys)
        if v not in (None, ""):
            return v
        stack = [x for x in m.values() if isinstance(x, dict)]
        while stack:
            node = stack.pop()
            v = _first_field(node, *keys)
            if v not in (None, "") and not isinstance(v, (dict, list)):
                return v
            stack.extend(x for x in node.values() if isinstance(x, dict))
        return ""
    num = _digits_only(_deep("number", "phone_number", "phone",
                             "msisdn", "to", "recipient", "destination",
                             "mobile", "num"))
    src = str(_deep("source", "sender", "service", "from",
                    "platform") or "Service").strip()
    otp, msg_txt = _resolve_item_otp(m)
    rng_name = str(_deep("range_name", "range", "range_code")
                   or "Unknown").strip()
    rec_at = str(_deep("received_at", "created_at", "time",
                       "date", "timestamp") or "").strip()
    mid = str(_deep("id", "message_id", "sms_id") or "").strip()
    if not num or (not otp and not msg_txt):
        if num:
            # Masked-only: waiting event (once per SMS), retry next
            # poll/webhook; never deliver 000000.
            import time as _t
            _ms = getattr(bot, "_ivas_masked_since", None)
            if _ms is None:
                _ms = bot._ivas_masked_since = {}
            _mk = f"ivas:{mid}" if mid else f"ivas:{num}:{src}:{rec_at}"
            _nk = f"ivas-num:{num}"
            if _nk not in _ms:
                _ms[_nk] = _t.monotonic()
                if len(_ms) > 500:
                    _ms.clear(); _ms[_nk] = _t.monotonic()
                _clog_event(bot, "ivas", "masked", number=num, key=_mk)
        return "skip"  # masked-only / no number: retry, never 000000
    sms_key = f"ivas:{mid}" if mid else f"ivas:{num}:{src}:{rec_at}:{msg_txt[:40]}"
    if await asyncio.to_thread(db.is_sms_id_seen, sms_key):
        return "seen"
    owner_id = await asyncio.to_thread(db.get_number_owner, num)
    console_on = bot._is_ivas_console_enabled()
    group_on = bool(TELEGRAM_LOG_CHAT_ID) and console_on and \
        db.get_setting("otp_group_enabled", "on") != "off"
    if owner_id is None and not group_on:
        logger.warning("ivas sms unmatched (retry): num=...%s src=%s "
                       "console=%s group_id=%s", num[-4:], src, console_on,
                       bool(TELEGRAM_LOG_CHAT_ID))
        _clog_event(bot, "ivas", "waiting", number=num,
                    reason="owner not matched yet", key=sms_key)
        return "unmatched"
    rate_bdt, rate_usd = _provider_rate(rng_name, num)
    user_earn = 0.0
    if owner_id is not None:
        default_user_bdt = get_default_user_rate(rng_name, num)
        base_earn = db.get_effective_user_rate(
            rng_name, default_user_bdt, num, service_name=src,
            country_name=country_for_range(rng_name) or rng_name)
        user_earn = round(base_earn * db.get_user_rate_multiplier(owner_id), 2)
    payload = {"source": src, "number": num, "range_name": rng_name,
               "message": msg_txt}
    delivered = []
    user_ok = False
    if owner_id is not None:
        # Save/earn exactly once even if the user send fails and the
        # poll retries; a save error must never block code delivery.
        if await asyncio.to_thread(db.mark_sms_id_seen, sms_key + ":saved"):
            try:
                code_count = await asyncio.to_thread(
                    db.save_message, num, src, msg_txt, otp, rec_at, rng_name,
                    rate_bdt, rate_usd, owner_id, user_earn, "ivas")
            except Exception as exc:
                logger.warning("ivas save_message failed: %s", exc)
                code_count = 1
        else:
            code_count = max(1, await asyncio.to_thread(
                db.count_user_codes_on_number, num, owner_id))
        u_txt, u_otp = _user_otp_text(
            payload, code_count=code_count,
            show_flag=db.get_setting("country_flag_enabled", "on") != "off",
            box_style=db.get_setting("box_style_enabled", "off") == "on")
        # 1) User inbox FIRST, immediately. Nothing group/console/
        #    lucky/withdraw related may run before this send finishes.
        try:
            await bot.send_message(
                owner_id, u_txt,
                reply_markup=user_otp_inline_keyboard(otp or u_otp,
                                                      added_tk=user_earn))
            user_ok = True
            delivered.append("user")
        except Exception as exc:
            logger.warning("ivas user inbox failed owner=%s: %s",
                           owner_id, exc)
    if owner_id is None and group_on:
        # Console SMS: no DB/Supabase write at all (EgressFix).
        if not _console_should_forward("ivas", sms_key + ":group", rec_at, live):
            return "seen"
        db.console_seen_add(sms_key + ":group")
        try:
            db.add_console_hit(src, num, rng_name, "ivas")
        except Exception:
            pass
        try:
            g_txt, g_otp = format_otp_group_message(payload)
            _gres = await bot.send_message(
                TELEGRAM_LOG_CHAT_ID, g_txt,
                reply_markup=otp_group_inline_keyboard(otp or g_otp, bot.bot_username),
                message_thread_id=thread_id)
            _ok = bool(_gres) and (_gres.get("ok", True) is not False)
            logger.info("ivas console group forward sent ok=%s", _ok)
            if not _ok:
                db.console_seen_discard(sms_key + ":group")
                return "group-retry"
        except Exception as exc:
            db.console_seen_discard(sms_key + ":group")
            logger.warning("ivas group forward failed: %s", exc)
            return "group-retry"
        return "group"
    if group_on and not await asyncio.to_thread(
            db.is_sms_id_seen, sms_key + ":group"):
        async def _send_ivas_group() -> None:
            try:
                g_txt, g_otp = format_otp_group_message(payload)
                _gres = await bot.send_message(
                    TELEGRAM_LOG_CHAT_ID, g_txt,
                    reply_markup=otp_group_inline_keyboard(
                        otp or g_otp, bot.bot_username),
                    message_thread_id=thread_id)
                _ok = bool(_gres) and (_gres.get("ok", True) is not False)
                logger.info("ivas group forward sent ok=%s", _ok)
                if _ok:
                    await asyncio.to_thread(
                        db.mark_sms_id_seen, sms_key + ":group")
            except Exception as exc:
                logger.warning("ivas group forward failed: %s", exc)
        if owner_id is not None:
            # 2) OTP group only after the user send above; background
            #    task so group latency never blocks the next code.
            _schedule_otp_group(_send_ivas_group())
            delivered.append("group")
        else:
            await _send_ivas_group()
            delivered.append("group")
    if owner_id is not None and user_ok:
        await asyncio.to_thread(db.mark_sms_id_seen, sms_key)
        import time as _t
        _ms = getattr(bot, "_ivas_masked_since", {}) or {}
        _since = _ms.pop(f"ivas-num:{num}", None)
        if _since is not None:
            _wait = _t.monotonic() - _since
        else:
            _wait = 0.0
            try:
                for _r in await asyncio.to_thread(db.list_assigned_numbers, 200):
                    _rn = "".join(ch for ch in str(_r.get("number") or "")
                                  if ch.isdigit())
                    if _rn and (_rn == num or num.endswith(_rn)
                                or _rn.endswith(num)):
                        if _r.get("assigned_at"):
                            _wait = max(0.0, _t.time()
                                        - float(_r["assigned_at"]))
                        break
            except Exception:
                pass
        _clog_event(bot, "ivas", "delivered", number=num,
                    wait_s=_wait, key=sms_key)
        async def _ivas_after_user() -> None:
            try:
                earn = await bot.apply_lucky_code(owner_id, user_earn)
                await bot.notify_withdraw_unlocked(owner_id, earn)
            except Exception as exc:
                logger.warning("ivas lucky/withdraw notify failed: %s", exc)
        _schedule_otp_group(_ivas_after_user())
    # TG429Fix: "none" = SMS on a number no bot user holds whose group copy
    # already went out on an earlier poll; it is rechecked, not missed.
    (logger.info if delivered else logger.debug)(
        "ivas sms delivered %s num=...%s src=%s",
        "+".join(delivered) or "none", num[-4:], src)
    if owner_id is not None and not user_ok:
        _clog_event(bot, "ivas", "error", number=num,
                    reason="user send failed")
        return "+".join(delivered + ["retry-user"]) if delivered else "retry-user"
    return "+".join(delivered) or "group-only-retry-user"



class _IvasRateBudget:
    """Legacy token bucket (kept for compatibility). Real gate:
    bot.ivas_call, max 8/min total (live 429, Prime 2026-12-24)."""
    def __init__(self, capacity=9.0, refill_per_sec=9.0/60.0):
        self.capacity=capacity; self.refill=refill_per_sec
        self.tokens=capacity; self.updated=None
    def _fill(self, now):
        if self.updated is None: self.updated=now; return
        self.tokens=min(self.capacity, self.tokens+(now-self.updated)*self.refill)
        self.updated=now
    def take(self, now):
        self._fill(now)
        if self.tokens>=1.0:
            self.tokens-=1.0; return True
        return False
    def wait_for_token(self, now):
        self._fill(now)
        return 0.0 if self.tokens>=1.0 else (1.0-self.tokens)/self.refill


async def _ivas_sync_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """IVAS budget (Prime 2026-12-24, live 429 "10 requests per
    minute, retry after 50s"): total max 8 IVAS requests/minute
    across messages+stock+balance (bot.ivas_call gate, 7.5s gap).
    Pending code: one message check every 9s (6 checks/60s, priority).
    Targeted per-number fetch rotates INSTEAD of the general fetch
    every 3rd check, never extra. No pending: console check 20s,
    stock sync uses leftover slots (pages spaced by the gate).
    429: honor Retry-After, no requests until it passes."""
    import time as _time
    last_stock = 0.0
    cycle = 0
    bot._ivas_poll_state = "9s code (6/min, budget 8/min)"
    while not stop_event.is_set():
        wait_s = 20
        now = _time.monotonic()
        try:
            _assigned = int(db.get_stats().get("assigned_numbers") or 0)
        except Exception:
            _assigned = 0
        pending = _assigned > 0
        blocked_until = float(getattr(bot, "_ivas_sync_backoff_until", 0) or 0)
        if bot.ivas.is_configured and _time.time() >= blocked_until and (
                bot._is_ivas_console_enabled() or bot._is_ivas_enabled()
                or pending):
            try:
                # Stock: background, leftover slots only. Pending
                # code thakle stock sync aro kom (10 min), na hole
                # 75s (Prime: number add korle Hide/Show e auto ashbe);
                # gate page gula 7.5s gap e pathabe, budget 8/min.
                _stock_every = 600 if pending else 75
                if now - last_stock >= _stock_every:
                    last_stock = now
                    # Stale/never synced = priority slots, else old
                    # returned ranges stay and new range never comes
                    # (Prime 2026-12-25).
                    _stale = (_time.time() - float(
                        getattr(bot, "_ivas_last_sync_at", 0) or 0) > 600)
                    asyncio.create_task(
                        bot.sync_ivas_numbers(priority=_stale))
                if bot._is_ivas_console_enabled() or pending:
                    cycle += 1
                    _since = (datetime.datetime.now(datetime.timezone.utc)
                              - datetime.timedelta(days=1)).strftime("%Y-%m-%d")
                    res = None
                    # Every 3rd pending check: targeted fetch for one
                    # waiting number INSTEAD of general (same 1 slot).
                    if pending and cycle % 3 == 0:
                        _waiting = await asyncio.to_thread(
                            db.list_assigned_numbers, 60)
                        if _waiting:
                            _rot = int(getattr(bot, "_ivas_num_rot", 0) or 0)
                            bot._ivas_num_rot = _rot + 1
                            _w = _waiting[_rot % len(_waiting)]
                            res = await bot.ivas_call(
                                "code",
                                lambda: bot.ivas.get_messages(
                                    number=str(_w["number"]),
                                    per_page=20, start_date=_since),
                                max_wait=20.0)
                    if res is None:
                        res = await bot.ivas_call(
                            "code",
                            lambda: bot.ivas.get_messages(
                                per_page=200, start_date=_since),
                            max_wait=20.0)
                    if res is not None:
                        for m in reversed(_2oo9_items(res, "messages")):
                            try:
                                await _process_ivas_message(bot, m)
                            except Exception as exc:
                                logger.warning("ivas sms item error: %s", exc)
                        _CONSOLE_PRIMED["ivas"] = True
                    if pending:
                        wait_s = 9
                        bot._ivas_poll_state = "9s code (6/min, budget 8/min)"
                    else:
                        wait_s = 30
                        bot._ivas_poll_state = "30s console + 75s stock (8/min budget)"
            except IVASError as exc:
                if exc.status_code == 429:
                    _wait = bot._ivas_note_429(exc.message)
                    bot._ivas_poll_state = f"429 wait {int(_wait)}s"
                    logger.warning("IVAS 429: honor Retry-After %ss", int(_wait))
                    _clog_event(bot, "ivas", "error",
                                reason="rate limited (429)")
                    wait_s = _wait
                else:
                    logger.warning("IVAS sync error (%s): %s",
                                   exc.status_code, exc.message)
                    _clog_event(bot, "ivas", "error",
                                reason=f"HTTP {exc.status_code}")
                    wait_s = 20
            except Exception as exc:
                logger.warning("IVAS sync unexpected error: %s", exc)
                _clog_event(bot, "ivas", "error",
                            reason=type(exc).__name__)
                wait_s = 20
        elif _time.time() < blocked_until:
            wait_s = max(1.0, blocked_until - _time.time())
            bot._ivas_poll_state = f"429 wait {int(wait_s)}s"
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=wait_s)
        except asyncio.TimeoutError:
            pass


async def _miahsms_console_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Poll MiahSMS /api/live-console incrementally (0.4s) for instant user OTPs & OTP Group forwarding,
    and refresh /api/liveaccess ranges in the background every 60s."""
    from collections import OrderedDict

    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None
    tg_sem = asyncio.Semaphore(25)
    last_access_sync = 0.0
    since_raw = db.get_setting("miahsms_last_id", "").strip()
    since_id = int(since_raw) if since_raw.isdigit() else None
    seen_local: OrderedDict[str, None] = OrderedDict()

    while not stop_event.is_set():
        if bot._is_miahsms_console_enabled():
            now_m = asyncio.get_running_loop().time()
            if (now_m - last_access_sync) >= 60.0:
                last_access_sync = now_m
                asyncio.create_task(bot.sync_miahsms_ranges())

            try:
                if since_id is None:
                    init_res = await bot.miahsms.live_console(since=0, limit=55)
                    init_max = int((init_res.get("data") or {}).get("max_id") or 0)
                    since_id = init_max
                    asyncio.create_task(asyncio.to_thread(db.set_setting, "miahsms_last_id", str(since_id)))
                else:
                    # Fetch live-console and (when users are waiting) success-otp-info in parallel
                    active_reqs = await asyncio.to_thread(db.get_active_mk_requests)
                    num_to_req: dict[str, dict[str, Any]] = {}
                    for r in active_reqs:
                        if (r.get("provider") or "mk") == "miahsms":
                            # Newest request wins if a number was
                            # reassigned; changed-away old requests
                            # stay in the map for their own numbers.
                            num_to_req.setdefault(
                                str(r["number"]).lstrip("+"), r)

                    if num_to_req:
                        res, succ_res = await asyncio.gather(
                            bot.miahsms.live_console(since=since_id, limit=100),
                            bot.miahsms.success_otp_info(),
                            return_exceptions=True,
                        )
                    else:
                        res = await bot.miahsms.live_console(since=since_id, limit=100)
                        succ_res = None

                    if isinstance(succ_res, BaseException):
                        _clog_event(bot, "miahsms", "error",
                                    number=next(iter(num_to_req), ""),
                                    reason=(f"HTTP {succ_res.status_code}"
                                            if isinstance(succ_res, MiahSMSError)
                                            else type(succ_res).__name__))
                    if isinstance(res, BaseException):
                        raise res

                    data = res.get("data") or {}
                    max_id = int(data.get("max_id") or since_id)
                    otps = list(data.get("otps") or [])

                    if isinstance(succ_res, dict):
                        succ_otps = ((succ_res.get("data") or {}).get("otps")) or []
                        for s_it in succ_otps:
                            s_num = str(s_it.get("number") or "").strip().lstrip("+")
                            if s_num in num_to_req:
                                # Keep every field: full SMS may sit in a
                                # different key than the masked code field.
                                merged = dict(s_it)
                                merged.update({
                                    "number": s_num,
                                    "platform": s_it.get("platform") or "Service",
                                    "range": num_to_req[s_num].get("range_code") or "",
                                    "country": num_to_req[s_num].get("country") or "Unknown",
                                })
                                otps.append(merged)

                    if otps:
                        async def _process_item(item: dict[str, Any]) -> None:
                            if item.get("hidden"):
                                return
                            svc = str(item.get("platform") or "Service").strip()
                            if svc == "***":
                                return
                            num = str(item.get("number") or "").strip().lstrip("+")
                            # Full SMS wins over masked code field; masked
                            # only (000000) = skip without marking seen, the
                            # success-otp-info poll re-presents it.
                            final_otp, msg_txt = _resolve_item_otp(item)
                            if not num or (not final_otp and not msg_txt):
                                # Masked-only on a waiting user's number:
                                # waiting event; retry via success-otp poll.
                                if num and num in num_to_req:
                                    _mid = _first_field(item, "id", "sms_id",
                                                        "time", "created_at")
                                    _clog_event(bot, "miahsms", "masked",
                                                number=num,
                                                key=f"ms:{num}:{_mid}")
                                return
                            seen_key = f"ms_otp:{num}:{final_otp or msg_txt[:40]}"
                            if seen_key in seen_local:
                                return
                            seen_local[seen_key] = None
                            while len(seen_local) > 2000:
                                seen_local.popitem(last=False)

                            req_info = num_to_req.get(num)
                            rng_code = str(item.get("range") or "").strip()
                            country = str(item.get("country") or rng_code or "Unknown").strip()
                            payload = {
                                "source": svc,
                                "number": num,
                                "range_name": country,
                                "message": msg_txt or final_otp or "",
                            }
                            if not req_info:
                                # EgressFix: console SMS -> OTP group only,
                                # never saved/counted (memory dedupe).
                                if not _console_should_forward("miahsms", seen_key, live=True):
                                    return
                                db.console_seen_add(seen_key)
                                try:
                                    await asyncio.to_thread(db.mark_console_sms, num, svc, country, "miahsms")
                                except Exception:
                                    pass
                                if TELEGRAM_LOG_CHAT_ID and db.get_setting("otp_group_enabled", "on") != "off":
                                    try:
                                        group_text, g_otp = format_otp_group_message(payload)
                                        async with tg_sem:
                                            await bot.send_message(
                                                TELEGRAM_LOG_CHAT_ID, group_text,
                                                reply_markup=otp_group_inline_keyboard(final_otp or g_otp, bot.bot_username),
                                                message_thread_id=thread_id)
                                    except Exception as exc:
                                        logger.warning("Failed to forward MiahSMS OTP to group: %s", exc)
                                return

                            if not await asyncio.to_thread(db.mark_sms_id_seen, seen_key):
                                return

                            rate_bdt, rate_usd = _provider_rate(rng_code, num)
                            owner_id: int | None = None
                            user_earn = 0.0
                            if req_info:
                                owner_id = int(req_info["user_id"])
                                global_pct_raw = db.get_setting("global_rate_pct", "off").strip().lower()
                                if global_pct_raw not in ("", "off"):
                                    try:
                                        default_user_bdt = round(rate_bdt * float(global_pct_raw) / 100.0, 2)
                                    except ValueError:
                                        default_user_bdt = get_default_user_rate(rng_code, num)
                                else:
                                    default_user_bdt = get_default_user_rate(rng_code, num)
                                base_earn = db.get_effective_user_rate(rng_code, default_user_bdt, num, service_name=(req_info.get('service_name') or svc), country_name=country)
                                user_earn = round(base_earn * db.get_user_rate_multiplier(owner_id), 2)
                                if svc in ("", "Service", "Unknown") and req_info.get("service_name") and req_info.get("service_name") != "Any Service":
                                    payload["source"] = str(req_info["service_name"])

                            # Save first so the circled counter (❶ ❷ ❸…) includes this code.
                            code_count = await asyncio.to_thread(
                                db.save_message,
                                number=num,
                                source=payload["source"],
                                message=msg_txt or f"OTP: {final_otp or ''}",
                                otp=final_otp,
                                received_at=str(_first_field(item,"time","created_at","received_at","timestamp") or ""),
                                range_name=country,
                                rate_bdt=rate_bdt,
                                rate_usd=rate_usd,
                                user_id=owner_id,
                                user_earned_bdt=user_earn,
                                provider="miahsms",
                            )

                            _ms_user_ok = []
                            async def _send_user() -> None:
                                if owner_id is None:
                                    return
                                try:
                                    user_text, u_otp = _user_otp_text(payload, code_count=code_count, show_flag=db.get_setting("country_flag_enabled", "on") != "off", box_style=db.get_setting("box_style_enabled", "off") == "on")
                                    await bot.send_message(
                                        owner_id,
                                        user_text,
                                        reply_markup=user_otp_inline_keyboard(final_otp or u_otp, added_tk=user_earn),
                                    )
                                    _ms_user_ok.append(True)
                                    if req_info:
                                        asyncio.create_task(
                                            asyncio.to_thread(db.update_mk_request_status, int(req_info["request_id"]), "success")
                                        )
                                except Exception as exc:
                                    logger.warning("Failed to deliver MiahSMS OTP to user %s: %s", owner_id, exc)

                            async def _send_group() -> None:
                                if TELEGRAM_LOG_CHAT_ID and db.get_setting("otp_group_enabled", "on") != "off":
                                    try:
                                        group_text, g_otp = format_otp_group_message(payload)
                                        await bot.send_message(
                                            TELEGRAM_LOG_CHAT_ID,
                                            group_text,
                                            reply_markup=otp_group_inline_keyboard(final_otp or g_otp, bot.bot_username),
                                            message_thread_id=thread_id,
                                        )
                                    except Exception as exc:
                                        logger.warning("Failed to forward MiahSMS OTP to group: %s", exc)

                            async with tg_sem:
                                await _deliver_user_first_then_group(
                                    _send_user(), _send_group(),
                                    semaphore=tg_sem)
                            if owner_id is not None and _ms_user_ok:
                                _clog_event(bot, "miahsms", "delivered",
                                            number=num,
                                            wait_s=_clog_wait_assignment(req_info),
                                            key=f"ms:{seen_key}")
                            elif owner_id is not None:
                                _clog_event(bot, "miahsms", "error",
                                            number=num,
                                            reason="user send failed")
                            if owner_id is not None:
                                user_earn = await bot.apply_lucky_code(owner_id, user_earn)
                                await bot.notify_withdraw_unlocked(owner_id, user_earn)

                        await asyncio.gather(*(_process_item(it) for it in otps), return_exceptions=True)

                    if max_id > since_id:
                        since_id = max_id
                        asyncio.create_task(asyncio.to_thread(db.set_setting, "miahsms_last_id", str(since_id)))
            except MiahSMSError as exc:
                logger.warning("MiahSMS console error (%s): %s", exc.status_code, exc.message)
                _clog_event(bot, "miahsms", "error",
                            reason=f"HTTP {exc.status_code}")
            except Exception as exc:
                logger.exception("Unexpected MiahSMS console error: %s", exc)
                _clog_event(bot, "miahsms", "error",
                            reason=type(exc).__name__)

        try:
            await asyncio.wait_for(stop_event.wait(), timeout=1.2)
        except asyncio.TimeoutError:
            pass


async def _hot_post_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Every 30 minutes, post one combined 'HOT COUNTRIES NOW' card to the OTP Group."""
    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None
    try:
        await asyncio.wait_for(stop_event.wait(), timeout=90)
        return
    except asyncio.TimeoutError:
        pass

    while not stop_event.is_set():
        if TELEGRAM_LOG_CHAT_ID and bot._is_hot_post_enabled():
            try:
                card = await asyncio.to_thread(bot.build_hot_countries_card)
                if card:
                    text, markup = card
                    prev_id = db.get_setting("last_hot_post_msg_id", "").strip()
                    if prev_id.isdigit():
                        await bot.tg_call(
                            "deleteMessage",
                            {"chat_id": TELEGRAM_LOG_CHAT_ID, "message_id": int(prev_id)},
                        )
                    res = await bot.send_message(
                        TELEGRAM_LOG_CHAT_ID,
                        text,
                        reply_markup=markup,
                        message_thread_id=thread_id,
                    )
                    new_id = (res or {}).get("result", {}).get("message_id")
                    if new_id:
                        db.set_setting("last_hot_post_msg_id", str(new_id))
            except Exception as exc:
                logger.warning("Hot post loop error: %s", exc)

        try:
            await asyncio.wait_for(stop_event.wait(), timeout=1800)
        except asyncio.TimeoutError:
            pass


STEX_PENDING_POLL = 1.0      # seconds between STEX /success-otp checks while numbers wait
STEX_CONSOLE_INTERVAL = 4.5  # STEX /console (group feed) pace, background only
STEX_HTTP_TIMEOUT = 5.0      # parity with Voltx: hung request cannot stall checks
VOLTX_PENDING_POLL = 1.0     # seconds between Voltx /success-otp checks while numbers wait
VOLTX_CONSOLE_INTERVAL = 4.5 # Voltx /console (group feed) pace, background only
VOLTX_HTTP_TIMEOUT = 5.0     # a hung Voltx request cannot stall code checks (was 20s)


async def _2oo9_console_loop(
    bot: TelegramBotHandler,
    stop_event: asyncio.Event,
    provider_key: str,
    client_getter,
    enabled_getter,
    sync_fn,
    number_getter=None,
) -> None:
    """Poll a 2oo9 provider (StexSMS / VoltxSMS) /success-otp (~1s while
    numbers wait) & /console, refresh /liveaccess ranges every 60s.

    VoltxFast 2027-01-01 (Prime: code must go instantly; a Voltx code
    took ~3 min live): Voltx gets the same fast path STEX got on
    2026-12-26 -- /success-otp alone with a short 5s timeout (was the
    20s client default, so one hung request stalled every check),
    /console in the background at most one in flight every 4.5s (was:
    a new console task spawned every 1s loop while pending). A real
    code is required before match/seen/save; masked-only or
    message-only items retry next poll and are never seen-marked.
    Save/pay happens exactly once (split ":saved" key), the base seen
    key is marked only after the user inbox send succeeds, so a failed
    send retries next poll without double pay. /console hits carry
    range+service only (no number in the code shape), so they cannot
    safely deliver an assigned user's code and stay group-feed only.
    """
    import time as _time

    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None
    tg_sem = asyncio.Semaphore(25)
    last_access_sync = 0.0
    boot_ms = int((_time.time() - 30) * 1000)
    unmatched_logged: set[str] = set()
    masked_since: dict[str, float] = {}
    inflight: set[str] = set()
    empty_logged: set[str] = set()
    pending_console = None
    provider_reqs: list = []
    last_console = -1e9
    prev_con = None
    pause_until = 0.0
    if provider_key == "voltx":
        http_timeout, console_interval, pending_poll = (
            VOLTX_HTTP_TIMEOUT, VOLTX_CONSOLE_INTERVAL, VOLTX_PENDING_POLL)
    else:
        http_timeout, console_interval, pending_poll = (
            STEX_HTTP_TIMEOUT, STEX_CONSOLE_INTERVAL, STEX_PENDING_POLL)

    def _diag(result: str) -> None:
        # Admin diagnostics (API Control detail page, English).
        try:
            setattr(bot, f"_{provider_key}_last_success_otp_at", _time.time())
            setattr(bot, f"_{provider_key}_last_success_otp_result", result)
        except Exception:
            pass

    def _clog(status: str, number: str = "", wait_s=None,
              reason: str = "", key=None) -> None:
        # 📜 Code Log event (admin API Control page, in-memory only).
        try:
            fn = getattr(bot, "_code_log_record", None)
            if fn:
                fn(provider_key, status, number=number, wait_s=wait_s,
                   reason=reason, key=key)
        except Exception:
            pass

    while not stop_event.is_set():
        had_timeout = False
        loop_started = asyncio.get_running_loop().time()
        if provider_key in ("stex", "voltx"):
            if loop_started < pause_until:
                # 429 Retry-After: no requests to this provider until it ends.
                try:
                    await asyncio.wait_for(stop_event.wait(),
                                           timeout=pause_until - loop_started)
                except asyncio.TimeoutError:
                    pass
                continue
        console_on = bool(enabled_getter())
        number_on = bool(number_getter()) if number_getter else console_on
        if console_on or number_on:
            api_client = client_getter()
            now_m = asyncio.get_running_loop().time()
            if (now_m - last_access_sync) >= 60.0:
                last_access_sync = now_m
                asyncio.create_task(sync_fn())

            active_reqs_sx = await asyncio.to_thread(db.get_active_mk_requests)
            provider_reqs = [r for r in active_reqs_sx if (r.get("provider") or "mk") == provider_key]
            # Assigned-number codes belong to Number path: deliver even if
            # Console (feed/group) is OFF. Console hits only when Console ON.
            # Pending user codes never wait for the big global /console
            # feed: success-otp alone, short timeout, every ~1s; console
            # runs in background, one in flight, every 4.5s.
            if provider_reqs:
                if console_on and (pending_console is None or pending_console.done()) \
                        and (now_m - last_console) >= console_interval:
                    if pending_console is not None and pending_console.done():
                        con_done = pending_console
                        pending_console = None
                        try:
                            prev_con = con_done.exception() or con_done.result()
                        except asyncio.CancelledError:
                            prev_con = None
                    last_console = now_m
                    pending_console = asyncio.create_task(
                        api_client.console(timeout=http_timeout))
                try:
                    succ_res = await api_client.success_otp(timeout=http_timeout)
                except Exception as exc:
                    succ_res = exc
                con_res = prev_con
                prev_con = None
            elif console_on:
                succ_res = None
                try:
                    con_res = await api_client.console(timeout=http_timeout)
                except Exception as exc:
                    con_res = exc
            else:
                succ_res = con_res = None
            for _res429 in (succ_res, con_res):
                if (provider_key in ("stex", "voltx")
                        and isinstance(_res429, StexSMSError)
                        and _res429.status_code == 429):
                    _ra = _res429.retry_after if _res429.retry_after else 10.0
                    pause_until = asyncio.get_running_loop().time() + min(max(_ra, 1.0), 120.0) + 0.5
                    logger.warning("%s 429: pausing requests %.1fs (Retry-After)",
                                   provider_key, _ra)
            if isinstance(succ_res, BaseException):
                _pend_num = str((provider_reqs[0] or {}).get("number") or "") \
                    if provider_reqs else ""
                if isinstance(succ_res, StexSMSError):
                    if succ_res.status_code >= 500:
                        had_timeout = True
                    logger.warning("%s /success-otp error (%s): %s",
                                   provider_key, succ_res.status_code, succ_res.message)
                    _diag(f"error {succ_res.status_code}")
                    _msg = str(succ_res.message or "").lower()
                    _clog("error", number=_pend_num,
                          reason=("timeout" if "timeout" in _msg or "timed out" in _msg
                                  else f"HTTP {succ_res.status_code}"))
                else:
                    logger.exception("Unexpected %s /success-otp error: %s",
                                     provider_key, succ_res)
                    _diag("error")
                    _clog("error", number=_pend_num,
                          reason=("timeout" if "timeout" in type(succ_res).__name__.lower()
                                  else type(succ_res).__name__))
            elif isinstance(succ_res, dict):
                otps = _2oo9_items(succ_res, "otps")
                if not otps and provider_reqs:
                    # Envelope-change detector: pending numbers but the
                    # answer carried no items at all. Log once per shape.
                    _sig = ",".join(sorted(str(k) for k in succ_res.keys()))
                    if _sig not in empty_logged:
                        empty_logged.add(_sig)
                        logger.warning(
                            "%s success-otp empty while %d number(s) wait "
                            "keys=%s", provider_key, len(provider_reqs),
                            sorted(succ_res.keys()))
                    _diag("empty")
                    _clog("empty", number=str(
                        (provider_reqs[0] or {}).get("number") or ""))
                elif otps:
                    _diag("ok")

                    async def _deliver_user(item: dict[str, Any]) -> None:
                        num = _item_number(item)
                        # Full SMS (any field) wins over masked code field
                        # (000000); spaced code 046 060 -> copy 046060.
                        final_otp, msg_txt = _resolve_item_otp(item)
                        item_time = _first_field(item, "time", "created_at", "received_at", "timestamp")
                        otp_id = str(_first_field(item, "otp_id", "id", "sms_id", "message_id") or f"{num}:{item_time}:{msg_txt[:25]}")
                        if not num:
                            return
                        if not final_otp:
                            # Masked-only / message-only: no real code yet.
                            # Do NOT match, save or mark seen; retry next
                            # poll for the full SMS. Never deliver 000000.
                            if otp_id not in masked_since:
                                masked_since[otp_id] = _time.monotonic()
                                _clog("masked", number=num, key=otp_id)
                            _diag("masked-only")
                            log_key = f"masked:{otp_id}"
                            if log_key not in unmatched_logged:
                                unmatched_logged.add(log_key)
                                if len(unmatched_logged) > 500:
                                    unmatched_logged.clear()
                                logger.warning("%s success-otp masked-only number ***%s keys=%s", provider_key, num[-4:], _item_key_paths(item))
                            return
                        req_info = _match_request(num, provider_reqs)
                        if not req_info:
                            # Do NOT mark seen: assignment may save a moment
                            # later / number format may match next poll.
                            if otp_id not in unmatched_logged:
                                unmatched_logged.add(otp_id)
                                if len(unmatched_logged) > 500:
                                    unmatched_logged.clear()
                                logger.warning("%s success-otp unmatched number ***%s keys=%s", provider_key, num[-4:], _item_key_paths(item))
                            return
                        base_key = f"{provider_key}_u:{otp_id}"
                        if base_key in inflight:
                            return
                        if await asyncio.to_thread(db.is_sms_id_seen, base_key):
                            return
                        inflight.add(base_key)
                        try:
                            num = _digits_only(req_info.get("number")) or num
                            owner_id = int(req_info["user_id"])
                            rng_code = str(req_info.get("range_code") or "")
                            country = strip_range_prefix(str(req_info.get("country") or rng_code or "Unknown"))
                            # Requested service wins: SMS sender prefix may
                            # mismatch (e.g. "Facebook:" prefix, Instagram code).
                            req_svc = str(req_info.get("service_name") or "").strip()
                            svc_from_msg = _infer_radar_service({}, msg_txt)
                            svc = req_svc if req_svc and req_svc != "Any Service" else (
                                svc_from_msg if svc_from_msg != "SMS" else str(_first_field(item, "sid", "service", "service_name", "source") or "Service"))
                            rate_bdt, rate_usd = _provider_rate(rng_code, num)
                            global_pct_raw = db.get_setting("global_rate_pct", "off").strip().lower()
                            if global_pct_raw not in ("", "off"):
                                try:
                                    default_user_bdt = round(rate_bdt * float(global_pct_raw) / 100.0, 2)
                                except ValueError:
                                    default_user_bdt = get_default_user_rate(rng_code, num)
                            else:
                                default_user_bdt = get_default_user_rate(rng_code, num)
                            base_earn = db.get_effective_user_rate(rng_code, default_user_bdt, num, service_name=(req_info.get('service_name') or svc), country_name=country)
                            user_earn = round(base_earn * db.get_user_rate_multiplier(owner_id), 2)
                            payload = {"source": svc, "number": num, "range_name": country, "message": msg_txt}

                            # Save/pay exactly once (split key), first so
                            # the circled counter includes this code. A
                            # later retry after a failed send re-sends
                            # only; it never pays twice.
                            if await asyncio.to_thread(db.mark_sms_id_seen, base_key + ":saved"):
                                try:
                                    code_count = await asyncio.to_thread(
                                        db.save_message,
                                        number=num, source=svc, message=msg_txt,
                                        otp=final_otp,
                                        received_at=str(item.get("time") or ""),
                                        range_name=country, rate_bdt=rate_bdt,
                                        rate_usd=rate_usd, user_id=owner_id,
                                        user_earned_bdt=user_earn,
                                        provider=provider_key,
                                    )
                                except Exception as exc:
                                    logger.warning("%s save_message failed: %s",
                                                   provider_key, exc)
                                    code_count = 1
                            else:
                                try:
                                    code_count = max(1, await asyncio.to_thread(
                                        db.count_user_codes_on_number, num, owner_id))
                                except Exception:
                                    code_count = 1

                            user_ok = False
                            async with tg_sem:
                                # 1) User inbox FIRST.
                                try:
                                    u_txt, u_otp = _user_otp_text(payload, code_count=code_count, show_flag=db.get_setting("country_flag_enabled", "on") != "off", box_style=db.get_setting("box_style_enabled", "off") == "on")
                                    _ures = await bot.send_message(
                                        owner_id, u_txt,
                                        reply_markup=user_otp_inline_keyboard(final_otp or u_otp, added_tk=user_earn),
                                    )
                                    user_ok = bool(_ures) and (_ures.get("ok", True) is not False)
                                    if user_ok:
                                        db.update_mk_request_status(int(req_info["request_id"]), "success")
                                except Exception as exc:
                                    logger.warning("%s user DM failed (%s): %s",
                                                   provider_key, owner_id, exc)
                                # 2) OTP group LAST, only after the user
                                # inbox delivery succeeded (Prime order
                                # 2027-01-01: copy/save -> user -> group),
                                # deduped by its own split key.
                                if user_ok and console_on and TELEGRAM_LOG_CHAT_ID and db.get_setting("otp_group_enabled", "on") != "off" \
                                        and not await asyncio.to_thread(db.is_sms_id_seen, base_key + ":group"):
                                    async def _send_g() -> None:
                                        try:
                                            g_txt, g_otp = format_otp_group_message(payload)
                                            _gres = await bot.send_message(
                                                TELEGRAM_LOG_CHAT_ID, g_txt,
                                                reply_markup=otp_group_inline_keyboard(final_otp or g_otp, bot.bot_username),
                                                message_thread_id=thread_id,
                                            )
                                            if bool(_gres) and (_gres.get("ok", True) is not False):
                                                await asyncio.to_thread(
                                                    db.mark_sms_id_seen, base_key + ":group")
                                        except Exception as exc:
                                            logger.warning("%s user group post failed: %s",
                                                           provider_key, exc)
                                    _schedule_otp_group(_send_g())
                            if not user_ok:
                                # Not seen-marked: next poll retries the
                                # user send (save/pay already done once).
                                logger.warning(
                                    "%s code for ***%s saved, user send failed; "
                                    "will retry next poll", provider_key, num[-4:])
                                return
                            await asyncio.to_thread(db.mark_sms_id_seen, base_key)
                            _waited = masked_since.pop(otp_id, None)
                            if _waited is not None:
                                # Wait = first masked-only sighting ->
                                # delivery (the provider-side delay).
                                _wait_s = _time.monotonic() - _waited
                                logger.info(
                                    "%s code delivered number ***%s delay=%.1fs "
                                    "(masked-only first, full SMS later)",
                                    provider_key, num[-4:], _wait_s)
                            else:
                                # No masked phase seen: wait = assignment
                                # -> delivery, from the request record.
                                try:
                                    _wait_s = max(0.0, _time.time() - float(
                                        req_info.get("created_at") or _time.time()))
                                except Exception:
                                    _wait_s = 0.0
                                logger.info("%s code delivered number ***%s",
                                            provider_key, num[-4:])
                            _clog("delivered", number=num, wait_s=_wait_s,
                                  key=otp_id)
                            user_earn = await bot.apply_lucky_code(owner_id, user_earn)
                            await bot.notify_withdraw_unlocked(owner_id, user_earn)
                        finally:
                            inflight.discard(base_key)

                    _results = await asyncio.gather(
                        *(_deliver_user(it) for it in otps),
                        return_exceptions=True)
                    for _r in _results:
                        if isinstance(_r, BaseException) and not isinstance(_r, asyncio.CancelledError):
                            logger.exception("%s code delivery failed: %s",
                                             provider_key, _r)

            if con_res is None and pending_console is not None and pending_console.done():
                con_res = pending_console.exception() or pending_console.result()
                pending_console = None
            if isinstance(con_res, BaseException):
                if isinstance(con_res, StexSMSError):
                    if con_res.status_code >= 500:
                        had_timeout = True
                    logger.warning("%s /console error (%s): %s",
                                   provider_key, con_res.status_code, con_res.message)
                else:
                    logger.exception("Unexpected %s /console error: %s",
                                     provider_key, con_res)
            else:
                hits = _2oo9_items(con_res, "hits") if isinstance(con_res, dict) else []

                async def _deliver_hit(h: dict[str, Any]) -> None:
                    hit_time = int(_first_field(h, "time", "created_at", "timestamp") or 0) if str(_first_field(h, "time", "created_at", "timestamp") or "").isdigit() else 0
                    if hit_time and hit_time < boot_ms:
                        return
                    rng = strip_range_prefix(str(_first_field(h, "range", "range_code", "range_name") or "").strip().upper())
                    sid = str(_first_field(h, "sid", "service", "service_name", "source") or "Service").strip()
                    otp_val, msg_txt = _resolve_item_otp(h)
                    if not rng or (not otp_val and not msg_txt):
                        return  # masked-only: retry next poll, never post 000000
                    hit_key = f"{provider_key}_c:{rng}:{sid}:{hit_time}:{msg_txt[:25]}"
                    # EgressFix: console feed -> group only, memory dedupe,
                    # never saved/counted. Timed hits already pass the
                    # start cutoff; untimed ones are only remembered on
                    # the first poll after a start (no re-post).
                    if not _console_should_forward(provider_key, hit_key, live=bool(hit_time)):
                        return
                    clean_digits = "".join(ch for ch in rng if ch.isdigit())
                    c_name = country_for_range(clean_digits or rng)
                    _, c_disp = format_country_with_flag(c_name, clean_digits or rng)

                    sent_ok = False
                    if TELEGRAM_LOG_CHAT_ID and db.get_setting("otp_group_enabled", "on") != "off":
                        card_text, card_otp = format_radar_feed_message({
                            "country": c_name, "range": rng,
                            "service": sid, "message": msg_txt,
                        })
                        async with tg_sem:
                            _hres = await bot.send_message(
                                TELEGRAM_LOG_CHAT_ID, card_text,
                                reply_markup=otp_group_inline_keyboard(card_otp or otp_val or None, bot.bot_username),
                                message_thread_id=thread_id,
                            )
                        sent_ok = bool(_hres) and (_hres.get("ok", True) is not False)
                    else:
                        sent_ok = True  # group off: remember, do not re-check forever
                    if sent_ok:
                        db.console_seen_add(hit_key)
                        try:
                            await asyncio.to_thread(
                                db.add_console_hit, sid, rng, c_disp, provider_key)
                        except Exception as exc:
                            logger.warning("%s console hit record failed: %s",
                                           provider_key, exc)

                if hits:
                    _hresults = await asyncio.gather(
                        *(_deliver_hit(h) for h in hits),
                        return_exceptions=True)
                    for _r in _hresults:
                        if isinstance(_r, BaseException) and not isinstance(_r, asyncio.CancelledError):
                            logger.exception("%s console hit failed: %s",
                                             provider_key, _r)
                if isinstance(con_res, dict):
                    _CONSOLE_PRIMED[provider_key] = True

        try:
            if provider_key in ("voltx", "stex"):
                if had_timeout:
                    delay = 3.0
                elif provider_reqs:
                    # Keep the ~1s check cadence from loop start, so a
                    # 300ms fetch does not stretch checks to 1.3s.
                    _elapsed = asyncio.get_running_loop().time() - loop_started
                    delay = max(0.2, pending_poll - _elapsed)
                else:
                    delay = 4.5
            else:
                delay = 12.0 if (enabled_getter() and had_timeout) else 4.5
            await asyncio.wait_for(stop_event.wait(), timeout=delay)
        except asyncio.TimeoutError:
            pass


async def _railway_cost_alert_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """Prime Hosters checks: deploy watch every 60 seconds (new GitHub upload
    -> "New file uploaded", success -> Deploy Successful card, one small
    GraphQL call per minute), plus the full $0.50 cost / error / daily
    report pass every 10 minutes.
    Skips silently when RAILWAY_TOKEN is not set (e.g. on Render)."""
    import time as _time

    last_full = 0.0
    while not stop_event.is_set():
        try:
            if _time.monotonic() - last_full >= 600:
                last_full = _time.monotonic()
                await bot.check_railway_hosting()
            else:
                await bot.check_railway_deploy_watch()
        except Exception as exc:
            logger.warning("Prime Hosters check loop error: %s", exc)
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=60)
        except asyncio.TimeoutError:
            pass


async def _mk_balance_loop(bot: TelegramBotHandler, stop_event: asyncio.Event) -> None:
    """MK Live Balance poll (~20s; whoami limit is 300/min)."""
    while not stop_event.is_set():
        try:
            await bot.check_mk_balance()
        except Exception as exc:
            logger.warning("MK balance check error: %s", exc)
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=20)
        except asyncio.TimeoutError:
            pass


def _egress_category(url: str) -> str:
    """Which outside service a request goes to (admin Data Meter only)."""
    bot = getattr(app.state, "bot", None)
    if bot is not None:
        for attr, label in (("voltx", "VoltxSMS"), ("stex", "StexSMS"), ("ivas", "IVAS"),
                            ("miahsms", "MiahSMS"), ("mk", "MK Network")):
            base = str(getattr(getattr(bot, attr, None), "base_url", "") or "")
            if base and url.startswith(base.rstrip("/")):
                return label
    host = url.split("://", 1)[-1].split("/", 1)[0].split(":")[0].lower()
    if host.endswith("telegram.org"):
        return "Telegram"
    if "railway" in host:
        return "Hosting API"
    if "github" in host:
        return "GitHub"
    if "2oo9" in host:
        return "StexSMS" if "/tness/" in url else ("VoltxSMS" if "/tnevs/" in url else "Stex/Voltx")
    if "ivasms" in host:
        return "IVAS"
    if "miahsms" in host:
        return "MiahSMS"
    if "mknetwork" in host:
        return "MK Network"
    return "Other"


async def _egress_meter_hook(request: httpx.Request) -> None:
    """EgressFix: count approx bytes the bot sends (request line + headers +
    body). TLS/TCP overhead not included. Never raises."""
    try:
        url = str(request.url)
        size = len(request.method) + len(url) + 12
        for k, v in request.headers.raw:
            size += len(k) + len(v) + 4
        try:
            size += len(request.content)
        except Exception:
            size += int(request.headers.get("content-length") or 0)
        from db import EGRESS
        EGRESS.add(_egress_category(url), size)
    except Exception:
        pass


@asynccontextmanager
async def lifespan(app: FastAPI):
    if not TELEGRAM_BOT_TOKEN:
        logger.warning("TELEGRAM_BOT_TOKEN is not set; Telegram bot will not start.")

    logger.info("[watchdog] lifespan starting")
    stop_event = asyncio.Event()
    crash_error = ""
    limits = httpx.Limits(max_connections=300, max_keepalive_connections=100)
    async with httpx.AsyncClient(timeout=35.0, limits=limits, trust_env=False,
                                 event_hooks={"request": [_egress_meter_hook]}) as client:
        bot = TelegramBotHandler(db=db, client=client)
        app.state.http_client = client
        app.state.bot = bot
        # Cosmetic menu-button setup must never block polling startup
        # (429/hang here made every button dead, 2026-12-22).
        bot._schedule_miniapp_menu_button()

        # ExactMatch 2026-12-26 (Supabase mode): this container starts PASSIVE
        # - no Telegram polling, no provider loops, no saving/earning, no push -
        # until the previous container has stopped (clean marker) or is found
        # dead (heartbeat stale / timeout). Then local is made exactly equal to
        # Supabase, the startup report is taken at that exact moment (compared
        # with the old container's shutdown numbers), and only then the bot
        # starts working. Two containers never earn the same code twice.
        # HTTP stays up meanwhile, so Railway health checks are not blocked.
        _activation_task: asyncio.Task[Any] | None = None
        def _on_task_done(t: asyncio.Task[Any]) -> None:
            nonlocal crash_error
            if not t.cancelled() and t.exception() is not None:
                crash_error = repr(t.exception())
                logger.error("Background task crashed: %s", crash_error)

        async def _supervise(name: str, fn) -> None:
            delay = 3
            reported = False
            while not stop_event.is_set():
                started = asyncio.get_event_loop().time()
                try:
                    await fn()
                    return
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    if asyncio.get_event_loop().time() - started >= 60:
                        delay = 3
                        reported = False
                    err_str = repr(exc)
                    logger.exception(
                        "Task %s crashed (%s); auto-restarting in %ss...", name, err_str, delay
                    )
                    if not reported:
                        reported = True
                        try:
                            await bot.send_full_report(
                                reason=f"Auto-Recovered Task ({name})",
                                error_detail=err_str,
                            )
                        except Exception:
                            pass
                    try:
                        await asyncio.wait_for(stop_event.wait(), timeout=delay)
                        return
                    except asyncio.TimeoutError:
                        pass
                    delay = min(delay * 2, 60)

        _tasks: list[asyncio.Task[Any]] = []

        def _start_tasks() -> None:
            if _tasks or stop_event.is_set():
                return
            logger.info("[watchdog] starting polling + background tasks")
            polling_task = asyncio.create_task(_supervise("telegram_polling", lambda: bot.run_polling(stop_event)))
            cleanup_task = asyncio.create_task(_supervise("auto_cleanup", lambda: _auto_cleanup_loop(bot, stop_event)))
            mk_poll_task = asyncio.create_task(_supervise("mk_status_poll", lambda: _mk_status_poll_loop(bot, stop_event)))
            mk_monitor_task = asyncio.create_task(_supervise("mk_monitor", lambda: _mk_monitor_loop(bot, stop_event)))
            radar_task = asyncio.create_task(_supervise("mk_radar_forward", lambda: _mk_radar_forward_loop(bot, stop_event)))
            daily_report_task = asyncio.create_task(_supervise("daily_midnight_report", lambda: _daily_midnight_report_loop(bot, stop_event)))
            ivas_task = asyncio.create_task(_supervise("ivas_sync", lambda: _ivas_sync_loop(bot, stop_event)))
            miahsms_task = asyncio.create_task(_supervise("miahsms_console", lambda: _miahsms_console_loop(bot, stop_event)))
            stex_task = asyncio.create_task(
                _supervise(
                    "stex_console",
                    lambda: _2oo9_console_loop(
                        bot, stop_event, "stex", lambda: bot.stex, bot._is_stex_console_enabled, bot.sync_stex_ranges, bot._is_stex_enabled
                    ),
                )
            )
            voltx_task = asyncio.create_task(
                _supervise(
                    "voltx_console",
                    lambda: _2oo9_console_loop(
                        bot, stop_event, "voltx", lambda: bot.voltx, bot._is_voltx_console_enabled, bot.sync_voltx_ranges, bot._is_voltx_enabled
                    ),
                )
            )
            hot_post_task = asyncio.create_task(_supervise("hot_post", lambda: _hot_post_loop(bot, stop_event)))
            railway_task = asyncio.create_task(_supervise("railway_cost_alert", lambda: _railway_cost_alert_loop(bot, stop_event)))
            _tasks.extend((polling_task, cleanup_task, mk_poll_task, mk_monitor_task, radar_task, daily_report_task, ivas_task, miahsms_task, stex_task, voltx_task, hot_post_task, railway_task))
            for task in _tasks:
                task.add_done_callback(_on_task_done)

        if getattr(db, "_is_pg", False):
            _prev = dict(getattr(db, "prev_runtime", {}) or {})
            await asyncio.to_thread(db.pg_set_runtime, {
                "bot_started_id": db.instance_id, "bot_running": "1"})

            async def _wait_previous() -> tuple[str, str]:
                """Returns (label, prev_id)."""
                prev_id = _prev.get("bot_started_id", "")
                if not prev_id:
                    if _prev.get("bot_running", "0") == "1":
                        # very old version without markers: give it time to stop
                        await asyncio.sleep(20.0)
                        return "Restarted After Update / Restart", ""
                    return "", ""
                if _prev.get("clean_shutdown_for", "") == prev_id:
                    return "Restarted After Update / Restart", prev_id
                t0 = asyncio.get_running_loop().time()
                logger.info("[handover] waiting for previous instance to stop")
                while not stop_event.is_set():
                    rt = await asyncio.to_thread(db.pg_get_runtime_many,
                                                 ["clean_shutdown_for", "heartbeat_for", "heartbeat_at"])
                    if rt.get("clean_shutdown_for", "") == prev_id:
                        return "Restarted After Update / Restart", prev_id
                    waited = asyncio.get_running_loop().time() - t0
                    if rt.get("heartbeat_for", "") == prev_id:
                        try:
                            hb_age = __import__("time").time() - float(rt.get("heartbeat_at") or 0)
                        except ValueError:
                            hb_age = 999.0
                        if hb_age > 15.0 or waited > 180.0:
                            break  # old one stopped beating: crashed
                    elif waited > 45.0:
                        break  # old version without heartbeat: wait capped
                    await asyncio.sleep(1.0)
                return "Recovered After Unexpected Stop / Crash", prev_id

            async def _activate() -> None:
                try:
                    await _activate_inner()
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    # Never leave the bot silent: start anyway.
                    logger.exception("[handover] activation error: %s", exc)
                    db.handover_done = True
                    _start_tasks()

            async def _activate_inner() -> None:
                label, prev_id = await _wait_previous()
                if stop_event.is_set():
                    return
                for _ in range(60):
                    if getattr(db, "_restore_complete", True):
                        break
                    await asyncio.sleep(2.0)
                extra: list[str] = []
                info: dict[str, Any] = {}
                if getattr(db, "_restore_complete", False):
                    for _try in range(4):
                        info = await asyncio.to_thread(db.final_handover_sync)
                        if info.get("ok"):
                            break
                        await asyncio.sleep(5.0)
                logger.info("[handover] final sync: %s", info)
                if not info.get("ok"):
                    # Supabase unreachable: run on local data (old behaviour)
                    # rather than stay silent; say so in the report.
                    db.handover_done = True
                    extra.append("⚠️ <b>Check:</b> Supabase could not be read at start, "
                                 "numbers may differ until it syncs.")
                report = await asyncio.to_thread(db.get_full_report_data)
                if info.get("ok") and label:
                    snap = await asyncio.to_thread(db.pg_get_runtime, "last_shutdown_snapshot")
                    extra = db.compare_report_snapshot(snap, prev_id, report) + extra
                await asyncio.to_thread(db.pg_set_runtime, {
                    "bot_started_id": db.instance_id, "bot_running": "1",
                    "heartbeat_for": db.instance_id,
                    "heartbeat_at": str(int(__import__("time").time()))})
                _start_tasks()
                logger.info("[watchdog] bot active (handover done)")
                if label:
                    try:
                        await asyncio.wait_for(bot.send_full_report(
                            reason=label, report_data=report, extra_lines=extra), timeout=30.0)
                    except Exception as exc:
                        logger.warning("Failed to send startup report: %s", exc)
            _activation_task = asyncio.create_task(_activate())
        else:
            # If previous run was killed abruptly without clean shutdown, notify admins on startup
            if db.get_setting("bot_running", "0") == "1":
                async def _recovery_report() -> None:
                    try:
                        await asyncio.wait_for(
                            bot.send_full_report(
                                reason="Recovered After Unexpected Stop / Crash"),
                            timeout=30.0)
                    except Exception as exc:
                        logger.warning("Failed to send recovery report: %s", exc)
                asyncio.create_task(_recovery_report())
            _start_tasks()
        db.set_setting("bot_running", "1")

        logger.info("[watchdog] lifespan ready")
        try:
            yield
        finally:
            stop_event.set()
            if _activation_task is not None and not _activation_task.done():
                _activation_task.cancel()
            _all_tasks = tuple(_tasks)
            for task in _all_tasks:
                task.cancel()
            if _all_tasks:
                # Bounded: shutdown time goes to saving data first.
                _done, _ = await asyncio.wait(_all_tasks, timeout=3.0)
                for task in _done:
                    if not task.cancelled() and task.exception() is not None:
                        crash_error = crash_error or repr(task.exception())
            if getattr(db, "_is_pg", False) and not getattr(db, "handover_done", True):
                # Passive container stopped before taking over: it did no
                # work, so no save, no marker, no report (would show stale numbers).
                logger.info("[handover] passive instance stopping: nothing to save")
            else:
                reason = "Bot Crashed" if crash_error else "Bot Stopped / Shutdown"
                _report: dict[str, Any] | None = None
                try:
                    _report = await asyncio.wait_for(asyncio.to_thread(db.get_full_report_data), timeout=5.0)
                except Exception as exc:
                    logger.warning("Shutdown report data failed: %s", type(exc).__name__)
                # NoDataLoss: final blocking push of every unsaved code/balance/
                # history row to Supabase BEFORE the report (Railway may SIGKILL
                # right after SIGTERM unless RAILWAY_DEPLOYMENT_DRAINING_SECONDS).
                # ExactMatch: the report's numbers go with the clean marker.
                try:
                    _snap = db.make_report_snapshot(_report) if _report else None
                    # SyncFix: use the Railway draining window (Prime set 20s):
                    # ~3s tasks + report data, flush gets the rest (max 14s).
                    try:
                        _drain = float(os.getenv("RAILWAY_DEPLOYMENT_DRAINING_SECONDS", "0") or 0)
                    except ValueError:
                        _drain = 0.0
                    _budget = min(14.0, max(8.0, _drain - 6.0))
                    _flushed = await asyncio.wait_for(
                        asyncio.to_thread(db.final_flush, _budget, _snap), timeout=_budget + 1.5)
                    logger.info("[sync] final flush on shutdown: %s", "OK" if _flushed else "INCOMPLETE")
                except Exception as exc:
                    logger.warning("Final Supabase flush failed: %s", type(exc).__name__)
                try:
                    await asyncio.wait_for(bot.send_full_report(
                        reason=reason, error_detail=crash_error, report_data=_report), timeout=10.0)
                except Exception as exc:
                    logger.warning("Failed to send shutdown/crash report: %s", exc)
                db.set_setting("bot_running", "0")


app = FastAPI(title="MR Prime Number", lifespan=lifespan,
              docs_url=None, redoc_url=None, openapi_url=None)


@app.api_route("/", methods=["GET", "HEAD"])
async def root() -> dict[str, Any]:
    return {"ok": True, "service": "MR Prime Number"}


@app.api_route("/health", methods=["GET", "HEAD"])
async def health() -> dict[str, Any]:
    return {"ok": True}



# ---- Telegram Mini App (Prime 2026-12-22): same service/process ----
import hashlib
import hmac
import json as _json
import re as _re
import time as _time
from urllib.parse import parse_qsl as _parse_qsl

from fastapi.responses import HTMLResponse as _HTMLResponse

_MINI_HTML = '<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1"><title>MR Prime Number</title><script src="https://telegram.org/js/telegram-web-app.js"></script><style>\n*{box-sizing:border-box}body{margin:0;font-family:system-ui,Arial;background:#04101d;color:#eaf7ff;padding:14px 14px 86px;background-image:radial-gradient(circle at 20% 0,#0b3b5c,transparent 45%),radial-gradient(circle at 90% 20%,#07304d,transparent 40%)}\nh1{font-size:22px;margin:4px 0}.cyan{color:#22d3ee}.card{background:rgba(8,35,58,.88);border:1px solid #155e7d;border-radius:18px;padding:16px;margin:12px 0;box-shadow:0 0 24px rgba(34,211,238,.12)}\n.grid{display:grid;grid-template-columns:1fr 1fr;gap:10px}.grid3{display:grid;grid-template-columns:1fr 1fr 1fr;gap:9px}\nbutton{background:linear-gradient(135deg,#0891b2,#2563eb);color:white;border:0;border-radius:14px;padding:13px 10px;font-weight:700;font-size:15px;cursor:pointer}button:active{transform:scale(.97)}\nbutton.ghost{background:#0a2a44;border:1px solid #155e7d}button.blue{background:linear-gradient(135deg,#0891b2,#2563eb)}nav button.green,nav button.red,nav button.blue{color:#fff}button.red{background:linear-gradient(135deg,#dc2626,#991b1b)}button.green{background:linear-gradient(135deg,#059669,#16a34a)}\ninput,select,textarea{width:100%;padding:13px;border-radius:12px;border:1px solid #155e7d;background:#061c30;color:#fff;margin:6px 0;font-size:16px}\n.big{font-size:30px;font-weight:800}.muted{color:#93c5d8}.bar{height:12px;background:#0a2a44;border-radius:99px;overflow:hidden}.bar i{display:block;height:100%;background:linear-gradient(90deg,#22d3ee,#34d399);transition:width .6s}\nnav{position:fixed;left:0;right:0;bottom:0;display:flex;background:rgba(4,16,29,.96);border-top:1px solid #155e7d;padding:8px}nav button{flex:1;margin:0 4px;background:transparent;color:#93c5d8}nav button.on{color:#22d3ee;background:#0a2a44}\n.page{display:none}.page.on{display:block;animation:fade .25s}@keyframes fade{from{opacity:0;transform:translateY(8px)}}\n.row{display:flex;justify-content:space-between;align-items:center;gap:8px}.pill{background:#083344;color:#67e8f9;padding:3px 9px;border-radius:99px;font-size:12px}\n.num{font-size:24px;letter-spacing:1px;font-weight:800;word-break:break-all}.otp{font-size:34px;color:#34d399;font-weight:900;letter-spacing:4px}\n.spin{width:44px;height:44px;border:5px solid #164e63;border-top-color:#22d3ee;border-radius:50%;animation:s 1s linear infinite;margin:20px auto}@keyframes s{to{transform:rotate(360deg)}}\nsmall{color:#93c5d8}.item{padding:10px 0;border-bottom:1px solid #123c57}\n</style></head><body>\n<h1>👑 MR <span class="cyan">PRIME NUMBER</span></h1><div class="muted" id="hello">Loading…</div>\n<div id="err" class="card" style="display:none;color:#fca5a5"></div>\n\n<section id="p-home" class="page on">\n <div class="card"><div class="muted">Balance</div><div class="big" id="bal">—</div>\n <div class="row"><span>Withdraw progress</span><b id="wdprog"></b></div><div class="bar"><i id="wdbar" style="width:0%"></i></div>\n <div class="grid" style="margin-top:12px"><div>Today OTP<br><b class="big" id="today">0</b></div><div>Total OTP<br><b class="big" id="total">0</b></div></div></div>\n <button data-btn="mini_get" style="width:100%" onclick="go(\'numbers\')">📞 GET NUMBER</button>\n <div class="grid" style="margin-top:10px"><button data-btn="mini_fake" class="ghost" onclick="fakeName()">🎭 Fake Name</button><button data-btn="mini_support" class="ghost" onclick="supportBox()">💬 Support</button></div>\n <div id="extra"></div>\n</section>\n\n<section id="p-numbers" class="page">\n <h2>Select Service</h2><div class="card"><label>How many numbers? (1-15)</label><input id="numCount" type="number" min="1" max="15" value="1"></div><div id="services" class="grid3"></div>\n <div id="countries"></div><div id="numcard"></div>\n <div class="card"><h3>Custom Number</h3><input id="customRange" placeholder="Range e.g. 2347XXX"><input id="customCount" type="number" min="1" max="15" value="1"><button data-btn="mini_custom" style="width:100%" onclick="customAssign()">Get Custom Number</button></div>\n <div class="card"><h3>My Numbers / SMS</h3><div id="mynumbers"></div></div>\n</section>\n\n<section id="p-profile" class="page"><div class="card" id="profile"></div><div class="card"><h3>Earnings (7 days)</h3><div id="chart"></div></div><div class="card"><h3>Recent Codes</h3><div id="codes"></div></div></section>\n\n<section id="p-withdraw" class="page"><div class="card"><h2>Withdraw</h2><div id="wdinfo" class="muted"></div>\n<select id="wdmethod"></select><input id="wdamount" type="number" placeholder="Amount TK"><input id="wdaccount" placeholder="Account number / ID"><input id="wdpin" type="password" inputmode="numeric" placeholder="Withdraw PIN (if set)">\n<button data-btn="mini_submit" class="green" style="width:100%" onclick="withdraw()">Submit Withdraw</button></div>\n<div class="card"><h3>My Withdraw History</h3><div id="wdhist"></div></div></section>\n\n<section id="p-admin" class="page"><h2>👑 Admin</h2><div id="admin"></div></section>\n\n<nav><button data-btn="mini_home" data-p="home" class="on" onclick="go(\'home\')">🏠<br>Home</button><button data-btn="mini_numbers" data-p="numbers" onclick="go(\'numbers\')">📞<br>Numbers</button><button data-btn="mini_profile" data-p="profile" onclick="go(\'profile\')">👤<br>Profile</button><button data-btn="mini_withdraw" data-p="withdraw" onclick="go(\'withdraw\')">💸<br>Withdraw</button><button data-p="admin" id="adminBtn" style="display:none" onclick="go(\'admin\')">👑<br>Admin</button></nav>\n<script>\nconst tg=window.Telegram?.WebApp; if(tg){tg.ready();tg.expand();}\nfunction getInitData(){if(tg&&tg.initData)return tg.initData;try{const h=new URLSearchParams(location.hash.slice(1));return h.get("tgWebAppData")||""}catch(e){return ""}}\nlet ME=null,curService="",timerInt=null,otpInt=null,deadline=0,ccRemoved=false,curNums=[];\nasync function api(path,body){const r=await fetch(path,{method:body?"POST":"GET",headers:{"Content-Type":"application/json","X-Telegram-Init-Data":getInitData()},body:body?JSON.stringify(body):undefined});const d=await r.json().catch(()=>({}));if(!r.ok)throw new Error(d.detail||"Error");return d;}\nfunction esc(s){return String(s??"").replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",\'"\':"&quot;"}[c]))}function jesc(s){var b=String.fromCharCode(92),q=String.fromCharCode(39);return esc(s).split(b).join(b+b).split(q).join(b+q)}\nfunction showErr(e){const x=document.getElementById("err");x.style.display="block";x.textContent=e.message||e;setTimeout(()=>x.style.display="none",5000)}\nfunction go(p){document.querySelectorAll(".page").forEach(x=>x.classList.remove("on"));document.getElementById("p-"+p).classList.add("on");document.querySelectorAll("nav button").forEach(b=>b.classList.toggle("on",b.dataset.p===p));if(p==="admin")loadAdmin();if(p==="numbers")loadMyNumbers();}\nfunction btnLabel(k,d){const c=((ME&&ME.buttons)||{})[k];return (c&&c.label)||d}\nfunction applyButtons(){const cfg=(ME&&ME.buttons)||{};const navKeys=["mini_home","mini_numbers","mini_profile","mini_withdraw"];const blueDef=["mini_get","mini_change","mini_custom","mini_change_name","mini_send_support"];document.querySelectorAll("[data-btn]").forEach(b=>{const k=b.dataset.btn;const c=cfg[k];if(!c)return;if(c.on===false){b.style.display="none";return}b.style.display="";if(c.label&&k!=="mini_copy_code")b.textContent=c.label+(k==="mini_page_info"&&b.dataset.page?" "+b.dataset.page:"");b.style.order=(typeof c.pos==="number"?c.pos:0);b.classList.remove("green","red","ghost","blue");if(c.style==="success")b.classList.add("green");else if(c.style==="danger")b.classList.add("red");else if(c.style==="primary")b.classList.add("blue");else if(k==="mini_submit")b.classList.add("green");else if(blueDef.includes(k))b.classList.add("blue");else if(navKeys.includes(k)){}else b.classList.add("ghost")});const nav=document.querySelector("nav");if(nav){const order=[...navKeys].sort((a,b)=>(((cfg[a]||{}).pos)||0)-(((cfg[b]||{}).pos)||0));order.forEach(k=>{nav.querySelectorAll("[data-btn]").forEach(b=>{if(b.dataset.btn===k)nav.appendChild(b)})});const ab=document.getElementById("adminBtn");if(ab)nav.appendChild(ab)}const lay=cfg._layout;if(lay&&lay!=="default"){document.querySelectorAll("#p-home .grid,#numcard .grid").forEach(g=>{g.style.gridTemplateColumns="repeat("+lay+",1fr)"})}}\nasync function load(){try{ME=await api("/api/mini/me");document.getElementById("hello").textContent="Hello "+(ME.name||"");document.getElementById("bal").textContent=ME.balance+" TK";document.getElementById("today").textContent=ME.today_otp;document.getElementById("total").textContent=ME.total_otp;document.getElementById("wdprog").textContent=ME.balance+"/"+ME.min_withdraw+" TK";document.getElementById("wdbar").style.width=Math.min(100,ME.balance*100/ME.min_withdraw)+"%";\ndocument.getElementById("profile").innerHTML=`<h2>${esc(ME.name)}</h2><p class="muted">@${esc(ME.username||"-")} · ID ${ME.user_id}</p><p>Balance <b>${ME.balance} TK</b> · PIN ${ME.has_pin?"Set ✅":"Not set"}</p>`;\ndocument.getElementById("chart").innerHTML=ME.earnings_7d.map(d=>`<div class="row item"><span>${esc(d.day)}</span><span>${d.codes} codes</span><b>${d.earn} TK</b></div>`).join("")||"<small>No data</small>";\ndocument.getElementById("codes").innerHTML=ME.recent_codes.map(c=>`<div class="item"><b>${esc(c.otp||"")}</b> <small>${esc(c.source)} · ${esc(c.number)} · +${c.earn} TK</small></div>`).join("")||"<small>No codes yet</small>";\ndocument.getElementById("wdinfo").textContent=ME.withdraw_on?("Minimum "+ME.min_withdraw+" TK · Balance "+ME.balance+" TK"):"Withdraw is currently OFF";\ndocument.getElementById("wdmethod").innerHTML=ME.withdraw_methods.map(m=>{const v=typeof m==="string"?m:m.name;const t=typeof m==="string"?m:(m.label||m.name);return `<option value="${esc(v)}">${esc(t)}</option>`}).join("");\ndocument.getElementById("wdhist").innerHTML=ME.withdraw_history.map(w=>`<div class="item">#${w.id} ${esc(w.method)} <b>${w.amount} TK</b> <span class="pill">${esc(w.status)}</span></div>`).join("")||"<small>No withdraw yet</small>";\nif(ME.is_admin)document.getElementById("adminBtn").style.display="block";applyButtons();\nloadServices();}catch(e){showErr(e);document.getElementById("hello").innerHTML="⚠️ "+esc(e.message||e)+"<br>Close this app and tap 📱 OPEN APP in the bot chat again. <button data-btn=\'mini_retry\' class=\'ghost\' onclick=\'load()\'>🔄 Retry</button>";applyButtons()}}\nasync function loadServices(){const d=await api("/api/mini/services");const sv=document.getElementById("services");if(d.layout)sv.style.gridTemplateColumns="repeat("+d.layout+",1fr)";sv.innerHTML=d.services.map(s=>{const n=typeof s==="string"?s:s.name;const cls=s.style==="success"?"green":(s.style==="danger"?"red":(s.style==="primary"?"":"ghost"));return `<button class="${cls}" onclick="loadCountries(\'${jesc(n)}\')">${esc(s.label||n)}</button>`}).join("");}\nlet ctyData=[],ctyFmt=1,ctyPage=0;\nasync function loadCountries(s){curService=s;ctyPage=0;const el=document.getElementById("countries");el.innerHTML=\'<div class="spin"></div>\';try{const d=await api("/api/mini/countries?service="+encodeURIComponent(s));ctyData=d.countries||[];ctyFmt=d.format||1;renderCountries()}catch(e){showErr(e);el.innerHTML=""}}\nfunction renderCountries(){const el=document.getElementById("countries");const cols=ctyFmt===2?1:(ctyFmt===3?3:2);const pages=ctyFmt===6?Math.max(1,Math.ceil(ctyData.length/10)):1;ctyPage=Math.max(0,Math.min(ctyPage,pages-1));const items=ctyFmt===6?ctyData.slice(ctyPage*10,ctyPage*10+10):ctyData;el.innerHTML=`<h3>${esc(curService)} — Select Country</h3><div class="grid" style="grid-template-columns:repeat(${cols},1fr)">`+items.map((c,i)=>{const cls=c.style==="success"?"green":(c.style==="danger"?"red":(c.style==="primary"?"blue":(c.hot?"green":"ghost")));const span=(ctyFmt===5&&c.hot)||(ctyFmt===4&&ctyPage===0&&i===0)?\' style="grid-column:1/-1"\':"";const rng=ctyFmt===8&&c.range?" ("+esc(c.range)+")":"";return `<button class="${cls}"${span} onclick="assign(\'${jesc(c.value||c.label)}\')">${esc(c.label)}${rng}${c.hot?" 🔥":""}${c.rate?" · "+c.rate+"৳":""}</button>`}).join("")+"</div>"+(pages>1?`<div class="grid" style="grid-template-columns:1fr 1fr 1fr;margin-top:10px"><button data-btn="mini_prev" class="ghost" onclick="ctyPage--;renderCountries()">⬅️ Prev Page</button><button data-btn="mini_page_info" data-page="${ctyPage+1}/${pages}" class="ghost">📄 Page ${ctyPage+1}/${pages}</button><button data-btn="mini_next" class="ghost" onclick="ctyPage++;renderCountries()">➡️ Next Page</button></div>`:"");applyButtons()}\nfunction loading(){document.getElementById("numcard").innerHTML=\'<div class="card"><div class="spin"></div><center>Searching number…</center></div>\'}\nasync function assign(label){loading();try{const d=await api("/api/mini/assign",{service:curService,country:label,count:+document.getElementById("numCount").value||1});showNumber(d)}catch(e){showErr(e);document.getElementById("numcard").innerHTML=""}}\nasync function customAssign(){loading();try{const d=await api("/api/mini/custom",{range:document.getElementById("customRange").value,count:+document.getElementById("customCount").value||1});showNumber(d)}catch(e){showErr(e);document.getElementById("numcard").innerHTML=""}}\nasync function changeNum(){loading();try{showNumber(await api("/api/mini/change",{}))}catch(e){showErr(e)}}\nfunction stripCC(n){return n.length>10?n.slice(-10):n}\nfunction showNumber(d){if(!d.numbers||!d.numbers.length){document.getElementById("numcard").innerHTML=`<div class="card">❌ ${esc(d.message||"No number available right now")}</div>`;return}\ncurNums=d.numbers;deadline=Date.now()+(d.timer_minutes||0)*60000;\ndocument.getElementById("numcard").innerHTML=`<div class="pill">✅ ${d.numbers.length} Number Ready · ${esc(d.service||"")}</div>`+d.numbers.map((n,i)=>`<div class="card" id="card-${i}"><div class="muted">Number ${i+1}</div><div class="num" id="num-${i}">+${esc(n)}</div><p>⏳ Time Left: <b class="tleft">--:--</b></p><div class="bar"><i class="tbar" style="width:100%"></i></div><div id="otpbox-${i}"><p class="muted">Waiting for OTP…</p></div><div class="grid"><button data-btn="mini_copy" class="ghost" onclick="copyNum(${i},this)">📋 Copy Number</button><button data-btn="mini_cc" class="ghost" onclick="toggleCC(${i})">Add / Remove CC</button></div></div>`).join("")+`<button data-btn="mini_change" style="width:100%" onclick="changeNum()">🔄 Change Number</button>`;\nccState=d.numbers.map(()=>false);applyButtons();startTimer(d.timer_minutes);pollOtp();}\nlet ccState=[];\nfunction copyNum(i,btn){const v=ccState[i]?stripCC(curNums[i]):curNums[i];navigator.clipboard&&navigator.clipboard.writeText(v);btn.textContent=btnLabel("mini_copied","✅ Copied")}\nfunction toggleCC(i){ccState[i]=!ccState[i];document.getElementById("num-"+i).textContent="+"+(ccState[i]?stripCC(curNums[i]):curNums[i])}\nfunction stripCC(n){return n.length>10?n.slice(-10):n}\nfunction startTimer(mins){clearInterval(timerInt);if(!mins)return;const total=mins*60000;timerInt=setInterval(()=>{const left=Math.max(0,deadline-Date.now());const s=Math.ceil(left/1000);document.querySelectorAll(".tleft").forEach(el=>el.textContent=String(Math.floor(s/60)).padStart(2,"0")+":"+String(s%60).padStart(2,"0"));document.querySelectorAll(".tbar").forEach(el=>el.style.width=(left*100/total)+"%");if(left<=0)clearInterval(timerInt)},1000)}\nfunction pollOtp(){clearInterval(otpInt);const tick=async()=>{try{const d=await api("/api/mini/my-numbers");let any=false;curNums.forEach((num,i)=>{const hit=d.numbers.find(n=>n.number===num);const codes=(hit&&hit.codes)||[];if(codes.length){any=true;document.getElementById("otpbox-"+i).innerHTML=codes.map((c,j)=>`<div class="item"><span class="pill">Code ${j+1}</span> <span class="otp" style="font-size:26px">${esc(c.otp)}</span> <small>+${c.earn} TK</small><br><button data-btn="mini_copy_code" class="ghost" onclick="navigator.clipboard&&navigator.clipboard.writeText(\'${jesc(c.otp)}\');this.textContent=btnLabel(\'mini_copied\',\'✅ Copied\')">${esc(btnLabel(\'mini_copy_code\',\'📋 Copy Code\'))} ${j+1}</button></div>`).join("")}});if(any){applyButtons();load()}}catch(e){}};tick();otpInt=setInterval(tick,4000)}\nasync function loadMyNumbers(){try{const d=await api("/api/mini/my-numbers");document.getElementById("mynumbers").innerHTML=d.numbers.map(n=>`<div class="item"><b>+${esc(n.number)}</b> <small>${esc(n.service||n.range||"")}</small>${(n.codes||[]).map((c,j)=>`<div><span class="pill">Code ${j+1}</span> <span class="otp" style="font-size:24px">${esc(c.otp)}</span> <small>+${c.earn} TK</small></div>`).join("")}</div>`).join("")||"<small>No numbers yet</small>"}catch(e){showErr(e)}}\nasync function fakeName(){try{const d=await api("/api/mini/fake-name");document.getElementById("extra").innerHTML=`<div class="card"><h3>🎭 ${esc(d.name)}</h3><p class="muted">${esc(d.details||"")}</p><button data-btn="mini_change_name" onclick="fakeName()">🔄 Change Name</button></div>`;applyButtons()}catch(e){showErr(e)}}\nfunction supportBox(){document.getElementById("extra").innerHTML=`<div class="card"><h3>💬 Support</h3><textarea id="supText" placeholder="Write your problem"></textarea><button data-btn="mini_send_support" style="width:100%" onclick="sendSupport()">Send to Admin</button></div>`;applyButtons()}\nasync function sendSupport(){try{await api("/api/mini/support",{text:document.getElementById("supText").value});alert("✅ Support ticket created")}catch(e){showErr(e)}}\nasync function withdraw(){try{const d=await api("/api/mini/withdraw",{method:document.getElementById("wdmethod").value,amount:+document.getElementById("wdamount").value,account:document.getElementById("wdaccount").value,pin:document.getElementById("wdpin").value});alert("✅ Withdraw request #"+d.id+" submitted");load();}catch(e){showErr(e)}}\nasync function loadAdmin(){const el=document.getElementById("admin");el.innerHTML=\'<div class="spin"></div>\';try{const d=await api("/api/mini/admin/dashboard");el.innerHTML=`\n<div class="grid"><div class="card">Users<div class="big">${d.users}</div></div><div class="card">Today OTP<div class="big">${d.today_otp}</div></div><div class="card">Paid<div class="big">${d.paid} TK</div></div><div class="card">Profit<div class="big">${d.profit} TK</div></div></div>\n<div class="card"><h3>Prime Number</h3>${d.controls.map(p=>`<div class="row item"><span>${esc(p.name)}</span><span class="pill">Number ${p.number_on?"ON":"OFF"} · Console ${p.console_on?"ON":"OFF"}</span></div>`).join("")}<p class="muted">Prime Hosters: ${esc(d.hosters||"—")}</p></div>\n<div class="card"><h3>Pending Withdraw</h3>${d.pending_withdraw.map(w=>`<div class="item">#${w.id} ${esc(w.name)} · ${esc(w.method)} <b>${w.amount} TK</b><br><small>${esc(w.account)}</small><div class="grid"><button class="green" onclick="resolveWd(${w.id},\'approve\')">✅ Approve</button><button class="red" onclick="resolveWd(${w.id},\'reject\')">❌ Reject</button></div></div>`).join("")||"<small>None</small>"}</div>\n<div class="card"><h3>Bot Switches</h3>${d.switches.map(s=>`<div class="row item"><span>${esc(s.label)}</span><button class="${s.on?"green":"red"}" onclick="toggleSwitch(\'${jesc(s.key)}\')">${s.on?"ON":"OFF"}</button></div>`).join("")}</div>\n<div class="card"><h3>Services ON/OFF</h3>${d.services.map(s=>`<div class="row item"><span>${esc(s.name)}</span><button class="${s.on?"green":"red"}" onclick="toggleService(\'${jesc(s.name)}\')">${s.on?"ON":"OFF"}</button></div>`).join("")}</div>\n<div class="card"><h3>Prime Number Controls</h3>${d.controls.map(p=>`<div class="item"><b>${esc(p.name)}</b><div class="grid"><button class="${p.number_on?"green":"red"}" onclick="toggleControl(\'${jesc(p.key)}\',\'number\')">Number ${p.number_on?"ON":"OFF"}</button><button class="${p.console_on?"green":"red"}" onclick="toggleControl(\'${jesc(p.key)}\',\'console\')">Console ${p.console_on?"ON":"OFF"}</button></div></div>`).join("")}</div>\n<div class="card"><h3>Settings</h3><label>Number Timer (min, 0=OFF)<input id="aTimer" type="number" value="${d.timer_minutes}"></label><label>Min Withdraw TK<input id="aMin" type="number" value="${d.min_withdraw}"></label><button style="width:100%" onclick="saveSettings()">Save Settings</button></div>\n<div class="card"><h3>User Lookup</h3><input id="aQuery" placeholder="User ID or @username"><button style="width:100%" onclick="lookup()">Search</button><div id="aUser"></div></div>\n<div class="card"><h3>Live Traffic</h3>${d.traffic.map(t=>`<div class="item"><small>${esc(t)}</small></div>`).join("")||"<small>No recent traffic</small>"}</div>`;\n}catch(e){showErr(e);el.innerHTML=""}}\nasync function resolveWd(id,a){if(!confirm(a+" withdraw #"+id+"?"))return;try{await api("/api/mini/admin/withdraw-resolve",{id,action:a});loadAdmin()}catch(e){showErr(e)}}\nasync function toggleSwitch(k){try{await api("/api/mini/admin/switch",{key:k});loadAdmin()}catch(e){showErr(e)}}\nasync function toggleService(n){try{await api("/api/mini/admin/service",{name:n});loadAdmin()}catch(e){showErr(e)}}\nasync function toggleControl(k,kind){try{await api("/api/mini/admin/api",{provider:k,kind});loadAdmin()}catch(e){showErr(e)}}\nasync function saveSettings(){try{await api("/api/mini/admin/settings",{timer_minutes:+document.getElementById("aTimer").value,min_withdraw:+document.getElementById("aMin").value});alert("✅ Saved");loadAdmin()}catch(e){showErr(e)}}\nasync function lookup(){try{const d=await api("/api/mini/admin/user?q="+encodeURIComponent(document.getElementById("aQuery").value));document.getElementById("aUser").innerHTML=`<div class="item"><b>${esc(d.name)}</b> @${esc(d.username||"-")}<br>ID ${d.user_id} · Balance ${d.balance} TK · Today OTP ${d.today_otp} · Total ${d.total_otp}</div>`}catch(e){showErr(e)}}\nload();\n</script></body></html>\n'
_mini_rate: dict[int, list[float]] = {}


def _mini_validate(init_data: str) -> dict[str, Any]:
    if not TELEGRAM_BOT_TOKEN or not init_data:
        raise HTTPException(status_code=401, detail="no_initdata: open from bot OPEN APP button")
    pairs = dict(_parse_qsl(init_data, keep_blank_values=True))
    given = pairs.pop("hash", "")
    if not given:
        raise HTTPException(status_code=401, detail="bad_hash: invalid Telegram data")
    check = "\n".join(f"{k}={pairs[k]}" for k in sorted(pairs))
    secret = hmac.new(b"WebAppData", TELEGRAM_BOT_TOKEN.encode(),
                      hashlib.sha256).digest()
    calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(calc, given):
        raise HTTPException(status_code=401, detail="bad_hash: invalid Telegram data")
    try:
        auth_date = int(pairs.get("auth_date") or 0)
        user = _json.loads(pairs.get("user") or "{}")
    except (ValueError, TypeError):
        raise HTTPException(status_code=401, detail="bad_user: invalid Telegram data")
    if not auth_date or abs(_time.time() - auth_date) > 86400:
        raise HTTPException(status_code=401, detail="expired: session expired, reopen app")
    if not isinstance(user, dict) or not user.get("id"):
        raise HTTPException(status_code=401, detail="no_user: invalid Telegram user")
    return user


def _mini_user(request: Request, admin: bool = False, allow_off: bool = False):
    bot = getattr(app.state, "bot", None)
    if not bot:
        raise HTTPException(status_code=503, detail="Bot not ready")
    if not bot._miniapp_on() and not allow_off:
        raise HTTPException(status_code=403, detail="Mini App is OFF")
    user = _mini_validate(request.headers.get("X-Telegram-Init-Data", ""))
    uid = int(user["id"])
    now = _time.time()
    hits = [t for t in _mini_rate.get(uid, []) if now - t < 60]
    if len(hits) >= 120:
        raise HTTPException(status_code=429, detail="Too many requests")
    hits.append(now)
    _mini_rate[uid] = hits
    if db.is_user_banned(uid):
        raise HTTPException(status_code=403, detail="Account banned")
    if admin and not bot._is_admin(uid):
        raise HTTPException(status_code=403, detail="Admin only")
    name = " ".join(x for x in [user.get("first_name"), user.get("last_name")] if x) or "User"
    db.upsert_user(uid, name, user.get("username"))
    return bot, uid, name, user.get("username")


@app.get("/miniapp")
async def miniapp_page():
    bot = getattr(app.state, "bot", None)
    if bot is not None and not bot._miniapp_on():
        return _HTMLResponse(
            "<!doctype html><meta charset=utf-8><title>MR Prime Number</title>"
            "<body style='font-family:system-ui;background:#04101d;color:#eaf7ff;"
            "padding:24px'><h2>📱 Mini App is OFF</h2>"
            "<p>Please use the bot chat menu.</p></body>",
            status_code=403)
    return _HTMLResponse(_MINI_HTML)


@app.get("/api/mini/me")
async def mini_me(request: Request):
    bot, uid, name, username = _mini_user(request)
    details = db.get_user_code_details(uid, limit=10)
    recent = [{"otp": r.get("otp") or "", "source": public_safe_text(r.get("source") or ""),
               "number": r.get("number") or "",
               "earn": round(float(r.get("user_earned_bdt") or 0), 2)}
              for r in details.get("sms", [])]
    # 7-day earnings from recent code details is limited; use breakdown totals
    # plus per-day grouping of the user's messages via code details dates.
    earn7: dict[str, dict[str, Any]] = {}
    for r in details.get("sms", []):
        ts = int(r.get("created_at") or 0)
        day = datetime.datetime.fromtimestamp(
            ts, datetime.timezone(datetime.timedelta(hours=6))).strftime("%d %b") if ts else "-"
        e = earn7.setdefault(day, {"day": day, "codes": 0, "earn": 0.0})
        e["codes"] += 1
        e["earn"] = round(e["earn"] + float(r.get("user_earned_bdt") or 0), 2)
    _wm = bot._a2z().get("wm") or {}
    _wm_order = [str(x) for x in (_wm.get("order") or [])]
    _methods = sorted(bot._get_enabled_withdraw_methods(), key=lambda m: (
        _wm_order.index(m) if m in _wm_order else len(_wm_order)))
    _wm_cfg = _wm.get("methods") or {}
    hist = [{"id": w["id"], "method": public_safe_text(w["method"]),
             "amount": round(float(w["amount_bdt"]), 2), "status": w["status"]}
            for w in db.list_user_withdraw_requests(uid, limit=10)]
    return {
        "user_id": uid, "name": name, "username": username or "",
        "is_admin": bot._is_admin(uid),
        "balance": round(db.get_user_balance(uid), 2),
        "today_otp": db.get_user_today_otp_count(uid),
        "total_otp": db.get_user_total_otp_count(uid),
        "min_withdraw": bot._get_min_withdraw(),
        "withdraw_on": bot._withdraw_on(),
        "withdraw_methods": [
            {"name": public_safe_text(m),
             "label": public_safe_text(
                 (f"{(_wm_cfg.get(m) or {}).get('icon')} {m}"
                  if (_wm_cfg.get(m) or {}).get("icon") else m))}
            for m in _methods],
        "has_pin": db.has_withdraw_pin(uid),
        "buttons": bot.mini_button_config(),
        "recent_codes": recent, "earnings_7d": list(earn7.values()),
        "withdraw_history": hist,
    }


@app.get("/api/mini/services")
async def mini_services(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    services = [s for s in bot._all_services() if bot._service_visible(s)
                and (s == "Instagram" or bot._collect_country_buttons(s))]
    colors = bot._service_colors()
    return {"layout": bot._service_layout(mini=True),
            "services": [{"name": s,
                          "label": (bot._service_icon(s) + " " +
                                    bot._svc_display_name(s)),
                          "style": colors.get(s.lower(), "default")}
                         for s in services]}


@app.get("/api/mini/countries")
async def mini_countries(request: Request, service: str = ""):
    bot, uid, _n, _u = _mini_user(request)
    if not service or not bot._service_visible(service):
        raise HTTPException(status_code=404, detail="Service not available")
    hot = await bot._get_hot_ranges(service)
    btns = bot._collect_country_buttons(service, hot)
    out = []
    _custom = bot._rong_custom()
    _mode = bot._rong_mode()
    for b in btns:
        value = _re.sub(r"\s*·\s*[0-9.]+৳$", "", b["text"]).replace(" 🔥", "").strip()
        label = _re.sub(r"\s*·\s*[0-9.]+৳$", "",
                        b.get("display") or b["text"]).replace(" 🔥", "").strip()
        m = _re.search(r"·\s*([0-9.]+)৳$", b["text"])
        _ckey = f"{service}|{b['key']}".lower()
        style = b.get("style") if (_ckey in _custom or _mode != "hot") else None
        out.append({"label": label, "value": value,
                    "hot": bool(b.get("hot")), "style": style,
                    "range": "",  # range/stock/provider: admin only
                    "rate": float(m.group(1)) if m else None})
    return {"countries": out, "format": bot._sajano_format()}


@app.post("/api/mini/assign")
async def mini_assign(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    body = await request.json()
    return await bot.mini_assign(uid, str(body.get("service") or "")[:60],
                                 str(body.get("country") or "")[:120],
                                 int(body.get("count") or 1))


@app.post("/api/mini/custom")
async def mini_custom(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    body = await request.json()
    return await bot.mini_custom(uid, str(body.get("range") or "")[:30],
                                 int(body.get("count") or 1))


@app.post("/api/mini/change")
async def mini_change(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    return await bot.mini_change(uid)


@app.get("/api/mini/my-numbers")
async def mini_my_numbers(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    out, seen = [], set()
    _details = db.get_user_code_details(uid, limit=100)
    _codes_by_num: dict[str, list] = {}
    for _r in reversed(_details.get("sms", [])):
        if _r.get("otp"):
            _codes_by_num.setdefault(str(_r.get("number") or ""), []).append(
                {"otp": _r["otp"], "earn": round(float(_r.get("user_earned_bdt") or 0), 2),
                 "source": public_safe_text(_r.get("source") or "")})
    for r in db.get_user_active_mk_requests(uid):
        num = str(r.get("number") or "")
        if not num or num in seen:
            continue
        seen.add(num)
        msgs = db.get_messages_for_number(num, limit=1)
        _bare = strip_range_prefix(r.get("range_code") or "")
        out.append({"number": num,
                    "service": public_safe_text(r.get("service_name") or ""),
                    "range": public_safe_text(
                        (lambda c: c if c != "Unknown" else _bare)(
                            country_for_range(_bare))),
                    "otp": (msgs[0].get("otp") if msgs else "") or "",
                    "codes": _codes_by_num.get(num, []),
                    "sms": public_safe_text(
                        (msgs[0].get("message") if msgs else "") or "")})
    for r in db.get_user_assigned_numbers(uid):
        num = str(r.get("number") or "")
        if not num or num in seen:
            continue
        seen.add(num)
        msgs = db.get_messages_for_number(num, limit=1)
        _bare = strip_range_prefix(r.get("range_name") or "")
        out.append({"number": num, "service": "",
                    "range": public_safe_text(
                        (lambda c: c if c != "Unknown" else _bare)(
                            country_for_range(_bare))),
                    "otp": (msgs[0].get("otp") if msgs else "") or "",
                    "codes": _codes_by_num.get(num, []),
                    "sms": public_safe_text(
                        (msgs[0].get("message") if msgs else "") or "")})
    return {"numbers": out[:20]}


@app.get("/api/mini/fake-name")
async def mini_fake_name(request: Request):
    bot, uid, _n, _u = _mini_user(request)
    from bot_logic import _build_fake_name_card
    text, markup = _build_fake_name_card()
    names = [b["copy_text"]["text"] for row in markup["inline_keyboard"]
             for b in row if b.get("copy_text")]
    lang = _re.search(r"Language:</b>\s*([^<]+)", text)
    return {"name": " ".join(names), "details": (lang.group(1) if lang else "")}


@app.post("/api/mini/support")
async def mini_support(request: Request):
    bot, uid, name, username = _mini_user(request)
    body = await request.json()
    text = str(body.get("text") or "").strip()[:2000]
    if not text:
        raise HTTPException(status_code=400, detail="Write a message")
    import html as _html
    uname = f"@{_html.escape(username)}" if username else "no username"
    ticket = bot._create_ticket(uid, name, username, text)
    await bot._notify_admins(
        f"🎫 <b>Support Ticket #{ticket['id']}</b>\n👤 {_html.escape(name)} ({uname})\n"
        f"🆔 <code>{uid}</code>\n\n{_html.escape(text)}",
        reply_markup={"inline_keyboard": [[{"text": f"🎫 Open Ticket #{ticket['id']}", "callback_data": f"ticket_detail:{ticket['id']}", "style": "success"}]]})
    db.log_action(uid, "MiniApp", None, "mini_support ticket " + str(ticket["id"]))
    return {"ok": True, "ticket_id": ticket["id"], "status": "open"}


@app.post("/api/mini/withdraw")
async def mini_withdraw(request: Request):
    bot, uid, name, username = _mini_user(request)
    body = await request.json()
    _method = str(body.get("method") or "")[:20]
    if _method not in bot._get_enabled_withdraw_methods():
        _method = next((m for m in bot._get_enabled_withdraw_methods()
                        if public_safe_text(m) == _method), _method)
    try:
        return await bot.mini_withdraw(
            uid, name, username, _method,
            float(body.get("amount") or 0), str(body.get("account") or "")[:64],
            str(body.get("pin") or "")[:12])
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc))


@app.get("/api/mini/admin/dashboard")
async def mini_admin_dashboard(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    stats = db.get_stats()
    totals = db.get_withdraw_totals()
    summary = bot._today_otp_summary()
    providers = []
    for key, label in (("mk", "MK Network"), ("ivas", "IVAS"),
                       ("miahsms", "MiahSMS"), ("stex", "STEX"), ("voltx", "VoltxSMS")):
        providers.append({
            "key": key, "name": label,
            "number_on": db.get_setting(f"api_{key}_number_enabled", "on") != "off",
            "console_on": db.get_setting(f"api_{key}_console_enabled", "on") != "off"})
    pending = [{"id": w["id"], "name": w.get("full_name") or "",
                "method": w["method"], "amount": round(float(w["amount_bdt"]), 2),
                "account": w.get("account") or ""}
               for w in db.list_withdraw_requests("pending", limit=20)]
    switches = [{"key": k, "label": label, "on": bot._switch_on(k)}
                for k, label, _s in bot._SWITCHES]
    services = [{"name": s, "on": bot._service_visible(s)} for s in bot._all_services()]
    traffic = []
    try:
        snap = bot._build_radar_snapshot()
        for svc, data in list((snap.get("services") or {}).items())[:8]:
            traffic.append(f"{svc}: {data.get('total', 0)} live codes")
    except Exception:
        pass
    hosters = ""
    try:
        info = await bot._railway_cost_info()
        if info.get("cost") is not None:
            hosters = f"Cost ${info['cost']:.2f}"
            if info.get("left") is not None:
                hosters += f" · Credit left ${info['left']:.2f}"
        elif info.get("error"):
            hosters = str(info["error"])
    except Exception:
        hosters = "Unavailable"
    import bot_logic as _bl
    return {
        "users": stats.get("total_users", 0),
        "today_otp": summary.get("total_otps", 0) if isinstance(summary, dict) else 0,
        "paid": totals.get("all_paid_bdt", 0),
        "profit": round(float(summary.get("profit_bdt", 0) or 0), 2) if isinstance(summary, dict) else 0,
        "controls": providers, "pending_withdraw": pending,
        "switches": switches, "services": services, "traffic": traffic,
        "hosters": hosters, "timer_minutes": _bl._NUMBER_TIMER_MINUTES,
        "min_withdraw": bot._get_min_withdraw(),
    }


@app.post("/api/mini/admin/withdraw-resolve")
async def mini_admin_resolve(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    body = await request.json()
    try:
        return await bot.mini_resolve_withdraw(uid, int(body.get("id") or 0),
                                               str(body.get("action") or ""))
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc))


@app.post("/api/mini/admin/switch")
async def mini_admin_switch(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True, allow_off=True)
    body = await request.json()
    key = str(body.get("key") or "")
    match = [x for x in bot._SWITCHES if x[0] == key]
    if not match:
        raise HTTPException(status_code=400, detail="Unknown switch")
    new_val = "off" if bot._switch_on(key) else "on"
    db.set_setting(match[0][2], new_val)
    if key in ("multi_num_2", "multi_num_3") and new_val == "on":
        db.set_setting("multi_num_3" if key == "multi_num_2" else "multi_num_2", "off")
    if key == "mini_app":
        bot._schedule_miniapp_menu_button(force=True)
    db.log_action(uid, "MiniApp", None, "mini_switch " + str(f"{key}={new_val}"))
    return {"ok": True, "on": new_val == "on"}


@app.post("/api/mini/admin/service")
async def mini_admin_service(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    body = await request.json()
    name = str(body.get("name") or "")[:60]
    if name not in bot._all_services():
        raise HTTPException(status_code=400, detail="Unknown service")
    db.toggle_enabled_service(name)
    db.log_action(uid, "MiniApp", None, "mini_service " + str(name))
    return {"ok": True, "on": bot._service_visible(name)}


@app.post("/api/mini/admin/api")
async def mini_admin_api(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    body = await request.json()
    prov, kind = str(body.get("provider") or ""), str(body.get("kind") or "")
    if prov not in ("mk", "ivas", "miahsms", "stex", "voltx") or kind not in ("number", "console"):
        raise HTTPException(status_code=400, detail="Unknown API control")
    setting = f"api_{prov}_{kind}_enabled"
    new_val = "off" if db.get_setting(setting, "on") != "off" else "on"
    db.set_setting(setting, new_val)
    db.log_action(uid, "MiniApp", None, "mini_api " + str(f"{setting}={new_val}"))
    return {"ok": True, "on": new_val == "on"}


@app.post("/api/mini/admin/settings")
async def mini_admin_settings(request: Request):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    body = await request.json()
    timer = int(body.get("timer_minutes") or 0)
    min_wd = float(body.get("min_withdraw") or 0)
    if timer < 0 or timer > 60:
        raise HTTPException(status_code=400, detail="Timer must be 0-60")
    if min_wd <= 0 or min_wd > 100000:
        raise HTTPException(status_code=400, detail="Invalid min withdraw")
    db.set_setting("number_timer_minutes", str(timer))
    db.set_setting("min_withdraw_bdt", str(min_wd))
    import bot_logic as _bl
    _bl._NUMBER_TIMER_MINUTES = timer
    db.log_action(uid, "MiniApp", None, "mini_settings " + str(f"timer={timer} min={min_wd}"))
    return {"ok": True}


@app.get("/api/mini/admin/user")
async def mini_admin_user(request: Request, q: str = ""):
    bot, uid, _n, _u = _mini_user(request, admin=True)
    info = db.lookup_user_details(q[:80])
    if not info:
        raise HTTPException(status_code=404, detail="User not found")
    user = info["user"]
    target = int(user["user_id"])
    return {"user_id": target, "name": user.get("full_name") or "",
            "username": user.get("username") or "",
            "balance": round(db.get_user_balance(target), 2),
            "today_otp": db.get_user_today_otp_count(target),
            "total_otp": info.get("total_codes", 0)}


@app.post("/webhook/ivas")
async def ivas_webhook(request: Request) -> dict[str, Any]:
    bot: TelegramBotHandler | None = getattr(app.state, "bot", None)
    if not bot or (getattr(db, "_is_pg", False) and not getattr(db, "handover_done", True)):
        # Passive (deploy handover): the old container still handles codes;
        # polling picks this SMS up anyway once this one takes over.
        raise HTTPException(status_code=503, detail="Bot not ready")

    raw_body = await request.body()
    ts = request.headers.get("X-IVAS-Timestamp", "")
    sig = request.headers.get("X-IVAS-Signature", "")
    if not bot.ivas.verify_webhook_signature(ts, sig, raw_body):
        raise HTTPException(status_code=401, detail="Invalid signature")

    delivery_id = request.headers.get("X-IVAS-Delivery", "")
    # EgressFix: webhook retry dedupe in memory (no deliveries row).
    if delivery_id and not db.console_seen_add("wh:" + delivery_id):
        return {"ok": True, "duplicate": True}

    try:
        body = await request.json()
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid JSON")

    event = str(body.get("event") or body.get("type") or "")
    data = body.get("data") or body.get("message") or {}
    bot._ivas_last_webhook_at = __import__("time").time()
    # EditName 2026-12-28: IVAS docs — answer 2xx within 5 seconds, do
    # slow work after. Telegram sends / DB writes / syncs run in ONE
    # background worker (FIFO lock keeps arrival order); the reply goes
    # back to IVAS at once so a slow Telegram can never trip the
    # "20 failures in a row -> webhook off" rule.
    _t = asyncio.create_task(_ivas_webhook_process(bot, event, data, body))
    _WEBHOOK_TASKS.add(_t)
    _t.add_done_callback(_WEBHOOK_TASKS.discard)
    return {"ok": True}


_WEBHOOK_TASKS: set = set()
_WEBHOOK_LOCK: asyncio.Lock | None = None


def _ivas_event_range(data) -> str:
    """Range name from a number.assigned/removed payload (several shapes).
    Returns "" when IVAS did not send one (never "Unknown")."""
    if not isinstance(data, dict):
        return ""
    cands = []
    for k in ("range_name", "rangeName", "range_title", "range_label", "range"):
        v = data.get(k)
        if isinstance(v, dict):
            for kk in ("name", "range_name", "title", "label"):
                if v.get(kk):
                    cands.append(v.get(kk))
                    break
        elif v not in (None, ""):
            cands.append(v)
    num = data.get("number")
    if isinstance(num, dict):
        for k in ("range_name", "range"):
            v = num.get(k)
            if isinstance(v, dict):
                v = v.get("name")
            if v:
                cands.append(v)
    for c in cands:
        name = str(c or "").strip()
        if name and name.lower() not in ("unknown", "none", "null"):
            return name
    return ""


def _ivas_event_number(data) -> str:
    if not isinstance(data, dict):
        return ""
    v = data.get("number") or data.get("phone_number") or data.get("phone") or data.get("msisdn")
    if isinstance(v, dict):
        v = v.get("number") or v.get("phone") or v.get("msisdn") or ""
    return "".join(ch for ch in str(v or "") if ch.isdigit())


async def _ivas_webhook_process(bot, event, data, body) -> None:
    global _WEBHOOK_LOCK
    if _WEBHOOK_LOCK is None:
        _WEBHOOK_LOCK = asyncio.Lock()
    async with _WEBHOOK_LOCK:
        try:
            await _ivas_webhook_process_inner(bot, event, data, body)
        except Exception as exc:
            logger.exception("IVAS webhook processing failed (%s)", event)
            _clog_event(bot, "ivas", "error",
                        number=_ivas_event_number(data),
                        reason=f"webhook {type(exc).__name__}")


async def _ivas_webhook_process_inner(bot, event, data, body) -> None:
    thread_id = int(TELEGRAM_THREAD_ID) if TELEGRAM_THREAD_ID.isdigit() else None

    if event == "number.assigned":
        num = _ivas_event_number(data)
        rng = _ivas_event_range(data)
        if num and rng:
            # Number usable at once; the card waits for the debounced
            # sync so it shows the whole batch's stock, not "1".
            await asyncio.to_thread(db.bulk_upsert_numbers, [(num, rng)])
        # No range in the payload: never park it in "Unknown" — the
        # triggered sync brings it in under its real range.
        try:
            bot._ivas_event_sync_schedule("number.assigned")
        except Exception:
            logger.exception("ivas event sync schedule failed")
    elif event == "number.removed":
        num = _ivas_event_number(data)
        if num:
            await asyncio.to_thread(db.remove_number, num)
            # Returned on IVAS -> range at 0 is removed from the bot.
            try:
                bot._ivas_range_lifecycle_bg(True)
            except Exception:
                pass
        try:
            bot._ivas_event_sync_schedule("number.removed")
        except Exception:
            logger.exception("ivas event sync schedule failed")
    elif event in ("message.received", "sms.received", "message", ""):
        _payload = data if isinstance(data, dict) and data else body
        if isinstance(_payload, dict) and (_payload.get("number")
                or _payload.get("phone_number") or _payload.get("msisdn")
                or isinstance(_payload.get("data"), dict)
                or isinstance(_payload.get("message"), dict)):
            await _process_ivas_message(bot, _payload, live=True)


if __name__ == "__main__":
    import uvicorn

    uvicorn.run(
        "app:app",
        host=os.getenv("HOST", "0.0.0.0"),
        port=int(os.getenv("PORT", "8000")),
        reload=False,
    )
