"""Format OTP messages for Telegram user inbox and public OTP Group."""

from __future__ import annotations

from collections import OrderedDict
import html
import re
import secrets
from typing import Any

from mk_catalog import format_country_with_flag

# OTP extraction (Prime 2026-12-23, Voltx full SMS): the panel copy text is
# like "Facebook: <#> 046 060 is your Instagram code. Don't share it.
# SIYRxKrru1t" — the copyable code is 046060 (spaced groups joined), the
# trailing app-hash token and the sender/service prefix are ignored, and a
# masked placeholder such as 000000 is NEVER a code. Candidates are scored
# by proximity to code keywords so dates / refs / phone digits elsewhere in
# the SMS do not win over the real code.
_OTP_KEYWORDS = (
    "code", "otp", "verification", "verify", "passcode", "pin",
    "one-time", "one time", "security", "authentication", "confirm",
    "is your", "your code", "<#>", "use ", "enter",
)
# Date / time spans whose digits must never be picked as a code.
_DATE_SPAN_PATTERN = re.compile(
    r"\b\d{1,4}[/.\-]\d{1,2}[/.\-]\d{1,4}\b"
    r"|\b\d{1,2}:\d{2}(?::\d{2})?\b"
)
# Grouped code: 046 060 / 123-456 / 12 34 56 / 1234 5678 (total 4-8 digits).
_GROUPED_OTP_PATTERN = re.compile(
    r"(?<![A-Za-z0-9])\d{2,4}(?:[ \-]\d{2,4}){1,2}(?![A-Za-z0-9])"
)
# Contiguous code, optionally letter-prefixed (G-482913), 4-8 digits.
_PLAIN_OTP_PATTERN = re.compile(
    r"(?<![A-Za-z0-9])(?:[A-Za-z]{1,3}-)?\d{4,8}(?![A-Za-z0-9])"
)
_MASKED_OTP_PATTERN = re.compile(r"^[0\*xX•·\- ]+$")


def is_masked_otp_placeholder(value: Any) -> bool:
    """True for panel-masked codes (000000, ******, xxxxxx, 'OTP: 000000').

    Such a value must never be delivered as the code; the caller should
    look for the full SMS in another field or retry on the next poll.
    """
    text = str(value or "").strip()
    if not text:
        return False
    # Strip a leading label like "OTP:" / "Code -" before judging.
    text = re.sub(r"^(?:otp|code|pin)\s*[:\-]?\s*", "", text, flags=re.IGNORECASE)
    if not text or len(text) > 12:
        return False
    if not _MASKED_OTP_PATTERN.match(text):
        return False
    digits = re.sub(r"\D", "", text)
    return not digits or set(digits) == {"0"}


def clean_otp_value(value: Any) -> str | None:
    """Normalize a dedicated code field; None for masked/invalid values.

    Accepts 046060, grouped 046 060 / 123-456 (joined), and letter-prefixed
    G-482913. Rejects 000000 and other placeholders, phone-length digit
    runs, and anything that is not purely a code.
    """
    text = str(value or "").strip()
    if not text or is_masked_otp_placeholder(text):
        return None
    m = re.fullmatch(r"([A-Za-z]{1,3}-)?(\d{4,8})", text)
    if m:
        return text if set(m.group(2)) != {"0"} else None
    if re.fullmatch(r"\d{2,4}(?:[ \-]\d{2,4}){1,2}", text):
        digits = re.sub(r"\D", "", text)
        if 4 <= len(digits) <= 8 and set(digits) != {"0"}:
            return digits
    return None


def extract_otp(message: str) -> str | None:
    """Return the likely OTP/verification code from a full SMS body.

    Spaced/hyphenated groups are joined (046 060 -> 046060). Candidates
    inside dates/times, longer digit runs (phone numbers), and
    alphanumeric hash tokens are excluded; all-zero placeholders are
    rejected. Keyword proximity decides between competing candidates.
    """
    text = str(message or "")
    if not text.strip() or is_masked_otp_placeholder(text):
        return None
    low = text.lower()
    date_spans = [(m.start(), m.end()) for m in _DATE_SPAN_PATTERN.finditer(text)]

    def _in_date(start: int, end: int) -> bool:
        return any(start < d_end and end > d_start for d_start, d_end in date_spans)

    candidates: list[tuple[int, int, str]] = []  # (start, end, code)
    for m in _GROUPED_OTP_PATTERN.finditer(text):
        digits = re.sub(r"\D", "", m.group(0))
        if not (4 <= len(digits) <= 8) or set(digits) == {"0"}:
            continue
        # A longer grouped digit sequence (phone/date) is not a code:
        # reject when digit groups continue on either side.
        before = text[max(0, m.start() - 6):m.start()]
        after = text[m.end():m.end() + 6]
        if re.search(r"\d[ \-]$", before) or re.match(r"[ \-]\d", after):
            continue
        if _in_date(m.start(), m.end()):
            continue
        candidates.append((m.start(), m.end(), digits))
    grouped_spans = [(s, e) for s, e, _ in candidates]
    for m in _PLAIN_OTP_PATTERN.finditer(text):
        raw = m.group(0)
        digits = re.sub(r"\D", "", raw)
        if set(digits) == {"0"}:
            continue
        if any(m.start() < g_end and m.end() > g_start for g_start, g_end in grouped_spans):
            continue
        if _in_date(m.start(), m.end()):
            continue
        # Part of a grouped longer sequence (e.g. 88013 9682 5197) or a
        # decimal/amount: digit group or '.' digit on either side.
        before = text[max(0, m.start() - 6):m.start()]
        after = text[m.end():m.end() + 6]
        if re.search(r"\d[ \-]$", before) or re.match(r"[ \-]\d", after):
            continue
        if re.search(r"\d\.$", before) or re.match(r"\.\d", after):
            continue
        candidates.append((m.start(), m.end(), raw))
    if not candidates:
        return None

    def _score(start: int, end: int, code: str) -> tuple:
        window = low[max(0, start - 60):end + 60]
        kw_hits = sum(1 for kw in _OTP_KEYWORDS if kw in window)
        # Nearest keyword distance (chars) — closer is better.
        nearest = 10_000
        for kw in _OTP_KEYWORDS:
            idx = low.rfind(kw, 0, start)
            if idx >= 0:
                nearest = min(nearest, start - (idx + len(kw)))
            idx = low.find(kw, end)
            if idx >= 0:
                nearest = min(nearest, idx - end)
        digit_len = len(re.sub(r"\D", "", code))
        len_rank = {6: 0, 5: 1, 4: 2, 7: 3, 8: 4}.get(digit_len, 5)
        # Higher kw_hits, smaller distance, preferred length, earlier wins.
        return (-kw_hits, nearest, len_rank, start)

    candidates.sort(key=lambda c: _score(c[0], c[1], c[2]))
    return candidates[0][2]


def resolve_otp_from_fields(
    code_values: list[Any], message_values: list[Any]
) -> tuple[str | None, str]:
    """Pick (otp, best_message) preferring the full SMS over code fields.

    A provider item may carry a masked code field (000000) plus the full
    SMS in another field; the full SMS wins. A masked placeholder alone
    yields (None, "") so the caller can retry instead of delivering it.
    """
    best_msg = ""
    best_otp: str | None = None
    for value in message_values:
        text = str(value or "").strip()
        if not text or is_masked_otp_placeholder(text):
            continue
        otp = extract_otp(text)
        if otp and (best_otp is None or len(text) > len(best_msg)):
            best_msg, best_otp = text, otp
        elif best_otp is None and len(text) > len(best_msg) and clean_otp_value(text) is None:
            best_msg = text
    if best_otp:
        return best_otp, best_msg
    for value in code_values:
        otp = clean_otp_value(value)
        if otp:
            return otp, best_msg or f"OTP: {otp}"
    # A message field that is itself just the code (no code field given).
    for value in message_values:
        otp = clean_otp_value(value)
        if otp:
            return otp, f"OTP: {otp}"
    return None, best_msg


_VIET_CHARS = set("ăâđêôơưĂÂĐÊÔƠƯáàảãạắằẳẵặấầẩẫậéèẻẽẹếềểễệíìỉĩịóòỏõọốồổỗộớờởỡợúùủũụứừửữựýỳỷỹỵ")
_LATIN_LANG_KEYWORDS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("FR", ("votre", "pour", "partager", "sécurité", "veuillez", "réinitialiser", "compte", "utiliser", "ne le", "jamais")),
    ("ES", ("código", "codigo", "compartas", "nadie", "verificación", "seguridad", "cuenta", "ingresa", "válido", "para")),
    ("PT", ("código", "codigo", "não", "compartilhe", "ninguém", "verificação", "segurança", "conta", "digite", "seu")),
    ("IT", ("codice", "condividere", "nessuno", "verifica", "sicurezza", "inserisci", "tuo", "per")),
    ("DE", ("bestätigungscode", "sicherheitscode", "nicht", "teilen", "ihr", "dein", "für", "konto")),
    ("ID", ("kode", "verifikasi", "jangan", "berikan", "siapapun", "rahasia", "untuk", "akun", "masukkan", "anda")),
    ("TR", ("doğrulama", "kodunuz", "kimseyle", "paylaşmayın", "şifre", "için", "güvenlik")),
    ("NL", ("verificatiecode", "deel", "niemand", "beveiligingscode", "uw")),
    ("PL", ("twój", "nikomu", "udostępniaj", "weryfikacyjny")),
    ("SW", ("msimbo", "wako", "usimpe", "yeyote", "thibitisha")),
)


def detect_sms_language(message: str) -> str:
    """Detect the language tag (e.g. EN, AR, FR, ES, RU, BN, VI) from the full SMS body."""
    text = str(message or "").strip()
    if not text:
        return "EN"

    for ch in text:
        cp = ord(ch)
        if 0x0600 <= cp <= 0x06FF or 0x0750 <= cp <= 0x077F:
            if any(c in text for c in "پچژگ"):
                return "FA"
            if any(c in text for c in "ٹڈڑںےہ"):
                return "UR"
            return "AR"
        if 0x0980 <= cp <= 0x09FF:
            return "BN"
        if 0x0900 <= cp <= 0x097F:
            return "HI"
        if 0x0400 <= cp <= 0x04FF:
            if any(c in text.lower() for c in "єіїґ"):
                return "UK"
            return "RU"
        if 0x4E00 <= cp <= 0x9FFF:
            return "ZH"
        if 0x3040 <= cp <= 0x30FF:
            return "JA"
        if 0xAC00 <= cp <= 0xD7AF:
            return "KO"
        if 0x0E00 <= cp <= 0x0E7F:
            return "TH"
        if 0x0370 <= cp <= 0x03FF:
            return "EL"
        if 0x0590 <= cp <= 0x05FF:
            return "HE"
        if 0x1200 <= cp <= 0x137F:
            return "AM"
        if 0x1000 <= cp <= 0x109F:
            return "MY"
        if 0x1780 <= cp <= 0x17FF:
            return "KM"

    if sum(1 for c in text if c in _VIET_CHARS) >= 2:
        return "VI"

    low = text.lower()
    words = set(re.findall(r"[a-zA-ZÀ-ÿ]+", low))
    best_lang = "EN"
    best_hits = 0
    for lang, kws in _LATIN_LANG_KEYWORDS:
        hits = sum(1 for kw in kws if (kw in words if " " not in kw else kw in low))
        if hits > best_hits:
            best_hits = hits
            best_lang = lang
    return best_lang if best_hits >= 2 else "EN"


# --- Public-name guard (Prime 2026-12-23) ---------------------------------
# Ordinary users / OTP group / public pages must NEVER see a provider,
# panel or hosting name. Admin private chat keeps the real names (the
# guard is applied by the caller only for non-admin recipients).
# Hosting name -> "Prime Hosters"; panel/provider name -> "Prime Number".
_HOST_URL_RE = re.compile(
    r"https?://[^\s<>\"']*(?:railway|supabase|github|render\.com)[^\s<>\"']*",
    re.IGNORECASE)
_PROVIDER_URL_RE = re.compile(
    r"https?://[^\s<>\"']*(?:mknetwork|miahsms|voltx|stex|ivas)[^\s<>\"']*",
    re.IGNORECASE)
_HOST_NAME_RE = re.compile(
    r"\b(?:railway|supabase|github|render\.com|render)\b", re.IGNORECASE)
_PROVIDER_NAME_RE = re.compile(
    r"\b(?:mk\s*network|miahsms|miah\s*sms|stex\s*sms|stex|"
    r"voltx\s*sms|voltx|ivas|mk)\b", re.IGNORECASE)
_RANGE_PREFIX_RE = re.compile(r"\b(?:MS|SX|VX|IV|S2):(?=[0-9XxA-Za-z])")
_PANEL_WORD_RE = re.compile(r"\b(?:providers?|panel|api)\b", re.IGNORECASE)


def strip_range_prefix(value: Any) -> str:
    """Drop provider range prefixes (MS:/SX:/VX:/IV:) for public display."""
    return _RANGE_PREFIX_RE.sub("", str(value or "")).strip()


def public_safe_text(value: Any) -> str:
    """Replace provider/panel/host names with Prime Number/Prime Hosters."""
    text = str(value or "")
    if not text:
        return text
    text = _HOST_URL_RE.sub("Prime Hosters", text)
    text = _PROVIDER_URL_RE.sub("Prime Number", text)
    text = _HOST_NAME_RE.sub("Prime Hosters", text)
    text = _PROVIDER_NAME_RE.sub("Prime Number", text)
    text = _RANGE_PREFIX_RE.sub("", text)
    text = _PANEL_WORD_RE.sub("Prime Number", text)
    return text


def public_safe_markup(markup: Any) -> Any:
    """Sanitize button labels/captions in a Telegram markup (deep copy).

    callback_data is left untouched (handlers key on it; Telegram does
    not show it to ordinary users). Provider/host URLs are neutralised.
    """
    if isinstance(markup, dict):
        out = {}
        for key, val in markup.items():
            if key in ("text", "caption") and isinstance(val, str):
                out[key] = public_safe_text(val)
            elif key in ("url",) and isinstance(val, str) and (
                    _HOST_URL_RE.search(val) or _PROVIDER_URL_RE.search(val)
                    or _HOST_NAME_RE.search(val)
                    or _PROVIDER_NAME_RE.search(val)):
                out[key] = "https://t.me/"
            else:
                out[key] = public_safe_markup(val)
        return out
    if isinstance(markup, list):
        return [public_safe_markup(v) for v in markup]
    return markup


def _esc(value: Any, default: str = "-") -> str:
    if value is None or value == "":
        return default
    return html.escape(str(value).replace("\x1b", ""))


def mask_phone_number(number: str) -> str:
    """Mask middle digits for public OTP group display (e.g. +2347XXXX6111)."""
    digits = str(number or "").strip().lstrip("+")
    if len(digits) <= 6:
        return f"+{digits}" if digits else "-"
    if len(digits) <= 8:
        return f"+{digits[:2]}XXXX{digits[-2:]}"
    return f"+{digits[:4]}XXXX{digits[-4:]}"


def format_otp_group_message(payload: dict[str, Any]) -> tuple[str, str | None]:
    """Format an incoming SMS into the public OTP Group card and return (text, otp)."""
    data = payload.get("data") or payload
    source = public_safe_text(data.get("source") or "Service")
    number = strip_range_prefix(data.get("number") or "")
    range_name = public_safe_text(data.get("range_name") or "Unknown")
    raw_msg = str(data.get("message") or "")
    otp, _ = resolve_otp_from_fields(
        [data.get("otp"), data.get("otp_code"), data.get("code")],
        [raw_msg, data.get("full_sms"), data.get("sms")])

    masked = mask_phone_number(number)
    flag, country_disp = format_country_with_flag(range_name, number)
    lang_tag = detect_sms_language(raw_msg)
    otp_display = f"<code>{_esc(otp)}</code>" if otp else "<i>See message</i>"

    text = "\n".join([
        "╔══════════════════════╗",
        f"  📩 <b>{_esc(source)} OTP RECEIVED</b>",
        "╚══════════════════════╝",
        "",
        f"📞 {flag} <code>{_esc(masked)}</code>",
        f"💬 <b>Language:</b> #{lang_tag}",
        f"🌍 <b>Country:</b> {_esc(country_disp)}",
        f"🔐 <b>OTP:</b> {otp_display}",
        "",
        "──────────────────────",
    ])
    return text, otp


def circled_code_count(count: int) -> str:
    """Return a circled counter like ❶ ❷ ❸ … for the Nth code on a number."""
    if count < 1:
        return ""
    if count <= 10:  # ❶-❿
        return chr(0x2775 + count)
    if count <= 20:  # ⓫-⓴
        return chr(0x24EA + count - 10)
    return f"({count})"


def _visual_width(text: str) -> int:
    """Monospace cell width: flag pair / emoji = 2, circled counter = 1."""
    width = 0
    i = 0
    while i < len(text):
        ch = text[i]
        cp = ord(ch)
        if 0x1F1E6 <= cp <= 0x1F1FF:  # regional indicator: pair = one flag
            width += 2
            i += 2 if i + 1 < len(text) and 0x1F1E6 <= ord(text[i + 1]) <= 0x1F1FF else 1
            continue
        if cp >= 0x1F000 or cp in (0x261D, 0x2764):  # emoji like 👉
            width += 2
        elif cp == 0xFE0F:  # variation selector
            pass
        else:
            width += 1
        i += 1
    return width


def boxed_number_block(lines: list[str]) -> str:
    """Number line(s) centered inside a ╔═╗ box (Prime Style 1, 2026-12-21):

        ╔══════════════════╗
           🇳🇬 +2347012345678 ❶
        ╚══════════════════╝

    Telegram has no true centering, so the block is monospace (<pre>):
    box width auto-grows with the longest number, and each line is
    space-padded so it sits in the middle of the box.
    """
    plain = [str(line) for line in lines] or [""]
    content = max(_visual_width(line) for line in plain)
    box_len = max(22, content + 4)
    top = "╔" + "═" * (box_len - 2) + "╗"
    bottom = "╚" + "═" * (box_len - 2) + "╝"
    body = []
    for line in plain:
        pad = max(0, (box_len - _visual_width(line)) // 2)
        body.append(" " * pad + _esc(line))
    return "<pre>" + top + "\n" + "\n".join(body) + "\n" + bottom + "</pre>"


# Back-compat alias (older imports).
centered_number_block = boxed_number_block


def format_user_otp_message(
    payload: dict[str, Any],
    code_count: int | None = None,
    show_flag: bool = True,
    box_style: bool = False,
) -> tuple[str, str | None]:
    """Format an incoming SMS for the user's private bot inbox (premium card).

    Prime's approved Style 1 Box format (2026-12-21):
        ╔══════════════════╗
           🇳🇬 +2347012345678 ❶
        ╚══════════════════╝
    with [code] [💰 Added X tk] buttons below (user_otp_inline_keyboard).

    code_count is how many codes this number has received for this user so
    far (1 for the first); shown as circled counter ❶ ❷ ❸ … after number.
    show_flag=False (Country Flag switch OFF) drops the flag.
    box_style=False (default, Box Style switch OFF) = clean plain line
    "🇳🇬 +2347012345678 ❶" with no ╔═╗ box.
    """
    data = payload.get("data") or payload
    number = str(data.get("number") or "").strip().lstrip("+")
    range_name = str(data.get("range_name") or "")
    raw_msg = public_safe_text(data.get("message") or "")
    otp, _ = resolve_otp_from_fields(
        [data.get("otp"), data.get("otp_code"), data.get("code")],
        [raw_msg, data.get("full_sms"), data.get("sms")])
    flag, _ = format_country_with_flag(range_name, number)

    num_display = f"+{number}" if number else "-"
    counter = circled_code_count(code_count) if code_count else ""
    suffix = f" {counter}" if counter else ""
    flag_prefix = f"{flag} " if show_flag and flag else ""
    if box_style:
        card = boxed_number_block([f"{flag_prefix}{num_display}{suffix}"])
    else:
        card = f"{flag_prefix}<code>{_esc(num_display)}</code>{suffix}"
    if otp:
        return card, otp
    if is_masked_otp_placeholder(raw_msg):
        return card, None
    return f"{card}\n<pre>{_esc(raw_msg)}</pre>", None


def generate_synthetic_radar_sms(
    template: str,
    recent_codes: OrderedDict[str, None] | None = None,
    max_recent: int = 2000,
) -> str:
    """Replace each '*' in a radar SMS template with a random digit."""
    raw = str(template or "-")
    if "*" not in raw:
        return raw

    def _fill_once() -> tuple[str, str]:
        digits: list[str] = []
        out: list[str] = []
        for ch in raw:
            if ch == "*":
                d = str(secrets.randbelow(10))
                digits.append(d)
                out.append(d)
            else:
                out.append(ch)
        return "".join(out), "".join(digits)

    filled, code_sig = _fill_once()
    if recent_codes is not None:
        for _ in range(25):
            if code_sig not in recent_codes:
                break
            filled, code_sig = _fill_once()
        recent_codes[code_sig] = None
        while len(recent_codes) > max_recent:
            recent_codes.popitem(last=False)

    return filled


_KNOWN_PLATFORMS: tuple[str, ...] = (
    "Threads", "Facebook", "Instagram", "WhatsApp", "Telegram",
    "Google", "Gmail", "TikTok", "Discord", "Microsoft",
    "Twitter", "PayPal", "Apple", "Amazon", "LinkedIn",
    "Snapchat", "Viber", "Imo", "Uber", "Netflix", "Spotify", "Binance",
)
_GENERIC_SENDERS = {"", "sms", "otp", "verify", "auth", "code", "info", "notice", "alert", "service"}


def _infer_radar_service(item: dict[str, Any], sms_text: str) -> str:
    raw_svc = str(
        item.get("service") or item.get("platform") or item.get("app")
        or item.get("source") or item.get("sender") or ""
    ).strip()
    if raw_svc and raw_svc.lower() not in _GENERIC_SENDERS:
        return raw_svc
    low_sms = sms_text.lower()
    for plat in _KNOWN_PLATFORMS:
        if re.search(rf"\b{re.escape(plat.lower())}\b", low_sms):
            return plat
    return raw_svc or "SMS"


def format_radar_feed_message(
    item: dict[str, Any],
    recent_codes: OrderedDict[str, None] | None = None,
) -> tuple[str, str]:
    """Format a live /radar item using the exact OTP Group card layout (real masked data)."""
    country = public_safe_text(item.get("country") or "Unknown").strip()
    rng = strip_range_prefix(item.get("range") or item.get("range_code") or item.get("range_name") or "-")
    sms_text = public_safe_text(item.get("message") or item.get("full_sms") or item.get("sms") or "-").strip()
    if is_masked_otp_placeholder(sms_text):
        sms_text = "OTP received"
    service = public_safe_text(_infer_radar_service(item, sms_text))
    num = strip_range_prefix(item.get("number") or item.get("masked_number") or rng)

    demo_sms = generate_synthetic_radar_sms(sms_text, recent_codes=recent_codes)
    demo_otp = extract_otp(demo_sms.replace("[DEMO]", "", 1).strip())
    masked_num = mask_phone_number(num) if any(ch.isdigit() for ch in num) else num
    flag, country_disp = format_country_with_flag(country, num or rng)
    lang_tag = detect_sms_language(demo_sms)

    text = "\n".join([
        "╔══════════════════════╗",
        f"  📩 <b>{_esc(service)} OTP RECEIVED</b>",
        "╚══════════════════════╝",
        "",
        f"📞 {flag} <code>{_esc(masked_num)}</code>",
        f"💬 <b>Language:</b> #{lang_tag}",
        f"🌍 <b>Country:</b> {_esc(country_disp)}",
        f"📩 <b>SMS:</b>\n<pre>{_esc(demo_sms)}</pre>",
        "──────────────────────",
    ])
    return text, (demo_otp or "")
