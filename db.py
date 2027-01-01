"""SQLite storage for numbers, no-repeat tracking, live traffic, and users."""

from __future__ import annotations

import datetime
import hashlib
import json
import os
import re
import sqlite3
import collections
import contextlib
import contextvars
import threading
import time
import uuid
from pathlib import Path
from typing import Any


class _HybridRow(dict):
    """Row supporting both dict-key access (row['col']) and positional access (row[0])."""

    def __init__(self, cols: list[str], vals: tuple[Any, ...]) -> None:
        super().__init__(zip(cols, vals))
        self._vals = vals

    def __getitem__(self, key: Any) -> Any:
        if isinstance(key, int):
            return self._vals[key]
        return super().__getitem__(key)


def _hybrid_row_factory(cursor: Any) -> Any:
    cols = [d.name for d in (cursor.description or ())]
    def _make(values: tuple[Any, ...]) -> _HybridRow:
        return _HybridRow(cols, values)
    return _make


_BDT_OFFSET = 6 * 3600


class EgressMeter:
    """EgressFix 2026-12-27 (Railway Usage: 7 GB/day egress). Approximate
    bytes this bot SENDS out, per category (Supabase sync, each panel,
    Telegram, hosting API). Counts request sizes only (query/URL/headers/
    body); TLS/TCP overhead is not included, so real egress is a bit higher.
    In memory, resets on restart; 'today' resets at Bangladesh midnight."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self.started_at = time.time()
        self.total: dict[str, int] = {}
        self.calls: dict[str, int] = {}
        self.today: dict[str, int] = {}
        self.today_calls: dict[str, int] = {}
        self._day = self._bdt_day()
        self.hosts: dict[str, str] = {}

    @staticmethod
    def _bdt_day() -> int:
        return int((time.time() + _BDT_OFFSET) // 86400)

    def add(self, cat: str, nbytes: int) -> None:
        if nbytes <= 0:
            return
        with self._lock:
            d = self._bdt_day()
            if d != self._day:
                self._day = d
                self.today = {}
                self.today_calls = {}
            self.total[cat] = self.total.get(cat, 0) + int(nbytes)
            self.calls[cat] = self.calls.get(cat, 0) + 1
            self.today[cat] = self.today.get(cat, 0) + int(nbytes)
            self.today_calls[cat] = self.today_calls.get(cat, 0) + 1

    def set_host(self, host: str, label: str) -> None:
        host = (host or "").strip().lower()
        if host:
            self.hosts[host] = label

    def label_for_host(self, host: str) -> str:
        host = (host or "").lower()
        if host in self.hosts:
            return self.hosts[host]
        if host.endswith("telegram.org"):
            return "Telegram"
        if "railway" in host:
            return "Hosting API"
        if "github" in host:
            return "GitHub"
        for h, lab in self.hosts.items():
            if host.endswith(h) or h.endswith(host):
                return lab
        return "Other"

    def snapshot(self) -> dict[str, Any]:
        with self._lock:
            if self._bdt_day() != self._day:
                self._day = self._bdt_day()
                self.today = {}
                self.today_calls = {}
            return {"started_at": self.started_at, "total": dict(self.total),
                    "calls": dict(self.calls), "today": dict(self.today),
                    "today_calls": dict(self.today_calls)}


EGRESS = EgressMeter()


def _param_bytes(params: Any) -> int:
    n = 0
    try:
        for p in (params or ()):
            if p is None:
                n += 4
            elif isinstance(p, (bytes, bytearray)):
                n += len(p) + 4
            else:
                n += len(str(p).encode("utf-8", "ignore")) + 4
    except TypeError:
        pass
    return n


class _PgConnWrapper:
    """Thin adapter so existing SQLite SQL in BotDatabase works transparently on PostgreSQL."""

    def __init__(self, pool: Any) -> None:
        self._pool = pool
        self._conn = pool.getconn()
        self._dirty = False

    def __enter__(self) -> "_PgConnWrapper":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        try:
            if not getattr(self._conn, "autocommit", False):
                if exc_type is not None:
                    self._conn.rollback()
                elif self._dirty:
                    self._conn.commit()
        finally:
            self._pool.putconn(self._conn)

    @staticmethod
    def _translate_sql(sql: str) -> str:
        s = sql.replace("?", "%s")
        if "INSERT OR IGNORE" in s.upper():
            s = re.sub(r"\bINSERT\s+OR\s+IGNORE\s+INTO\b", "INSERT INTO", s, flags=re.IGNORECASE)
            s = s.rstrip().rstrip(";") + " ON CONFLICT DO NOTHING"
        s = re.sub(
            r"ROUND\s*\(\s*balance_bdt\s*\+\s*%s\s*,\s*4\s*\)",
            "ROUND((balance_bdt + %s)::numeric, 4)",
            s,
            flags=re.IGNORECASE,
        )
        return s

    @staticmethod
    def _translate_ddl(sql: str) -> str:
        s = sql.replace("INTEGER PRIMARY KEY AUTOINCREMENT", "BIGSERIAL PRIMARY KEY")
        s = re.sub(r"\bINTEGER\b", "BIGINT", s)
        s = re.sub(r"\bREAL\b", "DOUBLE PRECISION", s)
        return s

    def execute(self, sql: str, params: tuple[Any, ...] | list[Any] = ()) -> Any:
        if not sql.lstrip()[:6].upper().startswith("SELECT"):
            self._dirty = True
        EGRESS.add("Supabase", len(sql) + _param_bytes(params) + 40)
        return self._conn.execute(self._translate_sql(sql), params)

    def tx(self) -> Any:
        """EgressFix: one atomic transaction (delete+insert of changed rows)."""
        return self._conn.transaction()

    def executemany(self, sql: str, seq_of_params: list[tuple[Any, ...]]) -> Any:
        self._dirty = True
        try:
            _rows = list(seq_of_params)
        except TypeError:
            _rows = []
        seq_of_params = _rows
        EGRESS.add("Supabase", sum(len(sql) // 4 + _param_bytes(r) + 30 for r in _rows) + len(sql))
        with self._conn.cursor() as cur:
            cur.executemany(self._translate_sql(sql), seq_of_params)
            return cur

    def executescript(self, sql: str) -> None:
        self._dirty = True
        ddl = self._translate_ddl(sql)
        for stmt in ddl.split(";"):
            stmt_clean = stmt.strip()
            if stmt_clean:
                self._conn.execute(stmt_clean)


# Chhoto boro SHOB table Supabase e save hobe (Prime er order)
_SYNC_TABLES = [
    "numbers", "users", "settings", "user_number_history", "deliveries",
    "mk_requests", "seen_sms_ids", "hidden_ranges", "hidden_services",
    "enabled_services", "enabled_ranges", "enabled_service_ranges", "user_logs", "dynamic_ranges",
    "custom_user_rates", "custom_ranges", "withdraw_requests", "messages", "radar_hits",
    "number_events",
]
# NumberHistory 2026-12-27 (Prime): every number taken from now on gets a
# durable event log (given / changed away / back to pool / used / blocked),
# written by SQLite triggers on `numbers`, so every provider and every path
# is covered without touching the assignment code. Label of the path that
# gave the number (Get Number / Change / Custom Number / Get API Number /
# Live Radar) comes from this context var.
NH_VIA: contextvars.ContextVar[str] = contextvars.ContextVar("nh_via", default="")
# Boro history table: full na pathiye shudhu notun row pathai, tai sync atke na
_APPEND_TABLES = {"messages", "radar_hits", "user_logs", "number_events"}  # seen_sms_ids e id column nai, full jabe
# User code/balance/history: restore/push e kokhono DELETE-replace na,
# shudhu union-merge. Supabase lagging/khali holeo local count 0 hobe na.
_PROTECTED_TABLES = {
    "users", "messages", "withdraw_requests", "user_logs", "radar_hits",
    "deliveries", "seen_sms_ids", "user_number_history", "mk_requests",
    "settings", "number_events",
}
# NoDataLoss 2026-12-26: runtime/handover keys never go through the generic
# settings push/restore (each instance writes them directly).
_RUNTIME_KEYS = {"bot_running", "bot_started_id", "clean_shutdown_for", "clean_shutdown_at",
                 # ExactMatch 2026-12-26: liveness + last shutdown numbers
                 "heartbeat_for", "heartbeat_at", "last_shutdown_snapshot",
                 # EgressFix 2026-12-27: recent console SMS keys forwarded to
                 # the OTP group (in memory only), handed to the next container
                 # once at shutdown so a restart never re-posts them.
                 "console_seen_keys"}
# Critical (user code/balance/history): fast write-through loop ~1.5s.
_CRITICAL_TABLES = _PROTECTED_TABLES
# Append-style tables: push only NEW local rows (rowid watermark), not the
# whole table every cycle (149k messages full diff made the push lag).
_INCR_TABLES = {"messages", "radar_hits", "user_logs", "deliveries",
                "seen_sms_ids", "user_number_history", "mk_requests", "number_events"}
_TIME_COLS = {"messages": "created_at", "radar_hits": "created_at",
              "user_logs": "created_at", "deliveries": "received_at",
              "seen_sms_ids": "seen_at", "withdraw_requests": "created_at",
              "number_events": "created_at"}
_PUSH_BATCH = 1000
_NATURAL_KEYS = {
    "messages": ("number", "otp", "message", "created_at", "user_id"),
    "user_logs": ("user_id", "action", "created_at"),
    "radar_hits": ("source", "number", "created_at"),
    "withdraw_requests": ("user_id", "amount_bdt", "account", "created_at"),
    "number_events": ("number", "event", "user_id", "created_at"),
}
_UID_TABLES = {"messages", "number_events"}
# SyncFix 2026-12-27 (live: Supabase messages stuck at 148688 since 12-26):
# old full pushes wrote explicit ids, so the Supabase id sequence stayed far
# behind MAX(id) and every insert without id hit "duplicate key (id)=(n)";
# each failed batch moved the sequence by only 1. Repair the sequence first.
_ID_SEQ_TABLES = ("messages", "user_logs", "radar_hits", "withdraw_requests", "number_events")
# Tables whose SQLite rowid IS the primary key (INTEGER PRIMARY KEY) and the
# key does not grow in order (MK request ids are small, other panels use
# ms*100): a rowid watermark skipped MK rows forever (live "Numbers -2").
# Push these by key + change signature (also pushes status updates).
_KEYED_TABLES = {"mk_requests": ("request_id",)}
# EgressFix 2026-12-27 (Railway Usage: Egress 7.06 GB/day, $0.34/day):
# numbers / ranges / ON-OFF tables were pushed as DELETE whole table + INSERT
# every row whenever anything touched them (every ~5s, console SMS touched
# `numbers` each time). Now only rows that are new/changed/removed versus
# what Supabase holds are sent. Supabase state per row is remembered as a
# signature, seeded from what restore/handover READ from Supabase (reads are
# ingress = free) and re-checked every 30 min.
_DIFF_PK = {
    "numbers": ("number",), "hidden_ranges": ("range_code",),
    "hidden_services": ("service_name",), "enabled_services": ("service_name",),
    "enabled_ranges": ("range_code",), "enabled_service_ranges": ("service_name", "range_code"),
    "dynamic_ranges": ("range_code",), "custom_user_rates": ("range_code",),
    "custom_ranges": ("id",),
    # protected tables: changed rows only, never deleted remotely
    "settings": ("key",), "users": ("user_id",),
}
_RECONCILE_EVERY = 1800.0
_MULTI_ROWS = 250          # rows per multi-row INSERT statement
_STUCK_RETRY = 200         # stuck rows retried per cycle
_RESTORE_PAGE = 20000      # big tables restored in id pages (8s statement timeout)


class _LocalConn:
    """Local SQLite connection that marks changed tables for Supabase sync."""

    def __init__(self, conn: Any, owner: Any) -> None:
        self._conn = conn
        self._owner = owner

    def __enter__(self) -> "_LocalConn":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        try:
            if exc_type is None:
                self._conn.commit()
            else:
                self._conn.rollback()
        finally:
            self._conn.close()

    def _mark(self, sql: str) -> None:
        m = re.search(r"\b(?:INSERT(?:\s+OR\s+\w+)?\s+INTO|UPDATE|DELETE\s+FROM)\s+(\w+)", sql, re.IGNORECASE)
        if m and m.group(1) in _SYNC_TABLES:
            if getattr(self._owner, '_restore_running', False) and \
                    threading.get_ident() != getattr(self._owner, '_restore_thread_ident', None):
                self._owner._live_writes_during_restore += 1
            if not getattr(self._owner,'_suppress_dirty',False):
                self._owner._dirty_tables.add(m.group(1))
                if m.group(1) == "numbers":
                    # trigger-written history rows (NumberHistory)
                    self._owner._dirty_tables.add("number_events")

    def execute(self, sql: str, params: Any = ()) -> Any:
        self._mark(sql)
        return self._conn.execute(sql, params)

    def executemany(self, sql: str, seq: Any) -> Any:
        self._mark(sql)
        return self._conn.executemany(sql, seq)

    def executescript(self, sql: str) -> Any:
        return self._conn.executescript(sql)

    def __getattr__(self, name: str) -> Any:
        return getattr(self._conn, name)


class BotDatabase:
    """Thread-safe SQLite / PostgreSQL wrapper for number pool, OTP routing, and live traffic."""

    def __init__(self, db_path: str = "bot.db", database_url: str | None = None) -> None:
        self.db_path = db_path
        self.database_url = (database_url if database_url is not None else os.getenv("DATABASE_URL", "")).strip()
        self._is_pg = bool(self.database_url)
        self._pg_pool: Any = None
        if self._is_pg:
            from psycopg_pool import ConnectionPool

            self._pg_pool = ConnectionPool(
                self.database_url,
                min_size=1,
                max_size=5,
                timeout=5.0,
                kwargs={"row_factory": _hybrid_row_factory, "autocommit": True,
                        "prepare_threshold": None, "connect_timeout": 5,
                        "options": "-c statement_timeout=8000"},
            )
        else:
            Path(db_path).parent.mkdir(parents=True, exist_ok=True)
        self._user_seen_cache: dict[int, tuple[float, str, str | None]] = {}
        self._banned_cache: dict[int, tuple[float, bool]] = {}
        self._limit_cache: dict[int, tuple[float, int]] = {}
        self._settings_cache: dict[str, tuple[float, str]] = {}
        self._hidden_ranges_cache: tuple[float, set[str]] | None = None
        self._hidden_services_cache: tuple[float, set[str]] | None = None
        self._dynamic_ranges_cache: tuple[float, list[dict[str, Any]]] | None = None
        self._custom_rates_cache: tuple[float, dict[str, float]] | None = None
        self._enabled_services_cache: tuple[float, set[str]] | None = None
        self._enabled_ranges_cache: tuple[float, set[str]] | None = None
        self._balance_cache: dict[int, tuple[float, float]] = {}
        self._dirty_tables: set[str] = set()
        # BUG fixed 2026-12-26: was `not bool(database_url)` (the PARAMETER,
        # always None from app.py) -> restore counted complete from boot, so a
        # timed-out restore never retried and pushes ran on partial data.
        self._restore_complete: bool = not self._is_pg
        self._push_lock = threading.Lock()
        self._dirty_lock = threading.Lock()
        self._wm: dict[str, int] = {}
        self._wm_ready: bool = False
        self._live_writes_during_restore: int = 0
        self._restore_thread_ident: int | None = None
        self.instance_id: str = (os.getenv("RAILWAY_DEPLOYMENT_ID", "").strip()[:24] or "i") + "-" + hashlib.sha1(
            f"{time.time()}-{os.getpid()}-{id(self)}".encode()).hexdigest()[:10]
        self.prev_runtime: dict[str, str] = {}
        # Handover: users/settings push waits until the previous instance's
        # final data is merged (delta), so two containers never overwrite
        # each other's balances during a Railway deploy.
        self.handover_done: bool = not self._is_pg
        self._restore_snapshot_users: dict[int, float] = {}
        self._restore_snapshot_earned: dict[str, float] = {}
        self._restore_started_at: int = int(time.time())
        self._suppress_dirty: bool = True
        self._restore_running: bool = False
        self.last_sync_at: int = 0
        self.sync_pending: bool = False
        self.sync_error: str = ''
        self._pg_ensured: bool = False
        # SyncFix: per-table push errors, rows that failed alone (kept and
        # retried, never skipped), keyed-table change signatures.
        self.sync_errors: dict[str, str] = {}
        self._stuck: dict[str, dict[int, str]] = {}
        self._keyed_sig: dict[str, dict[Any, str]] = {}
        self._explicit_id: dict[str, bool] = {}
        self._id_int: dict[str, bool] = {}
        self._flushing: bool = False
        self._restore_max_id: dict[str, int] = {}
        # EgressFix: what Supabase holds per row (signature). None = unknown
        # -> next push does one exact full replace, then diff from there.
        self._remote_sig: dict[str, dict[tuple, str] | None] = {t: None for t in _DIFF_PK}
        self._last_reconcile: float = time.monotonic()
        self._pos_flush_at: float = time.monotonic()
        self._flush_all: bool = False
        self.diff_stats: dict[str, int] = {"rows_sent": 0, "rows_deleted": 0, "full_pushes": 0,
                                           "skipped_same": 0}
        # Console SMS (numbers no bot user holds): forwarded to the OTP
        # group, never saved/counted (Prime 2026-12-27). Dedupe in memory.
        self._console_seen: "collections.OrderedDict[str, None]" = collections.OrderedDict()
        self._console_lock = threading.Lock()
        self._init_schema()
        self._nh_set_off(True)   # restore/boot writes are not history
        self._dirty_tables.clear()
        # Restore must never hang startup (Supabase hang = no polling =
        # every button dead). Bounded wait; abort flag stops the thread
        # between tables, statement_timeout bounds each query.
        self._restore_abort = False
        if self._is_pg:
            print("[watchdog] Supabase restore starting", flush=True)
            _rt = threading.Thread(target=self._restore_from_supabase, daemon=True)
            _rt.start()
            _rt.join(timeout=12.0)
            if _rt.is_alive():
                self._restore_abort = True
                print("[watchdog] Supabase restore TIMEOUT 12s; "
                      "starting on local data", flush=True)
            else:
                print("[watchdog] Supabase restore done", flush=True)
            self._load_console_seen()
        # Speed: shob setting/ON-OFF list start ei memory te load, click e DB trip lagbe na
        try:
            with self._connect() as conn:
                _now = time.monotonic()
                for _row in conn.execute("SELECT key, value FROM settings").fetchall():
                    self._settings_cache[str(_row["key"])] = (_now, str(_row["value"]))
            self.get_enabled_services()
            self.get_enabled_ranges()
            self.get_hidden_services()
            self.get_hidden_ranges()
            self.get_dynamic_ranges()
        except Exception:
            pass
        self._suppress_dirty=False
        self._nh_set_off(False)
        self._dirty_tables.clear()
        if self._is_pg:
            threading.Thread(target=self._sync_loop, daemon=True).start()
            threading.Thread(target=self._fast_sync_loop, daemon=True).start()

    def _pg_connect(self) -> Any:
        return _PgConnWrapper(self._pg_pool)

    def _restore_from_supabase(self) -> None:
        """Start ei Supabase theke shob data namiye local e boshao.
        Local e purono bot.db thakleo Supabase tai asol, tai always overwrite."""
        if not self._is_pg or getattr(self,'_restore_running',False):
            return
        self._restore_running=True
        self._restore_thread_ident = threading.get_ident()
        self._live_writes_during_restore = 0
        self._restore_started_at = int(time.time())
        _w0 = self._local_max_rowids()
        try:
            with self._pg_connect() as pg:
                self._ensure_pg_tables(pg)
                try:
                    self.prev_runtime = {
                        str(r["key"]): str(r["value"]) for r in pg.execute(
                            "SELECT key, value FROM settings WHERE key IN ("
                            + ",".join("'" + k + "'" for k in sorted(_RUNTIME_KEYS)) + ")").fetchall()}
                except Exception:
                    self.prev_runtime = {}
                # Supabase ekdom khali hole local tai asol (first migration),
                # local muche felbo na. Settings thaklei Supabase source of truth.
                try:
                    _settings_rows = pg.execute("SELECT * FROM settings").fetchall()
                    _user_rows = pg.execute("SELECT user_id FROM users LIMIT 1").fetchall()
                    _msg_rows = pg.execute("SELECT id FROM messages LIMIT 1").fetchall()
                except Exception:
                    _settings_rows = []
                    _user_rows = []
                    _msg_rows = []
                if not _settings_rows and not _user_rows and not _msg_rows:
                    print("[sync] Supabase khali, local data rekhe dilam", flush=True)
                    self._init_watermarks({}, full=True)
                    self._restore_complete=True
                    return
                # Snapshot remote balances/earnings at restore: handover
                # catch-up later adds only what the OLD instance pushed after
                # this moment (delta), never max/overwrite.
                try:
                    self._restore_snapshot_users = {
                        int(r["user_id"]): float(r["balance_bdt"] or 0)
                        for r in pg.execute("SELECT user_id, balance_bdt FROM users").fetchall()}
                    self._restore_snapshot_earned = {}
                    for r in _settings_rows:
                        if str(r["key"]).startswith("total_earned"):
                            try:
                                self._restore_snapshot_earned[str(r["key"])] = float(r["value"])
                            except (TypeError, ValueError):
                                pass
                except Exception:
                    pass
                _prio=['settings','enabled_services','enabled_ranges','enabled_service_ranges','hidden_services','hidden_ranges','custom_ranges','dynamic_ranges','custom_user_rates','users','number_events']
                _order=_prio+[t for t in _SYNC_TABLES if t not in _prio]
                _failed=[]
                for table in _order:
                    if getattr(self, "_restore_abort", False):
                        print("[watchdog] Supabase restore aborted (timeout)", flush=True)
                        return
                    try:
                        rows = pg.execute(f"SELECT * FROM {table}").fetchall()
                    except Exception as exc:
                        print(f"[sync] restore {table} failed: {exc}", flush=True)
                        _failed.append(table)
                        continue
                    if table in _ID_SEQ_TABLES:
                        # SyncFix: handover later pulls every row the old
                        # container pushes after this (by id, not only by
                        # time: a backlog can hold rows older than 15 min).
                        try:
                            self._restore_max_id[table] = max((int(r["id"]) for r in rows
                                                               if r["id"] is not None), default=0)
                        except (TypeError, ValueError, KeyError):
                            pass
                    try:
                        with self._connect() as conn:
                            local_cols = [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]
                            if not local_cols:
                                continue
                            if table in _DIFF_PK:
                                # EgressFix: remember exactly what Supabase has
                                self._seed_remote_sig(table, rows, local_cols)
                            if table in _PROTECTED_TABLES:
                                # User code/balance/history: DELETE na,
                                # union-merge (local notun + remote purono
                                # duitai thakbe, count kokhono 0 na).
                                self._merge_restore_rows(conn, table, rows, local_cols)
                                continue
                            # OFF mane row delete. Shudhu INSERT OR REPLACE korle
                            # purono local bot.db er delete kora row fire ashe,
                            # tai age local table khali kore Supabase er tai boshao.
                            conn.execute(f"DELETE FROM {table}")
                            if rows:
                                cols = [c for c in rows[0].keys() if c in local_cols]
                                if cols:
                                    ph = ",".join("?" * len(cols))
                                    conn.executemany(
                                        f"INSERT OR REPLACE INTO {table} ({','.join(cols)}) VALUES ({ph})",
                                        [tuple(r[c] for c in cols) for r in rows],
                                    )
                    except Exception as exc:
                        print(f"[sync] restore {table} failed: {exc}", flush=True)
                        _failed.append(table)
            # Recovery: global ON ranges thakle per-service e migrate
            try:
                with self._connect() as _c:
                    _n=_c.execute("SELECT COUNT(*) FROM enabled_service_ranges").fetchone()[0]
                    if not _n:
                        _c.execute("INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) SELECT s.service_name, r.range_code FROM enabled_services s CROSS JOIN enabled_ranges r")
            except Exception:
                pass
            if not _failed:
                # Rows restored from Supabase need no push back. If the live
                # bot wrote during restore, fall back to the pre-restore
                # watermark (dedupe by key handles restored rows).
                if self._live_writes_during_restore == 0:
                    self._init_watermarks(self._local_max_rowids(), full=False)
                else:
                    self._init_watermarks(_w0, full=False, keyed_from_local=False)
                self._restore_complete=True
            with self._dirty_lock:
                _keep = {t for t in self._dirty_tables if t in _CRITICAL_TABLES} \
                    if self._live_writes_during_restore else set()
                self._dirty_tables.clear()
                self._dirty_tables.update(_keep)
            self._settings_cache.clear()
            self._enabled_services_cache = None
            self._enabled_ranges_cache = None
            print("[sync] Supabase theke restore complete", flush=True)
        except Exception as exc:
            print(f"[sync] restore failed: {exc}", flush=True)
        finally:
            self._restore_running=False
            self._restore_thread_ident = None

    # ---------------- EgressFix helpers (2026-12-27) ----------------
    @staticmethod
    def _tok(v: Any) -> str:
        if v is None:
            return "\x00"
        if isinstance(v, bool):
            v = int(v)
        if isinstance(v, (int, float)):
            f = float(v)
            return str(int(f)) if f.is_integer() and abs(f) < 1e15 else repr(f)
        if isinstance(v, (bytes, bytearray, memoryview)):
            return bytes(v).hex()
        sv = str(v)
        if "." in sv and len(sv) < 40:
            try:
                f = float(sv)
                return str(int(f)) if f.is_integer() and abs(f) < 1e15 else repr(f)
            except ValueError:
                pass
        return sv

    @staticmethod
    def _rget(row: Any, c: str) -> Any:
        try:
            return row[c]
        except (KeyError, IndexError):
            return None

    def _row_sig(self, row: Any, cols: list[str]) -> str:
        return "\x1f".join(self._tok(self._rget(row, c)) for c in cols)

    def _pk_of(self, table: str, row: Any) -> tuple:
        return tuple(str(self._rget(row, c)) for c in _DIFF_PK[table])

    def _local_cols(self, table: str) -> list[str]:
        with self._connect() as conn:
            return [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]

    def _seed_remote_sig(self, table: str, rows: list, local_cols: list[str] | None = None) -> None:
        """Remember what Supabase holds for a table (from rows READ from it)."""
        if table not in _DIFF_PK:
            return
        cols = local_cols or self._local_cols(table)
        sig: dict[tuple, str] = {}
        for r in rows or []:
            if table == "settings" and str(self._rget(r, "key")) in _RUNTIME_KEYS:
                continue
            sig[self._pk_of(table, r)] = self._row_sig(r, cols)
        self._remote_sig[table] = sig

    @staticmethod
    def _pg_tx(pg: Any) -> Any:
        tx = getattr(pg, "tx", None)
        return tx() if callable(tx) else contextlib.nullcontext()

    def _push_diff(self, pg: Any, table: str) -> None:
        """Non-protected table: send only new/changed rows and delete only
        rows removed locally. Unknown remote state -> one exact replace."""
        pk = _DIFF_PK[table]
        with self._connect() as conn:
            cols = [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]
            rows = conn.execute(f"SELECT * FROM {table}").fetchall()
        remote = self._remote_sig.get(table)
        if remote is None:
            with self._pg_tx(pg):
                pg.execute(f"DELETE FROM {table}")
                if rows:
                    self._pg_insert_multi(pg, table, cols, [tuple(r[c] for c in cols) for r in rows])
            self._remote_sig[table] = {self._pk_of(table, r): self._row_sig(r, cols) for r in rows}
            self.diff_stats["full_pushes"] += 1
            self.diff_stats["rows_sent"] += len(rows)
            return
        cur: dict[tuple, tuple[str, Any]] = {}
        for r in rows:
            cur[self._pk_of(table, r)] = (self._row_sig(r, cols), r)
        removed = [k for k in remote if k not in cur]
        changed = [(k, sg, r) for k, (sg, r) in cur.items() if remote.get(k) != sg]
        if table == "numbers" and changed and ("ivas_pos" in cols or "added_at" in cols):
            # IVAS list position shifts for many numbers whenever one stock
            # number comes/goes; it only matters for serial order after a
            # restart (stock sync re-sets it within ~75s anyway). Position-
            # only changes go every 20 min and at shutdown, not every 5s.
            # Same for added_at (IVAS stock sync re-stamps every available
            # number each ~75s = "still on panel" time, used by cleanup).
            vol = {cols.index(c) for c in ("ivas_pos", "added_at") if c in cols}
            now_m = time.monotonic()
            if not self._flush_all and now_m - self._pos_flush_at < 1200:
                def _core(sig: str) -> list[str]:
                    return [x for i, x in enumerate(sig.split("\x1f")) if i not in vol]
                changed = [c for c in changed if c[0] not in remote
                           or _core(remote[c[0]]) != _core(c[1])]
            else:
                self._pos_flush_at = now_m
        if not removed and not changed:
            self.diff_stats["skipped_same"] += 1
            return
        gone = removed + [k for k, _, _ in changed if k in remote]
        with self._pg_tx(pg):
            for i in range(0, len(gone), 400):
                chunk = gone[i:i + 400]
                if len(pk) == 1:
                    pg.execute(f"DELETE FROM {table} WHERE {pk[0]} IN ({','.join('?' * len(chunk))})",
                               tuple(k[0] for k in chunk))
                else:
                    one = "(" + ",".join("?" * len(pk)) + ")"
                    flat: list[Any] = []
                    for k in chunk:
                        flat.extend(k)
                    pg.execute(f"DELETE FROM {table} WHERE ({','.join(pk)}) IN ("
                               + ",".join([one] * len(chunk)) + ")", tuple(flat))
            if changed:
                self._pg_insert_multi(pg, table, cols, [tuple(r[c] for c in cols) for _, _, r in changed])
        for k in removed:
            remote.pop(k, None)
        for k, sg, _ in changed:
            remote[k] = sg
        self.diff_stats["rows_sent"] += len(changed)
        self.diff_stats["rows_deleted"] += len(removed)

    def _diff_changed_rows(self, table: str) -> tuple[list[str], list[Any]]:
        """Protected settings/users: local rows that differ from Supabase."""
        remote = self._remote_sig.get(table) or {}
        with self._connect() as conn:
            cols = [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]
            rows = conn.execute(f"SELECT * FROM {table}").fetchall()
        out = []
        for r in rows:
            if table == "settings" and str(r["key"]) in _RUNTIME_KEYS:
                continue
            if remote.get(self._pk_of(table, r)) != self._row_sig(r, cols):
                out.append(r)
        return cols, out

    def reconcile_remote(self) -> dict[str, int]:
        """Every 30 min: re-read Supabase (ingress, free) for the diff tables
        so any drift is found and fixed by the next push."""
        out: dict[str, int] = {}
        if not self._is_pg or not self._restore_complete or not self.handover_done:
            return out
        if not self._push_lock.acquire(timeout=5):
            return out
        try:
            with self._pg_connect() as pg:
                for t in _DIFF_PK:
                    try:
                        rows = pg.execute(f"SELECT * FROM {t}").fetchall()
                    except Exception as exc:
                        if self._is_conn_error(exc):
                            raise
                        continue
                    before = self._remote_sig.get(t)
                    self._seed_remote_sig(t, rows)
                    cols, diff = None, 0
                    if t in ("settings", "users"):
                        _, ch = self._diff_changed_rows(t)
                        diff = len(ch)
                    else:
                        cols = self._local_cols(t)
                        with self._connect() as conn:
                            loc = {self._pk_of(t, r): self._row_sig(r, cols)
                                   for r in conn.execute(f"SELECT * FROM {t}").fetchall()}
                        rem = self._remote_sig.get(t) or {}
                        diff = sum(1 for k, v in loc.items() if rem.get(k) != v) + \
                            sum(1 for k in rem if k not in loc)
                    if diff:
                        out[t] = diff
                        with self._dirty_lock:
                            self._dirty_tables.add(t)
        except Exception as exc:
            print(f"[sync] reconcile failed: {exc}", flush=True)
        finally:
            self._last_reconcile = time.monotonic()
            self._push_lock.release()
        if out:
            print(f"[sync] reconcile: fixing {out}", flush=True)
        return out

    # ---- console SMS: forwarded, never saved (Prime 2026-12-27) ----
    def console_seen_has(self, key: str) -> bool:
        if not key:
            return False
        with self._console_lock:
            if key in self._console_seen:
                return True
        # Keys saved by older versions stay valid (read only, no write).
        try:
            return self.is_sms_id_seen(key)
        except Exception:
            return False

    def console_seen_add(self, key: str) -> bool:
        """True if new. Memory only (no DB row, nothing sent to Supabase)."""
        if not key:
            return True
        with self._console_lock:
            if key in self._console_seen:
                return False
            self._console_seen[key] = None
            while len(self._console_seen) > 20000:
                self._console_seen.popitem(last=False)
        return True

    def console_seen_discard(self, key: str) -> None:
        with self._console_lock:
            self._console_seen.pop(key, None)

    def console_seen_export(self, n: int = 600) -> str:
        with self._console_lock:
            keys = list(self._console_seen.keys())[-n:]
        return json.dumps(keys, separators=(",", ":"))

    def _load_console_seen(self) -> None:
        raw = (self.prev_runtime or {}).get("console_seen_keys") or ""
        try:
            keys = json.loads(raw) if raw else []
        except (TypeError, ValueError):
            keys = []
        with self._console_lock:
            for k in keys if isinstance(keys, list) else []:
                self._console_seen[str(k)] = None

    def mark_console_sms(self, number: str, source: str, range_name: str, provider: str) -> None:
        """Console SMS bookkeeping WITHOUT saving/counting it: the stock
        number is still flagged as having received an SMS (so a number
        used on the panel never goes to a user; changes 1 numbers row only
        if it was not flagged yet) and Live Radar sees it in memory."""
        clean = str(number or "").strip().lstrip("+")
        if clean:
            with self._connect() as conn:
                conn.execute("UPDATE numbers SET has_received_sms = 1 "
                             "WHERE number = ? AND COALESCE(has_received_sms,0) = 0", (clean,))
        self.add_console_hit(source, clean, range_name, provider)

    def add_console_hit(self, source: str, number: str, range_name: str, provider: str) -> None:
        """Live Radar / hot countries only: kept inside this running bot for
        6h (local table, never synced, gone after restart)."""
        now = int(time.time())
        with self._connect() as conn:
            conn.execute(
                "INSERT INTO console_live (source, number, range_name, provider, created_at) VALUES (?, ?, ?, ?, ?)",
                (source or "Unknown", str(number or "").strip().lstrip("+"), range_name or "Unknown",
                 provider or "", now))
            if now % 60 == 0 or not getattr(self, "_cl_pruned", 0) or now - self._cl_pruned > 300:
                conn.execute("DELETE FROM console_live WHERE created_at < ?", (now - 6 * 3600,))
                self._cl_pruned = now

    # ---------------- NoDataLoss helpers (2026-12-26) ----------------
    def _local_max_rowids(self) -> dict[str, int]:
        out: dict[str, int] = {}
        try:
            with self._connect() as conn:
                for t in _INCR_TABLES:
                    try:
                        out[t] = int(conn.execute(f"SELECT COALESCE(MAX(rowid),0) FROM {t}").fetchone()[0] or 0)
                    except Exception:
                        out[t] = 0
        except Exception:
            pass
        return out

    def _init_watermarks(self, marks: dict[str, int], full: bool, keyed_from_local: bool | None = None) -> None:
        for t in _INCR_TABLES:
            self._wm[t] = 0 if full else int(marks.get(t, 0))
        # SyncFix: keyed tables (mk_requests) remember what Supabase already
        # has; full / unsure => empty map => everything is upserted once.
        if keyed_from_local is None:
            keyed_from_local = not full
        for t in _KEYED_TABLES:
            sigs: dict[Any, str] = {}
            if keyed_from_local:
                try:
                    with self._connect() as conn:
                        for r in conn.execute(f"SELECT * FROM {t}").fetchall():
                            sigs[self._keyed_key(t, r)] = self._keyed_sig_of(r)
                except Exception:
                    sigs = {}
            self._keyed_sig[t] = sigs
        self._stuck = {}
        self._wm_ready = True

    # ---------------- SyncFix (2026-12-27) ----------------
    @staticmethod
    def _keyed_key(table: str, row: Any) -> Any:
        kc = _KEYED_TABLES[table]
        return tuple(str(row[c]) for c in kc)

    @staticmethod
    def _keyed_sig_of(row: Any) -> str:
        return "\x1f".join("" if row[c] is None else str(row[c]) for c in row.keys())

    @staticmethod
    def _is_conn_error(exc: BaseException) -> bool:
        name = type(exc).__name__
        if name in ("OperationalError", "InterfaceError", "PoolTimeout", "PoolClosed",
                    "ConnectionTimeout", "ConnectionError", "TimeoutError", "QueryCanceled"):
            return True
        low = str(exc).lower()
        return ("connection" in low and ("closed" in low or "lost" in low or "refused" in low)) \
            or "server closed" in low or "statement timeout" in low

    def _pg_insert_multi(self, pg: Any, table: str, cols: list[str], rows: list[tuple],
                         suffix: str = "") -> None:
        """One multi-row INSERT per _MULTI_ROWS rows (one round trip each)."""
        if not rows:
            return
        one = "(" + ",".join("?" * len(cols)) + ")"
        for i in range(0, len(rows), _MULTI_ROWS):
            chunk = rows[i:i + _MULTI_ROWS]
            flat: list[Any] = []
            for r in chunk:
                flat.extend(r)
            pg.execute(f"INSERT INTO {table} ({','.join(cols)}) VALUES "
                       + ",".join([one] * len(chunk)) + (" " + suffix if suffix else ""), tuple(flat))

    def _pg_id_setup(self, pg: Any, table: str) -> None:
        """Detect how Supabase gives ids to new rows of an id table and repair
        a sequence that is behind MAX(id) (the 2026-12-26 stuck-sync cause)."""
        try:
            info = pg.execute(
                "SELECT data_type, column_default FROM information_schema.columns "
                "WHERE table_name=? AND column_name='id'", (table,)).fetchone()
        except Exception:
            info = None
        if info is None:
            return
        dtype = str(info["data_type"] or "").lower()
        self._id_int[table] = any(x in dtype for x in ("int", "numeric", "serial"))
        seq = None
        try:
            r = pg.execute("SELECT pg_get_serial_sequence(?, 'id') AS s", (table,)).fetchone()
            seq = r["s"] if r is not None else None
        except Exception:
            seq = None
        if not seq:
            # No sequence/identity: id must be given explicitly (MAX+1).
            self._explicit_id[table] = info["column_default"] is None
            return
        self._explicit_id[table] = False
        try:
            mx = pg.execute(f"SELECT COALESCE(MAX(id),0) AS m FROM {table}").fetchone()["m"]
            lv = pg.execute(f"SELECT last_value AS v, is_called AS c FROM {seq}").fetchone()
            nxt = int(lv["v"]) + (1 if lv["c"] else 0)
            if int(mx or 0) >= nxt:
                pg.execute("SELECT setval(?, ?, true)", (seq, int(mx)))
                print(f"[sync] {table}: id sequence was behind (next {nxt} <= max {mx}), repaired", flush=True)
        except Exception as exc:
            print(f"[sync] {table}: sequence check failed: {exc}", flush=True)

    def _insert_new_rows(self, pg: Any, table: str, ins_cols: list[str], rows: list[Any]) -> list[tuple[int, str]]:
        """Insert natural-key rows (no local id). Returns [(rowid, error)] of
        rows that failed on their own; raises on connection/systemic errors."""
        if not rows:
            return []
        explicit = bool(self._explicit_id.get(table))

        def _vals(chunk: list[Any]) -> tuple[list[str], list[tuple]]:
            if not explicit:
                return ins_cols, [tuple(r[c] for c in ins_cols) for r in chunk]
            if self._id_int.get(table, True):
                mx = pg.execute(f"SELECT COALESCE(MAX(id),0) AS m FROM {table}").fetchone()["m"]
            else:
                mx = pg.execute(f"SELECT COALESCE(MAX(CAST(id AS BIGINT)),0) AS m FROM {table} "
                                "WHERE id ~ '^[0-9]+$'").fetchone()["m"]
            base = int(mx or 0)
            return ["id"] + ins_cols, [(base + i + 1,) + tuple(r[c] for c in ins_cols)
                                       for i, r in enumerate(chunk)]

        def _put(chunk: list[Any]) -> None:
            cols, vals = _vals(chunk)
            self._pg_insert_multi(pg, table, cols, vals)

        failed: list[tuple[int, str]] = []
        for i in range(0, len(rows), _MULTI_ROWS):
            chunk = rows[i:i + _MULTI_ROWS]
            try:
                _put(chunk)
                continue
            except Exception as exc:
                if self._is_conn_error(exc):
                    raise
                first = exc
            # Repair ids once, retry the whole chunk.
            self._pg_id_setup(pg, table)
            try:
                _put(chunk)
                continue
            except Exception as exc:
                if self._is_conn_error(exc):
                    raise
                first = exc
            # Row by row: one bad row never blocks the others.
            ok_any = False
            errs = 0
            for r in chunk:
                try:
                    _put([r])
                    ok_any = True
                except Exception as exc:
                    if self._is_conn_error(exc):
                        raise
                    errs += 1
                    failed.append((int(r["_rid"]), str(exc).splitlines()[0][:160]))
                    if not ok_any and errs >= 5:
                        # Every row fails the same way: systemic, keep all
                        # unsaved (watermark stays) and show the error.
                        raise first
        return failed

    def _retry_stuck(self, pg: Any, table: str) -> None:
        stuck = self._stuck.get(table)
        if not stuck:
            return
        ids = sorted(stuck)[:_STUCK_RETRY]
        with self._connect() as conn:
            ph = ",".join("?" * len(ids))
            rows = conn.execute(f"SELECT rowid AS _rid, * FROM {table} WHERE rowid IN ({ph})",
                                tuple(ids)).fetchall()
        present = {int(r["_rid"]) for r in rows}
        for rid in ids:
            if rid not in present:
                stuck.pop(rid, None)  # deleted locally
        if not rows:
            return
        todo = self._dedupe_new(pg, table, rows)
        todo_ids = {int(r["_rid"]) for r in todo}
        for r in rows:
            if int(r["_rid"]) not in todo_ids:
                stuck.pop(int(r["_rid"]), None)  # already in Supabase
        if not todo:
            return
        cols = [c for c in rows[0].keys() if c not in ("_rid", "id")]
        bad = dict(self._insert_new_rows(pg, table, cols, todo))
        for r in todo:
            rid = int(r["_rid"])
            if rid in bad:
                stuck[rid] = bad[rid]
            else:
                stuck.pop(rid, None)

    def _dedupe_new(self, pg: Any, table: str, rows: list[Any]) -> list[Any]:
        tcol = _TIME_COLS.get(table, "created_at")
        lo = min(int(r[tcol] or 0) for r in rows)
        hi = max(int(r[tcol] or 0) for r in rows)
        kc = ",".join(_NATURAL_KEYS[table]) + (",row_uid" if table in _UID_TABLES else "")
        remote_keys = {self._nat_key(table, x) for x in pg.execute(
            f"SELECT {kc} FROM {table} WHERE {tcol} >= ? AND {tcol} <= ?", (lo, hi)).fetchall()}
        seen: set = set()
        todo = []
        for r in rows:
            k = self._nat_key(table, r)
            if k in remote_keys or k in seen:
                continue
            seen.add(k)
            todo.append(r)
        return todo

    def _push_keyed(self, pg: Any, table: str) -> None:
        """mk_requests: push every new or changed row by its key (a rowid
        watermark skipped MK rows whose request_id is smaller than an earlier
        panel's id)."""
        kc = _KEYED_TABLES[table]
        sigs = self._keyed_sig.setdefault(table, {})
        with self._connect() as conn:
            rows = conn.execute(f"SELECT * FROM {table}").fetchall()
        changed = [r for r in rows if sigs.get(self._keyed_key(table, r)) != self._keyed_sig_of(r)]
        if not changed:
            return
        cols = list(changed[0].keys())
        upd = ",".join(f"{c}=EXCLUDED.{c}" for c in cols if c not in kc)
        suffix = f"ON CONFLICT ({','.join(kc)}) DO UPDATE SET {upd}" if upd else "ON CONFLICT DO NOTHING"
        for i in range(0, len(changed), _MULTI_ROWS):
            chunk = changed[i:i + _MULTI_ROWS]
            vals = [tuple(r[c] for c in cols) for r in chunk]
            try:
                self._pg_insert_multi(pg, table, cols, vals, suffix)
            except Exception as exc:
                if self._is_conn_error(exc):
                    raise
                # No unique key on the remote table: insert only missing keys.
                ph = ",".join("?" * len(chunk))
                have = {tuple(str(x[c]) for c in kc) for x in pg.execute(
                    f"SELECT {','.join(kc)} FROM {table} WHERE {kc[0]} IN ({ph})",
                    tuple(r[kc[0]] for r in chunk)).fetchall()}
                miss = [v for r, v in zip(chunk, vals) if self._keyed_key(table, r) not in have]
                self._pg_insert_multi(pg, table, cols, miss)
                for r in chunk:
                    if self._keyed_key(table, r) in have and upd:
                        pg.execute(f"UPDATE {table} SET " + ",".join(f"{c}=?" for c in cols if c not in kc)
                                   + " WHERE " + " AND ".join(f"{c}=?" for c in kc),
                                   tuple(r[c] for c in cols if c not in kc) + tuple(r[c] for c in kc))
            for r in chunk:
                sigs[self._keyed_key(table, r)] = self._keyed_sig_of(r)

    def _pull_window(self, pg: Any, t: str, since: int) -> list:
        tc = _TIME_COLS[t]
        mid = self._restore_max_id.get(t)
        if mid is not None and t in _ID_SEQ_TABLES:
            try:
                return pg.execute(f"SELECT * FROM {t} WHERE {tc} >= ? OR id > ?", (since, int(mid))).fetchall()
            except Exception as exc:
                if self._is_conn_error(exc):
                    raise
        return pg.execute(f"SELECT * FROM {t} WHERE {tc} >= ?", (since,)).fetchall()

    def sync_backlog(self) -> dict[str, int]:
        """Rows that exist only in this container (not yet in Supabase).
        {} when not using Supabase; {"restore": -1} while restore runs."""
        if not self._is_pg:
            return {}
        if not self._restore_complete or not self._wm_ready:
            return {"restore": -1}
        out: dict[str, int] = {}
        try:
            with self._connect() as conn:
                for t in _INCR_TABLES:
                    if t in _KEYED_TABLES:
                        sigs = self._keyed_sig.get(t, {})
                        n = sum(1 for r in conn.execute(f"SELECT * FROM {t}").fetchall()
                                if sigs.get(self._keyed_key(t, r)) != self._keyed_sig_of(r))
                    else:
                        n = int(conn.execute(f"SELECT COUNT(*) FROM {t} WHERE rowid > ?",
                                             (int(self._wm.get(t, 0)),)).fetchone()[0])
                        n += len(self._stuck.get(t) or {})
                    if n:
                        out[t] = n
        except Exception:
            pass
        with self._dirty_lock:
            for t in ("users", "settings"):
                if t in self._dirty_tables and t not in out:
                    out[t] = 1
        return out

    def sync_backlog_total(self) -> int:
        b = self.sync_backlog()
        if b.get("restore") == -1:
            return -1
        return sum(v for v in b.values() if v > 0)

    def sync_status_lines(self) -> list[str]:
        """Admin-only English lines for Stats / Prime Hosters / Bot Update."""
        if not self._is_pg:
            return []
        import html as _h
        b = self.sync_backlog()
        if b.get("restore") == -1:
            return ["📦 Supabase backlog: ⏳ restoring..."]
        total = sum(v for v in b.values() if v > 0)
        if total == 0:
            lines = ["📦 Supabase backlog: 0 (all saved ✅)"]
        else:
            names = {"messages": "OTP codes", "mk_requests": "numbers", "users": "users",
                     "settings": "settings", "user_logs": "logs", "radar_hits": "radar",
                     "deliveries": "deliveries", "seen_sms_ids": "sms ids",
                     "user_number_history": "number history", "number_events": "number events",
                     "withdraw_requests": "withdraws"}
            parts = ", ".join(f"{names.get(t, t)} {n}" for t, n in sorted(b.items(), key=lambda x: -x[1])[:5])
            lines = [f"⚠️ Supabase backlog: {total} rows unsaved ({parts})"]
        err = self.sync_error or ""
        if err:
            lines.append("⚠️ Last sync error: <code>" + _h.escape(err[:150]) + "</code>")
        return lines

    def _take_dirty(self, tables: set[str] | None) -> list[str]:
        with self._dirty_lock:
            if tables is None:
                got = list(self._dirty_tables)
            else:
                got = [t for t in self._dirty_tables if t in tables]
            if not self.handover_done:
                # users/settings wait for handover merge (kept dirty).
                got = [t for t in got if t not in ("users", "settings")]
            for t in got:
                self._dirty_tables.discard(t)
        return got

    @staticmethod
    def _nat_key(table: str, row: Any) -> tuple:
        # ExactMatch: every new message row carries a unique row_uid, so two
        # real rows with the same text in the same second are never merged
        # into one in Supabase (that made restart counts drop).
        if table in _UID_TABLES:
            try:
                _u = row["row_uid"]
            except Exception:
                _u = None
            if _u:
                return ("u", str(_u))
        return tuple(str(row[c]) if row[c] is not None else "" for c in _NATURAL_KEYS[table])

    def _merge_restore_rows(self, conn: Any, table: str, rows: list, local_cols: list) -> None:
        if not rows:
            return  # remote khali = local history rekhe dao, 0 koro na
        cols = [c for c in rows[0].keys() if c in local_cols]
        if not cols:
            return
        if table == "users":
            for r in rows:
                cur = conn.execute("SELECT * FROM users WHERE user_id=?", (r["user_id"],)).fetchone()
                if cur is None:
                    ph = ",".join("?" * len(cols))
                    conn.execute(f"INSERT OR IGNORE INTO users ({','.join(cols)}) VALUES ({ph})",
                                 tuple(r[c] for c in cols))
                else:
                    # Balance: 0 diye positive muche na, max tai thakbe.
                    bal = max(float(cur["balance_bdt"] or 0), float(r["balance_bdt"] or 0)) \
                        if "balance_bdt" in cols else float(cur["balance_bdt"] or 0)
                    conn.execute(
                        "UPDATE users SET balance_bdt=?, first_seen=MIN(first_seen,?), "
                        "last_seen=MAX(last_seen,?), is_banned=MAX(is_banned,?) WHERE user_id=?",
                        (bal, int(r["first_seen"] or cur["first_seen"]),
                         int(r["last_seen"] or cur["last_seen"]),
                         int(r["is_banned"] or 0) if "is_banned" in cols else 0, r["user_id"]))
            self._balance_cache.clear()
            return
        if table == "settings":
            for r in rows:
                if str(r["key"]) in _RUNTIME_KEYS:
                    continue
                cur = conn.execute("SELECT value FROM settings WHERE key=?", (r["key"],)).fetchone()
                if cur is None:
                    conn.execute("INSERT OR IGNORE INTO settings (key,value) VALUES (?,?)",
                                 (r["key"], r["value"]))
                elif str(r["key"]).startswith("total_earned"):
                    try:
                        if float(r["value"]) > float(cur["value"]):
                            conn.execute("UPDATE settings SET value=? WHERE key=?",
                                         (r["value"], r["key"]))
                    except (TypeError, ValueError):
                        pass
                else:
                    conn.execute("UPDATE settings SET value=? WHERE key=?", (r["value"], r["key"]))
            return
        if table in _NATURAL_KEYS:
            existing = {self._nat_key(table, x) for x in conn.execute(f"SELECT * FROM {table}").fetchall()}
            ins_cols = [c for c in cols if c != "id"]
            ph = ",".join("?" * len(ins_cols))
            for r in rows:
                if self._nat_key(table, r) in existing:
                    if table == "withdraw_requests" and str(r["status"]) != "pending":
                        conn.execute(
                            "UPDATE withdraw_requests SET status=?, resolved_at=? "
                            "WHERE user_id=? AND amount_bdt=? AND account=? AND created_at=? AND status='pending'",
                            (r["status"], r["resolved_at"], r["user_id"], r["amount_bdt"],
                             r["account"], r["created_at"]))
                    continue
                conn.execute(f"INSERT INTO {table} ({','.join(ins_cols)}) VALUES ({ph})",
                             tuple(r[c] for c in ins_cols))
            return
        # PK table (deliveries/seen/history/mk_requests): missing gula jog,
        # local live row te hat na.
        ph = ",".join("?" * len(cols))
        conn.executemany(f"INSERT OR IGNORE INTO {table} ({','.join(cols)}) VALUES ({ph})",
                         [tuple(r[c] for c in cols) for r in rows])

    def _ensure_pg_tables(self, pg: Any) -> None:
        if self._pg_ensured:
            return
        if time.monotonic() < getattr(self, "_ens_next", 0.0):
            return  # last check failed: retry at most once a minute
        self._pg_ensured = True
        _ens_ok = True
        pg.execute(
            "CREATE TABLE IF NOT EXISTS enabled_service_ranges "
            "(service_name TEXT NOT NULL, range_code TEXT NOT NULL, "
            "PRIMARY KEY (service_name, range_code))"
        )
        pg.execute(
            "CREATE TABLE IF NOT EXISTS custom_ranges "
            "(id INTEGER PRIMARY KEY, service_name TEXT NOT NULL, "
            "country TEXT NOT NULL, range_code TEXT NOT NULL, "
            "provider TEXT NOT NULL DEFAULT 'auto', "
            "enabled INTEGER NOT NULL DEFAULT 1, "
            "created_at INTEGER NOT NULL DEFAULT 0, "
            "UNIQUE (service_name, country, range_code, provider))"
        )
        try:
            pg.execute(
                "CREATE TABLE IF NOT EXISTS number_events "
                "(id BIGSERIAL PRIMARY KEY, number TEXT NOT NULL, event TEXT NOT NULL, "
                "old_status TEXT NOT NULL DEFAULT '', user_id BIGINT, prev_user_id BIGINT, "
                "range_name TEXT NOT NULL DEFAULT '', provider TEXT NOT NULL DEFAULT '', "
                "via TEXT NOT NULL DEFAULT '', created_at BIGINT NOT NULL, row_uid TEXT)")
            pg.execute("CREATE INDEX IF NOT EXISTS idx_nh_number ON number_events (number)")
        except Exception as exc:
            print(f"[sync] number_events table: {exc}", flush=True)
        # Time-window lookups for incremental push / handover catch-up.
        for _t, _c in _TIME_COLS.items():
            try:
                pg.execute(f"CREATE INDEX IF NOT EXISTS idx_nd_{_t}_{_c} ON {_t} ({_c})")
            except Exception as exc:
                print(f"[sync] index {_t}: {exc}", flush=True)
        # Local e notun column thakle Supabase eo baniye nao, naile sync atke jay
        for table in _SYNC_TABLES:
            try:
                with self._connect() as conn:
                    local_cols = [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]
                pg_cols = {
                    r["column_name"]
                    for r in pg.execute(
                        "SELECT column_name FROM information_schema.columns WHERE table_name=?",
                        (table,),
                    ).fetchall()
                }
                for col in local_cols:
                    if col not in pg_cols:
                        pg.execute(f"ALTER TABLE {table} ADD COLUMN IF NOT EXISTS {col} TEXT")
            except Exception as exc:
                print(f"[sync] column check {table}: {exc}", flush=True)
                _ens_ok = False
        # SyncFix: repair id sequences that are behind (else every new code
        # fails with duplicate key and never reaches Supabase).
        for table in _ID_SEQ_TABLES:
            try:
                self._pg_id_setup(pg, table)
            except Exception as exc:
                print(f"[sync] id check {table}: {exc}", flush=True)
                _ens_ok = False
        if not _ens_ok:
            self._pg_ensured = False  # try again (at most once a minute)
            self._ens_next = time.monotonic() + 60.0

    def _push_incremental(self, pg: Any, table: str) -> None:
        """Push only local rows newer than the watermark (rowid). Natural-key
        tables dedupe against remote rows in the batch's time window only."""
        if table in _NATURAL_KEYS and self._stuck.get(table):
            self._retry_stuck(pg, table)
        while True:
            wm = int(self._wm.get(table, 0))
            with self._connect() as conn:
                rows = conn.execute(
                    f"SELECT rowid AS _rid, * FROM {table} WHERE rowid > ? ORDER BY rowid LIMIT ?",
                    (wm, _PUSH_BATCH)).fetchall()
            if not rows:
                return
            cols = [c for c in rows[0].keys() if c != "_rid"]
            top = int(rows[-1]["_rid"])
            if table in _NATURAL_KEYS:
                # SyncFix: dedupe by natural key, then fast multi-row insert;
                # a row that fails alone is kept as "stuck" (retried every
                # cycle, counted in backlog) instead of blocking the table.
                todo = self._dedupe_new(pg, table, rows)
                ins_cols = [c for c in cols if c != "id"]
                bad = self._insert_new_rows(pg, table, ins_cols, todo)
                if bad:
                    st = self._stuck.setdefault(table, {})
                    for rid, err in bad:
                        st[rid] = err
                    self.sync_errors[table] = bad[0][1]
                    self.sync_error = f"{table}: {bad[0][1]}"[:180]
            else:
                self._pg_insert_multi(pg, table, cols, [tuple(r[c] for c in cols) for r in rows],
                                      "ON CONFLICT DO NOTHING")
            # Advance only after the batch landed in Supabase.
            self._wm[table] = max(int(self._wm.get(table, 0)), top)
            if len(rows) < _PUSH_BATCH:
                return

    def _push_protected_table(self, pg: Any, table: str) -> None:
        if table in _KEYED_TABLES and self._wm_ready:
            self._push_keyed(pg, table)
            return
        if table in _INCR_TABLES and self._wm_ready:
            self._push_incremental(pg, table)
            return
        if table in ("users", "settings"):
            # EgressFix: only rows that changed versus Supabase are sent
            # (was: every user / every setting, one statement each, on any
            # change). Same guards as before on the rows that are sent.
            cols, rows = self._diff_changed_rows(table)
            if not rows:
                return  # nothing changed (or local khali: remote e hat na)
            remote_sig = self._remote_sig.get(table)
            if remote_sig is None:
                remote_sig = {}
                self._remote_sig[table] = remote_sig
            if table == "users":
                ids = [int(r["user_id"]) for r in rows]
                remote: dict[int, Any] = {}
                for i in range(0, len(ids), 400):
                    ch = ids[i:i + 400]
                    for x in pg.execute("SELECT user_id, balance_bdt FROM users WHERE user_id IN ("
                                        + ",".join("?" * len(ch)) + ")", tuple(ch)).fetchall():
                        remote[int(x["user_id"])] = x
                ph = ",".join("?" * len(cols))
                upd = ",".join(f"{c}=EXCLUDED.{c}" for c in cols if c != "user_id")
                for r in rows:
                    vals = [r[c] for c in cols]
                    # Local 0 diye remote positive balance muche na.
                    if "balance_bdt" in cols and float(r["balance_bdt"] or 0) == 0 \
                            and int(r["user_id"]) in remote \
                            and float(remote[int(r["user_id"])]["balance_bdt"] or 0) > 0:
                        vals[cols.index("balance_bdt")] = remote[int(r["user_id"])]["balance_bdt"]
                    pg.execute(
                        f"INSERT INTO users ({','.join(cols)}) VALUES ({ph}) "
                        f"ON CONFLICT (user_id) DO UPDATE SET {upd}", tuple(vals))
                    remote_sig[self._pk_of("users", r)] = self._row_sig(r, cols)
                return
            earned = [str(r["key"]) for r in rows if str(r["key"]).startswith("total_earned")]
            remote_v: dict[str, Any] = {}
            if earned:
                remote_v = {str(x["key"]): x["value"] for x in pg.execute(
                    "SELECT key, value FROM settings WHERE key IN (" + ",".join("?" * len(earned)) + ")",
                    tuple(earned)).fetchall()}
            for r in rows:
                val = r["value"]
                if str(r["key"]) in remote_v:
                    try:
                        val = str(max(float(val), float(remote_v[str(r["key"])])))
                    except (TypeError, ValueError):
                        pass
                pg.execute(
                    "INSERT INTO settings (key, value) VALUES (?,?) "
                    "ON CONFLICT (key) DO UPDATE SET value=EXCLUDED.value",
                    (r["key"], val))
                remote_sig[self._pk_of("settings", r)] = self._row_sig(r, cols)
            return
        with self._connect() as conn:
            rows = conn.execute(f"SELECT * FROM {table}").fetchall()
        if not rows:
            return  # local khali hole remote history te hat na
        cols = list(rows[0].keys())
        if table in _NATURAL_KEYS:
            # id>max watermark na (local id reset hole notun code hariye
            # jeto): natural key diye missing row-i push.
            remote_keys = {self._nat_key(table, x) for x in pg.execute(f"SELECT * FROM {table}").fetchall()}
            ins_cols = [c for c in cols if c != "id"]
            ph = ",".join("?" * len(ins_cols))
            for r in rows:
                if self._nat_key(table, r) in remote_keys:
                    if table == "withdraw_requests" and str(r["status"]) != "pending":
                        pg.execute(
                            "UPDATE withdraw_requests SET status=?, resolved_at=? "
                            "WHERE user_id=? AND amount_bdt=? AND account=? AND created_at=? AND status='pending'",
                            (r["status"], r["resolved_at"], r["user_id"], r["amount_bdt"],
                             r["account"], r["created_at"]))
                    continue
                pg.execute(f"INSERT INTO {table} ({','.join(ins_cols)}) VALUES ({ph})",
                           tuple(r[c] for c in ins_cols))
            return
        ph = ",".join("?" * len(cols))
        pg.executemany(
            f"INSERT INTO {table} ({','.join(cols)}) VALUES ({ph}) ON CONFLICT DO NOTHING",
            [tuple(r[c] for c in cols) for r in rows])

    def _push_to_supabase(self, only: set[str] | None = None, exclude: set[str] | None = None,
                          lock_timeout: float = -1) -> None:
        if not self._is_pg or not self._dirty_tables:
            return
        if not getattr(self,'_restore_complete',False):
            return  # restore sesh na hole push korle khali local PG er ON row muche dibe
        if not getattr(self, 'handover_done', True):
            # ExactMatch: a new container stays passive (no push at all)
            # until the previous one has stopped and its final data is
            # pulled; otherwise its stale tables could overwrite live data.
            return
        if not self._push_lock.acquire(timeout=lock_timeout):
            return
        try:
            self._push_to_supabase_locked(only, exclude)
        finally:
            self._push_lock.release()

    def _push_to_supabase_locked(self, only: set[str] | None, exclude: set[str] | None) -> None:
        tables = self._take_dirty(only)
        if exclude:
            back = [t for t in tables if t in exclude]
            tables = [t for t in tables if t not in exclude]
            if back:
                with self._dirty_lock:
                    self._dirty_tables.update(back)
        # Critical (user code/balance/history) first.
        tables.sort(key=lambda t: 0 if t in _CRITICAL_TABLES else 1)
        if not tables:
            return
        self.sync_pending = True
        failed: list[str] = []
        try:
            with self._pg_connect() as pg:
                self._ensure_pg_tables(pg)
                for table in tables:
                    try:
                        if table in _PROTECTED_TABLES:
                            # User code/balance/history push e DELETE na:
                            # khali/partial local Supabase er history
                            # muche dite parbe na, shudhu merge/upsert.
                            self._push_protected_table(pg, table)
                            if self._stuck.get(table):
                                failed.append(table)
                            else:
                                self.sync_errors.pop(table, None)
                            continue
                        if table in _DIFF_PK:
                            # EgressFix: only new/changed/removed rows.
                            self._push_diff(pg, table)
                            self.sync_errors.pop(table, None)
                            continue
                        with self._connect() as conn:
                            rows = conn.execute(f"SELECT * FROM {table}").fetchall()
                        pg.execute(f"DELETE FROM {table}")
                        if rows:
                            cols = list(rows[0].keys())
                            ph = ",".join("?" * len(cols))
                            pg.executemany(
                                f"INSERT INTO {table} ({','.join(cols)}) VALUES ({ph})",
                                [tuple(r[c] for c in cols) for r in rows],
                            )
                    except Exception as exc:
                        _e = str(exc).splitlines()[0] if str(exc) else type(exc).__name__
                        print(f"[sync] {table} failed: {_e}", flush=True)
                        self.sync_error = f"{table}: {_e}"[:180]
                        self.sync_errors[table] = _e[:180]
                        failed.append(table)
        except Exception as exc:
            print(f"[sync] connect failed: {exc}", flush=True)
            self.sync_error = f"connect: {exc}"[:180]
            failed = tables
        if failed:
            with self._dirty_lock:
                self._dirty_tables.update(failed)
            self.sync_pending = True
        elif self._dirty_tables:
            self.sync_pending = True
        else:
            self.last_sync_at = int(time.time())
            self.sync_pending = False
            if not self.sync_errors:
                self.sync_error = ''

    def _sync_loop(self) -> None:
        while True:
            time.sleep(5)
            if not getattr(self,'_restore_complete',True):
                self._restore_abort=False
                self._restore_from_supabase()
                # Dirty clear na: restore er majhe asha notun code/balance
                # merge e thakbe, restore complete hole push hobe.
                continue
            # Non-critical tables (numbers/ranges/ON-OFF) every 5s.
            self._push_to_supabase(exclude=_CRITICAL_TABLES)
            if time.monotonic() - self._last_reconcile > _RECONCILE_EVERY:
                self.reconcile_remote()
            # ExactMatch: active instance heartbeat, so a new container can
            # tell "old one still running (deploy)" from "old one crashed".
            if self._is_pg and self.handover_done and not getattr(self, '_stopped', False):
                self.pg_set_runtime({"heartbeat_for": self.instance_id,
                                     "heartbeat_at": str(int(time.time()))})

    def _fast_sync_loop(self) -> None:
        """Write-through for user codes/balances/history: ~1.5s after a
        change it is in Supabase. Background thread, clicks stay local."""
        while True:
            time.sleep(1.5)
            if not getattr(self, '_restore_complete', True):
                continue
            try:
                self._push_to_supabase(only=_CRITICAL_TABLES)
            except Exception as exc:  # never kill the loop
                print(f"[sync] fast push error: {exc}", flush=True)

    # ---------------- runtime markers / shutdown / handover ----------------
    def pg_set_runtime(self, values: dict[str, str]) -> bool:
        if not self._is_pg:
            return False
        try:
            with self._pg_connect() as pg:
                for k, v in values.items():
                    pg.execute("INSERT INTO settings (key, value) VALUES (?,?) "
                               "ON CONFLICT (key) DO UPDATE SET value=EXCLUDED.value", (k, str(v)))
            return True
        except Exception as exc:
            print(f"[sync] runtime write failed: {exc}", flush=True)
            return False

    def pg_get_runtime(self, key: str) -> str | None:
        if not self._is_pg:
            return None
        try:
            with self._pg_connect() as pg:
                row = pg.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
            return None if row is None else str(row["value"])
        except Exception:
            return None

    def final_flush(self, timeout: float = 8.0, snapshot: dict[str, Any] | None = None) -> bool:
        """Shutdown: push EVERY dirty table (critical first) then mark this
        instance cleanly stopped (+ the numbers of its shutdown report, so the
        next instance can prove its startup report matches). Returns True if
        everything landed."""
        if not self._is_pg:
            return True
        deadline = time.monotonic() + max(1.0, timeout)
        if not self._restore_complete:
            print("[sync] final flush skipped: restore not complete", flush=True)
            return False
        if not self.handover_done:
            # Passive container (never took over): it did no work, so it has
            # nothing to save and must not mark itself as the clean stop.
            print("[sync] final flush skipped: instance was never active", flush=True)
            return False
        ok = True
        self._flush_all = True   # EgressFix: deferred IVAS positions too
        with self._dirty_lock:
            self._dirty_tables.add("numbers")
        for attempt in range(6):
            left = deadline - time.monotonic()
            if left <= 0.3:
                ok = False
                break
            self._push_to_supabase(only=_CRITICAL_TABLES, lock_timeout=left)
            left = deadline - time.monotonic()
            if left > 0.3:
                self._push_to_supabase(lock_timeout=left)
            if not self._dirty_tables:
                break
        if self._dirty_tables:
            ok = False
        self._stopped = True
        _vals = {"bot_running": "0", "clean_shutdown_for": self.instance_id,
                 "clean_shutdown_at": str(int(time.time())),
                 # EgressFix: console SMS already posted to the OTP group
                 # (memory only) -> next container never re-posts them.
                 "console_seen_keys": self.console_seen_export(1500)}
        if snapshot is not None:
            _snap = dict(snapshot)
            _snap["for"] = self.instance_id
            _snap["flush_ok"] = bool(ok)
            _vals["last_shutdown_snapshot"] = json.dumps(_snap, separators=(",", ":"))
        marked = self.pg_set_runtime(_vals)
        print(f"[sync] final flush {'OK' if ok else 'INCOMPLETE'}, marker {'OK' if marked else 'FAILED'}", flush=True)
        return ok and marked

    def handover_catchup(self) -> dict[str, Any]:
        """After the previous instance stopped: pull what it pushed after our
        restore (codes/history union-merge, balances/earnings as delta) so a
        deploy never loses or doubles user data. Then allow users/settings push."""
        info: dict[str, Any] = {"ok": False, "users": 0, "rows": 0}
        if not self._is_pg:
            self.handover_done = True
            info["ok"] = True
            return info
        if not self._restore_complete:
            return info
        since = int(self._restore_started_at) - 900
        try:
            with self._pg_connect() as pg:
                remote_users = pg.execute("SELECT * FROM users").fetchall()
                remote_earned = {str(r["key"]): r["value"] for r in pg.execute(
                    "SELECT key, value FROM settings").fetchall()
                    if str(r["key"]).startswith("total_earned")}
                pulled: dict[str, list] = {}
                for t in ("messages", "radar_hits", "user_logs", "deliveries",
                          "seen_sms_ids", "withdraw_requests", "number_events"):
                    pulled[t] = self._pull_window(pg, t, since)
                for t in ("user_number_history", "mk_requests"):
                    pulled[t] = pg.execute(f"SELECT * FROM {t}").fetchall()
            with self._connect() as conn:
                for t, rows in pulled.items():
                    if not rows:
                        continue
                    local_cols = [r[1] for r in conn.execute(f"PRAGMA table_info({t})").fetchall()]
                    before = conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                    self._merge_restore_rows(conn, t, rows, local_cols)
                    info["rows"] += int(conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]) - int(before)
                snap = self._restore_snapshot_users
                for r in remote_users:
                    uid = int(r["user_id"])
                    rb = float(r["balance_bdt"] or 0)
                    cur = conn.execute("SELECT balance_bdt FROM users WHERE user_id=?", (uid,)).fetchone()
                    if cur is None:
                        cols = [c for c in r.keys()]
                        lc = [x[1] for x in conn.execute("PRAGMA table_info(users)").fetchall()]
                        cols = [c for c in cols if c in lc]
                        conn.execute(f"INSERT OR IGNORE INTO users ({','.join(cols)}) VALUES ({','.join('?'*len(cols))})",
                                     tuple(r[c] for c in cols))
                        info["users"] += 1
                        continue
                    delta = round(rb - float(snap.get(uid, rb)), 4)
                    if abs(delta) >= 0.0001:
                        conn.execute("UPDATE users SET balance_bdt=ROUND(balance_bdt + ?, 4) WHERE user_id=?",
                                     (delta, uid))
                        info["users"] += 1
                for k, v in remote_earned.items():
                    try:
                        rv = float(v)
                    except (TypeError, ValueError):
                        continue
                    base = self._restore_snapshot_earned.get(k)
                    if base is None:
                        continue
                    d = rv - base
                    if abs(d) >= 0.00001:
                        cur = conn.execute("SELECT value FROM settings WHERE key=?", (k,)).fetchone()
                        try:
                            lv = float(cur["value"]) if cur else 0.0
                        except (TypeError, ValueError):
                            lv = 0.0
                        conn.execute("INSERT INTO settings (key, value) VALUES (?,?) "
                                     "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                                     (k, str(round(lv + d, 6))))
            self._balance_cache.clear()
            self._settings_cache.pop("total_earned_bdt", None)
            self._settings_cache.pop("total_earned_usd", None)
            info["ok"] = True
        except Exception as exc:
            print(f"[sync] handover catch-up failed: {exc}", flush=True)
            info["error"] = str(exc)[:160]
        # Rows merged in now already exist remotely: watermark-dedupe handles them.
        self.handover_done = True
        with self._dirty_lock:
            self._dirty_tables.update({"users", "settings"})
        return info

    # ---------------- ExactMatch (2026-12-26) ----------------
    def pg_get_runtime_many(self, keys: list[str]) -> dict[str, str]:
        if not self._is_pg or not keys:
            return {}
        try:
            with self._pg_connect() as pg:
                ph = ",".join("?" * len(keys))
                rows = pg.execute(f"SELECT key, value FROM settings WHERE key IN ({ph})",
                                  tuple(keys)).fetchall()
            return {str(r["key"]): str(r["value"]) for r in rows}
        except Exception:
            return {}

    def final_handover_sync(self) -> dict[str, Any]:
        """New container, after the previous one stopped (or was found dead):
        make local EXACTLY equal to Supabase. This container did no work while
        passive, so Supabase (= the old container's final flush) is the truth:
        balances and total earnings are taken as-is (no max, no delta), codes
        and history are union-merged, everything else replaced. Then pushes
        and the heartbeat start."""
        info: dict[str, Any] = {"ok": False, "users": 0, "rows": 0}
        if not self._is_pg:
            self.handover_done = True
            info["ok"] = True
            return info
        if not self._restore_complete:
            info["error"] = "restore not complete"
            return info
        since = int(self._restore_started_at) - 900
        try:
            with self._pg_connect() as pg:
                self._ensure_pg_tables(pg)
                remote_settings = pg.execute("SELECT key, value FROM settings").fetchall()
                remote_users = pg.execute("SELECT * FROM users").fetchall()
                has_msgs = pg.execute("SELECT id FROM messages LIMIT 1").fetchall()
                if not remote_settings and not remote_users and not has_msgs:
                    # First migration: Supabase empty, local is the truth.
                    self.handover_done = True
                    with self._dirty_lock:
                        self._dirty_tables.update(_SYNC_TABLES)
                    info.update(ok=True, empty_remote=True)
                    return info
                window: dict[str, list] = {}
                for t in ("messages", "radar_hits", "user_logs", "deliveries", "seen_sms_ids",
                          "number_events"):
                    window[t] = self._pull_window(pg, t, since)
                full_pk = {t: pg.execute(f"SELECT * FROM {t}").fetchall()
                           for t in ("user_number_history", "mk_requests")}
                withdraws = pg.execute("SELECT * FROM withdraw_requests").fetchall()
                replace = {t: pg.execute(f"SELECT * FROM {t}").fetchall()
                           for t in _SYNC_TABLES if t not in _PROTECTED_TABLES}
                try:
                    _ck = pg.execute("SELECT value FROM settings WHERE key='console_seen_keys'").fetchone()
                    if _ck:
                        self.prev_runtime = dict(self.prev_runtime or {})
                        self.prev_runtime["console_seen_keys"] = str(_ck["value"])
                        self._load_console_seen()
                except Exception:
                    pass
            self._suppress_dirty = True
            self._nh_set_off(True)
            try:
                with self._connect() as conn:
                    def _cols(t: str) -> list[str]:
                        return [r[1] for r in conn.execute(f"PRAGMA table_info({t})").fetchall()]
                    # 1) non-protected tables (numbers, ranges, ON/OFF): replace
                    for t, rows in replace.items():
                        lc = _cols(t)
                        if not lc:
                            continue
                        conn.execute(f"DELETE FROM {t}")
                        if rows:
                            cols = [c for c in rows[0].keys() if c in lc]
                            conn.executemany(
                                f"INSERT OR REPLACE INTO {t} ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                                [tuple(r[c] for c in cols) for r in rows])
                    # 2) users: Supabase values exactly (balance incl.)
                    lc = _cols("users")
                    for r in remote_users:
                        cols = [c for c in r.keys() if c in lc]
                        conn.execute(
                            f"INSERT OR REPLACE INTO users ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                            tuple(r[c] for c in cols))
                        info["users"] += 1
                    # 3) settings: Supabase values exactly (total earnings
                    # incl.); local-only new keys of this version stay.
                    for r in remote_settings:
                        k = str(r["key"])
                        if k in _RUNTIME_KEYS:
                            continue
                        conn.execute("INSERT INTO settings (key, value) VALUES (?,?) "
                                     "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (k, r["value"]))
                    # 4) codes/history: union (local is a subset anyway)
                    for t, rows in window.items():
                        if not rows:
                            continue
                        before = conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                        self._merge_restore_rows(conn, t, rows, _cols(t))
                        info["rows"] += int(conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]) - int(before)
                    if withdraws:
                        self._merge_restore_rows(conn, "withdraw_requests", withdraws, _cols("withdraw_requests"))
                    for t, rows in full_pk.items():
                        if not rows:
                            continue
                        lc = _cols(t)
                        cols = [c for c in rows[0].keys() if c in lc]
                        conn.executemany(
                            f"INSERT OR REPLACE INTO {t} ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                            [tuple(r[c] for c in cols) for r in rows])
            finally:
                self._suppress_dirty = False
                self._nh_set_off(False)
            # EgressFix: Supabase now holds exactly these rows.
            for t, rows in replace.items():
                if t in _DIFF_PK:
                    self._seed_remote_sig(t, rows)
            self._seed_remote_sig("users", remote_users)
            self._seed_remote_sig("settings", remote_settings)
            # Everything local now exists in Supabase: nothing to push back.
            self._init_watermarks(self._local_max_rowids(), full=False)
            with self._dirty_lock:
                self._dirty_tables.clear()
                self._dirty_tables.add("settings")  # new keys of this version
            self._balance_cache.clear()
            self._settings_cache.clear()
            self._enabled_services_cache = None
            self._enabled_ranges_cache = None
            self._hidden_ranges_cache = None
            self._hidden_services_cache = None
            self._dynamic_ranges_cache = None
            self._custom_rates_cache = None
            info["ok"] = True
        except Exception as exc:
            print(f"[sync] final handover sync failed: {exc}", flush=True)
            info["error"] = str(exc)[:160]
            return info
        self.handover_done = True
        return info

    @staticmethod
    def make_report_snapshot(report: dict[str, Any]) -> dict[str, Any]:
        st = report.get("stats") or {}
        users = {}
        for u in (report.get("users") or [])[:500]:
            users[str(u.get("user_id"))] = [
                round(float(u.get("balance_bdt") or 0), 4), int(u.get("codes_received") or 0),
                int(u.get("numbers_taken") or 0), str(u.get("full_name") or "User")[:40]]
        return {"at": int(time.time()), "messages": int(st.get("total_messages") or 0),
                "requests": int(st.get("total_requests") or 0),
                "users_n": int(st.get("total_users") or 0),
                "earned_bdt": round(float(st.get("earned_bdt") or 0), 6),
                "earned_usd": round(float(st.get("earned_usd") or 0), 6), "users": users}

    @staticmethod
    def compare_report_snapshot(snap_json: str | None, prev_id: str,
                                report: dict[str, Any]) -> list[str]:
        """Admin-only lines comparing this startup report with the previous
        instance's shutdown report."""
        if not snap_json:
            return ["ℹ️ <b>Check:</b> previous version saved no shutdown numbers, "
                    "so there is nothing to compare this time. From the next update every "
                    "restart report is checked."]
        try:
            snap = json.loads(snap_json)
        except Exception:
            return ["ℹ️ <b>Check:</b> last shutdown numbers could not be read."]
        if prev_id and str(snap.get("for") or "") != prev_id:
            return ["ℹ️ <b>Check:</b> previous run stopped without a clean shutdown, "
                    "so there are no shutdown numbers to compare."]
        now = BotDatabase.make_report_snapshot(report)
        diffs: list[str] = []
        d_msg = now["messages"] - int(snap.get("messages") or 0)
        d_req = now["requests"] - int(snap.get("requests") or 0)
        d_bdt = round(now["earned_bdt"] - float(snap.get("earned_bdt") or 0), 6)
        d_usd = round(now["earned_usd"] - float(snap.get("earned_usd") or 0), 6)
        if d_msg:
            diffs.append(f"OTP {d_msg:+d}")
        if d_req:
            diffs.append(f"Numbers {d_req:+d}")
        if abs(d_bdt) >= 0.005 or abs(d_usd) >= 0.000005:
            diffs.append(f"Earnings ৳{d_bdt:+.2f} (${d_usd:+.5f})")
        if now["users_n"] != int(snap.get("users_n") or 0):
            diffs.append(f"Users {now['users_n'] - int(snap.get('users_n') or 0):+d}")
        user_lines: list[str] = []
        old_users = snap.get("users") or {}
        for uid, vals in now["users"].items():
            ov = old_users.get(uid)
            if not ov:
                continue
            db_ = round(vals[0] - float(ov[0]), 4)
            dc = vals[1] - int(ov[1])
            dn = vals[2] - int(ov[2])
            if abs(db_) >= 0.005 or dc or dn:
                parts = []
                if dc:
                    parts.append(f"codes {dc:+d}")
                if dn:
                    parts.append(f"nums {dn:+d}")
                if abs(db_) >= 0.005:
                    parts.append(f"balance ৳{db_:+.2f}")
                import html as _h
                user_lines.append(f"• {_h.escape(vals[3])} [<code>{uid}</code>]: " + ", ".join(parts))
        missing = [u for u in old_users if u not in now["users"]]
        if missing:
            diffs.append(f"{len(missing)} user(s) missing")
        if not diffs and not user_lines:
            return ["✅ <b>Matches last shutdown</b> (OTP codes, numbers, earnings, "
                    "every user's codes and balance)"]
        out = ["⚠️ <b>Difference vs last shutdown:</b> " + (", ".join(diffs) if diffs else "user details below")]
        out.extend(user_lines[:10])
        if not snap.get("flush_ok", True):
            out.append("⚠️ Last shutdown could not finish saving in time.")
        return out

    def _connect(self) -> Any:
        # Speed: bot shobshomoy local SQLite e chole (instant click),
        # Supabase background e sync hoy, restart e sekhan theke restore hoy.
        conn = sqlite3.connect(self.db_path, timeout=10.0, check_same_thread=False)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA journal_mode=WAL")
        conn.execute("PRAGMA synchronous=NORMAL")
        conn.execute("PRAGMA busy_timeout=5000")
        return _LocalConn(conn, self)

    def _init_schema(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS numbers (
                    number TEXT PRIMARY KEY,
                    range_name TEXT NOT NULL DEFAULT 'Unknown',
                    status TEXT NOT NULL DEFAULT 'available',
                    assigned_to INTEGER,
                    assigned_at INTEGER,
                    has_received_sms INTEGER NOT NULL DEFAULT 0,
                    added_at INTEGER NOT NULL DEFAULT 0
                );

                CREATE TABLE IF NOT EXISTS users (
                    user_id INTEGER PRIMARY KEY,
                    full_name TEXT,
                    username TEXT,
                    first_seen INTEGER NOT NULL,
                    last_seen INTEGER NOT NULL,
                    is_banned INTEGER NOT NULL DEFAULT 0,
                    number_limit INTEGER NOT NULL DEFAULT 1,
                    balance_bdt REAL NOT NULL DEFAULT 0
                );

                CREATE TABLE IF NOT EXISTS settings (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS user_number_history (
                    user_id INTEGER NOT NULL,
                    number TEXT NOT NULL,
                    PRIMARY KEY (user_id, number)
                );

                CREATE TABLE IF NOT EXISTS deliveries (
                    delivery_id TEXT PRIMARY KEY,
                    received_at INTEGER NOT NULL
                );

                CREATE TABLE IF NOT EXISTS mk_requests (
                    request_id INTEGER PRIMARY KEY,
                    user_id INTEGER NOT NULL,
                    number TEXT NOT NULL,
                    country TEXT NOT NULL DEFAULT 'Unknown',
                    range_code TEXT NOT NULL DEFAULT '',
                    service_name TEXT NOT NULL DEFAULT 'Any Service',
                    status TEXT NOT NULL DEFAULT 'pending',
                    expires_at TEXT,
                    card_message_id INTEGER NOT NULL DEFAULT 0,
                    provider TEXT NOT NULL DEFAULT 'mk',
                    created_at INTEGER NOT NULL
                );

                CREATE TABLE IF NOT EXISTS seen_sms_ids (
                    sms_id TEXT PRIMARY KEY,
                    seen_at INTEGER NOT NULL
                );

                CREATE TABLE IF NOT EXISTS hidden_ranges (
                    range_code TEXT PRIMARY KEY
                );

                CREATE TABLE IF NOT EXISTS hidden_services (
                    service_name TEXT PRIMARY KEY
                );

                -- Default-hide visibility: a service/country is shown to users
                -- only after the admin turns it ON (row present here).
                CREATE TABLE IF NOT EXISTS enabled_services (
                    service_name TEXT PRIMARY KEY
                );

                CREATE TABLE IF NOT EXISTS enabled_ranges (
                    range_code TEXT PRIMARY KEY
                );

                -- Per-service country ON/OFF: Facebook er country shudhu Facebook ei
                CREATE TABLE IF NOT EXISTS enabled_service_ranges (
                    service_name TEXT NOT NULL,
                    range_code TEXT NOT NULL,
                    PRIMARY KEY (service_name, range_code)
                );

                -- Admin nije add kora country/range (Add Range, Format 1+3).
                -- Supabase sync hoy, OFF/delete na korle restart eo thake.
                CREATE TABLE IF NOT EXISTS custom_ranges (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    service_name TEXT NOT NULL,
                    country TEXT NOT NULL,
                    range_code TEXT NOT NULL,
                    provider TEXT NOT NULL DEFAULT 'auto',
                    enabled INTEGER NOT NULL DEFAULT 1,
                    created_at INTEGER NOT NULL DEFAULT 0,
                    UNIQUE (service_name, country, range_code, provider)
                );

                CREATE TABLE IF NOT EXISTS user_logs (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER NOT NULL,
                    full_name TEXT,
                    username TEXT,
                    action TEXT NOT NULL,
                    created_at INTEGER NOT NULL
                );

                CREATE TABLE IF NOT EXISTS dynamic_ranges (
                    range_code TEXT PRIMARY KEY,
                    country TEXT NOT NULL,
                    services TEXT NOT NULL DEFAULT 'All Platforms',
                    health TEXT NOT NULL DEFAULT 'unknown',
                    is_active INTEGER NOT NULL DEFAULT 1,
                    updated_at INTEGER NOT NULL,
                    provider_rate REAL NOT NULL DEFAULT 0
                );

                CREATE TABLE IF NOT EXISTS custom_user_rates (
                    range_code TEXT PRIMARY KEY,
                    rate_bdt REAL NOT NULL
                );

                CREATE TABLE IF NOT EXISTS withdraw_requests (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER NOT NULL,
                    full_name TEXT,
                    username TEXT,
                    method TEXT NOT NULL,
                    amount_bdt REAL NOT NULL,
                    account TEXT NOT NULL,
                    status TEXT NOT NULL DEFAULT 'pending',
                    created_at INTEGER NOT NULL,
                    resolved_at INTEGER
                );

                CREATE INDEX IF NOT EXISTS idx_user_logs_id
                    ON user_logs (id DESC);

                CREATE TABLE IF NOT EXISTS messages (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    number TEXT NOT NULL,
                    range_name TEXT NOT NULL DEFAULT 'Unknown',
                    source TEXT,
                    message TEXT,
                    otp TEXT,
                    received_at TEXT,
                    rate_bdt REAL NOT NULL DEFAULT 0,
                    rate_usd REAL NOT NULL DEFAULT 0,
                    user_id INTEGER,
                    user_earned_bdt REAL NOT NULL DEFAULT 0,
                    provider TEXT NOT NULL DEFAULT '',
                    created_at INTEGER NOT NULL
                );

                CREATE INDEX IF NOT EXISTS idx_numbers_status_range
                    ON numbers (status, range_name);
                CREATE INDEX IF NOT EXISTS idx_numbers_assigned
                    ON numbers (assigned_to, status);
                CREATE INDEX IF NOT EXISTS idx_messages_number
                    ON messages (number, id DESC);
                CREATE INDEX IF NOT EXISTS idx_messages_source_range
                    ON messages (source, range_name, created_at DESC);

                CREATE TABLE IF NOT EXISTS radar_hits (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    source TEXT NOT NULL DEFAULT 'Unknown',
                    number TEXT NOT NULL DEFAULT '',
                    range_name TEXT NOT NULL DEFAULT 'Unknown',
                    provider TEXT NOT NULL DEFAULT 'mk',
                    created_at INTEGER NOT NULL
                );
                CREATE INDEX IF NOT EXISTS idx_radar_hits_created
                    ON radar_hits (created_at);

                CREATE TABLE IF NOT EXISTS console_live (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    source TEXT NOT NULL DEFAULT 'Unknown',
                    number TEXT NOT NULL DEFAULT '',
                    range_name TEXT NOT NULL DEFAULT 'Unknown',
                    provider TEXT NOT NULL DEFAULT '',
                    created_at INTEGER NOT NULL
                );
                CREATE INDEX IF NOT EXISTS idx_console_live_created
                    ON console_live (created_at);
                """
            )
            self._migrate_columns(conn)
            for _idx in (
                "CREATE INDEX IF NOT EXISTS idx_messages_user_created ON messages(user_id, created_at)",
                "CREATE INDEX IF NOT EXISTS idx_mk_requests_user ON mk_requests(user_id)",
                "CREATE INDEX IF NOT EXISTS idx_mk_requests_number ON mk_requests(number)",
                "CREATE INDEX IF NOT EXISTS idx_messages_number ON messages(number)",
            ):
                try:
                    conn.execute(_idx)
                except Exception:
                    pass
            self._init_number_history(conn)

    def _migrate_columns(self, conn: Any) -> None:
        """Auto-add any missing columns to existing tables without losing data."""
        migrations = {
            "users": {
                "is_banned": "INTEGER NOT NULL DEFAULT 0",
                "number_limit": "INTEGER NOT NULL DEFAULT 1",
                "balance_bdt": "REAL NOT NULL DEFAULT 0",
                "rate_multiplier": "REAL NOT NULL DEFAULT 1.0",
                "withdraw_pin_hash": "TEXT NOT NULL DEFAULT ''",
                "pin_attempts": "INTEGER NOT NULL DEFAULT 0",
                "pin_locked_until": "INTEGER NOT NULL DEFAULT 0",
            },
            "numbers": {
                "status": "TEXT NOT NULL DEFAULT 'available'",
                "has_received_sms": "INTEGER NOT NULL DEFAULT 0",
                "added_at": "INTEGER NOT NULL DEFAULT 0",
                # IVASSerial 2026-12-26: website (API) list position.
                "ivas_pos": "INTEGER",
            },
            "messages": {
                "range_name": "TEXT NOT NULL DEFAULT 'Unknown'",
                "provider": "TEXT NOT NULL DEFAULT ''",
                "rate_bdt": "REAL NOT NULL DEFAULT 0",
                "rate_usd": "REAL NOT NULL DEFAULT 0",
                "user_id": "INTEGER",
                "user_earned_bdt": "REAL NOT NULL DEFAULT 0",
                "row_uid": "TEXT",
            },
            "dynamic_ranges": {
                "provider_rate": "REAL NOT NULL DEFAULT 0",
            },
            "mk_requests": {
                "card_message_id": "INTEGER NOT NULL DEFAULT 0",
                "provider": "TEXT NOT NULL DEFAULT 'mk'",
            },
        }
        for table, cols in migrations.items():
            # Bot local SQLite e chole, Supabase shudhu sync — tai local check
            existing = {row[1] for row in conn.execute(f"PRAGMA table_info({table})").fetchall()}
            for col_name, col_def in cols.items():
                if col_name not in existing:
                    ddl_def = col_def
                    conn.execute(f"ALTER TABLE {table} ADD COLUMN {col_name} {ddl_def}")

        # Purono global ON country gula ekbar prottek ON service e copy
        try:
            _seeded = conn.execute("SELECT value FROM settings WHERE key='svc_ranges_seeded'").fetchone()
            if not _seeded:
                conn.execute(
                    "INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) "
                    "SELECT s.service_name, r.range_code FROM enabled_services s CROSS JOIN enabled_ranges r"
                )
                conn.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('svc_ranges_seeded','done')")
        except Exception:
            pass

        # Seed initial starting balance (৳24.20 / $0.2420) once if not yet set
        init_bdt = os.getenv("INITIAL_EARNED_BDT", "24.20").strip()
        init_usd = os.getenv("INITIAL_EARNED_USD", "0.2420").strip()
        conn.execute(
            "INSERT OR IGNORE INTO settings (key, value) VALUES ('total_earned_bdt', ?)",
            (init_bdt,),
        )
        conn.execute(
            "INSERT OR IGNORE INTO settings (key, value) VALUES ('total_earned_usd', ?)",
            (init_usd,),
        )

    # ---------------- NumberHistory (Prime 2026-12-27) ----------------
    _NH_TRACK = ("assigned", "watching", "used", "blocked")

    def _init_number_history(self, conn: Any) -> None:
        """Durable per-number event log. SQLite triggers on `numbers` write
        one row for every real state change (all providers, all paths),
        starting now. Stock churn (available<->removed) is not logged.
        A change identical to the number's last logged state is skipped, so
        restore/handover rewrites never create fake events."""
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS number_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                number TEXT NOT NULL,
                event TEXT NOT NULL,
                old_status TEXT NOT NULL DEFAULT '',
                user_id INTEGER,
                prev_user_id INTEGER,
                range_name TEXT NOT NULL DEFAULT '',
                provider TEXT NOT NULL DEFAULT '',
                via TEXT NOT NULL DEFAULT '',
                created_at INTEGER NOT NULL,
                row_uid TEXT
            );
            CREATE INDEX IF NOT EXISTS idx_number_events_number
                ON number_events (number, created_at);
            CREATE INDEX IF NOT EXISTS idx_number_events_created
                ON number_events (created_at);
            CREATE TABLE IF NOT EXISTS nh_ctx (
                k TEXT PRIMARY KEY,
                v TEXT NOT NULL DEFAULT ''
            );
            INSERT OR IGNORE INTO nh_ctx (k, v) VALUES ('off', '0');
            INSERT OR IGNORE INTO nh_ctx (k, v) VALUES ('via', '');
            """
        )
        prov = ("COALESCE((SELECT r.provider FROM mk_requests r WHERE r.number = NEW.number "
                "ORDER BY r.created_at DESC, r.request_id DESC LIMIT 1), "
                "CASE WHEN NEW.ivas_pos IS NOT NULL THEN 'ivas' ELSE '' END)")
        last_same = ("EXISTS (SELECT 1 FROM (SELECT e.event AS ev, e.user_id AS uid "
                     "FROM number_events e WHERE e.number = NEW.number "
                     "ORDER BY e.created_at DESC, e.id DESC LIMIT 1) l "
                     "WHERE l.ev = NEW.status AND l.uid IS {uid})")
        off = "COALESCE((SELECT v FROM nh_ctx WHERE k='off'), '0') <> '1'"
        ins_vals = ("(number, event, old_status, user_id, prev_user_id, range_name, provider, "
                    "via, created_at, row_uid) VALUES (NEW.number, NEW.status, {old}, {uid}, {prev}, "
                    "COALESCE(NEW.range_name, ''), " + prov + ", "
                    "COALESCE((SELECT v FROM nh_ctx WHERE k='via'), ''), "
                    "CAST(strftime('%s','now') AS INTEGER), lower(hex(randomblob(8))))")
        conn.execute("DROP TRIGGER IF EXISTS nh_numbers_ins")
        conn.execute("DROP TRIGGER IF EXISTS nh_numbers_upd")
        conn.execute(
            "CREATE TRIGGER nh_numbers_ins AFTER INSERT ON numbers "
            "WHEN NEW.status IN ('assigned','watching','used','blocked') AND " + off +
            " AND NOT " + last_same.format(uid="NEW.assigned_to") +
            " BEGIN INSERT INTO number_events " +
            ins_vals.format(old="''", uid="NEW.assigned_to", prev="NULL") + "; END")
        conn.execute(
            "CREATE TRIGGER nh_numbers_upd AFTER UPDATE OF status, assigned_to ON numbers "
            "WHEN (OLD.status IS NOT NEW.status OR OLD.assigned_to IS NOT NEW.assigned_to) "
            "AND NOT (COALESCE(OLD.status,'') IN ('available','removed','') "
            "AND NEW.status IN ('available','removed')) AND " + off +
            " AND NOT " + last_same.format(uid="COALESCE(NEW.assigned_to, OLD.assigned_to)") +
            " BEGIN INSERT INTO number_events " +
            ins_vals.format(old="COALESCE(OLD.status,'')",
                            uid="COALESCE(NEW.assigned_to, OLD.assigned_to)",
                            prev="OLD.assigned_to") + "; END")
        # Same user gets the same number again later (new provider request
        # for a number already in their hands): status/owner unchanged, only
        # assigned_at moves forward -> still a new "given" row.
        conn.execute("DROP TRIGGER IF EXISTS nh_numbers_regive")
        conn.execute(
            "CREATE TRIGGER nh_numbers_regive AFTER UPDATE OF assigned_at ON numbers "
            "WHEN OLD.status = 'assigned' AND NEW.status = 'assigned' "
            "AND OLD.assigned_to IS NEW.assigned_to AND NEW.assigned_to IS NOT NULL "
            "AND COALESCE(NEW.assigned_at, 0) > COALESCE(OLD.assigned_at, 0) AND " + off +
            " BEGIN INSERT INTO number_events " +
            ins_vals.format(old="'assigned'", uid="NEW.assigned_to", prev="OLD.assigned_to") + "; END")
        conn.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('nh_started_at', ?)",
                     (str(int(time.time())),))

    def _nh_set_off(self, off: bool) -> None:
        try:
            with self._connect() as conn:
                conn.execute("UPDATE nh_ctx SET v=? WHERE k='off'", ("1" if off else "0",))
        except Exception:
            pass

    @staticmethod
    @contextlib.contextmanager
    def _nh_via_scope(conn: Any):
        """Label (Get Number / Change / ...) for history rows written inside
        this transaction; always cleared again before commit."""
        via = NH_VIA.get()
        if via:
            conn.execute("UPDATE nh_ctx SET v=? WHERE k='via'", (via[:40],))
        try:
            yield
        finally:
            if via:
                conn.execute("UPDATE nh_ctx SET v='' WHERE k='via'")

    def nh_started_at(self) -> int:
        try:
            return int(self.get_setting("nh_started_at", "0") or 0)
        except (TypeError, ValueError):
            return 0

    def number_history_find(self, raw: str) -> dict[str, Any]:
        """Resolve admin input (any format) to stored number(s).
        Exact digits first; else unique suffix (local form without country
        code / leading 0). Returns {"number": str} or {"candidates": [...]}."""
        digits = re.sub(r"\D", "", str(raw or ""))
        if len(digits) < 6:
            return {"error": "short"}
        tables = ("numbers", "number_events", "mk_requests", "messages")
        with self._connect() as conn:
            for t in tables:
                if conn.execute(f"SELECT 1 FROM {t} WHERE number = ? LIMIT 1", (digits,)).fetchone():
                    return {"number": digits}
            tail = digits.lstrip("0")
            if len(tail) < 6:
                return {"error": "notfound", "digits": digits}
            found: list[str] = []
            for t in tables:
                for r in conn.execute(
                        f"SELECT DISTINCT number FROM {t} WHERE number LIKE ? LIMIT 10",
                        ("%" + tail,)).fetchall():
                    n = str(r["number"])
                    if n not in found:
                        found.append(n)
                if len(found) > 8:
                    break
        if len(found) == 1:
            return {"number": found[0]}
        if found:
            return {"candidates": found[:8]}
        return {"error": "notfound", "digits": digits}

    def number_history(self, number: str) -> dict[str, Any]:
        num = re.sub(r"\D", "", str(number or ""))
        with self._connect() as conn:
            cur = conn.execute(
                "SELECT number, range_name, status, assigned_to, assigned_at, "
                "has_received_sms, ivas_pos FROM numbers WHERE number = ?", (num,)).fetchone()
            events = [dict(r) for r in conn.execute(
                "SELECT * FROM number_events WHERE number = ? ORDER BY created_at, id",
                (num,)).fetchall()]
            reqs = [dict(r) for r in conn.execute(
                "SELECT request_id, user_id, country, range_code, service_name, status, "
                "provider, created_at FROM mk_requests WHERE number = ? ORDER BY created_at",
                (num,)).fetchall()]
            msgs = [dict(r) for r in conn.execute(
                "SELECT id, user_id, source, message, otp, provider, range_name, "
                "user_earned_bdt, created_at FROM messages WHERE number = ? "
                "ORDER BY created_at DESC, id DESC", (num,)).fetchall()]
            uids = {int(x["user_id"]) for x in events + reqs + msgs if x.get("user_id")}
            if cur is not None and cur["assigned_to"]:
                uids.add(int(cur["assigned_to"]))
            names: dict[int, str] = {}
            if uids:
                ph = ",".join("?" * len(uids))
                for r in conn.execute(
                        f"SELECT user_id, full_name, username FROM users WHERE user_id IN ({ph})",
                        tuple(uids)).fetchall():
                    names[int(r["user_id"])] = str(r["full_name"] or r["username"] or r["user_id"])
        provider = ""
        for src in (reversed(events), reversed(reqs), msgs):
            for x in src:
                if x.get("provider"):
                    provider = str(x["provider"])
                    break
            if provider:
                break
        if not provider and cur is not None and cur["ivas_pos"] is not None:
            provider = "ivas"
        # One row per time the number was given to someone.
        assigns: list[dict[str, Any]] = []
        for i, e in enumerate(events):
            if e["event"] != "assigned" or not e.get("user_id"):
                continue
            end_at, end_ev = None, ""
            for f in events[i + 1:]:
                if f["event"] in ("used", "available", "removed", "blocked") or (
                        f["event"] == "assigned" and f.get("user_id") != e.get("user_id")):
                    end_at, end_ev = int(f["created_at"]), str(f["event"])
                    break
            assigns.append({"user_id": int(e["user_id"]), "at": int(e["created_at"]),
                            "via": e.get("via") or "", "end_at": end_at, "end_event": end_ev,
                            "source": "log"})
        logged = {(a["user_id"], a["at"] // 60) for a in assigns}
        for r in reqs:  # provider requests (also older ones, if kept)
            if not r.get("user_id"):
                continue
            key = (int(r["user_id"]), int(r["created_at"] or 0) // 60)
            if key in logged or any(a["user_id"] == key[0] and abs(a["at"] - int(r["created_at"] or 0)) <= 120
                                    for a in assigns):
                continue
            assigns.append({"user_id": int(r["user_id"]), "at": int(r["created_at"] or 0),
                            "via": "", "end_at": None, "end_event": "", "source": "request",
                            "service": r.get("service_name") or ""})
        assigns.sort(key=lambda a: a["at"])
        for a in assigns:
            a["codes"] = sum(1 for m in msgs if m.get("user_id") and int(m["user_id"]) == a["user_id"])
        blocked = False
        try:
            blocked = self._is_ivas_blocked(num)
        except Exception:
            pass
        return {"number": num, "current": dict(cur) if cur is not None else None,
                "events": events, "requests": reqs, "messages": msgs, "assigns": assigns,
                "names": names, "provider": provider, "blocked": blocked,
                "range_name": (cur["range_name"] if cur is not None else
                               (reqs[-1]["country"] if reqs else (msgs[0]["range_name"] if msgs else ""))),
                "started_at": self.nh_started_at()}

    def upsert_user(self, user_id: int, full_name: str, username: str | None) -> bool:
        """Insert or update user; return True if this is a brand-new user."""
        now_m = time.monotonic()
        cached = self._user_seen_cache.get(user_id)
        if cached and (now_m - cached[0]) < 600.0 and cached[1] == full_name and cached[2] == username:
            return False

        now = int(time.time())
        with self._connect() as conn:
            existing = conn.execute("SELECT 1 FROM users WHERE user_id = ?", (user_id,)).fetchone()
            conn.execute(
                """
                INSERT INTO users (user_id, full_name, username, first_seen, last_seen)
                VALUES (?, ?, ?, ?, ?)
                ON CONFLICT(user_id) DO UPDATE SET
                    full_name = excluded.full_name,
                    username = excluded.username,
                    last_seen = excluded.last_seen
                """,
                (user_id, full_name, username, now, now),
            )
            self._user_seen_cache[user_id] = (now_m, full_name, username)
            return existing is None

    def list_users(self, limit: int = 25) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT user_id, full_name, username, first_seen, last_seen, is_banned, number_limit
                FROM users
                ORDER BY last_seen DESC
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return [dict(r) for r in rows]

    def list_all_users_basic(self) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT user_id, full_name, username, is_banned
                FROM users
                ORDER BY last_seen DESC
                """
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_number_limit(self, user_id: int) -> int:
        now_m = time.monotonic()
        cached = self._limit_cache.get(user_id)
        if cached is not None and (now_m - cached[0]) < 60.0:
            return cached[1]
        with self._connect() as conn:
            row = conn.execute("SELECT number_limit FROM users WHERE user_id = ?", (user_id,)).fetchone()
        val = 1 if (not row or row["number_limit"] is None) else max(1, min(15, int(row["number_limit"])))
        self._limit_cache[user_id] = (now_m, val)
        return val

    def set_user_number_limit(self, user_id: int, limit: int) -> bool:
        clamped = max(1, min(15, int(limit)))
        with self._connect() as conn:
            cur = conn.execute(
                "UPDATE users SET number_limit = ? WHERE user_id = ?",
                (clamped, user_id),
            )
            if cur.rowcount > 0:
                self._limit_cache[user_id] = (time.monotonic(), clamped)
            return cur.rowcount > 0

    def is_user_banned(self, user_id: int) -> bool:
        now_m = time.monotonic()
        cached = self._banned_cache.get(user_id)
        if cached is not None and (now_m - cached[0]) < 30.0:
            return cached[1]
        with self._connect() as conn:
            row = conn.execute("SELECT is_banned FROM users WHERE user_id = ?", (user_id,)).fetchone()
        val = bool(row and row["is_banned"])
        self._banned_cache[user_id] = (now_m, val)
        return val

    def set_user_banned(self, user_id: int, banned: bool) -> bool:
        with self._connect() as conn:
            cur = conn.execute(
                "UPDATE users SET is_banned = ? WHERE user_id = ?",
                (1 if banned else 0, user_id),
            )
            if cur.rowcount > 0:
                self._banned_cache[user_id] = (time.monotonic(), banned)
            return cur.rowcount > 0

    def get_setting(self, key: str, default: str = "") -> str:
        now_m = time.monotonic()
        cached = self._settings_cache.get(key)
        if cached is not None and (now_m - cached[0]) < 600.0:
            return cached[1]
        with self._connect() as conn:
            row = conn.execute("SELECT value FROM settings WHERE key = ?", (key,)).fetchone()
        val = str(row["value"]) if row else default
        self._settings_cache[key] = (now_m, val)
        return val

    def set_setting(self, key: str, value: str) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO settings (key, value) VALUES (?, ?)
                ON CONFLICT(key) DO UPDATE SET value = excluded.value
                """,
                (key, value),
            )
        self._settings_cache[key] = (time.monotonic(), value)

    def get_all_user_ids(self) -> list[int]:
        with self._connect() as conn:
            rows = conn.execute("SELECT user_id FROM users WHERE is_banned = 0").fetchall()
        return [int(r["user_id"]) for r in rows]

    def upsert_number(self, number: str, range_name: str = "Unknown") -> None:
        clean_num = number.strip().lstrip("+")
        if not clean_num:
            return
        now = int(time.time())
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO numbers (number, range_name, status, added_at)
                VALUES (?, ?, 'available', ?)
                ON CONFLICT(number) DO UPDATE SET
                    range_name = CASE
                        WHEN excluded.range_name != 'Unknown' THEN excluded.range_name
                        ELSE numbers.range_name
                    END,
                    status = CASE
                        WHEN numbers.status = 'removed' THEN 'available'
                        ELSE numbers.status
                    END,
                    added_at = CASE
                        WHEN numbers.status = 'removed' THEN excluded.added_at
                        ELSE numbers.added_at
                    END
                """,
                (clean_num, range_name or "Unknown", now),
            )

    def bulk_upsert_numbers(self, items: list[tuple[str, str]]) -> int:
        added = 0
        now = int(time.time())
        with self._connect() as conn:
            for number, range_name in items:
                clean_num = number.strip().lstrip("+")
                if not clean_num:
                    continue
                conn.execute(
                    """
                    INSERT INTO numbers (number, range_name, status, added_at)
                    VALUES (?, ?, 'available', ?)
                    ON CONFLICT(number) DO UPDATE SET
                        range_name = CASE
                            WHEN excluded.range_name != 'Unknown' THEN excluded.range_name
                            ELSE numbers.range_name
                        END,
                        status = CASE
                            WHEN numbers.status = 'removed' THEN 'available'
                            ELSE numbers.status
                        END,
                        added_at = CASE
                            WHEN numbers.status = 'removed' THEN excluded.added_at
                            ELSE numbers.added_at
                        END
                    """,
                    (clean_num, range_name or "Unknown", now),
                )
                added += 1
        return added

    def deactivate_number(self, number: str) -> None:
        clean_num = number.strip().lstrip("+")
        with self._connect() as conn:
            conn.execute(
                "UPDATE numbers SET status = 'removed', assigned_to = NULL, assigned_at = NULL WHERE number = ?",
                (clean_num,),
            )

    def list_available_ranges(self) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT range_name, COUNT(*) AS available_count
                FROM numbers
                WHERE status = 'available'
                GROUP BY range_name
                ORDER BY available_count DESC, range_name ASC
                """
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_number(self, user_id: int) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT number, range_name, assigned_at, has_received_sms
                FROM numbers
                WHERE assigned_to = ? AND status = 'assigned'
                ORDER BY assigned_at DESC
                LIMIT 1
                """,
                (user_id,),
            ).fetchone()
        return dict(row) if row else None

    def _release_current_for_user(self, conn: sqlite3.Connection, user_id: int,
                                  watch: bool = False) -> str | None:
        # Prime 2026-12-24: Change Number kore 1ta kore 5ta nile ager
        # number gulo checker e thakbe original timer porjonto. watch=True
        # (new assign/change): no-SMS number 'watching' hoy, owner+timer
        # thake, code ashle sei user inbox age tarpor OTP group, onno
        # user pabe na. Explicit Release (watch=False): sob chere dey.
        row = conn.execute(
            """
            SELECT number, has_received_sms
            FROM numbers
            WHERE assigned_to = ? AND status = 'assigned'
            LIMIT 1
            """,
            (user_id,),
        ).fetchone()
        if not row:
            return None
        # Release every number this user holds (not just the first row).
        rows = conn.execute(
            "SELECT number, has_received_sms FROM numbers "
            "WHERE assigned_to = ? AND status = 'assigned'", (user_id,)).fetchall()
        for r in rows:
            # SMS received -> permanently 'used', never repeats.
            if self._is_ivas_blocked(str(r["number"])):
                nxt = "blocked"
            elif r["has_received_sms"]:
                nxt = "used"
            elif self._is_ivas_returned(str(r["number"])):
                nxt = "removed"
            elif watch:
                # Keep owner + original assigned_at: checker keeps
                # watching until the original timer expires.
                conn.execute(
                    "UPDATE numbers SET status = 'watching' "
                    "WHERE number = ?", (r["number"],))
                continue
            else:
                nxt = "available"
            conn.execute(
                "UPDATE numbers SET status = ?, assigned_to = NULL, "
                "assigned_at = NULL WHERE number = ?", (nxt, r["number"]))
        if not watch:
            # Explicit release also drops changed-away watchers.
            wrows = conn.execute(
                "SELECT number, has_received_sms FROM numbers "
                "WHERE assigned_to = ? AND status = 'watching'",
                (user_id,)).fetchall()
            for r in wrows:
                nxt = ("blocked" if self._is_ivas_blocked(str(r["number"]))
                       else "used" if r["has_received_sms"]
                       else "removed" if self._is_ivas_returned(str(r["number"]))
                       else "available")
                conn.execute(
                    "UPDATE numbers SET status = ?, assigned_to = NULL, "
                    "assigned_at = NULL WHERE number = ?", (nxt, r["number"]))
        return str(row["number"])

    def release_user_number(self, user_id: int) -> str | None:
        with self._connect() as conn:
            return self._release_current_for_user(conn, user_id)

    def assign_number_to_user(
        self,
        user_id: int,
        range_name: str | None = None,
        service_name: str | None = None,
    ) -> dict[str, Any] | None:
        """Release user's previous number (marking it 'used' if it got SMS) and assign a fresh one."""
        now = int(time.time())
        with self._connect() as conn, self._nh_via_scope(conn):
            self._release_current_for_user(conn, user_id, watch=True)

            row = None
            if range_name:
                row = conn.execute(
                    """
                    SELECT n.number, n.range_name
                    FROM numbers n
                    WHERE n.status = 'available' AND COALESCE(n.has_received_sms,0) = 0
                      AND LOWER(n.range_name) = LOWER(?)
                      AND NOT EXISTS (
                          SELECT 1 FROM user_number_history h
                          WHERE h.user_id = ? AND h.number = n.number
                      )
                    ORDER BY COALESCE(n.ivas_pos, 2000000000), n.added_at, n.number
                    LIMIT 1
                    """,
                    (range_name, user_id),
                ).fetchone()
            elif service_name and service_name != "Any Service":
                # Prefer ranges that have the most Live Traffic in the last 30 min for this service
                cutoff_30m = now - 1800
                row = conn.execute(
                    """
                    SELECT n.number, n.range_name
                    FROM numbers n
                    LEFT JOIN (
                        SELECT range_name, COUNT(*) AS hits
                        FROM (SELECT source, range_name, created_at FROM messages UNION ALL SELECT source, range_name, created_at FROM console_live) t0
                        WHERE LOWER(source) LIKE ? AND created_at >= ?
                        GROUP BY range_name
                    ) t ON t.range_name = n.range_name
                    WHERE n.status = 'available' AND COALESCE(n.has_received_sms,0) = 0
                      AND NOT EXISTS (
                          SELECT 1 FROM user_number_history h
                          WHERE h.user_id = ? AND h.number = n.number
                      )
                    ORDER BY COALESCE(t.hits, 0) DESC, COALESCE(n.ivas_pos, 2000000000), n.added_at, n.number
                    LIMIT 1
                    """,
                    (f"%{service_name.lower()}%", cutoff_30m, user_id),
                ).fetchone()

            if row is None and not range_name:
                row = conn.execute(
                    """
                    SELECT n.number, n.range_name
                    FROM numbers n
                    WHERE n.status = 'available' AND COALESCE(n.has_received_sms,0) = 0
                      AND NOT EXISTS (
                          SELECT 1 FROM user_number_history h
                          WHERE h.user_id = ? AND h.number = n.number
                      )
                    ORDER BY COALESCE(n.ivas_pos, 2000000000), n.added_at, n.number
                    LIMIT 1
                    """,
                    (user_id,),
                ).fetchone()

            if not row:
                return None
            # Atomic claim: only succeeds while still 'available', so the
            # same stocked number can never go to two users at once.
            cur = conn.execute(
                """
                UPDATE numbers
                SET status = 'assigned', assigned_to = ?, assigned_at = ?,
                    has_received_sms = 0
                WHERE number = ? AND status = 'available'
                """,
                (user_id, now, row["number"]),
            )
            if cur.rowcount != 1:
                return None
            conn.execute(
                "INSERT OR IGNORE INTO user_number_history (user_id, number) VALUES (?, ?)",
                (user_id, row["number"]),
            )
            return {"number": row["number"], "range_name": row["range_name"], "assigned_at": now}

    # -- PasteSerial (Prime 2026-12-28, optional per IVAS range) -------
    # settings["ivas_paste_serial"] = {range_name: [digits, ...]} (synced
    # setting -> Supabase diff sync). Within that range the pasted
    # numbers go first in pasted order, then the rest in the normal
    # API order. Range selection is unchanged: only the order inside
    # a range's own slots is rearranged.
    _SERIAL_KEY = "ivas_paste_serial"

    def ivas_paste_serials(self) -> dict:
        try:
            data = json.loads(self.get_setting(self._SERIAL_KEY, "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        if not isinstance(data, dict):
            return {}
        return {str(k): [str(x) for x in v] for k, v in data.items()
                if isinstance(v, list) and v}

    def set_ivas_paste_serial(self, range_name, numbers) -> None:
        data = self.ivas_paste_serials()
        key = str(range_name or "")
        if numbers:
            data[key] = [self._digits(n) for n in numbers if self._digits(n)]
        else:
            data.pop(key, None)
        self.set_setting(self._SERIAL_KEY, json.dumps(data, sort_keys=True))

    def ivas_serial_check(self, range_name, numbers):
        """Validate pasted numbers against this range's stock.
        Returns (keep_in_order, skipped_list[(number, reason)])."""
        keep, skipped, seen = [], [], set()
        with self._connect() as conn:
            for raw in numbers:
                d = self._digits(raw)
                if len(d) < 7 or d in seen:
                    if d in seen:
                        skipped.append((d, "duplicate"))
                    continue
                seen.add(d)
                r = conn.execute(
                    "SELECT range_name, status, COALESCE(has_received_sms,0) AS h "
                    "FROM numbers WHERE number = ?", (d,)).fetchone()
                if r is None:
                    skipped.append((d, "not in your IVAS account"))
                elif str(r["range_name"] or "").lower() != str(range_name).lower():
                    skipped.append((d, "other range"))
                elif str(r["status"]) != "available" or int(r["h"] or 0):
                    skipped.append((d, {"assigned": "already taken", "watching": "already taken",
                                        "used": "used", "blocked": "blocked"}.get(
                                            str(r["status"]), "not in stock")))
                else:
                    keep.append(d)
        return keep, skipped

    def ivas_serial_prune(self) -> dict:
        """Drop serial numbers that left the range's IVAS stock (returned,
        used, blocked, moved). Taken (assigned) numbers stay so a no-code
        expiry returns them to their own pasted position."""
        data = self.ivas_paste_serials()
        if not data:
            return {}
        changed = {}
        with self._connect() as conn:
            for rng, nums in list(data.items()):
                ok = set()
                for i in range(0, len(nums), 400):
                    chunk = nums[i:i + 400]
                    ph = ",".join("?" for _ in chunk)
                    for r in conn.execute(
                            f"SELECT number FROM numbers WHERE number IN ({ph}) "
                            "AND LOWER(range_name) = LOWER(?) AND status IN "
                            "('available','assigned','watching') "
                            "AND COALESCE(has_received_sms,0) = 0",
                            list(chunk) + [rng]).fetchall():
                        ok.add(str(r["number"]))
                keep = [n for n in nums if n in ok]
                if keep != nums:
                    changed[rng] = len(nums) - len(keep)
                    if keep:
                        data[rng] = keep
                    else:
                        data.pop(rng, None)
        if changed:
            self.set_setting(self._SERIAL_KEY, json.dumps(data, sort_keys=True))
        return changed

    def _serial_reorder(self, rows, serials):
        if not serials or not rows:
            return list(rows)
        idx = {k.lower(): {n: i for i, n in enumerate(v)} for k, v in serials.items()}
        slots: dict = {}
        for i, r in enumerate(rows):
            k = str(r["range_name"] or "").lower()
            if k in idx:
                slots.setdefault(k, []).append(i)
        out = list(rows)
        for k, pos in slots.items():
            im = idx[k]
            items = [rows[i] for i in pos]
            order = sorted(range(len(items)), key=lambda j: (
                (0, im[str(items[j]["number"])]) if str(items[j]["number"]) in im
                else (1, j)))
            for p, j in zip(pos, order):
                out[p] = items[j]
        return out

    def assign_numbers_to_user(self, user_id, range_names, count):
        """Claim up to `count` DISTINCT stocked numbers for one user.

        Prime 2026-12-24: Get Number 5 on IVAS gave only 1. Root causes:
        the IVAS branch ignored requested_count, and the single-claim
        helper releases ALL of the user's numbers on every call, so a
        naive loop would release each previous claim. Here the previous
        batch is released ONCE, then up to count distinct available
        numbers are claimed atomically across the given pool ranges
        (merged country), skipping numbers this user already had."""
        want = max(1, min(15, int(count or 1)))
        names = [str(n) for n in (range_names or []) if str(n).strip()]
        if not names:
            return []
        now = int(time.time())
        out = []
        _serials = {k: v for k, v in self.ivas_paste_serials().items()
                    if k.lower() in {n.lower() for n in names}}
        # IVASSerial: claims are serialized so two users tapping at the
        # same moment take serial 1 and 2, never both miss.
        _lk = getattr(type(self), "_ivas_claim_lock", None)
        if _lk is None:
            _lk = type(self)._ivas_claim_lock = threading.Lock()
        with _lk, self._connect() as conn, self._nh_via_scope(conn):
            self._release_current_for_user(conn, user_id, watch=True)
            placeholders = ",".join("?" for _ in names)
            rows = conn.execute(
                f"""
                SELECT n.number, n.range_name FROM numbers n
                WHERE n.status = 'available'
                  AND COALESCE(n.has_received_sms,0) = 0
                  AND LOWER(n.range_name) IN ({placeholders})
                  AND NOT EXISTS (SELECT 1 FROM user_number_history h
                                  WHERE h.user_id = ? AND h.number = n.number)
                ORDER BY COALESCE(n.ivas_pos, 2000000000), n.added_at,
                         n.number
                LIMIT ?
                """,
                [n.lower() for n in names] + [user_id, (want + 60) if not _serials else 1000000],
            ).fetchall()
            if _serials:
                rows = self._serial_reorder(rows, _serials)
            for row in rows:
                if len(out) >= want:
                    break
                cur = conn.execute(
                    """
                    UPDATE numbers SET status = 'assigned', assigned_to = ?,
                        assigned_at = ?, has_received_sms = 0
                    WHERE number = ? AND status = 'available'
                    """, (user_id, now, row["number"]))
                if cur.rowcount != 1:
                    continue
                conn.execute(
                    "INSERT OR IGNORE INTO user_number_history "
                    "(user_id, number) VALUES (?, ?)",
                    (user_id, row["number"]))
                out.append({"number": row["number"],
                            "range_name": row["range_name"],
                            "assigned_at": now})
        return out

    def list_assigned_numbers(self, limit=60):
        """Currently assigned (code-waiting) stocked numbers + owners."""
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT number, assigned_to, range_name, assigned_at FROM numbers "
                "WHERE status IN ('assigned', 'watching') "
                "AND assigned_to IS NOT NULL "
                "ORDER BY assigned_at DESC LIMIT ?", (int(limit),)).fetchall()
        return [dict(r) for r in rows]

    def count_user_codes_on_number(self, number, user_id):
        clean = self._digits(number)
        with self._connect() as conn:
            row = conn.execute(
                "SELECT COUNT(*) AS c FROM messages "
                "WHERE number = ? AND user_id = ?",
                (clean, user_id)).fetchone()
        return int(row["c"]) if row else 0

    def get_number_owner(self, number: str) -> int | None:
        clean_num = "".join(ch for ch in str(number or "") if ch.isdigit())
        if not clean_num:
            return None
        with self._connect() as conn:
            row = conn.execute(
                "SELECT assigned_to FROM numbers WHERE number = ? "
                "AND status IN ('assigned', 'watching')",
                (clean_num,),
            ).fetchone()
            if row and row["assigned_to"] is not None:
                return int(row["assigned_to"])
            # Provider may report local form (no country code) or the pool
            # may hold it that way: suffix match only when unambiguous.
            rows = conn.execute(
                "SELECT number, assigned_to FROM numbers "
                "WHERE status IN ('assigned', 'watching') "
                "AND assigned_to IS NOT NULL").fetchall()
        cand = [r for r in rows
                if len(clean_num) >= 7 and len(str(r["number"])) >= 7
                and (clean_num.endswith(str(r["number"]))
                     or str(r["number"]).endswith(clean_num))]
        owners = {int(r["assigned_to"]) for r in cand}
        return owners.pop() if len(owners) == 1 else None

    # ---- IVAS used/blocked numbers (Prime 2026-12-24) ----
    @staticmethod
    def _digits(value):
        d = "".join(ch for ch in str(value or "") if ch.isdigit())
        return d[2:] if d.startswith("00") and len(d) > 9 else d

    @staticmethod
    def _num_match(a, b):
        return bool(a and b and len(a) >= 7 and len(b) >= 7
                    and (a == b or a.endswith(b) or b.endswith(a)))

    def ivas_blocked_numbers(self):
        try:
            data = json.loads(self.get_setting("ivas_blocked_numbers", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        if not isinstance(data, list):
            return []
        out = []
        for x in data:
            d = self._digits(x)
            if len(d) >= 7 and d not in out:
                out.append(d)
        return out

    def _save_ivas_blocked(self, nums):
        self.set_setting("ivas_blocked_numbers", json.dumps(sorted(set(nums))))

    def ivas_returned_numbers(self):
        """Assigned numbers a successful IVAS sync no longer lists
        (returned on the panel). They stay 'assigned' so a code can
        still reach the waiting user, but on release/expiry they go
        'removed', never back to the pool."""
        try:
            data = json.loads(self.get_setting("ivas_returned_numbers", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        if not isinstance(data, list):
            return []
        out = []
        for x in data:
            d = self._digits(x)
            if len(d) >= 7 and d not in out:
                out.append(d)
        return out

    def _is_ivas_returned(self, number, returned=None):
        d = self._digits(number)
        return any(self._num_match(d, b) for b in
                   (returned if returned is not None
                    else self.ivas_returned_numbers()))

    def _is_ivas_blocked(self, number, blocked=None):
        d = self._digits(number)
        return any(self._num_match(d, b) for b in
                   (blocked if blocked is not None else self.ivas_blocked_numbers()))

    def block_ivas_numbers(self, raw_numbers):
        """Returns (newly_blocked_entries, total_blocked, pool_rows_hit)."""
        blocked = self.ivas_blocked_numbers()
        added = 0
        pool_hit = 0
        with self._connect() as conn:
            pool = [str(r["number"]) for r in conn.execute(
                "SELECT number FROM numbers").fetchall()]
            for raw in raw_numbers:
                d = self._digits(raw)
                if len(d) < 7:
                    continue
                resolved = [p for p in pool if self._num_match(d, p)]
                for cand in [d] + resolved:
                    if cand not in blocked:
                        blocked.append(cand)
                        added += 1
                for p in resolved:
                    cur = conn.execute(
                        "UPDATE numbers SET status = 'blocked' "
                        "WHERE number = ? AND status NOT IN ('assigned', 'watching')", (p,))
                    pool_hit += cur.rowcount
        self._save_ivas_blocked(blocked)
        return added, len(blocked), pool_hit

    def unblock_ivas_numbers(self, raw_numbers):
        blocked = self.ivas_blocked_numbers()
        targets = [t for t in (self._digits(r) for r in raw_numbers) if len(t) >= 7]
        keep = [b for b in blocked if not any(self._num_match(b, t) for t in targets)]
        removed = len(blocked) - len(keep)
        if removed:
            with self._connect() as conn:
                rows = conn.execute(
                    "SELECT number FROM numbers WHERE status = 'blocked'").fetchall()
                returned = self.ivas_returned_numbers()
                for r in rows:
                    n = str(r["number"])
                    if not any(self._num_match(n, b) for b in keep):
                        conn.execute(
                            "UPDATE numbers SET status = ? WHERE number = ?",
                            ("removed" if self._is_ivas_returned(n, returned)
                             else "available", n))
            self._save_ivas_blocked(keep)
        return removed, len(keep)

    def clear_ivas_blocked(self):
        blocked = self.ivas_blocked_numbers()
        if blocked:
            returned = self.ivas_returned_numbers()
            with self._connect() as conn:
                for r in conn.execute(
                        "SELECT number FROM numbers WHERE status = 'blocked'").fetchall():
                    n = str(r["number"])
                    conn.execute(
                        "UPDATE numbers SET status = ? WHERE number = ?",
                        ("removed" if self._is_ivas_returned(n, returned)
                         else "available", n))
            self._save_ivas_blocked([])
        return len(blocked)

    def clear_ivas_available_cache(self):
        """Drop stale available pool cache only (Prime 2026-12-24).

        Assigned/used/blocked rows, history, messages and settings are
        preserved; the next full IVAS sync rebuilds available stock
        from the panel exactly as it is now."""
        with self._connect() as conn:
            cur = conn.execute(
                "UPDATE numbers SET status = 'removed', assigned_to = NULL, "
                "assigned_at = NULL WHERE status = 'available'")
            return cur.rowcount

    def sync_ivas_stock(self, items, authoritative=True):
        """items = (number, range_name[, already_used]). already_used =
        panel shows SMS history (Prime used it on website): enters/stays
        'used', never assigned. Manual blocked stays 'blocked'. Fresh
        stock enters 'available'; stale available -> 'removed'; assigned
        untouched. Authoritative (Prime 2026-12-24): items is the FULL
        successful panel fetch, so empty items clears every available
        number (all returned). Assigned numbers missing from items are
        registered returned: code-waiting preserved, but release/expiry
        sends them 'removed', never back to pool. Blocked/used history
        rows are preserved. Returns (stock_total, new_count, stale)."""
        now = int(time.time())
        seen = {}
        # IVASSerial (Prime 2026-12-26): items arrive in the IVAS API
        # list order (page 1 first). That order is the serial users get
        # numbers in: position 1 first, then 2, 3... A number keeps the
        # position it has in the latest fetch, so the bot always follows
        # the current website list. First occurrence wins on duplicates.
        pos_of = {}
        for item in items:
            _c = self._digits(item[0])
            if len(_c) >= 7 and _c not in pos_of:
                pos_of[_c] = len(pos_of) + 1
        for item in items:
            number = item[0]
            range_name = item[1] if len(item) > 1 else "Unknown"
            used_flag = bool(item[2]) if len(item) > 2 else False
            clean = self._digits(number)
            if len(clean) >= 7:
                prev = seen.get(clean)
                seen[clean] = (str(range_name or "Unknown").strip() or "Unknown",
                               used_flag or bool(prev and prev[1]))
        blocked = self.ivas_blocked_numbers()
        new_count = 0
        with self._connect() as conn:
            existing = {str(r["number"]): str(r["status"]) for r in conn.execute(
                "SELECT number, status FROM numbers").fetchall()}
            try:
                sms_nums = {self._digits(r["number"]) for r in conn.execute(
                    "SELECT DISTINCT number FROM messages").fetchall()}
            except Exception:
                sms_nums = set()
            sms_nums.discard("")
            for clean, (rng, used_flag) in seen.items():
                if clean not in existing:
                    new_count += 1
                # SMS-history match: exact, or suffix only when the
                # shorter side is >=9 digits — a 7-8 digit local
                # suffix of another country's number must not mark
                # fresh stock 'used' (Prime 2026-12-24: 6ta niye
                # bot e 4ta). Blocked-list matching stays lenient.
                has_hist = used_flag or any(
                    clean == s or (min(len(clean), len(s)) >= 9
                                   and (clean.endswith(s)
                                        or s.endswith(clean)))
                    for s in sms_nums)
                if self._is_ivas_blocked(clean, blocked):
                    target = "blocked"
                elif has_hist:
                    target = "used"
                else:
                    target = "available"
                conn.execute(
                    """
                    INSERT INTO numbers (number, range_name, status, added_at,
                                         has_received_sms)
                    VALUES (?, ?, ?, ?, ?)
                    ON CONFLICT(number) DO UPDATE SET
                        range_name = CASE
                            WHEN excluded.range_name != 'Unknown'
                            THEN excluded.range_name ELSE numbers.range_name END,
                        status = CASE
                            WHEN numbers.status IN ('assigned', 'watching') THEN numbers.status
                            WHEN excluded.status IN ('blocked', 'used')
                                THEN excluded.status
                            WHEN numbers.status IN ('blocked', 'used')
                                THEN numbers.status
                            ELSE 'available' END,
                        has_received_sms = CASE
                            WHEN excluded.has_received_sms = 1 THEN 1
                            ELSE numbers.has_received_sms END,
                        added_at = CASE
                            WHEN numbers.status IN ('removed', 'available')
                            THEN excluded.added_at ELSE numbers.added_at END
                    """, (clean, rng, target, now, 1 if has_hist else 0))
                conn.execute(
                    "UPDATE numbers SET ivas_pos = ? WHERE number = ?",
                    (pos_of.get(clean), clean))
            # Partial fetch (authoritative=False): fetched new stock
            # enters, but nothing is removed — removal needs the
            # complete panel list (Prime 2026-12-25).
            stale = [n for n, st in existing.items()
                     if authoritative and st == "available" and n not in seen]
            for n in stale:
                conn.execute(
                    "UPDATE numbers SET status = 'removed' WHERE number = ?", (n,))
            conn.execute(
                "UPDATE numbers SET status = 'used' "
                "WHERE status = 'available' AND has_received_sms = 1")
            # Returned registry: assigned-but-not-on-panel now; a number
            # back on the panel (seen again) leaves the registry.
            returned = [n for n, st in existing.items()
                        if st in ("assigned", "watching") and n not in seen]
        if authoritative:
            self.set_setting("ivas_returned_numbers",
                             json.dumps(sorted(set(returned))))
        return len(seen), new_count, len(stale)

    def pool_ranges_for_prefix(self, digits: str) -> list[str]:
        """Range names holding an available stocked number with this prefix."""
        d = "".join(ch for ch in str(digits or "") if ch.isdigit())
        if len(d) < 3:
            return []
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT range_name, COUNT(*) AS c FROM numbers "
                "WHERE status = 'available' AND number LIKE ? "
                "GROUP BY range_name ORDER BY c DESC", (d + "%",)).fetchall()
        return [str(r["range_name"]) for r in rows]

    def mark_delivery_seen(self, delivery_id: str) -> bool:
        """Return True if delivery_id is new, False if already seen."""
        if not delivery_id:
            return True
        now = int(time.time())
        with self._connect() as conn:
            cur = conn.execute(
                "INSERT OR IGNORE INTO deliveries (delivery_id, received_at) VALUES (?, ?)",
                (delivery_id, now),
            )
            return cur.rowcount > 0

    def save_message(
        self,
        number: str,
        source: str,
        message: str,
        otp: str | None,
        received_at: str,
        range_name: str = "Unknown",
        rate_bdt: float = 0.0,
        rate_usd: float = 0.0,
        user_id: int | None = None,
        user_earned_bdt: float = 0.0,
        provider: str = "",
    ) -> int:
        """Save an incoming SMS and return this user's code count on the number.

        The count is 1 for the first code the user receives on this number,
        2 for the second, and so on. It only counts codes since the number
        was assigned to this user, so if the same number is assigned again
        later the counter starts again from 1.
        """
        clean_num = number.strip().lstrip("+")
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO messages (number, range_name, source, message, otp, received_at, rate_bdt, rate_usd, user_id, user_earned_bdt, provider, created_at, row_uid)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (clean_num, range_name or "Unknown", source or "Unknown", message, otp, received_at, rate_bdt, rate_usd, user_id, user_earned_bdt, provider or "", int(time.time()), uuid.uuid4().hex),
            )
            conn.execute(
                "UPDATE numbers SET has_received_sms = 1 WHERE number = ?",
                (clean_num,),
            )
            if user_id is not None and user_earned_bdt > 0:
                conn.execute(
                    "UPDATE users SET balance_bdt = ROUND(balance_bdt + ?, 4) WHERE user_id = ?",
                    (user_earned_bdt, user_id),
                )
            # Persist cumulative MK earnings in settings so restart/crash/cleanup never alters them
            if rate_bdt > 0 or rate_usd > 0:
                row_b = conn.execute("SELECT value FROM settings WHERE key = 'total_earned_bdt'").fetchone()
                row_u = conn.execute("SELECT value FROM settings WHERE key = 'total_earned_usd'").fetchone()
                cur_b = float(row_b["value"]) if row_b else 0.0
                cur_u = float(row_u["value"]) if row_u else 0.0
                conn.execute(
                    "INSERT INTO settings (key, value) VALUES ('total_earned_bdt', ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                    (f"{cur_b + rate_bdt:.6f}",),
                )
                conn.execute(
                    "INSERT INTO settings (key, value) VALUES ('total_earned_usd', ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                    (f"{cur_u + rate_usd:.6f}",),
                )
            # Code count for this user on this number, since it was assigned
            # to them (falls back to all of the user's codes on the number
            # when there is no current assignment row).
            if user_id is None:
                return 0
            assigned_at = 0
            row_a = conn.execute(
                "SELECT assigned_at FROM numbers WHERE number = ? AND assigned_to = ?",
                (clean_num, user_id),
            ).fetchone()
            if row_a and row_a["assigned_at"]:
                assigned_at = int(row_a["assigned_at"])
            row_c = conn.execute(
                """
                SELECT COUNT(*) AS c FROM messages
                WHERE number = ? AND user_id = ? AND created_at >= ?
                """,
                (clean_num, user_id, assigned_at),
            ).fetchone()
            return int(row_c["c"]) if row_c else 1

    def save_synced_message(
        self,
        external_id: str,
        number: str,
        source: str,
        message: str,
        otp: str | None,
        received_at: str,
        range_name: str = "Unknown",
    ) -> bool:
        """Save a message pulled from IVAS GET /messages, deduplicating by external_id."""
        clean_num = number.strip().lstrip("+")
        dedup_key = f"api:{external_id}" if external_id else (
            "api:" + hashlib.sha256(f"{clean_num}|{source}|{received_at}|{message}".encode("utf-8")).hexdigest()
        )

        created_ts = int(time.time())
        if received_at:
            try:
                dt = datetime.datetime.fromisoformat(received_at.replace("Z", "+00:00"))
                created_ts = int(dt.timestamp())
            except ValueError:
                pass

        with self._connect() as conn:
            cur = conn.execute(
                "INSERT OR IGNORE INTO deliveries (delivery_id, received_at) VALUES (?, ?)",
                (dedup_key, created_ts),
            )
            if cur.rowcount == 0:
                return False

            conn.execute(
                """
                INSERT INTO messages (number, range_name, source, message, otp, received_at, created_at, row_uid)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (clean_num, range_name or "Unknown", source or "Unknown", message, otp, received_at, created_ts, uuid.uuid4().hex),
            )
            return True

    def get_messages_for_number(self, number: str, limit: int = 5) -> list[dict[str, Any]]:
        clean_num = number.strip().lstrip("+")
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT source, message, otp, received_at
                FROM messages
                WHERE number = ?
                ORDER BY id DESC
                LIMIT ?
                """,
                (clean_num, limit),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_live_traffic(self, minutes: int = 30, service_filter: str | None = None) -> dict[str, Any]:
        """Return all services and top countries/ranges per service from recent SMS."""
        cutoff = int(time.time()) - (minutes * 60)
        with self._connect() as conn:
            if service_filter:
                rows = conn.execute(
                    """
                    SELECT m.source, m.range_name, COUNT(*) AS sms_count,
                           COALESCE(a.avail, 0) AS available_numbers
                    FROM (SELECT source, range_name, created_at FROM messages UNION ALL SELECT source, range_name, created_at FROM console_live) m
                    LEFT JOIN (
                        SELECT range_name, COUNT(*) AS avail
                        FROM numbers
                        WHERE status = 'available'
                        GROUP BY range_name
                    ) a ON a.range_name = m.range_name
                    WHERE m.created_at >= ? AND LOWER(m.source) LIKE ?
                    GROUP BY m.source, m.range_name
                    ORDER BY sms_count DESC
                    LIMIT 20
                    """,
                    (cutoff, f"%{service_filter.lower()}%"),
                ).fetchall()
                return {"rows": [dict(r) for r in rows]}

            top_services = conn.execute(
                """
                SELECT source, COUNT(*) AS sms_count
                FROM (SELECT source, range_name, created_at FROM messages UNION ALL SELECT source, range_name, created_at FROM console_live) t0
                WHERE created_at >= ?
                GROUP BY source
                ORDER BY sms_count DESC
                LIMIT 50
                """,
                (cutoff,),
            ).fetchall()

            by_service: list[dict[str, Any]] = []
            for svc in top_services:
                src = svc["source"]
                top_ranges = conn.execute(
                    """
                    SELECT m.range_name, COUNT(*) AS sms_count,
                           COALESCE(a.avail, 0) AS available_numbers
                    FROM (SELECT source, range_name, created_at FROM messages UNION ALL SELECT source, range_name, created_at FROM console_live) m
                    LEFT JOIN (
                        SELECT range_name, COUNT(*) AS avail
                        FROM numbers
                        WHERE status = 'available'
                        GROUP BY range_name
                    ) a ON a.range_name = m.range_name
                    WHERE m.created_at >= ? AND m.source = ?
                    GROUP BY m.range_name
                    ORDER BY sms_count DESC
                    LIMIT 3
                    """,
                    (cutoff, src),
                ).fetchall()
                by_service.append(
                    {
                        "source": src,
                        "sms_count": int(svc["sms_count"]),
                        "top_ranges": [dict(r) for r in top_ranges],
                    }
                )
            return {"services": by_service}

    def add_radar_hit(self, source: str, number: str, range_name: str, provider: str = "mk") -> None:
        """Record one live panel feed OTP (e.g. MK /radar item forwarded to the OTP group) for Live Radar.
        These are NOT user deliveries, so they never touch messages / earnings. Rows older than 6h are pruned."""
        now = int(time.time())
        with self._connect() as conn:
            conn.execute(
                "INSERT INTO radar_hits (source, number, range_name, provider, created_at) VALUES (?, ?, ?, ?, ?)",
                (source or "Unknown", str(number or "").strip().lstrip("+"), range_name or "Unknown", provider or "mk", now),
            )
            conn.execute("DELETE FROM radar_hits WHERE created_at < ?", (now - 6 * 3600,))

    def get_recent_traffic_rows(self, minutes: int = 60, limit: int = 3000) -> list[dict[str, Any]]:
        """Return aggregated (source, number, range_name, provider, cnt) rows for Network Traffic Radar.
        Combines OTPs delivered to bot users (messages) with live panel feed hits (radar_hits)."""
        cutoff = int(time.time()) - (minutes * 60) if minutes > 0 else 0
        union_sql = """
                SELECT source, number, range_name, provider, COUNT(*) AS cnt
                FROM (
                    SELECT source, number, range_name, provider, created_at FROM messages
                    UNION ALL
                    SELECT source, number, range_name, provider, created_at FROM radar_hits
                    UNION ALL
                    SELECT source, number, range_name, provider, created_at FROM console_live
                ) t
                WHERE created_at >= ?
                GROUP BY source, number, range_name, provider
                ORDER BY cnt DESC
                LIMIT ?
                """
        with self._connect() as conn:
            rows = conn.execute(union_sql, (cutoff, limit)).fetchall()
            if not rows and minutes > 0:
                rows = conn.execute(union_sql, (0, limit)).fetchall()
        return [dict(r) for r in rows]

    def reset_used_numbers(self) -> int:
        """Admin utility: reset 'used' numbers back to 'available' and clear history."""
        with self._connect() as conn:
            blocked = self.ivas_blocked_numbers()
            _rows = conn.execute(
                "SELECT number FROM numbers WHERE status = 'used'").fetchall()
            _cnt = 0
            for _r in _rows:
                if self._is_ivas_blocked(str(_r["number"]), blocked):
                    conn.execute(
                        "UPDATE numbers SET status = 'blocked' WHERE number = ?",
                        (_r["number"],))
                elif self._is_ivas_returned(str(_r["number"])):
                    conn.execute(
                        "UPDATE numbers SET status = 'removed' WHERE number = ?",
                        (_r["number"],))
                else:
                    conn.execute(
                        "UPDATE numbers SET status = 'available', "
                        "has_received_sms = 0 WHERE number = ?", (_r["number"],))
                    _cnt += 1
            class _C:
                rowcount = _cnt
            cur = _C()
            conn.execute("DELETE FROM user_number_history")
            return cur.rowcount

    def clear_available_numbers(self) -> int:
        with self._connect() as conn:
            cur = conn.execute("DELETE FROM numbers WHERE status = 'available'")
            return cur.rowcount

    def list_all_ranges_stock(self) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT range_name,
                       SUM(CASE WHEN status = 'available' THEN 1 ELSE 0 END) AS avail,
                       SUM(CASE WHEN status IN ('assigned', 'watching') THEN 1 ELSE 0 END) AS assigned,
                       SUM(CASE WHEN status = 'used' THEN 1 ELSE 0 END) AS used
                FROM numbers
                WHERE status != 'removed'
                GROUP BY range_name
                ORDER BY avail DESC, range_name ASC
                """
            ).fetchall()
        return [dict(r) for r in rows]

    def ivas_stock_rows(self):
        """All IVAS pool rows (admin stock list), in serial (hand-out)
        order so the admin list reads like the order users get them."""
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT number, range_name, status FROM numbers "
                "WHERE status != 'removed' "
                "ORDER BY COALESCE(ivas_pos, 2000000000), added_at, number"
            ).fetchall()
        return [dict(r) for r in rows]

    def ivas_next_serial(self, range_names=None, limit=10):
        """SerialFix 2026-12-27: the next numbers the bot will hand out,
        same ORDER BY and filters as assign_numbers_to_user (minus the
        per-user history skip). Read-only, nothing is claimed."""
        names = [str(n).lower() for n in (range_names or []) if str(n).strip()]
        sql = ("SELECT number, range_name, ivas_pos FROM numbers "
               "WHERE status = 'available' AND COALESCE(has_received_sms,0) = 0 ")
        params: list = []
        if names:
            sql += "AND LOWER(range_name) IN (" + ",".join("?" for _ in names) + ") "
            params += names
        sql += ("ORDER BY COALESCE(ivas_pos, 2000000000), added_at, number "
                "LIMIT ?")
        params.append(int(limit))
        with self._connect() as conn:
            rows = conn.execute(sql, params).fetchall()
        return [dict(r) for r in rows]

    def ivas_pos_stats(self):
        """(available, available_with_serial) for Serial Check."""
        with self._connect() as conn:
            r = conn.execute(
                "SELECT COUNT(*) AS a, SUM(CASE WHEN ivas_pos IS NOT NULL "
                "THEN 1 ELSE 0 END) AS p FROM numbers "
                "WHERE status = 'available'").fetchone()
        return int(r["a"] or 0), int(r["p"] or 0)

    def delete_range(self, range_name: str) -> int:
        with self._connect() as conn:
            cur = conn.execute(
                "DELETE FROM numbers WHERE LOWER(range_name) = LOWER(?)",
                (range_name.strip(),),
            )
            return cur.rowcount

    def ivas_remove_range(self, range_name: str) -> dict[str, int]:
        """IVASStockCard 2026-12-28 (Prime: khali range hide na, bot theke
        puropuri remove). Only when the range has 0 available: deletes the
        range's unused stock rows (available/removed) and every ON/OFF row
        keyed to IV:<range> (all services + hidden). Numbers users took
        (assigned/watching/used), admin-blocked numbers, messages, balances,
        earnings, number_events and withdraws are never touched. Deletes reach
        Supabase through the diff sync (removed rows deleted there too)."""
        rng = str(range_name or "").strip()
        out = {"numbers": 0, "settings": 0, "aborted": 0}
        if not rng or rng.lower() == "unknown":
            out["aborted"] = 1
            return out
        code = f"IV:{rng}"
        with self._connect() as conn:
            avail = conn.execute(
                "SELECT COUNT(*) FROM numbers WHERE range_name = ? AND status = 'available'",
                (rng,)).fetchone()[0]
            if int(avail or 0) > 0:
                out["aborted"] = 1
                return out
            cur = conn.execute(
                "DELETE FROM numbers WHERE range_name = ? AND status IN ('available', 'removed')",
                (rng,))
            out["numbers"] = int(cur.rowcount or 0)
            n = 0
            for t, w in (("enabled_service_ranges", "range_code = ?"),
                         ("enabled_ranges", "range_code = ?"),
                         ("hidden_ranges", "range_code = ?")):
                c2 = conn.execute(f"DELETE FROM {t} WHERE {w}", (code,))
                n += int(c2.rowcount or 0)
            out["settings"] = n
        self._hidden_ranges_cache = None
        self._enabled_ranges_cache = None
        return out

    def remove_number(self, number: str) -> None:
        clean_num = number.strip().lstrip("+")
        with self._connect() as conn:
            conn.execute(
                "UPDATE numbers SET status = 'removed', assigned_to = NULL WHERE number = ?",
                (clean_num,),
            )

    def get_recent_messages(self, limit: int = 10) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT number, range_name, source, otp, message, received_at
                FROM messages
                ORDER BY id DESC
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return [dict(r) for r in rows]

    def cleanup_unused_numbers(self, max_age_minutes: int) -> int:
        """Auto-remove available numbers (and unused ranges) older than max_age_minutes."""
        if max_age_minutes <= 0:
            return 0
        cutoff = int(time.time()) - (max_age_minutes * 60)
        with self._connect() as conn:
            cur = conn.execute(
                """
                UPDATE numbers
                SET status = 'removed'
                WHERE status = 'available' AND added_at > 0 AND added_at < ?
                """,
                (cutoff,),
            )
            return cur.rowcount

    def release_expired_assignments(self, max_age_minutes: int) -> list[dict[str, Any]]:
        """Remove assigned numbers with no SMS after the admin-set timer."""
        if max_age_minutes <= 0:
            return []
        cutoff = int(time.time()) - (max_age_minutes * 60)
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT number, assigned_to FROM numbers
                WHERE status IN ('assigned', 'watching') AND assigned_at IS NOT NULL
                  AND assigned_at < ? AND COALESCE(has_received_sms, 0) = 0
                """,
                (cutoff,),
            ).fetchall()
            out = [{"number": r["number"], "user_id": r["assigned_to"]} for r in rows]
            if out:
                # No code in time: still stocked -> back to pool for
                # another user. Returned on panel (sync registry) ->
                # 'removed', never handed out again.
                returned = self.ivas_returned_numbers()
                for r in rows:
                    n = str(r["number"])
                    conn.execute(
                        "UPDATE numbers SET status = ?, assigned_to = NULL, "
                        "assigned_at = NULL WHERE number = ?",
                        ("removed" if self._is_ivas_returned(n, returned)
                         else "available", n))
            for _bn in self.ivas_blocked_numbers():
                conn.execute(
                    "UPDATE numbers SET status = 'blocked', "
                    "assigned_to = NULL, assigned_at = NULL "
                    "WHERE status = 'available' AND (number = ? "
                    "OR number LIKE '%' || ? OR ? LIKE '%' || number)",
                    (_bn, _bn, _bn))
            # Code received + timer over: permanently used, never repeats.
            conn.execute(
                """
                UPDATE numbers
                SET status = 'used', assigned_to = NULL, assigned_at = NULL
                WHERE status IN ('assigned', 'watching') AND assigned_at IS NOT NULL
                  AND assigned_at < ? AND COALESCE(has_received_sms, 0) = 1
                """,
                (cutoff,),
            )
            return out

    def release_expired_watchers(self, max_age_minutes: int) -> int:
        """Changed-away watchers expire on their original timer even
        when the Number Timer switch is OFF (cap applied by caller)."""
        if max_age_minutes <= 0:
            return 0
        cutoff = int(time.time()) - (max_age_minutes * 60)
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT number, has_received_sms FROM numbers "
                "WHERE status = 'watching' AND assigned_at IS NOT NULL "
                "AND assigned_at < ?", (cutoff,)).fetchall()
            returned = self.ivas_returned_numbers()
            for r in rows:
                n = str(r["number"])
                nxt = ("used" if r["has_received_sms"]
                       else "removed" if self._is_ivas_returned(n, returned)
                       else "available")
                conn.execute(
                    "UPDATE numbers SET status = ?, assigned_to = NULL, "
                    "assigned_at = NULL WHERE number = ?", (nxt, n))
            return len(rows)

    def get_stats(self) -> dict[str, Any]:
        with self._connect() as conn:
            total = conn.execute("SELECT COUNT(*) FROM numbers WHERE status != 'removed'").fetchone()[0]
            available = conn.execute("SELECT COUNT(*) FROM numbers WHERE status = 'available'").fetchone()[0]
            assigned = conn.execute("SELECT COUNT(*) FROM numbers WHERE status IN ('assigned', 'watching')").fetchone()[0]
            used = conn.execute("SELECT COUNT(*) FROM numbers WHERE status = 'used'").fetchone()[0]
            msg_count = conn.execute("SELECT COUNT(*) FROM messages").fetchone()[0]
            user_count = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
            row_b = conn.execute("SELECT value FROM settings WHERE key = 'total_earned_bdt'").fetchone()
            row_u = conn.execute("SELECT value FROM settings WHERE key = 'total_earned_usd'").fetchone()
        return {
            "total_numbers": int(total),
            "available_numbers": int(available),
            "assigned_numbers": int(assigned),
            "used_numbers": int(used),
            "total_messages": int(msg_count),
            "total_users": int(user_count),
            "earned_bdt": float(row_b["value"]) if row_b else 0.0,
            "earned_usd": float(row_u["value"]) if row_u else 0.0,
        }

    def save_mk_request(
        self,
        request_id: int,
        user_id: int,
        number: str,
        country: str,
        range_code: str,
        service_name: str,
        expires_at: str = "",
        card_message_id: int = 0,
    ) -> None:
        clean_num = number.strip().lstrip("+")
        now = int(time.time())
        with self._connect() as conn, self._nh_via_scope(conn):
            conn.execute(
                """
                INSERT INTO mk_requests (request_id, user_id, number, country, range_code, service_name, status, expires_at, card_message_id, created_at)
                VALUES (?, ?, ?, ?, ?, ?, 'pending', ?, ?, ?)
                ON CONFLICT(request_id) DO UPDATE SET
                    status = 'pending',
                    expires_at = excluded.expires_at,
                    card_message_id = CASE
                        WHEN excluded.card_message_id > 0 THEN excluded.card_message_id
                        ELSE mk_requests.card_message_id
                    END
                """,
                (request_id, user_id, clean_num, country or "Unknown", range_code, service_name, expires_at, card_message_id, now),
            )
            conn.execute(
                """
                INSERT INTO numbers (number, range_name, status, assigned_to, assigned_at, added_at)
                VALUES (?, ?, 'assigned', ?, ?, ?)
                ON CONFLICT(number) DO UPDATE SET
                    range_name = excluded.range_name,
                    status = 'assigned',
                    assigned_to = excluded.assigned_to,
                    assigned_at = excluded.assigned_at
                """,
                (clean_num, country or range_code or "Unknown", user_id, now, now),
            )

    def save_mk_requests_batch(self, rows: list[tuple[Any, ...]]) -> None:
        """Save multiple provider requests in a single DB transaction."""
        if not rows:
            return
        now = int(time.time())
        req_params: list[tuple[Any, ...]] = []
        num_params: list[tuple[Any, ...]] = []
        for row in rows:
            if len(row) >= 9:
                req_id, uid, number, country, range_code, service_name, expires_at, card_msg_id, provider = row[:9]
            else:
                req_id, uid, number, country, range_code, service_name, expires_at, card_msg_id = row[:8]
                provider = "mk"
            clean_num = number.strip().lstrip("+")
            req_params.append((req_id, uid, clean_num, country or "Unknown", range_code, service_name, expires_at, card_msg_id, provider, now))
            num_params.append((clean_num, country or range_code or "Unknown", uid, now, now))
        with self._connect() as conn, self._nh_via_scope(conn):
            conn.executemany(
                """
                INSERT INTO mk_requests (request_id, user_id, number, country, range_code, service_name, status, expires_at, card_message_id, provider, created_at)
                VALUES (?, ?, ?, ?, ?, ?, 'pending', ?, ?, ?, ?)
                ON CONFLICT(request_id) DO UPDATE SET
                    status = 'pending',
                    expires_at = excluded.expires_at,
                    provider = excluded.provider,
                    card_message_id = CASE
                        WHEN excluded.card_message_id > 0 THEN excluded.card_message_id
                        ELSE mk_requests.card_message_id
                    END
                """,
                req_params,
            )
            conn.executemany(
                """
                INSERT INTO numbers (number, range_name, status, assigned_to, assigned_at, added_at)
                VALUES (?, ?, 'assigned', ?, ?, ?)
                ON CONFLICT(number) DO UPDATE SET
                    range_name = excluded.range_name,
                    status = 'assigned',
                    assigned_to = excluded.assigned_to,
                    assigned_at = excluded.assigned_at
                """,
                num_params,
            )

    def get_active_mk_requests(self) -> list[dict[str, Any]]:
        try: timer_min = int(float(self.get_setting("number_timer_minutes", "60") or 60))
        except Exception: timer_min = 60
        window = max(1260, min(timer_min, 120) * 60 + 300) if timer_min > 0 else 7200
        cutoff = int(time.time()) - window
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT request_id, user_id, number, country, range_code, service_name, status, card_message_id, provider, created_at
                FROM mk_requests
                WHERE status NOT IN ('expired', 'not_found')
                  AND created_at >= ?
                ORDER BY created_at DESC
                """,
                (cutoff,),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_active_mk_requests(self, user_id: int) -> list[dict[str, Any]]:
        cutoff = int(time.time()) - 1200
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT request_id, number, country, range_code, service_name, status, created_at
                FROM mk_requests
                WHERE user_id = ?
                  AND created_at >= ?
                  AND status NOT IN ('expired', 'not_found')
                ORDER BY created_at DESC
                """,
                (user_id, cutoff),
            ).fetchall()
        return [dict(r) for r in rows]

    def count_user_active_mk_requests(self, user_id: int) -> int:
        cutoff = int(time.time()) - 1200
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT COUNT(*) FROM mk_requests
                WHERE user_id = ?
                  AND created_at >= ?
                  AND status NOT IN ('expired', 'not_found')
                """,
                (user_id, cutoff),
            ).fetchone()
        return int(row[0]) if row else 0

    def get_latest_mk_request_for_user(self, user_id: int) -> dict[str, Any] | None:
        cutoff = int(time.time()) - 1200
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT request_id, user_id, number, country, range_code, service_name, status, expires_at, card_message_id, created_at
                FROM mk_requests
                WHERE user_id = ? AND created_at >= ? AND status NOT IN ('expired', 'not_found')
                ORDER BY created_at DESC
                LIMIT 1
                """,
                (user_id, cutoff),
            ).fetchone()
        return dict(row) if row else None

    def get_mk_requests_by_card(self, user_id: int, card_message_id: int) -> list[dict[str, Any]]:
        # Admin Number Timer can be up to 60 min; keep the card lookup
        # window wider than that so a late CC toggle / re-render after a
        # restart still finds the original created_at (no timer reset).
        cutoff = int(time.time()) - 7200
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT request_id, number, country, range_code, service_name, status, created_at, expires_at
                FROM mk_requests
                WHERE user_id = ? AND card_message_id = ? AND created_at >= ?
                ORDER BY request_id ASC
                """,
                (user_id, card_message_id, cutoff),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_card_message_ids(self, user_id: int, limit: int = 20) -> list[int]:
        """Distinct recent number-card message ids for a user (old-card hide)."""
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT card_message_id, MAX(created_at) AS ts FROM mk_requests
                WHERE user_id = ? AND card_message_id > 0
                GROUP BY card_message_id ORDER BY ts DESC LIMIT ?
                """,
                (int(user_id), int(limit)),
            ).fetchall()
        return [int(r["card_message_id"]) for r in rows]

    def any_number_received_sms(self, numbers: list[str]) -> bool:
        # Card copy buttons may show the CC-stripped form (REMOVE CC), while
        # the DB stores the full international number — match by suffix so
        # the live timer still stops when a code arrives on such a card.
        clean = [re.sub(r"\D", "", str(n)) for n in numbers]
        clean = [n for n in clean if len(n) >= 7]
        if not clean:
            return False
        clauses = " OR ".join(
            "(number = ? OR number LIKE '%' || ?)" for _ in clean)
        params: list[str] = []
        for n in clean:
            params.extend([n, n])
        with self._connect() as conn:
            row = conn.execute(
                f"SELECT 1 FROM numbers WHERE ({clauses}) "
                "AND COALESCE(has_received_sms, 0) = 1 LIMIT 1", params).fetchone()
        return row is not None

    def get_number_assignment_times(self, user_id: int,
                                    numbers: list[str]) -> list[int]:
        """Original assignment timestamps for these numbers (full or
        CC-stripped form), from provider requests and the local pool.

        Used to recover the live-timer deadline after a restart or a
        display-only card re-render, so the countdown never resets to
        the full admin timer. Existing schema only — no new columns.
        """
        clean = [re.sub(r"\D", "", str(n)) for n in numbers]
        clean = [n for n in clean if len(n) >= 7]
        if not clean:
            return []
        cutoff = int(time.time()) - 7200
        clauses = " OR ".join(
            "(number = ? OR number LIKE '%' || ?)" for _ in clean)
        params: list[Any] = []
        for n in clean:
            params.extend([n, n])
        times: list[int] = []
        with self._connect() as conn:
            rows = conn.execute(
                f"SELECT created_at FROM mk_requests WHERE user_id = ? "
                f"AND created_at >= ? AND status NOT IN ('expired', 'not_found') "
                f"AND ({clauses})",
                [user_id, cutoff, *params]).fetchall()
            times.extend(int(r[0]) for r in rows if r[0])
            rows = conn.execute(
                f"SELECT assigned_at FROM numbers WHERE assigned_to = ? "
                f"AND status = 'assigned' AND assigned_at >= ? AND ({clauses})",
                [user_id, cutoff, *params]).fetchall()
            times.extend(int(r[0]) for r in rows if r[0])
        return times

    def card_has_received_otp(self, user_id: int, card_message_id: int) -> bool:
        """Return True if ANY number on this card has already received an OTP."""
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT 1 FROM mk_requests r
                LEFT JOIN numbers n ON n.number = r.number
                WHERE r.user_id = ? AND r.card_message_id = ?
                  AND (r.status IN ('success', 'multiple')
                       OR COALESCE(n.has_received_sms, 0) = 1)
                LIMIT 1
                """,
                (user_id, card_message_id),
            ).fetchone()
        return row is not None

    def update_mk_request_status(self, request_id: int, status: str) -> None:
        with self._connect() as conn:
            conn.execute(
                "UPDATE mk_requests SET status = ? WHERE request_id = ?",
                (status, request_id),
            )

    def is_sms_id_seen(self, sms_id: str) -> bool:
        if not sms_id:
            return False
        with self._connect() as conn:
            return conn.execute(
                "SELECT 1 FROM seen_sms_ids WHERE sms_id = ?",
                (sms_id,)).fetchone() is not None

    def mark_sms_id_seen(self, sms_id: str) -> bool:
        """Return True if sms_id is new, False if already processed."""
        if not sms_id:
            return True
        with self._connect() as conn:
            cur = conn.execute(
                "INSERT OR IGNORE INTO seen_sms_ids (sms_id, seen_at) VALUES (?, ?)",
                (sms_id, int(time.time())),
            )
            return cur.rowcount > 0

    def set_custom_provider_rate(self, key: str, rate_bdt: float | None) -> None:
        k = f"provider_rate:{key.strip().upper()}"
        if rate_bdt is None:
            with self._connect() as conn:
                conn.execute("DELETE FROM settings WHERE key = ?", (k,))
            self._settings_cache.pop(k, None)
        else:
            self.set_setting(k, str(round(float(rate_bdt), 4)))

    def get_custom_provider_rates(self) -> dict[str, float]:
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT key, value FROM settings WHERE key LIKE 'provider_rate:%'"
            ).fetchall()
        out: dict[str, float] = {}
        for r in rows:
            try:
                out[str(r["key"])[len("provider_rate:"):]] = float(r["value"])
            except (TypeError, ValueError):
                continue
        return out

    def get_provider_rate(self, range_code: str = "", number: str = "") -> float:
        """Provider payout (BDT/code) captured from API sync, 0 if API sends none."""
        rc = str(range_code or "").strip().upper()
        digits = "".join(ch for ch in str(number or "") if ch.isdigit())
        # Admin-set provider rate wins over API-captured rate.
        custom = self.get_custom_provider_rates()
        if rc in custom:
            return custom[rc]
        bare_rc = rc
        for pfx in ("MS:", "SX:", "VX:", "IV:"):
            if bare_rc.startswith(pfx):
                bare_rc = bare_rc[len(pfx):]
                break
        if bare_rc in custom:
            return custom[bare_rc]
        for key, val in custom.items():
            if key.isalpha() and len(key) >= 3 and key in rc:
                return val
        best_len = -1
        best = 0.0
        for key, val in custom.items():
            key_digits = key.rstrip("X")
            if key_digits.isdigit() and len(key_digits) >= 2 and (
                digits.startswith(key_digits)
                or "".join(ch for ch in bare_rc if ch.isdigit()).startswith(key_digits)
            ) and len(key_digits) > best_len:
                best_len = len(key_digits)
                best = val
        if best > 0:
            return best
        for row in self.get_dynamic_ranges():
            rate = float(row.get("provider_rate") or 0)
            if rate <= 0:
                continue
            code = str(row.get("range_code") or "").strip().upper()
            if code == rc:
                return rate
            bare = code
            for pfx in ("MS:", "SX:", "VX:", "IV:"):
                if bare.startswith(pfx):
                    bare = bare[len(pfx):]
                    break
            if bare == rc:
                return rate
            key_digits = "".join(ch for ch in bare if ch.isdigit())
            if digits and key_digits and digits.startswith(key_digits) and len(key_digits) > best_len:
                best_len = len(key_digits)
                best = rate
        return best

    def get_hidden_ranges(self) -> set[str]:
        now_m = time.monotonic()
        if self._hidden_ranges_cache and (now_m - self._hidden_ranges_cache[0]) < 600.0:
            return set(self._hidden_ranges_cache[1])
        with self._connect() as conn:
            rows = conn.execute("SELECT range_code FROM hidden_ranges").fetchall()
        res = {str(r["range_code"]) for r in rows}
        self._hidden_ranges_cache = (now_m, res)
        return set(res)

    def toggle_hidden_range(self, range_code: str) -> bool:
        """Toggle range_code visibility; return True if now hidden, False if visible."""
        code = range_code.strip()
        self._enabled_ranges_cache = None
        with self._connect() as conn:
            exists = conn.execute(
                "SELECT 1 FROM hidden_ranges WHERE range_code = ?",
                (code,),
            ).fetchone()
            if exists:
                conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
                self._hidden_ranges_cache = None
                return False
            conn.execute("INSERT OR IGNORE INTO hidden_ranges (range_code) VALUES (?)", (code,))
            self._hidden_ranges_cache = None
            self._enabled_ranges_cache = None
            return True

    def set_ranges_hidden(self, range_codes: list[str], hidden: bool) -> int:
        with self._connect() as conn:
            if hidden:
                for code in range_codes:
                    conn.execute("INSERT OR IGNORE INTO hidden_ranges (range_code) VALUES (?)", (code,))
                self._hidden_ranges_cache = None
                return len(range_codes)
            for code in range_codes:
                conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
            self._hidden_ranges_cache = None
            return len(range_codes)

    def get_hidden_services(self) -> set[str]:
        now_m = time.monotonic()
        if self._hidden_services_cache and (now_m - self._hidden_services_cache[0]) < 600.0:
            return set(self._hidden_services_cache[1])
        with self._connect() as conn:
            rows = conn.execute("SELECT service_name FROM hidden_services").fetchall()
        res = {str(r["service_name"]) for r in rows}
        self._hidden_services_cache = (now_m, res)
        return set(res)

    def toggle_hidden_service(self, service_name: str) -> bool:
        """Toggle service visibility; return True if now hidden, False if visible."""
        svc = service_name.strip()
        self._enabled_services_cache = None
        with self._connect() as conn:
            exists = conn.execute(
                "SELECT 1 FROM hidden_services WHERE service_name = ?",
                (svc,),
            ).fetchone()
            if exists:
                conn.execute("DELETE FROM hidden_services WHERE service_name = ?", (svc,))
                self._hidden_services_cache = None
                return False
            conn.execute("INSERT OR IGNORE INTO hidden_services (service_name) VALUES (?)", (svc,))
            self._hidden_services_cache = None
            self._enabled_services_cache = None
            return True

    # -- Default-hide visibility (admin must turn ON) --------------------
    def get_enabled_services(self) -> set[str]:
        now_m = time.monotonic()
        if self._enabled_services_cache and (now_m - self._enabled_services_cache[0]) < 600.0:
            return set(self._enabled_services_cache[1])
        with self._connect() as conn:
            rows = conn.execute("SELECT service_name FROM enabled_services").fetchall()
        out = {str(r["service_name"]) for r in rows}
        self._enabled_services_cache = (now_m, out)
        return set(out)

    def get_enabled_ranges(self, service_name: str | None = None) -> set[str]:
        if service_name:
            with self._connect() as conn:
                rows = conn.execute(
                    "SELECT range_code FROM enabled_service_ranges WHERE LOWER(service_name) = LOWER(?)",
                    (service_name.strip(),),
                ).fetchall()
            return {str(r["range_code"]) for r in rows}
        now_m = time.monotonic()
        if self._enabled_ranges_cache and (now_m - self._enabled_ranges_cache[0]) < 600.0:
            return set(self._enabled_ranges_cache[1])
        with self._connect() as conn:
            rows = conn.execute("SELECT range_code FROM enabled_ranges").fetchall()
        out = {str(r["range_code"]) for r in rows}
        self._enabled_ranges_cache = (now_m, out)
        return set(out)

    def get_enabled_service_range_codes(self) -> set[str]:
        """Range codes ON in Hide/Show for at least one service."""
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT DISTINCT range_code FROM enabled_service_ranges"
            ).fetchall()
        return {str(r["range_code"]) for r in rows}

    def toggle_enabled_service(self, service_name: str) -> bool:
        """Toggle admin ON/OFF for a service; return True if now ON."""
        svc = service_name.strip()
        self._enabled_services_cache = None
        with self._connect() as conn:
            exists = conn.execute(
                "SELECT 1 FROM enabled_services WHERE service_name = ?", (svc,)
            ).fetchone()
            if exists:
                conn.execute("DELETE FROM enabled_services WHERE service_name = ?", (svc,))
                return False
            conn.execute("INSERT OR IGNORE INTO enabled_services (service_name) VALUES (?)", (svc,))
            # Turning ON also clears any old Hide/Show hidden flag.
            conn.execute("DELETE FROM hidden_services WHERE service_name = ?", (svc,))
            self._hidden_services_cache = None
            self._enabled_services_cache = None
            return True

    def toggle_enabled_range(self, range_code: str, service_name: str | None = None) -> bool:
        """Toggle admin ON/OFF for a country/range; return True if now ON."""
        code = range_code.strip()
        self._enabled_ranges_cache = None
        with self._connect() as conn:
            if service_name:
                svc = service_name.strip()
                exists = conn.execute(
                    "SELECT 1 FROM enabled_service_ranges WHERE service_name = ? AND range_code = ?",
                    (svc, code),
                ).fetchone()
                if exists:
                    conn.execute(
                        "DELETE FROM enabled_service_ranges WHERE service_name = ? AND range_code = ?",
                        (svc, code),
                    )
                    return False
                conn.execute(
                    "INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) VALUES (?, ?)",
                    (svc, code),
                )
                conn.execute("INSERT OR IGNORE INTO enabled_ranges (range_code) VALUES (?)", (code,))
            else:
                exists = conn.execute(
                    "SELECT 1 FROM enabled_ranges WHERE range_code = ?", (code,)
                ).fetchone()
                if exists:
                    conn.execute("DELETE FROM enabled_ranges WHERE range_code = ?", (code,))
                    return False
                conn.execute("INSERT OR IGNORE INTO enabled_ranges (range_code) VALUES (?)", (code,))
            conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
            self._hidden_ranges_cache = None
            self._enabled_ranges_cache = None
            return True

    def set_ranges_enabled(self, range_codes: list[str], enabled: bool, service_name: str | None = None) -> int:
        with self._connect() as conn:
            for code in range_codes:
                if service_name:
                    if enabled:
                        conn.execute(
                            "INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) VALUES (?, ?)",
                            (service_name.strip(), code),
                        )
                        conn.execute("INSERT OR IGNORE INTO enabled_ranges (range_code) VALUES (?)", (code,))
                        conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
                    else:
                        conn.execute(
                            "DELETE FROM enabled_service_ranges WHERE service_name = ? AND range_code = ?",
                            (service_name.strip(), code),
                        )
                elif enabled:
                    conn.execute("INSERT OR IGNORE INTO enabled_ranges (range_code) VALUES (?)", (code,))
                    conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
                else:
                    conn.execute("DELETE FROM enabled_ranges WHERE range_code = ?", (code,))
            self._hidden_ranges_cache = None
            self._enabled_ranges_cache = None
        return len(range_codes)

    # -- Admin custom ranges (Add Range) ----------------------------------
    def _custom_range_enabled_rows(self, conn: Any, row: dict[str, Any], on: bool) -> None:
        code = str(row["range_code"])
        svc = str(row["service_name"])
        if on:
            conn.execute(
                "INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) VALUES (?, ?)",
                (svc, code),
            )
            conn.execute("INSERT OR IGNORE INTO enabled_ranges (range_code) VALUES (?)", (code,))
            conn.execute("DELETE FROM hidden_ranges WHERE range_code = ?", (code,))
            self._hidden_ranges_cache = None
        else:
            conn.execute(
                "DELETE FROM enabled_service_ranges WHERE service_name = ? AND range_code = ?",
                (svc, code),
            )
        self._enabled_ranges_cache = None

    def add_custom_range(
        self, service_name: str, country: str, range_code: str, provider: str = "auto"
    ) -> dict[str, Any]:
        svc, cty = service_name.strip(), country.strip()
        code, prov = range_code.strip().upper(), (provider or "auto").strip().lower()
        with self._connect() as conn:
            conn.execute(
                "INSERT INTO custom_ranges (service_name, country, range_code, provider, enabled, created_at) "
                "VALUES (?, ?, ?, ?, 1, ?) "
                "ON CONFLICT(service_name, country, range_code, provider) "
                "DO UPDATE SET enabled = 1",
                (svc, cty, code, prov, int(time.time())),
            )
            row = conn.execute(
                "SELECT * FROM custom_ranges WHERE service_name = ? AND country = ? "
                "AND range_code = ? AND provider = ?",
                (svc, cty, code, prov),
            ).fetchone()
            out = dict(row)
        return out

    def list_custom_ranges(
        self, service_name: str | None = None, enabled_only: bool = False
    ) -> list[dict[str, Any]]:
        sql = "SELECT * FROM custom_ranges"
        conds, params = [], []
        if service_name:
            conds.append("service_name = ? COLLATE NOCASE")
            params.append(service_name.strip())
        if enabled_only:
            conds.append("enabled = 1")
        if conds:
            sql += " WHERE " + " AND ".join(conds)
        sql += " ORDER BY service_name, country, range_code, provider"
        with self._connect() as conn:
            return [dict(r) for r in conn.execute(sql, params).fetchall()]

    def get_custom_range(self, custom_id: int) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
        return dict(row) if row else None

    def set_custom_range_enabled(self, custom_id: int, enabled: bool) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            out = dict(row)
            conn.execute(
                "UPDATE custom_ranges SET enabled = ? WHERE id = ?",
                (1 if enabled else 0, int(custom_id)),
            )
            out["enabled"] = 1 if enabled else 0
        return out

    def delete_custom_range(self, custom_id: int) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            out = dict(row)
            conn.execute("DELETE FROM custom_ranges WHERE id = ?", (int(custom_id),))
        return out

    def update_custom_range_code(self, custom_id: int, range_code: str) -> dict[str, Any] | None:
        code = range_code.strip().upper().lstrip("+")
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            out = dict(row)
            dup = conn.execute(
                "SELECT 1 FROM custom_ranges WHERE id != ? AND service_name = ? "
                "AND country = ? AND range_code = ? AND provider = ?",
                (int(custom_id), out["service_name"], out["country"], code, out["provider"]),
            ).fetchone()
            if dup:
                raise ValueError("duplicate")
            conn.execute("UPDATE custom_ranges SET range_code = ? WHERE id = ?",
                         (code, int(custom_id)))
            out["range_code"] = code
        return out

    def update_custom_range_name(self, custom_id: int, country: str) -> dict[str, Any] | None:
        name = str(country)
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            out = dict(row)
            dup = conn.execute(
                "SELECT 1 FROM custom_ranges WHERE id != ? AND service_name = ? "
                "AND country = ? AND range_code = ? AND provider = ?",
                (int(custom_id), out["service_name"], name, out["range_code"], out["provider"]),
            ).fetchone()
            if dup:
                raise ValueError("duplicate")
            conn.execute("UPDATE custom_ranges SET country = ? WHERE id = ?",
                         (name, int(custom_id)))
            out["country"] = name
        return out

    def update_custom_range_provider(self, custom_id: int, provider: str) -> dict[str, Any] | None:
        prov = (provider or "auto").strip().lower()
        if prov not in ("auto", "mk", "ivas", "miahsms", "stex", "voltx"):
            raise ValueError("provider")
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            out = dict(row)
            dup = conn.execute(
                "SELECT 1 FROM custom_ranges WHERE id != ? AND service_name = ? "
                "AND country = ? AND range_code = ? AND provider = ?",
                (int(custom_id), out["service_name"], out["country"], out["range_code"], prov),
            ).fetchone()
            if dup:
                raise ValueError("duplicate")
            conn.execute("UPDATE custom_ranges SET provider = ? WHERE id = ?",
                         (prov, int(custom_id)))
            out["provider"] = prov
        return out

    def copy_custom_range(self, custom_id: int) -> dict[str, Any] | None:
        """Copy as a new independent row, OFF. Name gets a Copy suffix so
        the unique (service, country, code, provider) key never collides
        and the two buttons stay distinguishable for the admin."""
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM custom_ranges WHERE id = ?", (int(custom_id),)).fetchone()
            if not row:
                return None
            src = dict(row)
            base = str(src["country"]).strip()
            name = base
            n = 1
            while conn.execute(
                "SELECT 1 FROM custom_ranges WHERE service_name = ? AND country = ? "
                "AND range_code = ? AND provider = ?",
                (src["service_name"], name, src["range_code"], src["provider"]),
            ).fetchone():
                n += 1
                name = f"{base} Copy" if n == 2 else f"{base} Copy {n - 1}"
            cur = conn.execute(
                "INSERT INTO custom_ranges (service_name, country, range_code, provider, enabled, created_at) "
                "VALUES (?, ?, ?, ?, 0, ?)",
                (src["service_name"], name, src["range_code"], src["provider"], int(time.time())),
            )
            out = dict(conn.execute(
                "SELECT * FROM custom_ranges WHERE id = ?", (cur.lastrowid,)).fetchone())
        return out

    def delete_off_custom_ranges(self, service_name: str | None = None) -> int:
        with self._connect() as conn:
            if service_name:
                cur = conn.execute(
                    "DELETE FROM custom_ranges WHERE enabled = 0 AND service_name = ?",
                    (service_name.strip(),))
            else:
                cur = conn.execute("DELETE FROM custom_ranges WHERE enabled = 0")
            return int(cur.rowcount or 0)

    def rename_service_rows(self, old: str, new: str) -> None:
        """Move every service-keyed row from old name to new name."""
        old, new = old.strip(), new.strip()
        if not old or not new or old == new:
            return
        with self._connect() as conn:
            conn.execute("UPDATE custom_ranges SET service_name = ? WHERE service_name = ?",
                         (new, old))
            conn.execute(
                "INSERT OR IGNORE INTO enabled_services (service_name) "
                "SELECT ? FROM enabled_services WHERE service_name = ?", (new, old))
            conn.execute("DELETE FROM enabled_services WHERE service_name = ?", (old,))
            conn.execute(
                "INSERT OR IGNORE INTO hidden_services (service_name) "
                "SELECT ? FROM hidden_services WHERE service_name = ?", (new, old))
            conn.execute("DELETE FROM hidden_services WHERE service_name = ?", (old,))
            conn.execute(
                "INSERT OR IGNORE INTO enabled_service_ranges (service_name, range_code) "
                "SELECT ?, range_code FROM enabled_service_ranges WHERE service_name = ?",
                (new, old))
            conn.execute("DELETE FROM enabled_service_ranges WHERE service_name = ?", (old,))
            row = conn.execute("SELECT value FROM settings WHERE key = ?",
                               (f"button_order:{old}",)).fetchone()
            if row:
                conn.execute(
                    "INSERT INTO settings (key, value) VALUES (?, ?) "
                    "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                    (f"button_order:{new}", row["value"]))
                conn.execute("DELETE FROM settings WHERE key = ?",
                             (f"button_order:{old}",))
        self._enabled_services_cache = None
        self._hidden_services_cache = None
        self._enabled_ranges_cache = None
        self._settings_cache.pop(f"button_order:{old}", None)
        self._settings_cache.pop(f"button_order:{new}", None)

    def log_action(
        self,
        user_id: int,
        full_name: str,
        username: str | None,
        action: str,
    ) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO user_logs (user_id, full_name, username, action, created_at)
                VALUES (?, ?, ?, ?, ?)
                """,
                (user_id, full_name, username or "", action, int(time.time())),
            )

    def get_recent_logs(self, limit: int = 20) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT user_id, full_name, username, action, created_at
                FROM user_logs
                ORDER BY id DESC
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_full_report_data(self) -> dict[str, Any]:
        """Return overall bot stats, per-user numbers/codes breakdown, and recent SMS."""
        with self._connect() as conn:
            user_rows = conn.execute(
                """
                SELECT
                    u.user_id,
                    u.full_name,
                    u.username,
                    u.first_seen,
                    u.last_seen,
                    u.is_banned,
                    u.number_limit,
                    u.balance_bdt,
                    (SELECT COUNT(*) FROM mk_requests r WHERE r.user_id = u.user_id) AS numbers_taken,
                    (
                        SELECT COUNT(*)
                        FROM messages m
                        WHERE m.number IN (
                            SELECT DISTINCT r2.number FROM mk_requests r2 WHERE r2.user_id = u.user_id
                        )
                    ) AS codes_received
                FROM users u
                ORDER BY codes_received DESC, numbers_taken DESC, u.last_seen DESC
                """
            ).fetchall()
            total_reqs = conn.execute("SELECT COUNT(*) FROM mk_requests").fetchone()[0]
            recent_sms = conn.execute(
                """
                SELECT number, range_name, source, otp, received_at, created_at
                FROM messages
                ORDER BY id DESC
                LIMIT 50
                """
            ).fetchall()
        stats = self.get_stats()
        return {
            "stats": {**stats, "total_requests": int(total_reqs)},
            "users": [dict(r) for r in user_rows],
            "recent_sms": [dict(r) for r in recent_sms],
        }

    def lookup_user_details(self, query: str) -> dict[str, Any] | None:
        """Find a user by user_id or @username and return stats, active orders, and recent logs."""
        q = query.strip().lstrip("@")
        with self._connect() as conn:
            if q.lstrip("-").isdigit():
                user = conn.execute("SELECT * FROM users WHERE user_id = ?", (int(q),)).fetchone()
            else:
                user = conn.execute(
                    "SELECT * FROM users WHERE LOWER(username) = LOWER(?)", (q,)
                ).fetchone()
            if not user:
                return None

            uid = int(user["user_id"])
            total_reqs = conn.execute(
                "SELECT COUNT(*) FROM mk_requests WHERE user_id = ?", (uid,)
            ).fetchone()[0]
            total_codes = conn.execute(
                """
                SELECT COUNT(*) FROM messages m
                WHERE m.user_id = ?
                   OR (m.user_id IS NULL AND m.number IN
                       (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?))
                """,
                (uid, uid),
            ).fetchone()[0]
            logs = conn.execute(
                "SELECT action, created_at FROM user_logs WHERE user_id = ? ORDER BY id DESC LIMIT 5",
                (uid,),
            ).fetchall()

        return {
            "user": dict(user),
            "total_requests": int(total_reqs),
            "total_codes": int(total_codes),
            "active_requests": self.get_user_active_mk_requests(uid),
            "recent_logs": [dict(r) for r in logs],
        }

    def get_top_users(self, limit: int = 10) -> list[dict[str, Any]]:
        """Return top users ranked by OTP codes received."""
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT
                    u.user_id,
                    u.full_name,
                    u.username,
                    (SELECT COUNT(*) FROM mk_requests r WHERE r.user_id = u.user_id) AS numbers_taken,
                    (
                        SELECT COUNT(*) FROM messages m
                        WHERE m.number IN (
                            SELECT DISTINCT r2.number FROM mk_requests r2 WHERE r2.user_id = u.user_id
                        )
                    ) AS codes_received
                FROM users u
                ORDER BY codes_received DESC, numbers_taken DESC
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return [dict(r) for r in rows]

    def cleanup_old_logs(self, days: int = 7) -> int:
        """Delete user_logs, seen_sms_ids, and deliveries older than `days`."""
        cutoff = int(time.time()) - (days * 86400)
        total_deleted = 0
        with self._connect() as conn:
            total_deleted += conn.execute("DELETE FROM user_logs WHERE created_at < ?", (cutoff,)).rowcount
            total_deleted += conn.execute("DELETE FROM seen_sms_ids WHERE seen_at < ?", (cutoff,)).rowcount
            total_deleted += conn.execute("DELETE FROM deliveries WHERE received_at < ?", (cutoff,)).rowcount
        return total_deleted

    def sync_mk_ranges(self, items: list[dict[str, Any]], prefix: str = "") -> None:
        """Persist live provider ranges and mark missing ranges (for that prefix) inactive."""
        if not items:
            return
        now = int(time.time())
        active_codes: list[str] = []
        with self._connect() as conn:
            for it in items:
                code = str(it.get("range") or it.get("range_code") or "").strip()
                if not code:
                    continue
                active_codes.append(code)
                country = str(it.get("country") or "Unknown").strip()
                health = str(it.get("health") or it.get("status") or "unknown").strip()
                svcs = it.get("services") or it.get("platforms") or "All Platforms"
                # Provider payout rate, if the API sends one (any common field name).
                provider_rate = 0.0
                for _k in ("provider_rate", "rate_bdt", "payout_bdt", "earning_bdt",
                           "price_bdt", "bdt", "rate", "price", "payout", "earning", "amount"):
                    _v = it.get(_k)
                    if _v is not None:
                        try:
                            provider_rate = float(str(_v).replace("$", "").replace(",", "").strip() or 0)
                        except ValueError:
                            provider_rate = 0.0
                        if provider_rate > 0:
                            break
                if provider_rate <= 0:
                    for _k in ("rate_usd", "payout_usd", "earning_usd", "usd"):
                        _v = it.get(_k)
                        if _v is not None:
                            try:
                                # RANGE_RATES convention: BDT ~= USD x 100.
                                provider_rate = round(float(str(_v).replace("$", "").strip() or 0) * 100, 4)
                            except ValueError:
                                provider_rate = 0.0
                            if provider_rate > 0:
                                break
                if isinstance(svcs, list):
                    svcs_str = ",".join(str(s).strip() for s in svcs if s)
                else:
                    svcs_str = str(svcs).strip() or "All Platforms"

                conn.execute(
                    """
                    INSERT INTO dynamic_ranges (range_code, country, services, health, is_active, updated_at, provider_rate)
                    VALUES (?, ?, ?, ?, 1, ?, ?)
                    ON CONFLICT(range_code) DO UPDATE SET
                        country = excluded.country,
                        services = excluded.services,
                        health = excluded.health,
                        is_active = 1,
                        updated_at = excluded.updated_at,
                        provider_rate = CASE WHEN excluded.provider_rate > 0
                                             THEN excluded.provider_rate
                                             ELSE dynamic_ranges.provider_rate END
                    """,
                    (code, country, svcs_str, health, now, provider_rate),
                )

            if active_codes:
                placeholders = ",".join("?" for _ in active_codes)
                if prefix:
                    conn.execute(
                        f"UPDATE dynamic_ranges SET is_active = 0, updated_at = ? WHERE range_code LIKE ? AND range_code NOT IN ({placeholders})",
                        [now, f"{prefix}%", *active_codes],
                    )
                else:
                    conn.execute(
                        f"UPDATE dynamic_ranges SET is_active = 0, updated_at = ? WHERE range_code NOT LIKE 'SX:%' AND range_code NOT LIKE 'MS:%' AND range_code NOT LIKE 'VX:%' AND range_code NOT IN ({placeholders})",
                        [now, *active_codes],
                    )
        self._dynamic_ranges_cache = None

    def get_dynamic_ranges(self) -> list[dict[str, Any]]:
        now_m = time.monotonic()
        if self._dynamic_ranges_cache and (now_m - self._dynamic_ranges_cache[0]) < 600.0:
            return list(self._dynamic_ranges_cache[1])
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT range_code, country, services, health, is_active, updated_at, provider_rate FROM dynamic_ranges"
            ).fetchall()
        res = [dict(r) for r in rows]
        self._dynamic_ranges_cache = (now_m, res)
        return list(res)

    def get_user_balance(self, user_id: int) -> float:
        now_m = time.monotonic()
        cached = self._balance_cache.get(user_id)
        if cached and (now_m - cached[0]) < 15.0:
            return cached[1]
        with self._connect() as conn:
            row = conn.execute("SELECT balance_bdt FROM users WHERE user_id = ?", (user_id,)).fetchone()
        val = float(row["balance_bdt"]) if row and row["balance_bdt"] is not None else 0.0
        self._balance_cache[user_id] = (now_m, val)
        return val

    def get_user_rate_multiplier(self, user_id: int) -> float:
        with self._connect() as conn:
            row = conn.execute("SELECT rate_multiplier FROM users WHERE user_id = ?", (user_id,)).fetchone()
        val = float(row["rate_multiplier"]) if row and row["rate_multiplier"] is not None else 1.0
        return val if val >= 0 else 1.0

    def set_user_rate_pct(self, user_id: int, pct: float | None) -> bool:
        mult = 1.0 if pct is None else round(float(pct) / 100.0, 4)
        with self._connect() as conn:
            cur = conn.execute("UPDATE users SET rate_multiplier = ? WHERE user_id = ?", (mult, user_id))
            return cur.rowcount > 0

    @staticmethod
    def _pin_hash(user_id: int, pin: str) -> str:
        return hashlib.sha256(f"mkprime:{user_id}:{pin}".encode()).hexdigest()

    def has_withdraw_pin(self, user_id: int) -> bool:
        with self._connect() as conn:
            row = conn.execute(
                "SELECT withdraw_pin_hash FROM users WHERE user_id = ?", (user_id,)
            ).fetchone()
        return bool(row and str(row["withdraw_pin_hash"] or "").strip())

    def set_withdraw_pin(self, user_id: int, pin: str) -> None:
        with self._connect() as conn:
            conn.execute(
                "UPDATE users SET withdraw_pin_hash = ?, pin_attempts = 0, pin_locked_until = 0 WHERE user_id = ?",
                (self._pin_hash(user_id, pin), user_id),
            )

    def reset_withdraw_pin(self, user_id: int) -> bool:
        """Admin reset: clear PIN + attempts + lock. False if user not found."""
        with self._connect() as conn:
            row = conn.execute("SELECT user_id FROM users WHERE user_id = ?", (user_id,)).fetchone()
            if not row:
                return False
            conn.execute(
                "UPDATE users SET withdraw_pin_hash = '', pin_attempts = 0, pin_locked_until = 0 WHERE user_id = ?",
                (user_id,),
            )
        return True

    def check_withdraw_pin(self, user_id: int, pin: str) -> tuple[bool, str]:
        """Returns (ok, reason). 3 wrong tries lock withdraw PIN for 30 min."""
        now = int(time.time())
        with self._connect() as conn:
            row = conn.execute(
                "SELECT withdraw_pin_hash, pin_attempts, pin_locked_until FROM users WHERE user_id = ?",
                (user_id,),
            ).fetchone()
            if not row or not str(row["withdraw_pin_hash"] or "").strip():
                return True, "no_pin"
            locked_until = int(row["pin_locked_until"] or 0)
            if locked_until > now:
                return False, f"locked:{max(1, (locked_until - now + 59) // 60)}"
            if self._pin_hash(user_id, pin) == str(row["withdraw_pin_hash"]):
                conn.execute(
                    "UPDATE users SET pin_attempts = 0, pin_locked_until = 0 WHERE user_id = ?",
                    (user_id,),
                )
                return True, "ok"
            attempts = int(row["pin_attempts"] or 0) + 1
            if attempts >= 3:
                conn.execute(
                    "UPDATE users SET pin_attempts = 0, pin_locked_until = ? WHERE user_id = ?",
                    (now + 30 * 60, user_id),
                )
                return False, "locked:30"
            conn.execute(
                "UPDATE users SET pin_attempts = ? WHERE user_id = ?", (attempts, user_id)
            )
            return False, f"wrong:{3 - attempts}"

    def adjust_user_balance(self, user_id: int, mode: str, amount: float) -> float | None:
        """Adjust user balance. mode: 'add', 'set'. Returns new balance or None if user missing."""
        with self._connect() as conn:
            row = conn.execute("SELECT balance_bdt FROM users WHERE user_id = ?", (user_id,)).fetchone()
            if not row:
                return None
            cur = float(row["balance_bdt"] or 0.0)
            new_bal = max(0.0, round(amount if mode == "set" else cur + amount, 4))
            conn.execute("UPDATE users SET balance_bdt = ? WHERE user_id = ?", (new_bal, user_id))
        self._balance_cache[user_id] = (time.monotonic(), new_bal)
        return new_bal

    def get_user_today_otp_count(self, user_id: int) -> int:
        # Today in UTC+6 (BDT)
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        start_of_day = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT COUNT(*) FROM messages
                WHERE created_at >= ?
                  AND (
                      user_id = ?
                      OR (user_id IS NULL AND number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?))
                  )
                """,
                (start_of_day, user_id, user_id),
            ).fetchone()
        return int(row[0]) if row else 0

    def get_user_code_details(self, user_id: int, limit: int = 10, offset: int = 0) -> dict[str, Any]:
        """Admin UserID Lookup: service-wise + number-wise counts, recent SMS."""
        where = """(user_id = ?
                   OR (user_id IS NULL AND number IN
                       (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?)))"""
        with self._connect() as conn:
            svc_rows = conn.execute(
                f"""SELECT COALESCE(NULLIF(source, ''), 'Unknown') AS service,
                           COUNT(*) AS codes, COALESCE(SUM(user_earned_bdt), 0) AS earned
                    FROM messages WHERE {where}
                    GROUP BY service ORDER BY codes DESC LIMIT 15""",
                (user_id, user_id),
            ).fetchall()
            num_rows = conn.execute(
                f"""SELECT number, COUNT(*) AS codes,
                           GROUP_CONCAT(DISTINCT COALESCE(NULLIF(source, ''), 'Unknown')) AS services,
                           MAX(created_at) AS last_at
                    FROM messages WHERE {where}
                    GROUP BY number ORDER BY codes DESC, last_at DESC LIMIT 15""",
                (user_id, user_id),
            ).fetchall()
            sms_rows = conn.execute(
                f"""SELECT id, number, source, message, otp, range_name, provider,
                           user_earned_bdt, created_at
                    FROM messages WHERE {where}
                    ORDER BY id DESC LIMIT ? OFFSET ?""",
                (user_id, user_id, int(limit), int(offset)),
            ).fetchall()
            total = conn.execute(
                f"SELECT COUNT(*) FROM messages WHERE {where}", (user_id, user_id)
            ).fetchone()[0]
        return {
            "services": [dict(r) for r in svc_rows],
            "numbers": [dict(r) for r in num_rows],
            "sms": [dict(r) for r in sms_rows],
            "total": int(total or 0),
        }

    def get_message_by_id(self, message_id: int) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute(
                """SELECT id, number, source, message, otp, range_name, provider,
                          user_id, user_earned_bdt, created_at
                   FROM messages WHERE id = ?""",
                (int(message_id),),
            ).fetchone()
        return dict(row) if row else None

    def get_user_today_work_history(self, user_id: int) -> list[dict[str, Any]]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        start_of_day = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT number, otp, user_earned_bdt, range_name, created_at
                FROM messages
                WHERE created_at >= ?
                  AND (
                      user_id = ?
                      OR (user_id IS NULL AND number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?))
                  )
                ORDER BY id ASC
                """,
                (start_of_day, user_id, user_id),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_today_top_rankers(self, limit: int = 3) -> list[dict[str, Any]]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        start_of_day = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT u.full_name, u.username, COUNT(m.id) AS today_otps
                FROM messages m
                JOIN users u ON u.user_id = m.user_id
                WHERE m.created_at >= ?
                GROUP BY u.user_id
                HAVING today_otps > 0
                ORDER BY today_otps DESC, MAX(m.created_at) ASC
                LIMIT ?
                """,
                (start_of_day, limit),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_earnings_breakdown(self, user_id: int) -> dict[str, Any]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        today_start = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        week_start = today_start - (6 * 86400)
        month_start = int(now_bdt.replace(day=1, hour=0, minute=0, second=0, microsecond=0).timestamp())
        with self._connect() as conn:
            msg_row = conn.execute(
                """
                SELECT
                    SUM(CASE WHEN created_at >= ? THEN 1 ELSE 0 END) AS today_otps,
                    COALESCE(SUM(CASE WHEN created_at >= ? THEN user_earned_bdt ELSE 0 END), 0) AS today_tk,
                    COALESCE(SUM(CASE WHEN created_at >= ? THEN user_earned_bdt ELSE 0 END), 0) AS weekly_tk,
                    COALESCE(SUM(CASE WHEN created_at >= ? THEN user_earned_bdt ELSE 0 END), 0) AS monthly_tk,
                    COALESCE(SUM(user_earned_bdt), 0) AS lifetime_tk
                FROM messages
                WHERE user_id = ?
                   OR (user_id IS NULL AND number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?))
                """,
                (today_start, today_start, week_start, month_start, user_id, user_id),
            ).fetchone()
            wd_row = conn.execute(
                "SELECT COALESCE(SUM(amount_bdt), 0) AS paid_tk FROM withdraw_requests WHERE user_id = ? AND status = 'approved'",
                (user_id,),
            ).fetchone()
        return {
            "today_otps": int(msg_row["today_otps"] or 0) if msg_row else 0,
            "today_tk": round(float(msg_row["today_tk"] or 0.0), 2) if msg_row else 0.0,
            "weekly_tk": round(float(msg_row["weekly_tk"] or 0.0), 2) if msg_row else 0.0,
            "monthly_tk": round(float(msg_row["monthly_tk"] or 0.0), 2) if msg_row else 0.0,
            "lifetime_tk": round(float(msg_row["lifetime_tk"] or 0.0), 2) if msg_row else 0.0,
            "withdrawn_tk": round(float(wd_row["paid_tk"] or 0.0), 2) if wd_row else 0.0,
        }

    def get_user_total_otp_count(self, user_id: int) -> int:
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT COUNT(*) FROM messages
                WHERE user_id = ?
                   OR (user_id IS NULL AND number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = ?))
                """,
                (user_id, user_id),
            ).fetchone()
        return int(row[0]) if row else 0

    def get_daily_user_otp_stats(self, limit: int = 25) -> list[dict[str, Any]]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        today_start = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        yest_start = today_start - 86400
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT
                    u.user_id,
                    u.full_name,
                    u.username,
                    u.balance_bdt,
                    (
                        SELECT COUNT(*) FROM messages m
                        WHERE m.created_at >= ?
                          AND (m.user_id = u.user_id OR (m.user_id IS NULL AND m.number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = u.user_id)))
                    ) AS today_otps,
                    (
                        SELECT COUNT(*) FROM messages m
                        WHERE m.created_at >= ? AND m.created_at < ?
                          AND (m.user_id = u.user_id OR (m.user_id IS NULL AND m.number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = u.user_id)))
                    ) AS yesterday_otps,
                    (
                        SELECT COUNT(*) FROM messages m
                        WHERE (m.user_id = u.user_id OR (m.user_id IS NULL AND m.number IN (SELECT DISTINCT number FROM mk_requests WHERE user_id = u.user_id)))
                    ) AS total_otps
                FROM users u
                ORDER BY today_otps DESC, total_otps DESC, u.last_seen DESC
                LIMIT ?
                """,
                (today_start, yest_start, today_start, limit),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_daily_summary_report(self, day_start: int, day_end: int) -> dict[str, Any]:
        with self._connect() as conn:
            totals = conn.execute(
                """
                SELECT
                    COUNT(*) AS total_otps,
                    COALESCE(SUM(rate_bdt), 0) AS mk_total_bdt,
                    COALESCE(SUM(user_earned_bdt), 0) AS user_total_bdt
                FROM messages
                WHERE created_at >= ? AND created_at < ?
                """,
                (day_start, day_end),
            ).fetchone()
            user_rows = conn.execute(
                """
                SELECT
                    u.user_id,
                    u.full_name,
                    u.username,
                    u.balance_bdt,
                    COUNT(m.id) AS otps,
                    COALESCE(SUM(m.user_earned_bdt), 0) AS earned_bdt,
                    COALESCE(SUM(m.rate_bdt), 0) AS mk_bdt
                FROM messages m
                JOIN users u ON u.user_id = m.user_id
                WHERE m.created_at >= ? AND m.created_at < ?
                GROUP BY u.user_id
                ORDER BY otps DESC, earned_bdt DESC
                """,
                (day_start, day_end),
            ).fetchall()
        mk_tot = round(float(totals["mk_total_bdt"] or 0.0), 2) if totals else 0.0
        usr_tot = round(float(totals["user_total_bdt"] or 0.0), 2) if totals else 0.0
        return {
            "total_otps": int(totals["total_otps"] or 0) if totals else 0,
            "mk_total_bdt": mk_tot,
            "user_total_bdt": usr_tot,
            "profit_bdt": round(mk_tot - usr_tot, 2),
            "users": [dict(r) for r in user_rows],
        }

    def set_custom_user_rate(self, range_code: str, rate_bdt: float | None) -> None:
        code = range_code.strip().upper()
        with self._connect() as conn:
            if rate_bdt is None:
                conn.execute("DELETE FROM custom_user_rates WHERE range_code = ?", (code,))
            else:
                conn.execute(
                    "INSERT INTO custom_user_rates (range_code, rate_bdt) VALUES (?, ?) ON CONFLICT(range_code) DO UPDATE SET rate_bdt = excluded.rate_bdt",
                    (code, round(float(rate_bdt), 4)),
                )
        self._custom_rates_cache = None

    def get_custom_user_rates(self) -> dict[str, float]:
        now_m = time.monotonic()
        if self._custom_rates_cache and (now_m - self._custom_rates_cache[0]) < 600.0:
            return dict(self._custom_rates_cache[1])
        with self._connect() as conn:
            rows = conn.execute("SELECT range_code, rate_bdt FROM custom_user_rates").fetchall()
        res = {str(r["range_code"]): float(r["rate_bdt"]) for r in rows}
        self._custom_rates_cache = (now_m, res)
        return dict(res)

    # -- Service / Country price (MiahSMS format, Prime 2026-12-20) -----
    def _price_map(self, key: str) -> dict:
        try:
            data = json.loads(self.get_setting(key, "{}") or "{}")
        except (ValueError, TypeError):
            return {}
        return data if isinstance(data, dict) else {}

    def set_service_price(self, service: str, rate_bdt: float | None) -> None:
        m = self._price_map("service_prices")
        if rate_bdt is None or rate_bdt <= 0:
            m.pop(service, None)
        else:
            m[service] = {"rate": round(float(rate_bdt), 4), "ts": time.time()}
        self.set_setting("service_prices", json.dumps(m))

    def get_service_price(self, service: str) -> float | None:
        e = self._price_map("service_prices").get(service)
        return float(e["rate"]) if isinstance(e, dict) and e.get("rate") else None

    def set_country_price(self, country: str, rate_bdt: float | None) -> None:
        m = self._price_map("country_prices")
        key = country.strip().upper()
        if rate_bdt is None or rate_bdt <= 0:
            m.pop(key, None)
        else:
            m[key] = {"rate": round(float(rate_bdt), 4), "ts": time.time()}
        self.set_setting("country_prices", json.dumps(m))

    def get_country_price(self, country: str) -> float | None:
        e = self._price_map("country_prices").get(country.strip().upper())
        return float(e["rate"]) if isinstance(e, dict) and e.get("rate") else None

    def get_service_country_price(self, service: str, country: str) -> float | None:
        """Newest of service price / country price wins (PHP format)."""
        cands = []
        e = self._price_map("service_prices").get(service)
        if isinstance(e, dict) and e.get("rate"):
            cands.append((float(e.get("ts") or 0), float(e["rate"])))
        e = self._price_map("country_prices").get(country.strip().upper())
        if isinstance(e, dict) and e.get("rate"):
            cands.append((float(e.get("ts") or 0), float(e["rate"])))
        return max(cands)[1] if cands else None

    def get_effective_user_rate(
        self, range_code: str, default_half_bdt: float, number: str = "",
        service_name: str = "", country_name: str = "",
    ) -> float:
        """Admin-set rate wins: exact range, country name, or country/range
        prefix (e.g. admin set Nigeria = 1.5 tk, stored as 234, so every
        234... number/range from any API pays 1.5 tk)."""
        rc = str(range_code or "").strip().upper()
        rates = self.get_custom_user_rates()
        if rc in rates:
            return rates[rc]
        bare = rc
        for pfx in ("MS:", "SX:", "VX:", "IV:"):
            if bare.startswith(pfx):
                bare = bare[len(pfx):]
                break
        if bare in rates:
            return rates[bare]
        # Service/Country price: newest set wins over country/range-prefix
        # rates; an exact range rate above still wins (documented in UI).
        sc_price = self.get_service_country_price(service_name, country_name) \
            if (service_name or country_name) else None
        if sc_price is not None:
            return sc_price
        # Country-name key, e.g. "NIGERIA" inside an IVAS range name.
        for key, val in rates.items():
            if key.isalpha() and len(key) >= 3 and key in rc:
                return val
        # Longest digit-prefix key matching the number or range.
        digits = "".join(ch for ch in str(number or "") if ch.isdigit())
        range_digits = "".join(ch for ch in bare if ch.isdigit())
        best_len = 0
        best_val: float | None = None
        for key, val in rates.items():
            key_digits = key.rstrip("X")
            if not key_digits.isdigit() or len(key_digits) < 2:
                continue
            if (digits.startswith(key_digits) or range_digits.startswith(key_digits)) and len(key_digits) > best_len:
                best_len = len(key_digits)
                best_val = val
        if best_val is not None:
            return best_val
        return round(default_half_bdt, 2)

    def create_withdraw_request(
        self,
        user_id: int,
        full_name: str,
        username: str | None,
        method: str,
        amount_bdt: float,
        account: str,
    ) -> int:
        now = int(time.time())
        with self._connect() as conn:
            cur = conn.execute(
                """
                INSERT INTO withdraw_requests (user_id, full_name, username, method, amount_bdt, account, status, created_at)
                VALUES (?, ?, ?, ?, ?, ?, 'pending', ?)
                """,
                (user_id, full_name, username, method, round(float(amount_bdt), 2), account, now),
            )
            return int(cur.lastrowid)

    def get_withdraw_request(self, req_id: int) -> dict[str, Any] | None:
        with self._connect() as conn:
            row = conn.execute("SELECT * FROM withdraw_requests WHERE id = ?", (req_id,)).fetchone()
        return dict(row) if row else None

    def resolve_withdraw_request(self, req_id: int, status: str) -> bool:
        now = int(time.time())
        with self._connect() as conn:
            cur = conn.execute(
                "UPDATE withdraw_requests SET status = ?, resolved_at = ? WHERE id = ? AND status = 'pending'",
                (status, now, req_id),
            )
            return cur.rowcount > 0

    def list_withdraw_requests(self, status: str | None = None, limit: int = 20) -> list[dict[str, Any]]:
        with self._connect() as conn:
            if status:
                rows = conn.execute(
                    "SELECT * FROM withdraw_requests WHERE status = ? ORDER BY id DESC LIMIT ?",
                    (status, limit),
                ).fetchall()
            else:
                rows = conn.execute(
                    "SELECT * FROM withdraw_requests ORDER BY id DESC LIMIT ?",
                    (limit,),
                ).fetchall()
        return [dict(r) for r in rows]

    def list_user_withdraw_requests(self, user_id: int, limit: int = 10) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT * FROM withdraw_requests WHERE user_id = ? ORDER BY id DESC LIMIT ?",
                (int(user_id), int(limit)),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_user_assigned_numbers(self, user_id: int) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute(
                """SELECT number, range_name, assigned_at, has_received_sms
                   FROM numbers WHERE assigned_to = ? AND status = 'assigned'
                   ORDER BY assigned_at DESC LIMIT 15""",
                (int(user_id),),
            ).fetchall()
        return [dict(r) for r in rows]

    def get_withdraw_totals(self) -> dict[str, Any]:
        bdt = datetime.timezone(datetime.timedelta(hours=6))
        now_bdt = datetime.datetime.now(bdt)
        today_start = int(now_bdt.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
        month_start = int(now_bdt.replace(day=1, hour=0, minute=0, second=0, microsecond=0).timestamp())
        with self._connect() as conn:
            row = conn.execute(
                """
                SELECT
                    SUM(CASE WHEN status = 'pending' THEN 1 ELSE 0 END) AS pending_count,
                    COALESCE(SUM(CASE WHEN status = 'pending' THEN amount_bdt ELSE 0 END), 0) AS pending_bdt,
                    COALESCE(SUM(CASE WHEN status = 'approved' AND COALESCE(resolved_at, created_at) >= ? THEN amount_bdt ELSE 0 END), 0) AS today_paid_bdt,
                    COALESCE(SUM(CASE WHEN status = 'approved' AND COALESCE(resolved_at, created_at) >= ? THEN amount_bdt ELSE 0 END), 0) AS month_paid_bdt,
                    COALESCE(SUM(CASE WHEN status = 'approved' THEN amount_bdt ELSE 0 END), 0) AS all_paid_bdt
                FROM withdraw_requests
                """,
                (today_start, month_start),
            ).fetchone()
        return {
            "pending_count": int(row["pending_count"] or 0) if row else 0,
            "pending_bdt": round(float(row["pending_bdt"] or 0.0), 2) if row else 0.0,
            "today_paid_bdt": round(float(row["today_paid_bdt"] or 0.0), 2) if row else 0.0,
            "month_paid_bdt": round(float(row["month_paid_bdt"] or 0.0), 2) if row else 0.0,
            "all_paid_bdt": round(float(row["all_paid_bdt"] or 0.0), 2) if row else 0.0,
        }

    def get_country_success_rates(self, hours: int = 24, limit: int = 25) -> list[dict[str, Any]]:
        """Return per-range taken count, OTP success count, and conversion % for the last N hours."""
        cutoff = int(time.time()) - (hours * 3600)
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT range_code,
                       MAX(country) AS country,
                       MAX(provider) AS provider,
                       COUNT(*) AS taken,
                       SUM(CASE WHEN status IN ('success', 'multiple') THEN 1 ELSE 0 END) AS otps
                FROM mk_requests
                WHERE created_at >= ? AND range_code != ''
                GROUP BY range_code
                ORDER BY taken DESC, otps DESC
                LIMIT ?
                """,
                (cutoff, limit),
            ).fetchall()
        out: list[dict[str, Any]] = []
        for r in rows:
            taken = int(r["taken"] or 0)
            otps = int(r["otps"] or 0)
            pct = round((otps * 100.0 / taken), 1) if taken > 0 else 0.0
            out.append({
                "range_code": str(r["range_code"]),
                "country": str(r["country"] or r["range_code"]),
                "provider": str(r["provider"] or "mk"),
                "taken": taken,
                "otps": otps,
                "rate_pct": pct,
            })
        return out

    def find_dead_ranges(self, min_taken: int = 35, hours: int = 12) -> list[dict[str, Any]]:
        """Return unhidden ranges that have >= min_taken numbers with 0 OTPs in the last N hours."""
        cutoff = int(time.time()) - (hours * 3600)
        hidden = self.get_hidden_ranges()
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT range_code,
                       MAX(country) AS country,
                       MAX(provider) AS provider,
                       COUNT(*) AS taken,
                       SUM(CASE WHEN status IN ('success', 'multiple') THEN 1 ELSE 0 END) AS otps
                FROM mk_requests
                WHERE created_at >= ? AND range_code != ''
                GROUP BY range_code
                HAVING COUNT(*) >= ?
                   AND SUM(CASE WHEN status IN ('success', 'multiple') THEN 1 ELSE 0 END) = 0
                """,
                (cutoff, min_taken),
            ).fetchall()
        dead: list[dict[str, Any]] = []
        for r in rows:
            rc = str(r["range_code"])
            prov = str(r["provider"] or "mk")
            pref = "MS:" if prov == "miahsms" else ("SX:" if prov == "stex" else ("VX:" if prov == "voltx" else ""))
            target_code = f"{pref}{rc}" if pref and not rc.startswith(pref) else rc
            if rc in hidden or target_code in hidden:
                continue
            dead.append({
                "range_code": rc,
                "hide_code": target_code,
                "country": str(r["country"] or rc),
                "provider": prov,
                "taken": int(r["taken"] or 0),
            })
        return dead
