"""LLM calls through the Claude Code CLI (`claude -p`), on the user's
subscription. Every response is cached in SQLite by a hash of its inputs, so
an interrupted run resumes without repeating calls.

Usage guard: every call reports the subscription's 5-hour and 7-day usage
(a `rate_limit_event` in the stream). Before each call, if every account is
at or above THEOREMMAP_MAX_UTIL (default 0.95) in some window, the call waits
until that window resets instead of running into the limit.

Several subscriptions: set THEOREMMAP_CLAUDE_CONFIG_DIRS to a colon-separated
list of Claude config directories, each logged in to a different account
(`CLAUDE_CONFIG_DIR=<dir> claude` then `/login`). Calls use the first
account with room left. An empty entry means the default config.
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
import sqlite3
import subprocess
import tempfile
import threading
import time
from pathlib import Path

CACHE = Path(__file__).resolve().parent.parent / "out" / "llm-cache.sqlite"
_lock = threading.Lock()
MAX_UTIL = float(os.environ.get("THEOREMMAP_MAX_UTIL", "0.95"))
ACCOUNTS = os.environ.get("THEOREMMAP_CLAUDE_CONFIG_DIRS", "").split(":")
_usage: dict[str, dict] = {}  # account -> latest rate_limit_info


def _blocked_until(info: dict) -> float:
    """Unix time until which this account should not be used (0 if usable)."""
    if not info:
        return 0
    now = time.time()
    until = 0.0
    windows = info.get("unifiedWindows") or {}
    for w in windows.values():
        if w.get("utilization", 0) >= MAX_UTIL and w.get("resetsAt", 0) > now:
            until = max(until, w["resetsAt"])
    if info.get("status") == "rejected" and info.get("resetsAt", 0) > now:
        until = max(until, info["resetsAt"])
    return until


def _pick_account() -> str:
    """First account with room left; if none, sleep until the earliest reset."""
    while True:
        with _lock:
            blocked = {a: _blocked_until(_usage.get(a, {})) for a in ACCOUNTS}
        for a in ACCOUNTS:
            if not blocked[a]:
                return a
        wake = min(blocked.values()) + 60
        print(f"[llm] usage at or above {MAX_UTIL:.0%} on every account; waiting until "
              f"{time.strftime('%H:%M', time.localtime(wake))}", file=sys.stderr, flush=True)
        # Short steps against the wall clock (one long time.sleep does not
        # advance while the Mac sleeps), and a tiny probe every 10 minutes:
        # windows can reset earlier than the last reported reset time.
        last_probe = time.time()
        while time.time() < wake:
            time.sleep(60)
            if time.time() - last_probe >= 600:
                last_probe = time.time()
                for a in ACCOUNTS:
                    _run(["claude", "-p", "--output-format", "stream-json", "--verbose", "--tools", "",
                          "--no-session-persistence", "--strict-mcp-config"], a, 120, "ok")
                with _lock:
                    if any(not _blocked_until(_usage.get(a, {})) for a in ACCOUNTS):
                        break


def _run(cmd: list[str], account: str, timeout: int, prompt: str = "") -> tuple[dict | None, str]:
    env = dict(os.environ)
    if account:
        env["CLAUDE_CONFIG_DIR"] = account
    # The prompt goes on stdin: as an argument, one starting with "-" is read
    # as an option, and long prompts can exceed the argument length limit.
    r = subprocess.run(cmd, cwd=tempfile.gettempdir(), capture_output=True, text=True,
                       timeout=timeout, env=env, input=prompt)
    result = None
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except json.JSONDecodeError:
            continue
        if j.get("type") == "rate_limit_event":
            with _lock:
                _usage[account] = j.get("rate_limit_info") or {}
        elif j.get("type") == "result":
            result = j
    if r.returncode != 0 and result is None:
        return None, r.stderr[-2000:] or r.stdout[-2000:]
    if result is None:
        return None, r.stdout[-2000:]
    if result.get("is_error"):
        return None, str(result.get("result"))
    return result, ""


def usage() -> dict[str, dict]:
    """Current usage of every account (one tiny uncached call each)."""
    for a in ACCOUNTS:
        _run(["claude", "-p", "--output-format", "stream-json", "--verbose", "--tools", "",
              "--no-session-persistence", "--strict-mcp-config"], a, 120, "ok")
    return {a or "default": _usage.get(a, {}) for a in ACCOUNTS}


def _db() -> sqlite3.Connection:
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(CACHE, check_same_thread=False)
    db.execute(
        "create table if not exists calls (key text primary key, model text, system text,"
        " prompt text, response text, meta text, created real)"
    )
    return db


def ask(prompt: str, system: str, model: str | None = None, timeout: int = 900) -> str:
    key = hashlib.sha256(json.dumps([model, system, prompt]).encode()).hexdigest()
    with _lock:
        db = _db()
        row = db.execute("select response from calls where key = ?", (key,)).fetchone()
        db.close()
    if row:
        return row[0]
    cmd = [
        "claude", "-p", "--output-format", "stream-json", "--verbose", "--tools", "",
        "--no-session-persistence", "--strict-mcp-config", "--system-prompt", system,
    ]
    if model:
        cmd += ["--model", model]
    # Run outside the repo so no project CLAUDE.md or settings leak in.
    # Retries with backoff cover transient failures; the usage guard in
    # _pick_account covers subscription limits.
    err = ""
    for attempt in range(6):
        if attempt:
            time.sleep(min(600, 30 * 2 ** (attempt - 1)))
        account = _pick_account()
        try:
            out, err = _run(cmd, account, timeout, prompt)
        except subprocess.TimeoutExpired:
            out, err = None, "timeout"
        if out is not None:
            break
    else:
        raise RuntimeError(f"claude -p failed after retries: {err}")
    text = out["result"]
    meta = {k: out.get(k) for k in ("duration_ms", "total_cost_usd", "modelUsage")}
    with _lock:
        db = _db()
        db.execute(
            "insert or replace into calls values (?,?,?,?,?,?,?)",
            (key, model, system, prompt, text, json.dumps(meta), time.time()),
        )
        db.commit()
        db.close()
    return text


def loads(text: str):
    """json.loads for model replies containing LaTeX.

    Models often write `\\operatorname` or `\\frac` with a single backslash
    inside JSON strings. The first is invalid JSON; the second is silently
    read as a form feed plus "rac"; `\\{` is invalid. Doubling every lone
    backslash not followed by a quote, slash or backslash keeps the LaTeX
    intact (a JSON escape like \\n then reads as the two characters, which is
    harmless here).
    """
    import re

    return json.loads(re.sub(r"(?<!\\)\\(?=[^\"\\/])", r"\\\\", text))
