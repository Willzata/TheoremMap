"""LLM calls through the Claude Code CLI (`claude -p`), on the user's
subscription. Every response is cached in SQLite by a hash of its inputs, so
an interrupted run resumes without repeating calls.
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
import subprocess
import tempfile
import threading
import time
from pathlib import Path

CACHE = Path(__file__).resolve().parent.parent / "out" / "llm-cache.sqlite"
_lock = threading.Lock()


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
        "claude", "-p", prompt, "--output-format", "json", "--tools", "",
        "--no-session-persistence", "--strict-mcp-config", "--system-prompt", system,
    ]
    if model:
        cmd += ["--model", model]
    # Run outside the repo so no project CLAUDE.md or settings leak in.
    r = subprocess.run(cmd, cwd=tempfile.gettempdir(), capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"claude -p failed: {r.stderr[-2000:] or r.stdout[-2000:]}")
    out = json.loads(r.stdout)
    if out.get("is_error"):
        raise RuntimeError(f"claude -p error: {out.get('result')}")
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
