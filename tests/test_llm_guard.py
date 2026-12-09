"""Usage guard: when to stop calling an account."""

import time

from theoremmap import llm


def info(five, seven, status="allowed"):
    now = time.time()
    return {"status": status, "resetsAt": now + 100, "unifiedWindows": {
        "five_hour": {"utilization": five, "resetsAt": now + 100},
        "seven_day": {"utilization": seven, "resetsAt": now + 1000}}}


def test_blocked_until():
    assert llm._blocked_until({}) == 0
    assert llm._blocked_until(info(0.5, 0.5)) == 0
    assert llm._blocked_until(info(0.99, 0.5)) > time.time()
    assert llm._blocked_until(info(0.5, 0.99)) > time.time() + 500
    assert llm._blocked_until(info(0.1, 0.1, status="rejected")) > time.time()


def test_pick_first_account_with_room(monkeypatch):
    monkeypatch.setattr(llm, "ACCOUNTS", ["", "/acct2"])
    monkeypatch.setattr(llm, "_usage", {"": info(0.99, 0.4), "/acct2": info(0.2, 0.1)})
    assert llm._pick_account() == "/acct2"
