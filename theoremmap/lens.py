"""Concept lens: where does a named mathematical idea sit in a proof?

A concept (concepts.json) is a question plus two patterns, one for Lean
names and one for summary text. The lens

1. finds candidate results by those patterns;
2. measures precision: an AI judge answers the concept's question for a
   random sample of candidates (with a 95% interval), and the same judge
   checks a random sample of non-candidates, to estimate what the patterns
   miss;
3. measures position: how many steps from the main result the nearest
   member is, and what share of everything the main result uses rests on
   at least one member (depends on it, directly or not).

Patterns find; the judge measures how well they find. Neither decides
whether the idea is new.
"""

from __future__ import annotations

import json
import math
import random
import re
from collections import deque
from pathlib import Path

from .audit import Report
from .llm import ask, loads

JUDGE = """You check whether a result from a formal proof uses a given mathematical idea.
You get the idea as a yes/no question, and the result's Lean statement and plain-English summary.
Reply with one ```json block: {"answer": "yes" | "no", "reason": "<one short sentence>"}."""


def wilson(k: int, n: int) -> tuple[float, float]:
    if not n:
        return 0.0, 1.0
    z, p = 1.96, k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return max(0.0, c - h), min(1.0, c + h)


def _judge(concept: dict, node: dict, card: dict, model: str | None) -> bool | None:
    text = (f"Question: {concept['question']}\n\nLean statement:\n{node['type'][:1500]}\n\n"
            f"Summary: {card.get('intuition', '')} {card.get('idea', '')}")
    reply = ask(text, JUDGE, model)
    m = re.findall(r"```json\s*\n(.*?)```", reply, re.S)
    try:
        return loads(m[-1])["answer"].strip().lower() == "yes"
    except (IndexError, KeyError, ValueError, AttributeError):
        return None


def lens(r: Report, cards: dict, concept: dict, root: str, sample: int = 20, model: str | None = None,
         seed: int = 0) -> dict:
    name_rx = re.compile(concept["names"])
    sum_rx = re.compile(concept["summaries"], re.I)
    members = sorted(n for n in r.nodes
                     if name_rx.search(n) or (n in cards and sum_rx.search(
                         f"{cards[n].get('intuition', '')} {cards[n].get('idea', '')}")))
    mset = set(members)

    # distance (dependency steps) from the main result to every result
    dist = {root: 0}
    q = deque([root])
    while q:
        u = q.popleft()
        for v in r.graph.deps[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    upstream = set(dist) - {root}
    reached = [dist[m] for m in members if m in dist]
    # results the main result uses that rest on at least one member
    rests = {u for u in upstream if u in mset or r.graph.upstream(u) & mset}

    rng = random.Random(seed)
    with_card = [n for n in members if n in cards]
    others = [n for n in r.nodes if n not in mset and n in cards]
    pos_s = rng.sample(with_card, min(sample, len(with_card)))
    neg_s = rng.sample(others, min(sample, len(others)))
    pos = [v for v in (_judge(concept, r.nodes[n], cards[n], model) for n in pos_s) if v is not None]
    neg = [v for v in (_judge(concept, r.nodes[n], cards[n], model) for n in neg_s) if v is not None]
    return {
        "concept": concept["title"],
        "members": members,
        "count": len(members),
        "share_of_results": len(members) / max(1, len(r.nodes)),
        "nearest_to_main": min(reached) if reached else None,
        "used_by_main": len(set(members) & upstream),
        "share_of_main_resting_on_it": len(rests) / max(1, len(upstream)),
        "precision": {"yes": sum(pos), "n": len(pos), "interval": wilson(sum(pos), len(pos))},
        "missed_in_others": {"yes": sum(neg), "n": len(neg), "interval": wilson(sum(neg), len(neg))},
    }
