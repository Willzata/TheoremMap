"""Stage 4: group declarations into topics and name each topic.

Groups come from the graph (Louvain, `Graph.communities`), not from the
model. The model only names a group from its members' existing summaries.
Groups smaller than `min_size` are pooled as "other".
"""

from __future__ import annotations

import json
import re
from collections import defaultdict

from .audit import Report
from .llm import ask, loads

SYSTEM = """You name a group of related results from one formal proof.
You get short summaries of the group's most important members.
Reply with one ```json block: {"title": "<at most 6 words, plain English>",
"summary": "<one sentence: what this group establishes and what it is for>"}.
Use only what the summaries say. Write any formula as LaTeX inside $...$."""


def clusters(r: Report, cards: dict, min_size: int = 5, model: str | None = None, workers: int = 4) -> dict:
    from concurrent.futures import ThreadPoolExecutor

    comm = r.graph.communities()
    groups: dict[int, list[str]] = defaultdict(list)
    for n, c in comm.items():
        groups[c].append(n)
    big = sorted((g for g in groups.values() if len(g) >= min_size), key=len, reverse=True)
    other = sorted(n for g in groups.values() if len(g) < min_size for n in g)

    def name(members: list[str]) -> dict:
        top = sorted(members, key=lambda n: -r.blast[n])[:25]
        lines = [f"- {n}: {cards[n]['intuition']}" for n in top if n in cards and cards[n].get("intuition")]
        if not lines:
            return {"title": f"Group of {len(members)}", "summary": ""}
        reply = ask("\n".join(lines), SYSTEM, model)
        blocks = re.findall(r"```json\s*\n(.*?)```", reply, re.S) or re.findall(r"\{.*\}", reply, re.S)
        try:
            j = loads(blocks[-1])
            return {"title": j.get("title", ""), "summary": j.get("summary", "")}
        except (IndexError, json.JSONDecodeError):
            return {"title": f"Group of {len(members)}", "summary": ""}

    with ThreadPoolExecutor(max_workers=workers) as pool:
        names = list(pool.map(name, big))
    out = {"clusters": [], "of": {}}
    for i, (members, nm) in enumerate(zip(big, names)):
        out["clusters"].append({"id": i, "size": len(members), **nm})
        for n in members:
            out["of"][n] = i
    if other:
        k = len(big)
        out["clusters"].append({"id": k, "size": len(other), "title": "Other",
                                "summary": "Small groups and declarations with few links to the rest."})
        for n in other:
            out["of"][n] = k
    return out


def nmi(a: list, b: list) -> float:
    """Normalised mutual information of two labelings of the same items.

    I(A;B) = Σ p(x,y) log(p(x,y) / (p(x) p(y))) measures how much knowing an
    item's label in A tells you about its label in B. Dividing by the mean of
    the two entropies gives 0 for unrelated labelings and 1 for identical
    ones (up to renaming).
    """
    import math
    from collections import Counter

    n = len(a)
    pa, pb, pab = Counter(a), Counter(b), Counter(zip(a, b))
    mi = sum(c / n * math.log(c * n / (pa[x] * pb[y])) for (x, y), c in pab.items())
    ha = -sum(c / n * math.log(c / n) for c in pa.values())
    hb = -sum(c / n * math.log(c / n) for c in pb.values())
    return mi / ((ha + hb) / 2) if ha + hb else 1.0
