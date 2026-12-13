"""One table across projects, every number measured the same way.

Reads each project's existing outputs (graph, compression attempts, prune
summary, drift, evals) and the matched-pair tables. Nothing here calls a
model or Lean.
"""

from __future__ import annotations

import json
import random
import statistics as st
from pathlib import Path

from .audit import audit, load_graph

PROJECTS = [  # stem, label, written by
    ("erdos1051", "Erdős #1051 (Seed-Prover)", "AI"),
    ("imo2025", "IMO 2025 (Seed-Prover)", "AI"),
    ("aristotle-imo2025", "IMO 2025 (Aristotle)", "AI"),
    ("strongpnt", "Strong PNT (Gauss)", "AI"),
    ("pntplus", "PrimeNumberTheoremAnd", "people"),
    ("human-imo2025p1", "IMO 2025 P1 (compfiles)", "people"),
]


def _compress_stats(out: Path, stem: str, k: int = 40, seed: int = 0) -> dict | None:
    f = out / f"{stem}-compress" / "attempts.jsonl"
    if not f.exists():
        return None
    old, best = {}, {}
    for line in f.read_text().splitlines():
        a = json.loads(line)
        if a["old_lines"]:
            old[a["decl"]] = a["old_lines"]
        if a["accepted"] and a["old_lines"] and (a["decl"] not in best or a["new_lines"] < best[a["decl"]]["new_lines"]):
            best[a["decl"]] = a
    top = sorted(old, key=lambda n: -old[n])[:k]
    if not top:
        return None
    cuts = [1 - best[n]["new_lines"] / best[n]["old_lines"] if n in best else 0.0 for n in top]
    rng = random.Random(seed)
    boots = sorted(st.median(rng.choice(cuts) for _ in cuts) for _ in range(2000))
    return {"n": len(top), "accepted": sum(n in best for n in top), "median_cut": st.median(cuts),
            "interval": [boots[50], boots[1949]], "median_length": st.median(old[n] for n in top)}


def build(out: Path) -> dict:
    rows = []
    for stem, label, who in PROJECTS:
        g = out / f"{stem}.json"
        if not g.exists():
            continue
        r = audit(load_graph(g))
        thms = [n for n, d in r.nodes.items() if d["kind"] == "theorem"]
        row = {"stem": stem, "label": label, "written_by": who, "declarations": len(r.nodes),
               "theorems": len(thms),
               "duplicate_share": sum("duplicate_statement" in r.flags[n] for n in thms) / max(1, len(thms)),
               "long_proof_share": sum("long_proof" in r.flags[n] for n in thms) / max(1, len(thms)),
               "compress": _compress_stats(out, stem)}
        for p in ("pruned3", "pruned2", "pruned"):
            s = out / f"{stem}-{p}" / "summary.json"
            if s.exists():
                j = json.loads(s.read_text())
                if j.get("accepted"):
                    row["project_lines"] = j["lines"]
                    row["deleted"] = len(j.get("deleted", []))
                    row["merged"] = len(j.get("merged", {}))
                break
        for suffix in ("-judge-sonnet", ""):
            e = out / f"{stem}-evals{suffix}.json"
            if e.exists():
                j = json.loads(e.read_text())
                row["evals"] = {k: v for k, v in j.items() if k in (
                    "full: real accepted", "full: mutants rejected", "full: decoy rejected (control)", "mechanical_pass")}
                row["evals"]["judge"] = "sonnet" if suffix else "opus"
                break
        d = out / f"{stem}-drift.json"
        if d.exists():
            row["drift"] = json.loads(d.read_text()).get("report", {}).get("verdicts")
        rows.append(row)
    pairs = {}
    for f in sorted(out.glob("pairs-*.json")):
        pairs[f.stem.removeprefix("pairs-")] = json.loads(f.read_text())
    return {"projects": rows, "pairs": pairs}
