"""miniCTX-v2: Seed-Prover's proofs against the human proofs of the same theorems.

Seed-Prover published one file per theorem: the human-written context, then
`/- Start of proof attempt -/`, then its proof (helper lemmas and the final
theorem). The miniCTX-v2 dataset (l3lab/miniCTX-v2) holds the human proof of
each theorem from the upstream project. Both are counted with the same token
counter. The AI size is the attempt section minus the theorem statement, so it
includes helper lemmas and their statements. Not re-checked here: these are
the files as published.
"""

from __future__ import annotations

import ast
import json
import os
import re
import statistics as st
from pathlib import Path

from .measure import strip_comments, tokens

MARK = "/- Start of proof attempt -/"


def _field(v):
    return ast.literal_eval(v) if isinstance(v, str) else v


def human_proofs(dataset: Path) -> dict[str, dict]:
    out = {}
    for f in sorted(dataset.glob("minictx-*/*.jsonl")):
        for line in f.read_text().splitlines():
            r = json.loads(line)
            pm = _field(r["proofMetadata"])
            if pm.get("hasProof"):
                out[r["theoremName"]] = {"project": f.stem, "statement": r["theoremStatement"], "proof": pm["proof"],
                                         "created": _field(r["theoremCreated"])["date"]}
    return out


def run(seed_dir: Path, dataset: Path) -> dict:
    hum = human_proofs(dataset)
    by_suffix = {}
    for name in hum:
        by_suffix.setdefault(name.split(".")[-1], []).append(name)
    rows, unmatched = [], []
    for f in sorted(seed_dir.glob("*/*.lean")):
        name = f.stem
        cands = [name] if name in hum else [n for n in hum if n.endswith("." + name)] or by_suffix.get(name.split(".")[-1], [])
        cands = [c for c in cands if hum[c]["project"] == f.parent.name] or cands
        if len(cands) != 1:
            unmatched.append(f"{f.parent.name}/{name}")
            continue
        h = hum[cands[0]]
        attempt = f.read_text().split(MARK, 1)[1]
        code = strip_comments(attempt)
        ai = max(1, tokens(attempt) - tokens(h["statement"]))
        rows.append({"theorem": cands[0], "project": f.parent.name, "created": h["created"],
                     "human_tokens": max(1, tokens(h["proof"])), "ai_tokens": ai,
                     "ai_lemmas": len(re.findall(r"^\s*(?:theorem|lemma)\s", code, re.M)),
                     "ai_search_left": len(re.findall(r"(?<![\w.])(?:exact|apply|rw|simp)\?", code)),
                     "ai_native_decide": len(re.findall(r"(?<![\w.])native_decide\b", code))})
    ratios = [r["ai_tokens"] / r["human_tokens"] for r in rows]
    per_project = {}
    for p in sorted({r["project"] for r in rows}):
        rs = [r for r in rows if r["project"] == p]
        per_project[p] = {"n": len(rs), "median_ratio": st.median(r["ai_tokens"] / r["human_tokens"] for r in rs),
                          "ai_shorter": sum(r["ai_tokens"] < r["human_tokens"] for r in rs)}
    return {"n": len(rows), "unmatched": unmatched,
            "median_ratio": st.median(ratios),
            "quartiles": st.quantiles(ratios, n=4),
            "ai_shorter": sum(x < 1 for x in ratios),
            "with_search_left": sum(r["ai_search_left"] > 0 for r in rows),
            "with_native_decide": sum(r["ai_native_decide"] > 0 for r in rows),
            "per_project": per_project, "rows": rows}


if __name__ == "__main__":
    t = Path(os.path.expanduser("~/prooflens-targets"))
    res = run(t / "Seed-Prover/SeedProver/miniCTX-v2", t / "miniCTX-v2")
    Path("out/minictx-pairs.json").write_text(json.dumps(res, indent=1))
    print({k: v for k, v in res.items() if k not in ("rows", "unmatched", "per_project")})
    print("unmatched", len(res["unmatched"]), res["unmatched"][:8])
    for p, v in res["per_project"].items():
        print(f"  {p:12} n {v['n']:3}  median AI/human {v['median_ratio']:.1f}x  AI shorter {v['ai_shorter']}")
