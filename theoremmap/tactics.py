"""Tactic profile of matched pairs: which tactics each writer uses on the same problems.

Counted from source with comments removed; no model. Rates are per 1,000
tokens so long and short proofs compare. `nlinarith`/`linarith` hint terms are
the comma-separated items inside the brackets that follow the tactic.
"""

from __future__ import annotations

import json
import os
import re
from collections import Counter
from pathlib import Path

from .measure import strip_comments, tokens

TACTICS = ["simp", "simp_all", "omega", "linarith", "nlinarith", "norm_num", "ring", "ring_nf",
           "field_simp", "positivity", "aesop", "decide", "native_decide", "polyrith", "gcongr",
           "interval_cases", "rcases", "obtain", "induction", "calc", "exact", "apply", "rw",
           "by_contra", "push_cast", "norm_cast", "exact_mod_cast", "grind", "bound",
           "linear_combination", "constructor", "intro", "use", "refine"]
# Closing procedures: they search for the proof of a goal rather than state a step.
AUTOMATION = {"simp", "simp_all", "omega", "linarith", "nlinarith", "norm_num", "field_simp",
              "positivity", "aesop", "decide", "native_decide", "polyrith", "grind", "bound"}


def _hint_terms(code: str) -> list[int]:
    out = []
    for m in re.finditer(r"(?<![\w.])n?linarith\s*\[", code):
        depth, i = 1, m.end()
        while i < len(code) and depth:
            depth += {"[": 1, "]": -1}.get(code[i], 0)
            i += 1
        inner, d, n = code[m.end(): i - 1], 0, 1
        for ch in inner:
            d += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(ch, 0)
            n += ch == "," and d == 0
        out.append(n if inner.strip() else 0)
    return out


def profile(paths: list[Path]) -> dict:
    code = "\n".join(strip_comments(p.read_text()) for p in paths)
    tok = sum(tokens(p.read_text()) for p in paths)
    counts = Counter({t: len(re.findall(rf"(?<![\w.']){re.escape(t)}(?![\w'?!])", code)) for t in TACTICS})
    total = sum(counts.values())
    hints = _hint_terms(code)
    return {"tokens": tok, "per_1k": {t: round(1000 * c / tok, 2) for t, c in counts.items()},
            "automation_share": sum(counts[t] for t in AUTOMATION) / max(1, total),
            "nlinarith_calls": len(hints), "hint_terms_mean": sum(hints) / max(1, len(hints)),
            "hint_terms_max": max(hints, default=0)}


def pairs(targets: Path) -> dict:
    t = targets
    imo = {"Seed-Prover": [t / f"imo2025/IMO2025/{p}.lean" for p in ("P1", "P3", "P4", "P5")],
           "Aristotle": [t / f"harmonic-imo2025/HarmonicLean/IMO2025{p}.lean" for p in ("P1", "P3", "P4", "P5")],
           "human (compfiles)": [t / f"compfiles/Compfiles/Imo2025{p}.lean" for p in ("P1", "P3", "P4", "P5")]}
    put = [f"{s}{i}" for s in "AB" for i in range(1, 7) if f"{s}{i}" != "A5"]  # Seed-Prover has no A5
    putnam = {"Seed-Prover 1.5": [t / f"seed-putnam2025/Putnam2025/Putnam2025/putnam_2025_{p.lower()}.lean" for p in put],
              "AxiomProver": [t / f"axiom-putnam2025/Putnam2025/{p}/solution.lean" for p in put],
              "Numina agent": [t / f"numina-putnam2025/NuminaPutnam2025/putnam_2025_{p.lower()}.lean" for p in put]}
    return {"imo2025": {w: profile(ps) for w, ps in imo.items()},
            "putnam2025": {w: profile(ps) for w, ps in putnam.items()}}


if __name__ == "__main__":
    res = pairs(Path(os.path.expanduser("~/prooflens-targets")))
    Path("out/tactics-pairs.json").write_text(json.dumps(res, indent=1))
    for set_, ws in res.items():
        print(set_)
        for w, p in ws.items():
            top = sorted(p["per_1k"].items(), key=lambda kv: -kv[1])[:8]
            print(f"  {w:18} auto {p['automation_share']:.0%}  nlinarith calls {p['nlinarith_calls']:4} "
                  f"hints mean {p['hint_terms_mean']:.1f} max {p['hint_terms_max']:3}  top/1k {top}")
