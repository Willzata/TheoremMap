"""Blueprint drift: does each Lean declaration state what its blueprint says?

A Lean Blueprint tags each LaTeX statement with the Lean declaration meant to
formalise it (`\\lean{name}`). Lean checks the declaration's proof, not that it
matches the blueprint. When an AI writes the Lean, the two can drift apart.

For every tagged declaration a judge model compares the Lean statement with
the blueprint text and classifies the relationship. Two controls show the
judge can tell them apart:
  decoy    the Lean statement against a *different* declaration's blueprint
           (must not be "same")
  planted  the real blueprint against a mutated Lean statement
           (must not be "same")
"""

from __future__ import annotations

import json
import random
import re
from pathlib import Path

from . import llm
from .audit import Report
from .evals import mutants, statement
from .summarize import strip_comments
from .verify import decl_text

DRIFT = """You compare a statement from a project's human-written blueprint (LaTeX) with the Lean 4 declaration tagged as its formalisation.
Classify how the Lean relates to the blueprint:
  "same": the same mathematical claim (or definition), up to notation, naming, coercions and standard Lean conventions.
  "lean_stronger": the Lean implies the blueprint but not conversely (weaker hypotheses, or a stronger or more general conclusion).
  "lean_weaker": the blueprint implies the Lean but not conversely (extra hypotheses, a special case, or a weaker conclusion).
  "different": neither implies the other, or they are about different things.
  "unclear": the blueprint is too informal to compare.
Reply with one ```json block: {"verdict": "...", "reason": "<one sentence naming the exact difference, or empty>"}."""

VERDICTS = ("same", "lean_stronger", "lean_weaker", "different", "unclear")


def lean_side(project: Path, report: Report, name: str) -> str:
    d = report.nodes[name]
    if d["kind"] == "theorem":
        stmt = statement(d["binders"], d["conclusion"]) if d["binders"] else d["type"]
        return f"theorem {name} {stmt}"
    src = strip_comments(decl_text(project, d["module"], d["start_line"], d["end_line"])).strip()
    return src[:3000]


def judge(lean: str, blueprint: str, model: str | None) -> dict:
    reply = llm.ask(f"Blueprint statement:\n{blueprint}\n\nLean declaration:\n```lean\n{lean}\n```", DRIFT, model=model)
    for b in reversed(re.findall(r"```json\s*\n(.*?)```", reply, re.S)):
        try:
            j = json.loads(b)
            v = j.get("verdict")
            return {"verdict": v if v in VERDICTS else None, "reason": j.get("reason", "")}
        except json.JSONDecodeError:
            continue
    return {"verdict": None, "reason": "unparsable judge reply"}


def run(project: Path, report: Report, bp: dict[str, dict], model: str | None, workers: int,
        controls: int, seed: int) -> dict:
    from concurrent.futures import ThreadPoolExecutor

    project = project.resolve()
    names = sorted(n for n in bp if n in report.nodes)
    rng = random.Random(seed)
    ctl = rng.sample(names, min(controls, len(names)))
    thm_ctl = [n for n in ctl if report.nodes[n]["kind"] == "theorem" and report.nodes[n]["binders"]]

    def real(n):
        return n, judge(lean_side(project, report, n), bp[n]["statement"], model)

    def decoy(n):
        other = rng_for(n).choice([m for m in names if bp[m]["statement"] != bp[n]["statement"]])
        return n, {"other": other, **judge(lean_side(project, report, n), bp[other]["statement"], model)}

    def planted(n):
        d = report.nodes[n]
        muts = mutants(d, rng_for(n), k=1)
        if not muts:
            return n, None
        return n, {"mutant": muts[0], **judge(f"theorem {n} {muts[0]}", bp[n]["statement"], model)}

    def rng_for(n):
        return random.Random(f"{seed}:{n}")

    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = dict(pool.map(real, names))
        decoys = dict(pool.map(decoy, ctl))
        plants = {n: r for n, r in pool.map(planted, thm_ctl) if r}
    return {"results": results, "decoy": decoys, "planted": plants}


def tally(rows: dict) -> dict:
    out = {v: 0 for v in VERDICTS}
    out["unparsed"] = 0
    for r in rows.values():
        out[r["verdict"] or "unparsed"] += 1
    return {k: v for k, v in out.items() if v}
