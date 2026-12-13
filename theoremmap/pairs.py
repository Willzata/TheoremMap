"""Matched pairs: the same theorem proved by different writers.

For each problem and each writer, measured the same way from the source
file and the extracted graph: tokens (comments and layout ignored; the same
counter as measure.py), declarations, theorems, inline `have` steps per
theorem, duplicate statements, and dependency depth. Comparing writers on
the same problem removes the subject, the confounder that whole-library
comparisons cannot control.
"""

from __future__ import annotations

import re
from pathlib import Path

from .audit import audit, load_graph
from .measure import strip_comments, tokens


def file_stats(path: Path) -> dict:
    text = path.read_text()
    code = strip_comments(text)
    lines = [ln for ln in code.splitlines() if ln.strip()]
    return {
        "lines": len(lines),
        "tokens": tokens(text),
        "haves": len(re.findall(r"(?<![\w.])have\b", code)),
        "sorry": len(re.findall(r"(?<![\w.])sorry\b", code)),
    }


def graph_stats(graph: Path, module: str | None = None) -> dict:
    r = audit(load_graph(graph))
    names = [n for n, d in r.nodes.items() if module is None or d["module"] == module]
    thms = [n for n in names if r.nodes[n]["kind"] == "theorem"]
    return {
        "declarations": len(names),
        "theorems": len(thms),
        "duplicates": sum(1 for n in thms if "duplicate_statement" in r.flags[n]),
        "depth": max((r.depth[n] for n in names), default=0),
        "axioms": sorted({a for n in names for a in r.nodes[n]["axioms"]}),
    }


def row(writer: str, problem: str, path: Path, graph: Path, module: str | None = None) -> dict:
    f, g = file_stats(path), graph_stats(graph, module)
    return {"writer": writer, "problem": problem, **f, **g,
            "haves_per_theorem": f["haves"] / max(1, g["theorems"])}
