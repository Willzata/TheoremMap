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


def merge_graphs(paths: list[Path], out: Path) -> None:
    """Join per-problem extractions (AxiomProver ships one library per problem)."""
    import json

    gs = [json.loads(p.read_text()) for p in paths]
    merged = {**gs[0], "nodes": [n for g in gs for n in g["nodes"]],
              "modules": sorted({m for g in gs for m in g["modules"]})}
    out.write_text(json.dumps(merged))


def putnam2025(out: Path, targets: Path) -> None:
    """Rebuild out/pairs-putnam2025.json with graph metrics for every writer."""
    import json

    writers = {
        "Seed-Prover 1.5": (lambda p: targets / f"seed-putnam2025/Putnam2025/Putnam2025/putnam_2025_{p.lower()}.lean",
                            out / "seed-putnam2025.json", lambda p: f"Putnam2025.putnam_2025_{p.lower()}"),
        "AxiomProver": (lambda p: targets / f"axiom-putnam2025/Putnam2025/{p}/solution.lean",
                        out / "axiom-putnam2025.json", lambda p: f"Putnam2025.{p}.solution"),
        "Numina agent": (lambda p: targets / f"numina-putnam2025/NuminaPutnam2025/putnam_2025_{p.lower()}.lean",
                         out / "numina-putnam2025.json", lambda p: f"NuminaPutnam2025.putnam_2025_{p.lower()}"),
    }
    rows = []
    for p in [f"{s}{i}" for s in "AB" for i in range(1, 7)]:
        for w, (src, graph, mod) in writers.items():
            rows.append({"problem": p, **row(w, p, src(p), graph, mod(p))} if src(p).exists()
                        else {"problem": p, "writer": w, "missing": True})
    (out / "pairs-putnam2025.json").write_text(json.dumps(rows, indent=1))
