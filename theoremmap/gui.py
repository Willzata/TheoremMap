"""Bundle a graph and every result about it into one JSON file for the viewer.

Layout is computed here so the browser only draws. Each declaration sits in
the row given by its depth (longest dependency chain below it), so
dependencies are always in lower rows. Within a row, nodes are ordered by
the barycentre heuristic: each node moves to the average position of its
neighbours in the row already placed, which reduces edge crossings. One
sweep up (by dependencies) and one down (by users) is enough for reading.
"""

from __future__ import annotations

import json
from collections import Counter
from collections import defaultdict
from pathlib import Path

from .audit import Report, line_count

X_GAP = 220
Y_GAP = 110
ROW_MAX = 40


def layout(r: Report) -> dict[str, tuple[float, float]]:
    rows: dict[int, list[str]] = defaultdict(list)
    for n, d in r.depth.items():
        rows[d].append(n)
    top = max(rows, default=0)
    rows[0].sort(key=lambda n: (r.nodes[n]["module"], r.nodes[n]["start_line"] or 0))
    pos = {n: i for i, n in enumerate(rows[0])}

    def order(level: int, neighbours) -> None:
        def key(n):
            ps = [pos[m] for m in neighbours(n) if m in pos]
            return (sum(ps) / len(ps)) if ps else pos.get(n, 0)
        rows[level].sort(key=key)
        for i, n in enumerate(rows[level]):
            pos[n] = i

    for level in range(1, top + 1):
        order(level, lambda n: r.graph.deps[n])
    for level in range(top - 1, -1, -1):
        order(level, lambda n: r.graph.users[n])

    # Wrap long rows into blocks of ROW_MAX so the map stays roughly square
    # (Strong PNT has a row of 477). Deeper levels go on top.
    out = {}
    y = 0.0
    for level in range(top, -1, -1):
        names = rows.get(level, [])
        for k in range(0, len(names), ROW_MAX):
            chunk = names[k : k + ROW_MAX]
            offset = -(len(chunk) - 1) / 2
            for i, n in enumerate(chunk):
                out[n] = ((offset + i) * X_GAP, y)
            y += Y_GAP
        y += Y_GAP * 0.5  # extra gap between depth levels
    return out


def best_proofs(attempts: Path) -> dict[str, str]:
    best: dict[str, dict] = {}
    for line in attempts.read_text().splitlines():
        a = json.loads(line)
        if a["accepted"] and (a["decl"] not in best or a["new_lines"] < best[a["decl"]]["new_lines"]):
            best[a["decl"]] = a
    return {n: a["proof"] for n, a in best.items()}


# A declaration is "routine" when its proof is short and little rests on it;
# the outline hides these behind a "+N routine" link.
ROUTINE_LINES = 10
ROUTINE_BLAST = 3


def default_root(r: Report) -> str:
    """The theorem with the longest dependency chain: usually the main result."""
    thms = [n for n, d in r.nodes.items() if d["kind"] == "theorem"] or list(r.nodes)
    return max(thms, key=lambda n: (r.depth[n], r.blast[n] == 0, -len(n)))


def bundle(r: Report, graph_path: Path, project: Path | None = None,
           blueprint: dict[str, dict] | None = None, root: str | None = None) -> dict:
    stem, out_dir = graph_path.stem, graph_path.parent
    summaries = _load(out_dir / f"{stem}-summaries.json") or {}
    drift = (_load(out_dir / f"{stem}-drift.json") or {}).get("results", {})
    comp_dir = out_dir / f"{stem}-compress"
    comp = (_load(comp_dir / "summary.json") or {}).get("per_decl", {})
    proofs = best_proofs(comp_dir / "attempts.jsonl") if (comp_dir / "attempts.jsonl").exists() else {}
    sources: dict[str, list[str]] = {}
    pos = layout(r)
    meta = (_load(Path(__file__).resolve().parent.parent / "targets.json") or {}).get(stem, {})
    bp_url, bp_pages = meta.get("blueprint_url"), meta.get("blueprint_pages", {})

    nodes = []
    for n, d in r.nodes.items():
        x, y = pos[n]
        node = {
            "id": n, "kind": d["kind"], "module": d["module"], "type": d["type"],
            "status": r.status(n), "flags": sorted(r.flags[n]),
            "blast": r.blast[n], "depth": r.depth[n], "lines": line_count(d),
            "x": x, "y": y,
            "deps": sorted(r.graph.deps[n]), "users": sorted(r.graph.users[n]),
            "routine": line_count(d) < ROUTINE_LINES and r.blast[n] <= ROUTINE_BLAST,
        }
        if n in summaries:
            node["summary"] = summaries[n]
        if n in comp:
            old, new, how = comp[n]
            node["compressed"] = {"old_lines": old, "new_lines": new, "source": how, "proof": proofs.get(n)}
        if n in drift:
            node["drift"] = drift[n]
        if blueprint and n in blueprint:
            node["blueprint"] = {k: blueprint[n][k] for k in ("kind", "title", "statement") if k in blueprint[n]}
            page = bp_pages.get(blueprint[n].get("file"))
            if bp_url and page and blueprint[n].get("label"):
                node["blueprint"]["url"] = f"{bp_url}{page}#{blueprint[n]['label']}"
        if project and d["start_line"]:
            if d["module"] not in sources:
                path = project / (d["module"].replace(".", "/") + ".lean")
                sources[d["module"]] = path.read_text().splitlines() if path.exists() else []
            node["source"] = "\n".join(sources[d["module"]][d["start_line"] - 1 : d["end_line"]])
        nodes.append(node)
    root = root or default_root(r)

    # Report card: who wrote it, three numbers, one surprise (targets.json),
    # and the evals that back the summaries.
    # Prefer the run judged by a different model from the writer (larger sample).
    evals = _load(out_dir / f"{stem}-evals-judge-sonnet.json") or _load(out_dir / f"{stem}-evals.json") or {}
    mech_fail = set((evals.get("mechanical_failures") or {}).keys())
    for node in nodes:
        if "summary" in node:
            node["checks_ok"] = node["id"] not in mech_fail
    pruned = next((_load(out_dir / f"{stem}-{p}" / "summary.json") for p in ("pruned3", "pruned2", "pruned")
                   if (out_dir / f"{stem}-{p}" / "summary.json").exists()), None)
    comp_old = sum(n["compressed"]["old_lines"] for n in nodes if "compressed" in n)
    comp_new = sum(n["compressed"]["new_lines"] for n in nodes if "compressed" in n)
    report = {
        **meta,
        "results": len(nodes),
        "red": sum(n["status"] == "red" for n in nodes),
        "amber": sum(n["status"] == "amber" for n in nodes),
        "compressed": sum("compressed" in n for n in nodes),
        "proof_lines": [comp_old, comp_new],
        "project_lines": pruned["lines"] if pruned and pruned.get("accepted") else None,
        "summarised": sum("summary" in n for n in nodes),
        "blueprint_entries": sum("blueprint" in n for n in nodes),
        "drift_controls": {k: v for k, v in ((_load(out_dir / f"{stem}-drift.json") or {}).get("report") or {}).items()
                           if k.startswith("control")},
        "drift": dict(Counter((n.get("drift") or {}).get("verdict") or "not compared"
                              for n in nodes if "blueprint" in n)),
        "evals": {k: v for k, v in evals.items() if k not in ("sample", "mechanical_failures", "summaries")},
    }
    story = _load(out_dir / f"{stem}-story.json")
    cl = _load(out_dir / f"{stem}-clusters.json")
    if cl:
        for node in nodes:
            node["cluster"] = cl["of"].get(node["id"])
    return {"name": stem, "root": root, "story": story, "report": report,
            "clusters": cl["clusters"] if cl else [], "nodes": nodes}


def _load(path: Path):
    return json.loads(path.read_text()) if path.exists() else None
