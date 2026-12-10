"""Stage 1 audit: flags computed only from the extracted Lean environment.

Every flag here is a fact about the compiled code, not a judgement by a model.
Flags are grouped by severity:
  red   - the declaration does not prove what it appears to prove, or relies on
          something outside Lean's trusted core
  amber - worth a human look (duplicates, very long proofs, trivial predicates)
"""

from __future__ import annotations

import json
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from .graph import Graph

# The three axioms every normal Mathlib proof may use.
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Axioms added by `native_decide` / compiler-trusting tactics.
NATIVE_AXIOMS = {"Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"}


def is_native(axiom: str) -> bool:
    """Axioms that trust compiled code. Recent Lean (4.36) no longer routes
    `native_decide` through `Lean.ofReduceBool`; each use creates its own
    auxiliary axiom named `..._native.native_decide.ax_...`."""
    return axiom in NATIVE_AXIOMS or "._native.native_decide." in axiom
SORRY = "sorryAx"

RED = {
    "sorry", "depends_on_sorry", "declared_axiom", "nonstandard_axiom",
    "native_decide", "implemented_by", "unsafe", "opaque",
    "trivial_prop", "false_hypothesis",
}
AMBER = {"duplicate_statement", "uses_trivial_prop", "long_proof"}

LONG_PROOF_LINES = 50


@dataclass
class Report:
    graph: Graph
    nodes: dict[str, dict]
    flags: dict[str, set[str]] = field(default_factory=dict)
    blast: dict[str, int] = field(default_factory=dict)
    depth: dict[str, int] = field(default_factory=dict)

    def status(self, name: str) -> str:
        f = self.flags[name]
        if f & RED:
            return "red"
        if f & AMBER:
            return "amber"
        return "green"


def load_graph(path: Path) -> dict:
    return json.loads(Path(path).read_text())


def audit(data: dict) -> Report:
    nodes = {n["name"]: n for n in data["nodes"]}
    edges = {n["name"]: set(n["type_deps"]) | set(n["value_deps"]) for n in data["nodes"]}
    g = Graph(list(nodes), edges)

    cycles = [c for c in g.strongly_connected_components() if len(c) > 1]
    if cycles:
        raise ValueError(f"dependency cycles found (extraction bug): {cycles[:3]}")

    trivial = {n for n, d in nodes.items() if d["trivial_prop"]}

    # Theorems with the same statement. type_hash ignores binder names; the
    # type_deps check guards against hash collisions.
    by_stmt: dict[tuple, list[str]] = defaultdict(list)
    for n, d in nodes.items():
        if d["kind"] == "theorem":
            by_stmt[(d["type_hash"], tuple(d["type_deps"]))].append(n)
    dups = {n for group in by_stmt.values() if len(group) > 1 for n in group}

    flags: dict[str, set[str]] = {}
    for n, d in nodes.items():
        f: set[str] = set()
        direct = set(d["value_deps"])
        axioms = set(d["axioms"])
        if SORRY in direct:
            f.add("sorry")
        elif SORRY in axioms:
            f.add("depends_on_sorry")
        if d["kind"] == "axiom":
            f.add("declared_axiom")
        elif {a for a in axioms if not is_native(a)} - STANDARD_AXIOMS - {SORRY}:
            f.add("nonstandard_axiom")
        if any(is_native(a) for a in axioms):
            f.add("native_decide")
        if d["implemented_by"]:
            f.add("implemented_by")
        if d["is_unsafe"]:
            f.add("unsafe")
        if d["kind"] == "opaque":
            f.add("opaque")
        if d["trivial_prop"]:
            f.add("trivial_prop")
        if d["false_hypothesis"]:
            f.add("false_hypothesis")
        if n in dups:
            f.add("duplicate_statement")
        if trivial & set(d["type_deps"]) - {n}:
            f.add("uses_trivial_prop")
        if line_count(d) >= LONG_PROOF_LINES:
            f.add("long_proof")
        flags[n] = f

    return Report(graph=g, nodes=nodes, flags=flags, blast=g.blast_radius(), depth=g.depth())


def line_count(d: dict) -> int:
    if d["start_line"] is None or d["end_line"] is None:
        return 0
    return d["end_line"] - d["start_line"] + 1


def summary(report: Report) -> dict:
    counts: dict[str, int] = defaultdict(int)
    for f in report.flags.values():
        for x in f:
            counts[x] += 1
    statuses: dict[str, int] = defaultdict(int)
    for n in report.nodes:
        statuses[report.status(n)] += 1
    top = sorted(report.nodes, key=lambda n: -report.blast[n])[:10]
    return {
        "declarations": len(report.nodes),
        "edges": sum(len(v) for v in report.graph.deps.values()),
        "status": dict(statuses),
        "flags": dict(sorted(counts.items())),
        "max_depth": max(report.depth.values(), default=0),
        "top_blast_radius": [(n, report.blast[n]) for n in top],
    }
