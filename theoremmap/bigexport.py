"""Audit a whole-environment graph from `tools/export-graph` (a lean4export dump).

The dump holds every declaration the proof's environment contains: Lean core,
Mathlib and the project. Project declarations are those whose names are not
in a list of names from the matching Mathlib release.

Everything here is reachability over the dependency graph, done with
breadth-first search on integer ids so 1.5M declarations fit comfortably:

- the spine of each target theorem: everything it transitively uses;
- the axioms each target reaches, against the permitted list;
- project declarations no target uses (candidates for deletion);
- declarations that reach `sorryAx` or a non-permitted axiom, found by one
  reverse search from those axioms instead of one search per declaration.
"""

from __future__ import annotations

import json
import re
from array import array
from collections import Counter, deque
from pathlib import Path

# Compiler- and elaborator-generated names; counted separately so the
# headline numbers are about declarations a person (or AI) wrote.
GENERATED = re.compile(r"(^|\.)(_|match_\d+$|proof_\d+$|eq_\d+$|eq_def$|.*_def$|.*_unfold$|.*_sunfold$|.*\._?aux|mk\.inj|.*\.inj(Eq)?$|.*\.sizeOf_spec$|.*\.noConfusion|.*\.below$|.*\.brecOn$|.*\.rec(On)?$|.*\.casesOn$|.*\.ind$)")
NATIVE = {"Lean.ofReduceBool", "Lean.trustCompiler"}


class Big:
    def __init__(self, path: Path):
        self.ids: dict[str, int] = {}
        self.names: list[str] = []
        self.kind: list[str] = []
        self.safety: list[str] = []
        self.size: array = array("Q")
        self.trivial: array = array("b")
        self.false_hyp: array = array("b")
        self.deps: list[array] = []
        pending: list[tuple[int, list[str]]] = []
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                i = self._id(r["name"])
                self.kind[i] = r["kind"]
                self.safety[i] = r["safety"]
                self.size[i] = r["type_size"] + r["value_size"]
                self.trivial[i] = r["trivial_prop"]
                self.false_hyp[i] = r["false_hypothesis"]
                pending.append((i, r["type_deps"] + r["value_deps"]))
        self.deps = [array("I") for _ in self.names]
        for i, ds in pending:
            self.deps[i] = array("I", sorted({self._id(d) for d in ds} - {i}))

    def _id(self, name: str) -> int:
        i = self.ids.get(name)
        if i is None:
            i = self.ids[name] = len(self.names)
            self.names.append(name)
            self.kind.append("missing")
            self.safety.append("")
            self.size.append(0)
            self.trivial.append(0)
            self.false_hyp.append(0)
        return i

    def reach(self, starts, adj) -> bytearray:
        seen = bytearray(len(self.names))
        q = deque(starts)
        for s in starts:
            seen[s] = 1
        while q:
            for w in adj[q.popleft()]:
                if not seen[w]:
                    seen[w] = 1
                    q.append(w)
        return seen

    def users(self) -> list[array]:
        out = [array("I") for _ in self.names]
        for u, ds in enumerate(self.deps):
            for v in ds:
                out[v].append(u)
        return out


def analyse(graph: Path, mathlib_names: Path, targets: list[str], permitted: list[str]) -> dict:
    g = Big(graph)
    n = len(g.names)
    upstream_lib = set(Path(mathlib_names).read_text().split())
    project = [i for i in range(n) if g.names[i] not in upstream_lib and g.kind[i] != "missing"]
    is_proj = bytearray(n)
    for i in project:
        is_proj[i] = 1
    written = [i for i in project if not GENERATED.search(g.names[i])]

    axioms = [i for i in range(n) if g.kind[i] == "axiom"]
    bad_axioms = [i for i in axioms if g.names[i] not in permitted]
    users = g.users()
    tainted = g.reach(bad_axioms, users)  # everything that reaches a bad axiom

    out: dict = {
        "declarations": n,
        "missing (referenced, never declared)": sum(k == "missing" for k in g.kind),
        "project declarations": len(project),
        "project declarations, excluding generated": len(written),
        "project kinds": dict(Counter(g.kind[i] for i in written).most_common()),
        "axioms in environment": sorted(g.names[i] for i in axioms),
        "targets": {},
    }
    any_target = bytearray(n)
    for t in targets:
        if t not in g.ids:
            out["targets"][t] = "not found"
            continue
        seen = g.reach([g.ids[t]], g.deps)
        for i in range(n):
            if seen[i]:
                any_target[i] = 1
        out["targets"][t] = {
            "uses (all)": sum(seen),
            "uses (project)": sum(1 for i in project if seen[i]),
            "uses (project, excluding generated)": sum(1 for i in written if seen[i]),
            "axioms": sorted(g.names[i] for i in axioms if seen[i]),
            "only permitted axioms": not any(seen[i] for i in bad_axioms),
        }

    unused = [i for i in written if not any_target[i]]
    flagged = {
        "reaches a non-permitted axiom (incl. sorryAx)": [i for i in written if tainted[i]],
        "declared axiom": [i for i in project if g.kind[i] == "axiom"],
        "trivial_prop (def whose value is True)": [i for i in written if g.trivial[i]],
        "false_hypothesis": [i for i in written if g.false_hyp[i]],
        "unsafe or partial": [i for i in project if g.safety[i] not in ("safe", "")],
        "uses native code (ofReduceBool / trustCompiler)": [
            i for i in written if any(g.names[d] in NATIVE or "._native.native_decide." in g.names[d] for d in g.deps[i])],
    }
    out["flags (project)"] = {k: {"count": len(v), "in a target's spine": sum(any_target[i] for i in v),
                                  "examples": [g.names[i] for i in v[:15]]} for k, v in flagged.items()}
    out["project declarations no target uses"] = {
        "note": "lean4export writes only what the exported constants need; for an export of the "
                "targets this is 0 by construction, and unused code must be counted from source",
        "count": len(unused),
        "by kind": dict(Counter(g.kind[i] for i in unused).most_common()),
        "largest": [(g.names[i], g.size[i]) for i in sorted(unused, key=lambda i: -g.size[i])[:20]],
    }
    spine = [i for i in written if any_target[i]]
    out["largest project declarations in the spine (expression nodes)"] = [
        (g.names[i], g.size[i]) for i in sorted(spine, key=lambda i: -g.size[i])[:25]]
    out["most used project declarations (direct project users)"] = [
        (g.names[i], c) for i, c in sorted(
            ((i, sum(1 for u in users[i] if is_proj[u])) for i in written), key=lambda x: -x[1])[:25]]
    out["Mathlib/core declarations used by the targets"] = sum(
        1 for i in range(n) if any_target[i] and not is_proj[i])
    return out


def subset(graph: Path, mathlib_names: Path, targets: list[str], idx: dict, src_root: Path,
           limit: int, only: list[str] | None = None, extra_edges: dict | None = None,
           big=None) -> tuple[dict, dict]:
    """The top of the proof in the extractor's graph format.

    Breadth-first from the targets over project declarations, keeping the
    first `limit` that the source index can place (structure fields use
    their structure's position). Dependencies leaving the subset are dropped,
    so declarations at its edge are treated as leaves. Also returns counts
    comparing the source index with the export (declarations written but not
    needed by any target).
    """
    from .verify import split_decl

    g = big or Big(graph)
    lib = set(Path(mathlib_names).read_text().split())

    def place(name):
        """Source position of `name`, or of the nearest enclosing declaration
        (a structure field has no lines of its own), and that declaration's name."""
        while name:
            if name in idx:
                return idx[name], name
            name = name.rpartition(".")[0]
        return None

    def ok(i):
        n = g.names[i]
        return n not in lib and not GENERATED.search(n) and g.kind[i] in ("theorem", "def", "inductive", "opaque")

    if only is not None:  # a given set (e.g. the dominator skeleton) instead of breadth-first
        order = [g.ids[x] for x in only if x in g.ids and place(x)]
        targets = []
    else:
        order = []
    seen = bytearray(len(g.names))
    q = deque(g.ids[t] for t in targets if t in g.ids)
    for i in q:
        seen[i] = 1
    while q and len(order) < limit:
        i = q.popleft()
        if ok(i) and place(g.names[i]):
            order.append(i)
        for j in g.deps[i]:
            if not seen[j] and g.names[j] not in lib:
                seen[j] = 1
                q.append(j)
    keep = set(order)
    files: dict[str, list[str]] = {}
    nodes = []
    for i in order:
        n = g.names[i]
        (mod, kw, s, e), owner = place(n)
        if mod not in files:
            files[mod] = (src_root / (mod.replace(".", "/") + ".lean")).read_text(errors="replace").splitlines()
        text = "\n".join(files[mod][s - 1 : min(e, s + 80)])
        head = (split_decl(text) or (text, ""))[0]
        head = re.sub(r"^(?:@\[[^\]]*\]\s*|/--.*?-/\s*)*", "", head, flags=re.S)
        head = re.sub(r"^\S.*?(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\s+\S+\s*", "", head, count=1, flags=re.S)
        stmt = " ".join(head.split())[:1500]
        if owner != n:  # a field: do not reuse the structure's text as its statement
            stmt = f"field `{n[len(owner) + 1:]}` of `{owner}`"
        deps = [g.names[j] for j in g.deps[i] if j in keep]
        if extra_edges:  # e.g. dominator-tree children, to keep the skeleton connected
            deps = sorted(set(deps) | {x for x in extra_edges.get(n, ()) if g.ids.get(x) in keep})
        nodes.append({
            "name": n, "kind": "theorem" if g.kind[i] == "theorem" else g.kind[i], "module": mod,
            "is_unsafe": False, "is_partial": False, "implemented_by": None,
            "type_hash": hash(stmt) & 0xFFFFFFFF, "type": stmt, "type_deps": [], "value_deps": deps,
            "all_deps": [g.names[j] for j in g.deps[i]],
            "axioms": [], "trivial_prop": bool(g.trivial[i]), "false_hypothesis": bool(g.false_hyp[i]),
            "conclusion": stmt, "binders": [], "start_line": s, "end_line": e,
        })
    exported = {n for n in g.names if n not in lib}
    written = [n for n in idx if not GENERATED.search(n)]
    stats = {"source declarations (indexed)": len(written),
             "of those, in the export (needed by a target)": sum(1 for n in written if n in exported),
             "subset size": len(nodes)}
    stats["not needed by any target"] = stats["source declarations (indexed)"] - stats["of those, in the export (needed by a target)"]
    return {"schema": "theoremmap.graph/1", "nodes": nodes, "modules": sorted(files),
            "module_prefix": "", "lean_version": "v4.33.1"}, stats
