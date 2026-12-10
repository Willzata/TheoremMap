"""Remove declarations that nothing needed still uses.

After compression, some helper lemmas are only used by the long proofs that
were replaced. This finds every declaration the kept results do not depend
on, deletes them, and checks the result: every remaining declaration must be
unchanged (statement, kind, axioms) and only the listed ones may be missing.

Single-module projects only for now: a declaration used from another module
would need that module rebuilt too.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from .audit import audit
from .cli import EXTRACTOR, extractor_for, lake
from .verify import SCRATCH_MODULE, Verdict, check_module, lean_env


def graph_of_source(project: Path, source: str) -> dict:
    """Extract the declaration graph of `source` compiled as a scratch module."""
    tmp = Path(tempfile.mkdtemp(prefix="theoremmap-prune-"))
    try:
        src = tmp / f"{SCRATCH_MODULE}.lean"
        src.write_text(source)
        subprocess.run(
            [lake(), "env", "lean", f"--root={tmp}", str(src), "-o", str(tmp / f"{SCRATCH_MODULE}.olean")],
            cwd=project, env=lean_env(), check=True, capture_output=True,
        )
        out = tmp / "graph.json"
        subprocess.run(
            [lake(), "env", "lean", "--run", str(extractor_for(project)), SCRATCH_MODULE, str(out)],
            cwd=project, env=lean_env(tmp), check=True, capture_output=True,
        )
        return json.loads(out.read_text())
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


TOKEN = re.compile(r"[^\s()\[\]{}⟨⟩,;:=<>+*/|^`\"@#$%&~←→↔∀∃λ·]+")

DECL_START = re.compile(r"^\s*(@\[[^\]]*\]\s*)*((private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                        r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\b")


def deletable(source: str, d: dict) -> bool:
    """Only delete ranges that are an ordinary declaration. Notation, macros
    and syntax also create constants (a named `notation` makes a parser
    constant) that no proof term mentions, but deleting them breaks parsing."""
    lines = source.splitlines()[d["start_line"] - 1 : d["end_line"]]
    text = re.sub(r"/--.*?-/", "", "\n".join(lines), flags=re.S)
    return any(DECL_START.match(ln) for ln in text.splitlines() if ln.strip())


def mentioned_in_kept_text(r, sources: dict[str, str], needed: set[str]) -> set[str]:
    """Close `needed` under textual mention.

    A proof can name a declaration that its final term does not use (a lemma
    in a `simp [...]` list that simp did not need, a branch of `first` that
    never ran). Deleting it still breaks compilation. So keep any declaration
    whose full name or last component appears in the text that stays, plus
    everything it depends on, and repeat until nothing changes.
    """
    needed = set(needed)
    while True:
        unused = {n for n, d in r.nodes.items() if n not in needed and d["start_line"]}
        tokens: set[str] = set()
        for mod, src in sources.items():
            lines = src.splitlines()
            drop = set()
            for n in unused:
                d = r.nodes[n]
                if d["module"] == mod:
                    drop.update(range(d["start_line"] - 1, d["end_line"]))
            depth = 0  # inside /- ... -/ (comments do not keep anything)
            for i, ln in enumerate(lines):
                code = []
                j = 0
                while j < len(ln):
                    if ln.startswith("/-", j):
                        depth, j = depth + 1, j + 2
                    elif depth and ln.startswith("-/", j):
                        depth, j = depth - 1, j + 2
                    elif not depth and ln.startswith("--", j):
                        break
                    else:
                        if not depth:
                            code.append(ln[j])
                        j += 1
                if i not in drop:
                    for t in TOKEN.findall("".join(code)):
                        tokens.add(t)
                        tokens.add(t.split(".")[-1])
        rescued = {n for n in unused if n in tokens or n.split(".")[-1] in tokens}
        if not rescued:
            return needed
        needed |= rescued
        for n in rescued:
            needed |= r.graph.upstream(n)


def merge_duplicates(source: str, r) -> tuple[str, dict[str, str]]:
    """Point every use of a later duplicate theorem at the earliest copy.

    The later copy then has no users and `prune` deletes it. Only uses
    outside the duplicate's own declaration are rewritten.
    """
    import re
    from collections import defaultdict

    # The audit's duplicate test ignores binder names and kinds, but a call
    # site depends on both: `foo h` breaks if `foo`'s first argument becomes
    # implicit, `foo (x := a)` if it is renamed. So redirect only between
    # theorems whose printed statements are identical.
    groups = defaultdict(list)
    for n, d in r.nodes.items():
        if d["kind"] == "theorem":
            groups[(d["type_hash"], tuple(d["type_deps"]), d["type"])].append(n)
    redirect = {}
    for names in groups.values():
        if len(names) > 1:
            names.sort(key=lambda n: r.nodes[n]["start_line"])
            for later in names[1:]:
                redirect[later] = names[0]
    if not redirect:
        return source, {}
    lines = source.splitlines(keepends=True)
    own = {n: range(r.nodes[n]["start_line"] - 1, r.nodes[n]["end_line"]) for n in redirect}
    pat = re.compile(r"(?<![\w'.])(" + "|".join(map(re.escape, sorted(redirect, key=len, reverse=True))) + r")(?![\w'])")
    for i, ln in enumerate(lines):
        def sub(m, i=i):
            name = m.group(1)
            return m.group(0) if i in own[name] else redirect[name]
        lines[i] = pat.sub(sub, ln)
    return "".join(lines), redirect


def prune(project: Path, module: str, source: str, keep: list[str],
          merge: bool = True) -> tuple[str, list[str], Verdict]:
    project = project.resolve()
    r = audit(graph_of_source(project, source))
    if merge:
        source, _ = merge_duplicates(source, r)
        r = audit(graph_of_source(project, source))
    missing = [k for k in keep if k not in r.nodes]
    if missing:
        raise ValueError(f"not found: {missing}")
    needed = set(keep).union(*(r.graph.upstream(k) for k in keep))
    needed |= {n for n, d in r.nodes.items() if d["start_line"] and not deletable(source, d)}
    needed = mentioned_in_kept_text(r, {SCRATCH_MODULE: source}, needed)
    unused = sorted(n for n in r.nodes if n not in needed)
    lines = source.splitlines(keepends=True)
    for n in sorted(unused, key=lambda n: -r.nodes[n]["start_line"]):
        d = r.nodes[n]
        del lines[d["start_line"] - 1 : d["end_line"]]
    new = "".join(lines)
    v = check_module(project, module, new, deleted=tuple(unused))
    return new, unused, v


def _workspace(project: Path, sources: dict[str, str]) -> Path:
    """A copy of `project` with some modules replaced. Mathlib and the other
    packages are linked, not copied; the project's own build is copied so lake
    only rebuilds what changed."""
    ws = Path(tempfile.mkdtemp(prefix="theoremmap-ws-"))
    for p in project.iterdir():
        if p.name == ".lake":
            continue
        (shutil.copytree if p.is_dir() else shutil.copy2)(p, ws / p.name)
    (ws / ".lake").mkdir()
    (ws / ".lake" / "packages").symlink_to(project / ".lake" / "packages")
    if (project / ".lake" / "build").exists():
        shutil.copytree(project / ".lake" / "build", ws / ".lake" / "build", symlinks=True)
    for mod, src in sources.items():
        (ws / (mod.replace(".", "/") + ".lean")).write_text(src)
    return ws


def _build_and_extract(ws: Path, prefix: str, sources: dict[str, str]) -> dict:
    for mod, src in sources.items():
        (ws / (mod.replace(".", "/") + ".lean")).write_text(src)
    r = subprocess.run([lake(), "build"], cwd=ws, env=lean_env(), capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"lake build failed:\n{(r.stdout + r.stderr)[-3000:]}")
    out = ws / "theoremmap-graph.json"
    subprocess.run([lake(), "env", "lean", "--run", str(extractor_for(ws)), prefix, str(out)],
                   cwd=ws, env=lean_env(), check=True, capture_output=True)
    return json.loads(out.read_text())


def prune_project(project: Path, prefix: str, sources: dict[str, str], keep: list[str],
                  workers: int = 4, log=print) -> dict:
    """Delete every declaration `keep` no longer depends on, across all modules.

    `sources` are replacement module sources (e.g. from `compress`); other
    modules keep their original text. Duplicate theorems are merged within a
    module first. Every changed module is then checked against the original by
    all gates (with its deletions declared), and finally the whole pruned
    project is built and re-extracted to confirm the pieces fit together and
    that `keep` still has its original statements and only standard axioms.
    """
    from concurrent.futures import ThreadPoolExecutor
    from types import SimpleNamespace

    from .audit import STANDARD_AXIOMS

    project = project.resolve()
    original = {}
    for p in (project / prefix).rglob("*.lean"):
        original[".".join(p.relative_to(project).with_suffix("").parts)] = p.read_text()
    if (project / f"{prefix}.lean").exists():
        original[prefix] = (project / f"{prefix}.lean").read_text()
    current = {**original, **sources}
    ws = _workspace(project, sources)
    try:
        log("building compressed project ...")
        r = audit(_build_and_extract(ws, prefix, sources))
        merged = {}
        for mod in current:
            nodes = {n: d for n, d in r.nodes.items() if d["module"] == mod}
            src, redirect = merge_duplicates(current[mod], SimpleNamespace(nodes=nodes))
            if redirect:
                current[mod] = src
                merged.update(redirect)
        if merged:
            log(f"merged {len(merged)} duplicate theorem(s); rebuilding ...")
            r = audit(_build_and_extract(ws, prefix, current))
        needed = set(keep).union(*(r.graph.upstream(k) for k in keep))
        needed |= {n for n, d in r.nodes.items()
                   if d["start_line"] and not deletable(current[d["module"]], d)}
        needed = mentioned_in_kept_text(r, current, needed)
        unused = sorted(n for n, d in r.nodes.items() if n not in needed and d["start_line"])
        by_mod: dict[str, list[str]] = {}
        for n in unused:
            by_mod.setdefault(r.nodes[n]["module"], []).append(n)
        for mod, names in by_mod.items():
            lines = current[mod].splitlines(keepends=True)
            for n in sorted(names, key=lambda n: -r.nodes[n]["start_line"]):
                d = r.nodes[n]
                del lines[d["start_line"] - 1 : d["end_line"]]
            current[mod] = "".join(lines)
        changed = [m for m in current if current[m] != original[m]]
        log(f"deleting {len(unused)} declaration(s); checking {len(changed)} module(s) ...")

        def gate(mod):
            return mod, check_module(project, mod, current[mod], deleted=tuple(by_mod.get(mod, ())))

        with ThreadPoolExecutor(max_workers=workers) as pool:
            verdicts = dict(pool.map(gate, changed))
        log("building the pruned project ...")
        final = audit(_build_and_extract(ws, prefix, current))
        orig_graph = {n["name"]: n for n in r.nodes.values()}
        keep_ok = {k: k in final.nodes and final.nodes[k]["type_hash"] == orig_graph[k]["type_hash"]
                   and set(final.nodes[k]["axioms"]) <= STANDARD_AXIOMS for k in keep}
        return {
            "sources": current,
            "original": original,
            "merged": merged,
            "deleted": unused,
            "modules": {m: {"accepted": v.accepted, "failed": v.failed()} for m, v in verdicts.items()},
            "final_build": True,
            "keep_ok": keep_ok,
            "accepted": all(v.accepted for v in verdicts.values()) and all(keep_ok.values()),
        }
    finally:
        shutil.rmtree(ws, ignore_errors=True)
