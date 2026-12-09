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
import shutil
import subprocess
import tempfile
from pathlib import Path

from .audit import audit
from .cli import EXTRACTOR, lake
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
            [lake(), "env", "lean", "--run", str(EXTRACTOR), SCRATCH_MODULE, str(out)],
            cwd=project, env=lean_env(tmp), check=True, capture_output=True,
        )
        return json.loads(out.read_text())
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def merge_duplicates(source: str, r) -> tuple[str, dict[str, str]]:
    """Point every use of a later duplicate theorem at the earliest copy.

    The later copy then has no users and `prune` deletes it. Only uses
    outside the duplicate's own declaration are rewritten.
    """
    import re
    from collections import defaultdict

    groups = defaultdict(list)
    for n, d in r.nodes.items():
        if d["kind"] == "theorem":
            groups[(d["type_hash"], tuple(d["type_deps"]))].append(n)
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
    unused = sorted(n for n in r.nodes if n not in needed)
    lines = source.splitlines(keepends=True)
    for n in sorted(unused, key=lambda n: -r.nodes[n]["start_line"]):
        d = r.nodes[n]
        del lines[d["start_line"] - 1 : d["end_line"]]
    new = "".join(lines)
    v = check_module(project, module, new, deleted=tuple(unused))
    return new, unused, v
