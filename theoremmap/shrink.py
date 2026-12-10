"""Mechanical proof shrinking: delete proof steps Lean does not need.

No model involved. For one theorem:

1. Compile everything above it once, as a module (`TheoremMapPrefix`).
2. Each candidate is a small file that imports that module, replays the
   `open`/`namespace`/`section`/`variable` commands still in scope, and
   contains only the theorem. So a try costs one theorem's elaboration, not
   the whole file's.
3. A step is a tactic line together with the more-indented lines under it
   (its sub-proof). Going from the last step to the first, delete the step
   and keep the deletion if the theorem still compiles.
4. The final shrunk theorem goes through every gate in `verify.check`, the
   same ones the model's rewrites face. The fast compile in step 3 is only a
   filter.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from .cli import lake
from .verify import Verdict, check, lean_env, module_path, proof_lines, split_decl

PREFIX = "TheoremMapPrefix"
SCOPE = re.compile(r"^(open|namespace|section|end|variable|universe|set_option|noncomputable section|"
                   r"local notation|local infix|local attribute|attribute \[local|open scoped)\b")


def active_scope(prefix: str) -> str:
    """Scoping commands still open at the end of `prefix` (they do not travel
    through an import, so each candidate file replays them)."""
    stack: list[list[str]] = [[]]
    for line in prefix.splitlines():
        if line[:1].isspace() or not SCOPE.match(line):
            continue
        s = line.strip()
        if s.startswith(("namespace", "section", "noncomputable section")):
            stack.append([s])
        elif s.startswith("end"):
            if len(stack) > 1:
                stack.pop()
        else:
            stack[-1].append(s)
    return "\n".join(c for frame in stack for c in frame)


def steps(body: str) -> list[tuple[int, int]]:
    """(first, last) line indices of each step in a `by` block body."""
    lines = body.splitlines()
    out = []
    for i, ln in enumerate(lines):
        if not ln.strip() or ln.strip().startswith("--"):
            continue
        ind = len(ln) - len(ln.lstrip())
        j = i
        while j + 1 < len(lines) and (not lines[j + 1].strip() or len(lines[j + 1]) - len(lines[j + 1].lstrip()) > ind):
            j += 1
        out.append((i, j))
    return out


@dataclass
class Shrunk:
    name: str
    text: str
    old_lines: int
    new_lines: int
    tries: int
    removed: int
    verdict: Verdict | None
    note: str = ""


class Workspace:
    def __init__(self, project: Path, prefix_text: str, timeout: int):
        self.project, self.timeout = project, timeout
        self.tmp = Path(tempfile.mkdtemp(prefix="theoremmap-shrink-"))
        src = self.tmp / f"{PREFIX}.lean"
        src.write_text(prefix_text)
        r = subprocess.run([lake(), "env", "lean", f"--root={self.tmp}", str(src), "-o", str(self.tmp / f"{PREFIX}.olean")],
                           cwd=project, env=lean_env(), capture_output=True, text=True, timeout=timeout)
        self.ok = r.returncode == 0
        self.error = (r.stdout + r.stderr)[-2000:]
        self.scope = active_scope(prefix_text)
        self.n = 0

    def run(self, decl: str) -> tuple[bool, str]:
        """Compile `decl` after the prefix: (no errors and no sorry, Lean's messages)."""
        self.n += 1
        f = self.tmp / f"Cand{self.n}.lean"
        f.write_text(f"import {PREFIX}\n{self.scope}\n\n{decl}\n")
        try:
            r = subprocess.run([lake(), "env", "lean", f"--root={self.tmp}", str(f)], cwd=self.project,
                               env=lean_env(self.tmp), capture_output=True, text=True, timeout=self.timeout)
        except subprocess.TimeoutExpired:
            return False, "timeout"
        finally:
            f.unlink(missing_ok=True)
        out = r.stdout + r.stderr
        return r.returncode == 0 and "declaration uses 'sorry'" not in out, out

    def compiles(self, decl: str) -> bool:
        return self.run(decl)[0]

    def close(self):
        shutil.rmtree(self.tmp, ignore_errors=True)


def shrink(project: Path, module: str, name: str, start: int, end: int, timeout: int = 600,
           source: str | None = None) -> Shrunk:
    project = project.resolve()
    text = source if source is not None else module_path(project, module).read_text()
    lines = text.splitlines(keepends=True)
    decl = "".join(lines[start - 1 : end])
    split = split_decl(decl)
    if not split or not split[1].lstrip().startswith("by"):
        return Shrunk(name, decl, 0, 0, 0, 0, None, "not a tactic proof")
    head, body = split
    old_n = proof_lines(body)
    ws = Workspace(project, "".join(lines[: start - 1]), timeout)
    try:
        if not ws.ok:
            return Shrunk(name, decl, old_n, old_n, 0, 0, None, "prefix does not compile: " + ws.error[-300:])
        if not ws.compiles(decl):
            return Shrunk(name, decl, old_n, old_n, ws.n, 0, None, "theorem does not compile standalone")
        cur = body.splitlines(keepends=True)
        removed = 0
        # Skip the line holding `by`; try every step from the bottom up.
        first = next(i for i, ln in enumerate(cur) if ln.strip())
        for a, b in reversed(steps("".join(cur))):
            if a <= first and cur[first].strip() == "by":
                continue
            trial = cur[:a] + cur[b + 1 :]
            cand = f"{head}:={''.join(trial)}"
            if proof_lines("".join(trial)) and ws.compiles(cand):
                cur, removed = trial, removed + 1
    finally:
        ws.close()
    new_body = "".join(cur)
    new_decl = f"{head}:={new_body}"
    if not removed:
        return Shrunk(name, decl, old_n, old_n, ws.n, 0, None, "nothing removable")
    v = check(project, module, name, start, end, new_decl.rstrip("\n") + "\n", timeout=timeout * 3, source=source)
    return Shrunk(name, new_decl, old_n, proof_lines(new_body), ws.n, removed, v)
