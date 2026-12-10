"""Stage 2 gates: decide whether a rewritten declaration may replace the original.

A candidate is spliced into a copy of the original module (cut off after the
declaration), compiled, and compared against the original by
`extractor/Compare.lean`. "It compiles" is only one of the gates; see
README.md for why each of the others exists.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from .cli import extractor_for, lake

COMPARE = Path(__file__).resolve().parent.parent / "extractor" / "Compare.lean"
SCRATCH_MODULE = "TheoremMapScratch"

# Text-level gate. Conservative on purpose: it may reject a harmless proof
# (e.g. "sorry" inside a comment), never the other way round. The semantic
# gates below do not depend on it.
FORBIDDEN = re.compile(
    r"\b(sorry|admit|native_decide|set_option|axiom|implemented_by|extern|unsafe"
    r"|macro|macro_rules|elab|elab_rules|syntax|notation|infixl?|infixr|instance"
    r"|attribute|run_cmd|run_tac|run_elab|initialize|opaque|ofReduceBool"
    r"|ofReduceNat|trustCompiler)\b|debug\.|#eval|#exit|@\["
)

GATES = ["scan", "compiles", "type_equal", "is_theorem", "axioms_ok", "no_new_decls", "replay_ok"]


@dataclass
class Verdict:
    # True = passed, False = failed, None = not run (an earlier gate failed).
    gates: dict[str, bool | None]
    detail: dict = field(default_factory=dict)

    @property
    def accepted(self) -> bool:
        return all(self.gates.get(g) is True for g in GATES)

    def failed(self) -> list[str]:
        return [g for g in GATES if self.gates.get(g) is False]


def scan(text: str) -> list[str]:
    return sorted({m.group(0) for m in FORBIDDEN.finditer(text)})


def added_forbidden(old: str, new: str) -> list[str]:
    """Forbidden tokens `new` has more of than `old`. A human proof may
    already carry `set_option maxHeartbeats ... in`; keeping it is not a
    cheat, adding another is."""
    from collections import Counter

    added = Counter(m.group(0) for m in FORBIDDEN.finditer(new))
    added.subtract(Counter(m.group(0) for m in FORBIDDEN.finditer(old)))
    return sorted(k for k, c in added.items() if c > 0)


def split_decl(text: str) -> tuple[str, str] | None:
    """Split a declaration at the `:=` that starts its proof.

    That is the first `:=` outside brackets, comments and strings. Returns
    (head, body) with `:=` removed, or None for declarations written with
    equations (`| pat => ...`) instead of `:=`.
    """
    depth = 0
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            nest, i = 1, i + 2
            while i < n and nest:
                if text.startswith("/-", i):
                    nest, i = nest + 1, i + 2
                elif text.startswith("-/", i):
                    nest, i = nest - 1, i + 2
                else:
                    i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i], text[i + 2 :]
        i += 1
    return None


def proof_lines(body: str) -> int:
    """Non-blank, non-comment lines of a proof body."""
    return sum(1 for ln in body.splitlines() if ln.strip() and not ln.strip().startswith("--"))


def module_path(project: Path, module: str) -> Path:
    return project / (module.replace(".", "/") + ".lean")


def decl_text(project: Path, module: str, start: int, end: int) -> str:
    lines = module_path(project, module).read_text().splitlines(keepends=True)
    return "".join(lines[start - 1 : end])


def lean_env(extra_path: Path | None = None) -> dict:
    env = dict(os.environ, PATH=f"{Path(lake()).parent}:{os.environ['PATH']}")
    if extra_path is not None:
        env["LEAN_PATH"] = f"{extra_path}:{env['LEAN_PATH']}" if env.get("LEAN_PATH") else str(extra_path)
    return env


def check(
    project: Path, module: str, decl: str, start: int, end: int, new_decl: str,
    timeout: int = 900, keep: bool = False, deleted: tuple[str, ...] = (), source: str | None = None,
) -> Verdict:
    """Run every gate on `new_decl` as a replacement for lines start..end.

    `source` replaces the module's text (e.g. an already compressed version,
    to stack a second pass on the first). The gates still compare against
    the module as built, so statements and axioms are checked against the
    original."""
    project = project.resolve()
    gates: dict[str, bool | None] = {g: None for g in GATES}
    detail: dict = {}

    lines = (source if source is not None else module_path(project, module).read_text()).splitlines(keepends=True)
    old = "".join(lines[start - 1 : end])
    hits = added_forbidden(old, new_decl)
    gates["scan"] = not hits
    detail["scan_hits"] = hits

    scratch_src = "".join(lines[: start - 1]) + new_decl.rstrip("\n") + "\n"
    tmp = Path(tempfile.mkdtemp(prefix="theoremmap-"))
    try:
        src = tmp / f"{SCRATCH_MODULE}.lean"
        src.write_text(scratch_src)
        try:
            r = subprocess.run(
                [lake(), "env", "lean", f"--root={tmp}", str(src), "-o", str(tmp / f"{SCRATCH_MODULE}.olean")],
                cwd=project, env=lean_env(), capture_output=True, text=True, timeout=timeout,
            )
            gates["compiles"] = r.returncode == 0
            detail["compile_output"] = (r.stdout + r.stderr)[-4000:]
        except subprocess.TimeoutExpired:
            gates["compiles"] = False
            detail["compile_output"] = f"timeout after {timeout}s"
        if gates["compiles"]:
            out = tmp / "compare.json"
            r = subprocess.run(
                [lake(), "env", "lean", "--run", str(extractor_for(project, COMPARE)), module, SCRATCH_MODULE, decl, str(out), ",".join(deleted)],
                cwd=project, env=lean_env(tmp), capture_output=True, text=True, timeout=timeout,
            )
            if r.returncode != 0 or not out.exists():
                detail["compare_error"] = (r.stdout + r.stderr)[-4000:]
            else:
                cmp = json.loads(out.read_text())
                detail["compare"] = cmp
                for g in ["type_equal", "is_theorem", "axioms_ok", "no_new_decls", "replay_ok"]:
                    gates[g] = bool(cmp.get(g, False))
    finally:
        if keep:
            detail["scratch_dir"] = str(tmp)
        else:
            shutil.rmtree(tmp, ignore_errors=True)

    if decl == "*":
        return Verdict(gates=gates, detail=detail)
    split_old, split_new = split_decl(old), split_decl(new_decl)
    detail["old_lines"] = proof_lines(split_old[1]) if split_old else None
    detail["new_lines"] = proof_lines(split_new[1]) if split_new else None
    return Verdict(gates=gates, detail=detail)


def normalize_proof(proof: str) -> str:
    """Make a proof body safe to splice after `:=`: tactic lines under `by`
    are re-indented by two spaces (models often drop the indentation)."""
    import textwrap

    proof = proof.strip("\n")
    first, _, rest = proof.partition("\n")
    if not rest:
        return first.strip()
    if first.strip() == "by":
        return "by\n" + textwrap.indent(textwrap.dedent(rest), "  ")
    return first.strip() + "\n" + textwrap.indent(textwrap.dedent(rest), "  ")


def with_proof(project: Path, module: str, start: int, end: int, proof: str) -> str:
    """The original declaration with its proof body replaced by `proof`."""
    parts = split_decl(decl_text(project, module, start, end))
    if parts is None:
        raise ValueError("declaration has no `:=` proof to replace")
    return parts[0].rstrip() + " := " + normalize_proof(proof) + "\n"


def check_module(project: Path, module: str, new_source: str, timeout: int = 1800,
                 deleted: tuple[str, ...] = ()) -> Verdict:
    """Every gate, for a whole rewritten module against the original.

    The text scan only counts forbidden tokens the rewrite added: the
    original file may legitimately contain `set_option` and the like.
    """
    from collections import Counter

    original = module_path(project.resolve(), module).read_text()
    n = len(original.splitlines())
    v = check(project, module, "*", 1, n, new_source, timeout=timeout, deleted=deleted)
    added = Counter(m.group(0) for m in FORBIDDEN.finditer(new_source))
    added.subtract(Counter(m.group(0) for m in FORBIDDEN.finditer(original)))
    hits = sorted(k for k, c in added.items() if c > 0)
    v.gates["scan"] = not hits
    v.detail["scan_hits"] = hits
    return v
