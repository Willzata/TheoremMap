"""Stage 2 loop: propose shorter proofs, keep only those every gate accepts.

Targets, per module:
  - duplicate statements: the later copy is first tried with a one-line
    proof that applies the earlier copy (no LLM needed)
  - long proofs: an LLM proposes a shorter proof; on failure it gets the
    Lean error back, up to `attempts` times

Each candidate is checked against the original file in isolation. At the end
all accepted rewrites are applied together and the whole module is checked
once more (`final_check`).
"""

from __future__ import annotations

import json
import re
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
from pathlib import Path

from . import llm
from .audit import Report, line_count
from .verify import Verdict, check, decl_text, module_path, proof_lines, split_decl, with_proof

SYSTEM = """You shorten Lean 4 proofs that use Mathlib.
Reply with only the new proof body: the text that comes after `:=` in the declaration (for a tactic proof it starts with `by`), inside one ```lean code block.
Rules: keep the statement exactly as it is. Do not use sorry, admit, native_decide, set_option, axiom, or any new declaration or attribute.
You may use any lemma or tactic from Mathlib, and any lemma declared earlier in the same file.
The goal is fewer lines. Prefer automation (simp, simpa, ring, field_simp, linarith, nlinarith, positivity, omega, gcongr, norm_num) and existing Mathlib lemmas over manual steps."""


@dataclass
class Attempt:
    decl: str
    source: str  # "duplicate" or "llm"
    n: int
    proof: str
    accepted: bool
    failed: list[str]
    old_lines: int | None
    new_lines: int | None
    error: str = ""


@dataclass
class Outcome:
    decl: str
    module: str
    start: int
    end: int
    old_lines: int
    best: Attempt | None = None
    attempts: list[Attempt] = field(default_factory=list)


def header(project: Path, module: str) -> str:
    """Imports, options and `open`s at the top of the file, for context."""
    out = []
    for ln in module_path(project, module).read_text().splitlines():
        if re.match(r"\s*(theorem|lemma|def|abbrev|instance|structure|inductive|class|/--|@\[)", ln):
            break
        out.append(ln)
    return "\n".join(out).strip()


def extract_proof(reply: str) -> str | None:
    blocks = re.findall(r"```(?:lean4?|)\s*\n(.*?)```", reply, re.S)
    if not blocks:
        return None
    body = blocks[-1].strip("\n")
    head = body.lstrip()
    if re.match(r"(theorem|lemma)\b", head):
        parts = split_decl(body)
        return parts[1].strip("\n") if parts else None
    if head.startswith(":="):
        body = head[2:]
        head = body.lstrip()
    # A bare tactic block without `by` (a common slip) is wrapped.
    if re.match(r"(intro|intros|have|rw|simp|simpa|apply|exact|refine|obtain|rcases|calc|unfold|field_simp|nlinarith|linarith|norm_num|constructor|induction|cases|filter_upwards|positivity|gcongr|ring)\b", head):
        body = "by\n" + body
    return body.strip("\n")


def lean_errors(v: Verdict) -> str:
    out = v.detail.get("compile_output", "")
    errs = [blk for blk in re.split(r"\n(?=\S+\.lean:\d+:\d+:)", out) if ": error" in blk]
    msg = "\n".join(errs)[-3000:] if errs else ""
    if not msg:
        msg = f"Lean accepted it, but these checks failed: {', '.join(v.failed())}"
    return msg


class Compressor:
    def __init__(self, project: Path, report: Report, attempts: int = 3, model: str | None = None,
                 log: Path | None = None):
        self.project = project.resolve()
        self.r = report
        self.attempts = attempts
        self.model = model
        self.log = log
        self._log_lock = threading.Lock()

    # -- targets ---------------------------------------------------------
    def duplicate_partner(self, name: str) -> str | None:
        """The earliest-declared theorem in the same module with the same statement."""
        d = self.r.nodes[name]
        same = [
            m for m, e in self.r.nodes.items()
            if m != name and e["kind"] == "theorem" and e["module"] == d["module"]
            and e["type_hash"] == d["type_hash"] and e["type_deps"] == d["type_deps"]
            and (e["start_line"] or 0) < (d["start_line"] or 0)
        ]
        return min(same, key=lambda m: self.r.nodes[m]["start_line"]) if same else None

    def targets(self) -> list[str]:
        out = []
        for n, d in self.r.nodes.items():
            if d["kind"] != "theorem" or d["start_line"] is None:
                continue
            if "long_proof" in self.r.flags[n] or self.duplicate_partner(n):
                out.append(n)
        return sorted(out, key=lambda n: -line_count(self.r.nodes[n]))

    # -- one target ------------------------------------------------------
    def _record(self, a: Attempt) -> None:
        if self.log:
            with self._log_lock, open(self.log, "a") as f:
                f.write(json.dumps(asdict(a)) + "\n")

    def _try(self, o: Outcome, source: str, n: int, proof: str) -> tuple[Attempt, Verdict]:
        new = with_proof(self.project, o.module, o.start, o.end, proof)
        v = check(self.project, o.module, o.decl, o.start, o.end, new)
        a = Attempt(
            decl=o.decl, source=source, n=n, proof=proof, accepted=False, failed=v.failed(),
            old_lines=v.detail.get("old_lines"), new_lines=v.detail.get("new_lines"),
        )
        shorter = a.new_lines is not None and a.old_lines is not None and a.new_lines < a.old_lines
        a.accepted = v.accepted and shorter
        if v.accepted and not shorter:
            a.error = "passed every gate but is not shorter"
        elif not v.accepted:
            a.error = lean_errors(v)
        o.attempts.append(a)
        self._record(a)
        if a.accepted and (o.best is None or a.new_lines < o.best.new_lines):
            o.best = a
        return a, v

    def run_one(self, name: str) -> Outcome:
        d = self.r.nodes[name]
        text = decl_text(self.project, d["module"], d["start_line"], d["end_line"])
        parts = split_decl(text)
        o = Outcome(name, d["module"], d["start_line"], d["end_line"],
                    proof_lines(parts[1]) if parts else 0)
        if parts is None:
            return o
        partner = self.duplicate_partner(name)
        if partner:
            a, _ = self._try(o, "duplicate", 0, f"by\n  apply {partner} <;> assumption")
            if a.accepted:
                return o
        if "long_proof" not in self.r.flags[name] and not partner:
            return o
        deps = sorted(set(d["value_deps"]) & set(self.r.nodes))
        dep_text = "\n".join(f"{m} : {self.r.nodes[m]['type']}" for m in deps)
        prompt = (
            f"File header:\n```lean\n{header(self.project, d['module'])}\n```\n\n"
            f"Project lemmas this proof currently uses (all declared earlier in the file):\n```lean\n{dep_text or '(none)'}\n```\n\n"
            + (f"Note: `{partner}`, declared earlier, has exactly the same statement.\n\n" if partner else "")
            + f"Declaration to shorten ({o.old_lines} proof lines):\n```lean\n{text}\n```"
        )
        history = ""
        for n in range(1, self.attempts + 1):
            reply = llm.ask(prompt + history, SYSTEM, model=self.model)
            proof = extract_proof(reply)
            if proof is None:
                history += "\n\nYour last reply had no ```lean block. Reply with one."
                continue
            a, _ = self._try(o, "llm", n, proof)
            if a.accepted:
                break
            history += (
                f"\n\nAttempt {n}:\n```lean\n{proof}\n```\nResult: {a.error}\n"
                "Fix it, or try a different approach. Reply with the full proof body again."
            )
        return o

    def run(self, names: list[str], workers: int = 3) -> list[Outcome]:
        out = []
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futs = {pool.submit(self.run_one, n): n for n in names}
            for f in as_completed(futs):
                try:
                    o = f.result()
                except Exception as e:  # one bad target must not stop the run
                    print(f"  {futs[f]}: error {e!r:.300}", flush=True)
                    continue
                best = f"{o.old_lines} -> {o.best.new_lines} lines ({o.best.source})" if o.best else "no accepted rewrite"
                print(f"  {o.decl}: {best} after {len(o.attempts)} attempt(s)", flush=True)
                out.append(o)
        return out


def apply_all(project: Path, outcomes: list[Outcome]) -> dict[str, str]:
    """Module sources with every accepted rewrite applied (bottom-up so line
    numbers stay valid)."""
    by_mod: dict[str, list[Outcome]] = {}
    for o in outcomes:
        if o.best:
            by_mod.setdefault(o.module, []).append(o)
    result = {}
    for mod, os_ in by_mod.items():
        lines = module_path(project, mod).read_text().splitlines(keepends=True)
        for o in sorted(os_, key=lambda o: -o.start):
            new = with_proof(project, mod, o.start, o.end, o.best.proof)
            lines[o.start - 1 : o.end] = [new]
        result[mod] = "".join(lines)
    return result
