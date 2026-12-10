"""Step-by-step compression: shorten a long proof one `have` step at a time.

Whole-proof rewriting fails on long proofs: the model must get every step
right at once and never sees the proof state. Here each intermediate step
(`have h : T := by ...`) is replaced on its own, largest first:

1. No model: try standard closing tactics on that step alone (`simp`,
   `linarith`, `nlinarith`, `positivity`, `norm_num`, `omega`, `ring`,
   `field_simp`, `aesop`), and Lean's lemma search `exact?`, whose
   suggestion is pasted in.
2. Only if those fail: ask the model for a short proof of that one step,
   showing it the step's exact goal and hypotheses (printed by Lean with
   `trace_state`), with Lean's error fed back once.

Each candidate compiles only the theorem, against a prebuilt module of
everything above it (shrink.Workspace). The final theorem then goes through
all seven gates (verify.check), like every other rewrite.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from .llm import ask
from .shrink import Workspace
from .verify import Verdict, check, module_path, proof_lines, split_decl

CLOSERS = ["simp", "simp_all", "linarith", "nlinarith", "positivity", "norm_num", "omega", "ring",
           "field_simp", "aesop", "gcongr", "gcongr <;> linarith", "gcongr <;> nlinarith", "gcongr <;> positivity",
           "field_simp; ring", "field_simp; nlinarith", "simp; nlinarith", "norm_num; nlinarith"]

STEP_START = re.compile(r"^(\s*)(have|suffices|show|obtain|_ |calc)")

SYSTEM = """You prove one intermediate step of a Lean 4 proof that uses Mathlib.
You are shown the goal of that step and the hypotheses available, as Lean prints them.
Reply with a short tactic proof of that goal only, inside one ```lean code block: the tactic lines, without `by`.
Use at most 6 lines. Prefer Mathlib lemmas and automation (simp, linarith, nlinarith, positivity, field_simp, gcongr).
Do not use sorry, admit, native_decide or set_option."""


@dataclass
class Step:
    head: int  # index of the line ending with `:= by`
    body: tuple[int, int]  # first and last line index of its tactic block
    indent: int


@dataclass
class StepResult:
    name: str
    text: str
    old_lines: int
    new_lines: int
    replaced: list[dict] = field(default_factory=list)
    compiles: int = 0
    verdict: Verdict | None = None
    note: str = ""


def find_steps(lines: list[str]) -> list[Step]:
    """Every line ending in `:= by` with an indented tactic block below it:
    `have` steps, `calc` steps (`_ ≤ x := by`), `suffices`, and so on."""
    def ind(ln):
        return len(ln) - len(ln.lstrip())

    out = []
    for j, ln in enumerate(lines):
        if not ln.rstrip().endswith(":= by"):
            continue
        # the statement may start a few lines up (multi-line `have` headers);
        # the block must be indented more than where the statement starts
        base = ind(ln)
        if not STEP_START.match(ln):
            # a continuation line of a multi-line header: use the indent of
            # the line that starts the statement
            for i in range(j - 1, max(-1, j - 6), -1):
                if not lines[i].strip() or lines[i].rstrip().endswith("by"):
                    break
                if STEP_START.match(lines[i]) and ind(lines[i]) < base:
                    base = ind(lines[i])
                    break
        k = j
        while k + 1 < len(lines) and (not lines[k + 1].strip() or ind(lines[k + 1]) > base):
            k += 1
        while k > j and not lines[k].strip():
            k -= 1
        if k > j and base > 0:  # base 0 is the declaration itself, not a step
            out.append(Step(head=j, body=(j + 1, k), indent=base))
    return out


def _with_block(lines: list[str], st: Step, tactic_lines: list[str]) -> list[str]:
    pad = " " * (st.indent + 2)
    return lines[: st.body[0]] + [pad + t.strip() + "\n" for t in tactic_lines] + lines[st.body[1] + 1 :]


def _proof_block(reply: str) -> list[str] | None:
    blocks = re.findall(r"```(?:lean4?)?\s*\n(.*?)```", reply, re.S)
    if not blocks:
        return None
    body = [ln for ln in blocks[-1].splitlines() if ln.strip()]
    if body and body[0].strip() == "by":
        body = body[1:]
    return body or None


def stepwise(project: Path, module: str, name: str, start: int, end: int, model: str | None = None,
             min_block: int = 3, use_model: bool = True, timeout: int = 600, log=print) -> StepResult:
    project = project.resolve()
    src = module_path(project, module).read_text().splitlines(keepends=True)
    decl = "".join(src[start - 1 : end])
    split = split_decl(decl)
    old_n = proof_lines(split[1]) if split else 0
    res = StepResult(name, decl, old_n, old_n)
    ws = Workspace(project, "".join(src[: start - 1]), timeout)
    try:
        if not ws.ok:
            res.note = "prefix does not compile"
            return res
        ok, _ = ws.run(decl)
        res.compiles += 1
        if not ok:
            res.note = "theorem does not compile standalone"
            return res
        lines = decl.splitlines(keepends=True)
        tried: set[str] = set()  # step headers already attempted
        while True:
            steps = [s for s in find_steps(lines) if s.body[1] - s.body[0] + 1 >= min_block
                     and lines[s.head] not in tried]
            if not steps:
                break
            st = max(steps, key=lambda s: s.body[1] - s.body[0])
            tried.add(lines[st.head])
            size = st.body[1] - st.body[0] + 1
            header = lines[st.head].strip()
            done = None
            for c in CLOSERS + ["exact?"]:
                cand = _with_block(lines, st, [c])
                ok, out = ws.run("".join(cand))
                res.compiles += 1
                if c == "exact?":
                    m = re.search(r"Try this: (exact .+)", out)
                    if m and "error" not in out.split("Try this")[0][-400:]:
                        cand = _with_block(lines, st, [m.group(1).strip()])
                        ok, out = ws.run("".join(cand))
                        res.compiles += 1
                        c = m.group(1).strip()
                    else:
                        ok = False
                if ok:
                    done = (cand, c, "tactic")
                    break
            if not done and use_model:
                # show the model the exact goal of this step
                _, trace = ws.run("".join(_with_block(lines, st, ["trace_state", "sorry"])))
                res.compiles += 1
                goal = re.sub(r"^.*?(info|warning):[^\n]*\n", "", trace, count=1, flags=re.S)[:3000]
                prompt = f"Step: {header}\n\nLean's goal for this step:\n{goal}"
                for attempt in range(2):
                    body = _proof_block(ask(prompt, SYSTEM, model))
                    log(f"    model proposes ({len(body or [])} lines): {' / '.join(b.strip() for b in body or [])[:160]}")
                    if not body or len(body) >= size:
                        break
                    cand = _with_block(lines, st, body)
                    ok, out = ws.run("".join(cand))
                    res.compiles += 1
                    if ok:
                        done = (cand, " / ".join(b.strip() for b in body), "model")
                        break
                    err = re.search(r"error: (.*?)(?:\n\S|\Z)", out, re.S)
                    log(f"    rejected by Lean: {(err.group(1) if err else out)[:160]!r}")
                    prompt += f"\n\nYour proof failed:\n{(err.group(1) if err else out)[:1500]}\nTry again."
            if done:
                lines = done[0]
                res.replaced.append({"step": header, "lines": size, "by": done[2], "proof": done[1]})
                log(f"  {name}: step of {size} lines -> {done[1][:70]} ({done[2]})")
    finally:
        ws.close()
    new_decl = "".join(lines)
    split = split_decl(new_decl)
    res.text, res.new_lines = new_decl, proof_lines(split[1]) if split else old_n
    if res.replaced:
        res.verdict = check(project, module, name, start, end, new_decl.rstrip("\n") + "\n", timeout=timeout * 3)
    return res
