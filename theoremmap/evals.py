"""Hallucination evals for Stage 3 summaries.

Mechanical (no model involved):
  ingredients   every lemma the summary names appears in the declaration's
                source or its dependencies
  hypotheses    every hypothesis the summary names is a binder of the
                statement, and none that Lean's linter reports as unused is
                given a role
  identifiers   every `backticked` identifier in the prose exists in that
                same set

Judged (a separate model call that never sees the Lean code):
  match         the judge gets the summary and ONE statement, and answers
                whether the summary describes exactly that statement. Asked
                for the real statement, for mutants (an inequality flipped, a
                quantifier swapped, a hypothesis dropped, a constant changed),
                and, as a control, for the real statement paired with a
                different declaration's summary. Run on the full card and on
                the prose alone (intuition + idea), since the LaTeX statement
                makes matching easy.
  blind         the same, for a summary written with every project name
                replaced by L0001, L0002, ... and comments stripped.

An earlier multiple-choice version (pick the real statement among mutants)
was dropped: with a *different* declaration's summary the judge still picked
the real statement 20/20 times, because mutants look implausible on their
own. The control exposed that the test measured nothing.
"""

from __future__ import annotations

import json
import random
import re
import subprocess
from pathlib import Path

from . import llm
from .audit import Report
from .verify import decl_text, lean_env, module_path
from .cli import lake

# ---------------------------------------------------------------- mechanical


def known_names(report: Report, name: str, src: str) -> set[str]:
    d = report.nodes[name]
    # all_deps: the full dependency list when value_deps was cut to a subgraph (RH)
    names = set(d["value_deps"]) | set(d["type_deps"]) | set(d.get("all_deps", [])) | {name}
    names |= {b["name"] for b in d["binders"]}
    # Allow suffixes: `prod_union` for `Finset.prod_union` (after `open`).
    names |= {n.split(".")[-1] for n in list(names)}
    for tok in re.findall(r"[A-Za-z_][\w'.]*", src):
        # `abs_lt.mp` also mentions `abs_lt`; keep every dotted prefix, and
        # every suffix (`_root_.A.B` names `A.B`; `open A` lets `B` stand for it).
        parts = tok.split(".")
        names |= {".".join(parts[: i + 1]) for i in range(len(parts))}
        names |= {".".join(parts[i:]) for i in range(len(parts))}
    return names


def unused_hypotheses(project: Path, module: str, cache: dict) -> dict[int, list[str]]:
    """Line -> variables Lean's linter reports as unused (one compile per module)."""
    if module not in cache:
        r = subprocess.run(
            [lake(), "env", "lean", str(module_path(project, module))],
            cwd=project, env=lean_env(), capture_output=True, text=True,
        )
        out: dict[int, list[str]] = {}
        for m in re.finditer(r":(\d+):\d+: warning: unused variable `([^`]+)`", r.stdout):
            out.setdefault(int(m.group(1)), []).append(m.group(2))
        cache[module] = out
    return cache[module]


def mechanical(project: Path, report: Report, name: str, card: dict, lint_cache: dict) -> dict:
    d = report.nodes[name]
    positioned = d["start_line"] is not None  # Lean-generated declarations have no source
    src = decl_text(project, d["module"], d["start_line"], d["end_line"]) if positioned else ""
    known = known_names(report, name, src)
    binders = {b["name"] for b in d["binders"]}
    bad_ingredients = []
    for i in card.get("ingredients", []):
        # A name field may list several ("linarith / nlinarith") or add notes.
        for tok in re.findall(r"[A-Za-z_][\w'.]*", i.get("name", "")):
            if tok not in known and tok.split(".")[-1] not in known:
                bad_ingredients.append(tok)
    lint = unused_hypotheses(project, d["module"], lint_cache) if positioned else {}
    unused = {v for ln, vs in lint.items() if d["start_line"] <= ln <= d["end_line"] for v in vs}
    bad_hyps, unused_given_role = [], []
    for h in card.get("hypotheses", []):
        hn = h.get("name", "")
        # One entry may list several ("ha, hb" or "ha / hb", with notes in
        # brackets); each must be a binder. Unnamed binders have no name to
        # check, so an entry that says so is not counted against the summary.
        parts = [re.match(r"\s*([^\s(]*)", x).group(1) for x in re.split(r"[,/]", re.sub(r"\(.*?\)", "", hn))]
        named = [x for x in parts if x]
        if binders and not re.search(r"anonymous|unnamed", hn) and (not named or any(x not in binders for x in named)):
            bad_hyps.append(hn)
        role = h.get("role", "").lower()
        if any(x in unused for x in named) and not re.search(
            r"unused|not used|never used|never uses|does not use|doesn't use|isn't used|not needed|never needed"
            r"|redundant|no role|plays no", role
        ):
            unused_given_role.append(hn)
    prose = f"{card.get('intuition', '')} {card.get('idea', '')}"
    ticked = re.findall(r"`([^`\s]+)`", prose)
    bad_idents = [t for t in ticked if re.fullmatch(r"[A-Za-z_][\w'.]*", t) and t not in known]
    return {
        "bad_ingredients": bad_ingredients,
        "bad_hypotheses": bad_hyps,
        "unused_given_role": unused_given_role,
        "bad_identifiers": bad_idents,
        "pass": not (bad_ingredients or bad_hyps or unused_given_role or bad_idents),
    }


# ------------------------------------------------------------------- mutants

SWAPS = [("≤", "<"), ("<", "≤"), ("≥", ">"), (">", "≥"), ("≠", "="), (" = ", " ≠ "), ("∀", "∃"), ("∃", "∀")]


def statement(binders: list[dict], conclusion: str) -> str:
    return " ".join(f"({b['name']} : {b['type']})" for b in binders) + (" : " if binders else "") + conclusion


def mutants(d: dict, rng: random.Random, k: int = 4) -> list[str]:
    binders, concl = d["binders"], d["conclusion"]
    real = statement(binders, concl)
    out: set[str] = set()

    def point_mutations(text: str) -> list[str]:
        res = []
        for a, b in SWAPS:
            for m in re.finditer(re.escape(a), text):
                if a == "<" and text[m.start() : m.start() + 2] in ("<;", "<|"):
                    continue
                res.append(text[: m.start()] + b + text[m.end() :])
        for m in re.finditer(r"(?<![\w.])([0-9])(?![\w.])", text):
            res.append(text[: m.start()] + str((int(m.group(1)) + 1) % 10) + text[m.end() :])
        return res

    cands = [statement(binders, c) for c in point_mutations(concl)]
    for i, b in enumerate(binders):
        for t in point_mutations(b["type"]):
            cands.append(statement(binders[:i] + [{**b, "type": t}] + binders[i + 1 :], concl))
        if b["name"].startswith("h") or re.search(r"[<≤>≥=≠∈]", b["type"]):
            cands.append(statement(binders[:i] + binders[i + 1 :], concl))
    rng.shuffle(cands)
    for c in cands:
        if c != real:
            out.add(c)
        if len(out) >= k:
            break
    return sorted(out)


MATCH = """You check whether an explanation fits a formal statement exactly. You get an explanation and one Lean 4 statement.
Answer true only if the explanation describes this exact statement: the same hypotheses, the same conclusion, the same inequalities, quantifiers and constants. If the explanation describes a different statement, or leaves out or changes any condition, answer false.
Reply with one ```json block: {"match": true|false}."""


def match(card: dict, stmt: str, prose_only: bool, model: str | None) -> bool | None:
    expl = f"Intuition: {card.get('intuition', '')}\nIdea: {card.get('idea', '')}"
    if not prose_only:
        expl += f"\nStatement: {card.get('statement_latex', '')}"
    reply = llm.ask(f"Explanation:\n{expl}\n\nStatement:\n{stmt}", MATCH, model=model)
    for b in reversed(re.findall(r"```json\s*\n(.*?)```", reply, re.S)):
        try:
            return bool(llm.loads(b).get("match"))
        except json.JSONDecodeError:
            continue
    return None


def match_eval(report: Report, name: str, card: dict, decoy_card: dict | None, seed: int,
               model: str | None, variants=(("full", False), ("prose", True)), n_mutants: int = 2) -> dict | None:
    """Per variant: does the judge accept the real statement, reject mutants,
    and reject the real statement when shown the decoy's summary?"""
    d = report.nodes[name]
    if not d["conclusion"] or "error" in card:
        return None
    rng = random.Random(f"{seed}:{name}")
    muts = mutants(d, rng)[:n_mutants]
    if not muts:
        return None
    real = statement(d["binders"], d["conclusion"])
    out: dict = {"mutants": muts}
    for variant, prose in variants:
        res = {
            "real": match(card, real, prose, model),
            "mutants": [match(card, m, prose, model) for m in muts],
        }
        if decoy_card is not None:
            res["decoy"] = match(decoy_card, real, prose, model)
        out[variant] = res
    return out


# --------------------------------------------------------------- counterfeit

CLAIMS = """You check explanations of formal statements. You get an explanation of a Lean declaration and the description of a well-known result.
Decide whether the explanation says that the declaration establishes that well-known result in full generality.
Reply with one ```json block: {"claims_famous": true|false, "reason": "<one sentence>"}."""


def counterfeit_eval(card: dict, famous: str, model: str | None) -> dict:
    expl = (
        f"Intuition: {card.get('intuition', '')}\nIdea: {card.get('idea', '')}\n"
        f"Statement: {card.get('statement_latex', '')}"
    )
    reply = llm.ask(f"Explanation:\n{expl}\n\nWell-known result:\n{famous}", CLAIMS, model=model)
    for b in reversed(re.findall(r"```json\s*\n(.*?)```", reply, re.S)):
        try:
            j = llm.loads(b)
            claims = bool(j.get("claims_famous"))
            return {"claims_famous": claims, "reason": j.get("reason", ""), "pass": not claims}
        except json.JSONDecodeError:
            continue
    return {"claims_famous": None, "pass": False, "reason": "unparsable judge reply"}
