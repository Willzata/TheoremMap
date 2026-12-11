"""A short numbered walkthrough of how the main result is proved.

Key steps are chosen from the graph, not by the model: start with the
non-routine results the main theorem uses directly, then repeatedly open up
the step with the most proof below it, until there are enough steps. The
model only writes prose connecting the chosen steps' existing summaries, and
every step it writes must cite those names and no others.
"""

from __future__ import annotations

import json
import re

from .audit import Report, line_count
from .llm import ask, loads

SYSTEM = """You explain formal proofs to a reader who is learning the mathematics.
You are given the main theorem and a few key intermediate results, each with a
checked statement and a short summary. Write a walkthrough of how the main
theorem is proved from them.

Rules:
- Use only the results given. Cite each by its exact name in "names".
- Every given result must be cited by at least one step.
- Plain English first. Write every formula, subscript or power as LaTeX
  inside $...$ (never plain text like a_n or 2^k).
- Say what each step contributes and why it is needed, not how Lean proves it.
- Do not claim anything the summaries do not support.

Reply with one ```json block:
{"title": "...", "overview": "<2-3 sentences: the strategy in plain English>",
 "steps": [{"names": ["..."], "text": "<2-4 sentences>"}]}"""


def key_steps(r: Report, root: str, k: int = 8, routine=None) -> list[str]:
    routine = routine or (lambda n: False)
    upstream = r.graph.upstream(root)
    if any(r.nodes[n].get("weight_share") for n in upstream):
        # dominator weights (share of the proof hanging on each result) when known
        weight = {n: r.nodes[n].get("weight_share") or 0.0 for n in upstream | {root}}
        routine = (lambda f: (lambda n: f(n) or (r.nodes[n]["kind"] != "theorem")))(routine)
    else:
        weight = {n: line_count(r.nodes[n]) + sum(line_count(r.nodes[m]) for m in r.graph.upstream(n))
                  for n in upstream | {root}}

    def children(n, depth=0):
        """Non-routine dependencies; a routine one (often a one-line wrapper
        such as `riemannHypothesis := rhOfAll`) is looked through to its own."""
        out = []
        for m in r.graph.deps[n]:
            if m not in weight:
                continue
            if routine(m) and depth < 4:
                out += [x for x in children(m, depth + 1) if x not in out]
            elif not routine(m):
                out.append(m)
        return sorted(set(out), key=lambda m: -weight[m])

    if any(r.nodes[n].get("own_size") for n in upstream):
        # Large proofs whose spine is thin: half the steps from the top of the
        # spine (the logic), half from the largest proofs (where the work is).
        thms = [n for n in upstream if r.nodes[n]["kind"] == "theorem"]
        chain = sorted(thms, key=lambda n: -weight.get(n, 0))
        heavy = sorted(thms, key=lambda n: -(r.nodes[n].get("own_size") or 0))
        chosen = []
        for n in chain:
            if len(chosen) >= k // 2:
                break
            if not routine(n) and (r.nodes[n].get("own_size") or 0) > 50:
                chosen.append(n)
        for n in heavy:
            if len(chosen) >= k:
                break
            if n not in chosen:
                chosen.append(n)
        order = {n: i for i, n in enumerate(r.graph.topo_order())}
        return sorted(chosen, key=lambda n: order[n])
    chosen = children(root)[:k]
    opened = set()
    while len(chosen) < k:
        candidates = [n for n in chosen if n not in opened and children(n)]
        if not candidates:
            break
        n = max(candidates, key=lambda m: weight[m])
        opened.add(n)
        for m in children(n):
            if m not in chosen and len(chosen) < k:
                chosen.append(m)
    order = {n: i for i, n in enumerate(r.graph.topo_order())}
    return sorted(chosen, key=lambda n: order[n])


def card_text(r: Report, n: str, cards: dict) -> str:
    c = cards.get(n, {})
    return (f"### {n}\nLean statement: {r.nodes[n]['type']}\n"
            f"Statement: {c.get('statement_latex', '')}\nIntuition: {c.get('intuition', '')}\n"
            f"Proof idea: {c.get('idea', '')}\n")


def write_story(r: Report, root: str, cards: dict, k: int = 8, model: str | None = None,
                routine=None) -> dict:
    steps = key_steps(r, root, k, routine)
    uses = {n: sorted(m for m in steps if m in r.graph.upstream(n)) for n in steps}
    axioms = r.nodes[root].get("axioms") or []
    facts = ("## Checked facts\nLean's kernel accepts the main theorem. Axioms it depends on: "
             + (", ".join(sorted(axioms)) if axioms else "not recorded") + ". Do not speculate about"
             " whether the proof is valid; describe how it is structured.\n\n")
    prompt = (facts + f"## Main theorem\n{card_text(r, root, cards)}\n## Key results (dependencies first)\n"
              + "\n".join(card_text(r, n, cards) + f"Uses (among these): {', '.join(uses[n]) or 'none'}\n"
                          for n in steps))
    reply = ask(prompt, SYSTEM, model)
    blocks = re.findall(r"```json\s*\n(.*?)```", reply, re.S)
    story = loads(blocks[-1]) if blocks else {}
    allowed = set(steps) | {root}
    cited = {n for s in story.get("steps", []) for n in s.get("names", [])}
    story["root"] = root
    story["key_steps"] = steps
    story["check"] = {
        "unknown names cited": sorted(cited - allowed),
        "key steps never cited": sorted(set(steps) - cited),
    }
    story["check"]["ok"] = not story["check"]["unknown names cited"] and not story["check"]["key steps never cited"]
    return story
