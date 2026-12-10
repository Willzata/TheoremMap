"""Stage 3: bottom-up summaries.

Declarations are summarised in dependency order: a declaration's prompt holds
its own Lean source, plus the formal statement *and* the summary of each
project declaration it uses directly. The model never sees anything else.

Scheduling is Kahn's algorithm run in parallel: a declaration becomes ready
when all its dependencies are summarised, and ready ones run on a pool.

Every summary is labelled [AI Summary]. It becomes "eval-passed" only through
theoremmap/evals.py.
"""

from __future__ import annotations

import json
import re
import threading
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from . import llm
from .audit import Report
from .verify import decl_text

SYSTEM = """You explain Lean 4 declarations to a mathematician who is still learning the subject.
Work only from the Lean code you are given. Do not rely on the declaration's name or on what you know about famous results: names can be wrong or misleading. If a statement is vacuous, trivial, or weaker than its name suggests, say so plainly.
Reply with one ```json block containing an object with these keys:
  "intuition": one plain-English sentence saying what the statement says. Avoid jargon where you can.
  "idea": one to three sentences on how the proof works (for a definition: what it defines and what it is for).
  "statement_latex": the statement in LaTeX, faithful to the Lean: every hypothesis, the exact inequalities and quantifiers. Wrap every formula in $...$.
In every field, write all mathematics (symbols, subscripts, powers, even a_n or 2^k) as LaTeX inside $...$; never as plain text.
  "ingredients": a list of {"name", "role"} for the lemmas the proof relies on. Each name must appear in the code you were given.
  "hypotheses": a list of {"name", "role"} for each named hypothesis of the statement, saying what it is used for."""


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def rename_map(names: list[str]) -> dict[str, str]:
    return {n: f"L{i:04d}" for i, n in enumerate(sorted(names))}


def apply_renames(text: str, renames: dict[str, str]) -> str:
    if not renames:
        return text
    # Longest first so `foo_bar` is not hit by `foo`. Lean identifiers may
    # contain letters, digits, _, ' and . ; treat those as word characters.
    pat = re.compile(
        r"(?<![\w'.])(" + "|".join(re.escape(n) for n in sorted(renames, key=len, reverse=True)) + r")(?![\w'])"
    )
    return pat.sub(lambda m: renames[m.group(1)], text)


def parse_card(reply: str) -> dict | None:
    blocks = re.findall(r"```json\s*\n(.*?)```", reply, re.S)
    for b in reversed(blocks):
        try:
            card = json.loads(b)
        except json.JSONDecodeError:
            continue
        if isinstance(card, dict) and {"intuition", "idea", "statement_latex"} <= card.keys():
            return card
    return None


class Summarizer:
    def __init__(self, project: Path, report: Report, model: str | None = None, blind: bool = False,
                 system: str = SYSTEM, no_comments: bool = False):
        self.system = system
        self.no_comments = no_comments
        self.project = project.resolve()
        self.r = report
        self.model = model
        self.blind = blind
        self.cards: dict[str, dict] = {}
        self._lock = threading.Lock()
        self.renames = rename_map(list(report.nodes)) if blind else {}

    def deps(self, name: str) -> list[str]:
        return sorted(self.r.graph.deps[name])

    def prompt(self, name: str) -> str:
        d = self.r.nodes[name]
        src = decl_text(self.project, d["module"], d["start_line"], d["end_line"])
        parts = []
        for m in self.deps(name):
            e = self.r.nodes[m]
            card = self.cards.get(m)
            line = f"{m} : {e['type']}"
            if card:
                line += f"\n  -- explained as: {card.get('intuition', '')}"
            parts.append(line)
        deps = "\n".join(parts) or "(none)"
        text = (
            f"Project declarations this one uses directly (formal statement, then their explanation):\n"
            f"```lean\n{deps}\n```\n\nDeclaration to explain ({d['kind']}):\n```lean\n{src}\n```"
        )
        if self.blind or self.no_comments:
            text = strip_comments(text)
        if self.blind:
            text = apply_renames(text, self.renames)
        return text

    def summarize(self, name: str) -> dict:
        prompt = self.prompt(name)
        card = None
        for retry in range(2):
            reply = llm.ask(prompt + ("\n\nReply with one ```json block." if retry else ""), self.system, model=self.model)
            card = parse_card(reply)
            if card:
                break
        card = card or {"error": "no parsable reply"}
        card["label"] = "AI Summary"
        card["blind"] = self.blind
        return card

    def run(self, names: list[str] | None = None, workers: int = 3, on_done=None) -> dict[str, dict]:
        """Summarise `names` (default: all) and everything they depend on."""
        g = self.r.graph
        want = set(g.nodes) if names is None else set().union(*({n} | g.upstream(n) for n in names))
        want -= set(self.cards)  # already summarised (e.g. a resumed run)
        remaining = {n: len(g.deps[n] & want) for n in want}
        ready = sorted(n for n, k in remaining.items() if k == 0)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            running = {}
            while ready or running:
                while ready and len(running) < workers:
                    n = ready.pop()
                    running[pool.submit(self.summarize, n)] = n
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in done:
                    n = running.pop(f)
                    with self._lock:
                        self.cards[n] = f.result()
                    if on_done:
                        on_done(n, self.cards[n])
                    for u in g.users[n] & want:
                        remaining[u] -= 1
                        if remaining[u] == 0:
                            ready.append(u)
        return self.cards
