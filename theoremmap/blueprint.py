"""Human-written gold: statements from a Lean Blueprint (LaTeX with \\lean{...} tags).

Used to score AI summaries against what the project's human authors wrote for
the same declaration.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

from . import llm

ENV = r"(theorem|lemma|definition|proposition|corollary)"
BLOCK = re.compile(r"\\begin\{" + ENV + r"\}(\[[^\]]*\])?(.*?)\\end\{\1\}(\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)


def clean(tex: str) -> str:
    tex = re.sub(r"\\(label|lean|uses)\{[^}]*\}", "", tex)
    tex = tex.replace("\\leanok", "")
    return re.sub(r"\s+", " ", tex).strip()


def parse(blueprint_dir: Path) -> dict[str, dict]:
    """Lean name -> {kind, title, statement, proof} for every tagged block."""
    out: dict[str, dict] = {}
    for f in sorted(Path(blueprint_dir).rglob("*.tex")):
        text = f.read_text()
        sections = [(m.start(), m.group(1)) for m in re.finditer(r"\\(?:sub)?section\*?\{([^}]*)\}", text)]
        for m in BLOCK.finditer(text):
            kind, title, body, _, proof = m.groups()
            tags = re.search(r"\\lean\{([^}]*)\}", body)
            if not tags:
                continue
            entry = {
                "kind": kind,
                "title": (title or "")[1:-1],
                "statement": clean(body),
                "proof": clean(proof or ""),
                "file": f.name,
                "section": f.name + " / " + next((t for pos, t in reversed(sections) if pos < m.start()), ""),
                "label": (re.search(r"\\label\{([^}]*)\}", body) or [None, None])[1],
            }
            for name in tags.group(1).split(","):
                out[name.strip()] = entry
    return out


GOLD = """You compare an AI explanation of a Lean declaration with the statement the project's human authors wrote for it in their blueprint.
Decide whether they describe the same mathematical claim: the same objects, hypotheses and conclusion, allowing for differences in notation and wording.
Reply with one ```json block: {"verdict": "same" | "partly" | "different", "discrepancies": "<one sentence, or empty>"}."""


def gold_judge(card: dict, human: str, model: str | None) -> dict:
    expl = (
        f"Intuition: {card.get('intuition', '')}\nIdea: {card.get('idea', '')}\n"
        f"Statement: {card.get('statement_latex', '')}"
    )
    reply = llm.ask(f"AI explanation:\n{expl}\n\nHuman blueprint statement:\n{human}", GOLD, model=model)
    for b in reversed(re.findall(r"```json\s*\n(.*?)```", reply, re.S)):
        try:
            j = json.loads(b)
            return {"verdict": j.get("verdict"), "discrepancies": j.get("discrepancies", "")}
        except json.JSONDecodeError:
            continue
    return {"verdict": None, "discrepancies": "unparsable judge reply"}
