"""New definitions: what a proof defines for itself, ranked by how much
of the proof is built on it.

Looking for a hidden "right definition of the integers" means looking at
definitions (not theorems) that the project introduces, that are not in
Mathlib, that many results use, and that are about integers or number
rings. This module does the part with no model: candidates and ranking.
A judge then reads the top candidates (see `judge`).
"""

from __future__ import annotations

import re
from pathlib import Path

from .llm import ask, loads

# Source text that is about integers or number rings
NUMBERS = re.compile(r"ℤ|ℕ|ℚ|\bInt\b|\bNat\b|\bRat\b|NumberField|𝓞|RingOfIntegers|integer|Integer|"
                     r"\bZMod\b|Padic|ℤ_\[|ℚ_\[|Adele|adele|HeightOneSpectrum")

JUDGE = """You read one definition from a large formal proof (Lean 4, Mathlib).
Question: does it define a new or non-standard way to represent or characterise the integers, a number ring,
or arithmetic on them (for example an object that handles addition and multiplication together, or treats
the integers geometrically), rather than a routine helper, a data bundle, or a standard Mathlib notion under
another name?
Reply with one ```json block:
{"answer": "yes" | "no", "what": "<one sentence: what this definition is, in plain English>",
 "standard_name": "<the closest standard mathematical notion, or empty>"}"""


def candidates(big, lib: set[str], idx: dict, src_root: Path, top: int = 300) -> list[dict]:
    """Project definitions ranked by direct project users, kept if their
    source mentions integers or number rings."""
    from .bigexport import GENERATED

    users = big.users()
    out = []
    for i, n in enumerate(big.names):
        if n in lib or GENERATED.search(n) or big.kind[i] not in ("def", "inductive", "opaque"):
            continue
        k = sum(1 for u in users[i] if big.names[u] not in lib)
        if k >= 5:
            out.append((k, i))
    out.sort(reverse=True)
    files: dict[str, list[str]] = {}
    res = []
    for k, i in out:
        n = big.names[i]
        place = idx.get(n)
        if not place:
            continue
        mod, kw, s, e = place
        if mod not in files:
            files[mod] = (src_root / (mod.replace(".", "/") + ".lean")).read_text(errors="replace").splitlines()
        text = "\n".join(files[mod][s - 1 : min(e, s + 40)])
        if not NUMBERS.search(text):
            continue
        res.append({"name": n, "kind": kw, "users": k, "module": mod, "line": s, "source": text})
        if len(res) >= top:
            break
    return res


def judge(c: dict, model: str | None = None) -> dict:
    reply = ask(f"Definition `{c['name']}` (used directly by {c['users']} results):\n\n{c['source'][:3000]}",
                JUDGE, model)
    m = re.findall(r"```json\s*\n(.*?)```", reply, re.S)
    try:
        j = loads(m[-1])
        return {"answer": j.get("answer", "").lower(), "what": j.get("what", ""),
                "standard_name": j.get("standard_name", "")}
    except (IndexError, ValueError):
        return {"answer": None, "what": "", "standard_name": ""}
