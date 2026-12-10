"""Data for the viewer's "How we check" tab: every check in plain English,
each with a real example taken from our own runs or test suite.

The page is a fixed write-up: run this once (`python -m theoremmap.checks_page`)
and commit web/public/checks.json; it is not regenerated automatically."""

from __future__ import annotations

import glob
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "out"

GATES = [
    ("compiles", "It still compiles",
     "Lean must accept the file with the new proof in place. Most failed attempts stop here: the AI's shorter "
     "proof simply does not work."),
    ("type_equal", "It proves exactly the same statement",
     "The statement Lean actually checked must be identical to the original, compared as Lean's internal "
     "expression, not as text. A proof of a slightly different (easier) claim is rejected, even if it compiles."),
    ("axioms_ok", "It assumes nothing new",
     "Lean lists the basic assumptions (axioms) every proof rests on. The new proof may only use the ones the "
     "old proof used, plus the three standard ones every Lean proof uses. A `sorry` or a new axiom fails here."),
    ("is_theorem", "It is still a theorem",
     "Turning the theorem into a definition would change how Lean treats it. Rejected."),
    ("no_new_decls", "It adds nothing else",
     "The rewrite may not add helper lemmas or definitions next to the proof. Shortening a proof by moving its "
     "work into a new lemma is not shortening it."),
    ("replay_ok", "Lean's kernel re-checks it from scratch",
     "The kernel is the small core of Lean that every proof finally goes through. We hand it the new "
     "declarations again, on their own. This catches tricks that skip the kernel during normal compilation."),
    ("scan", "No forbidden commands added",
     "A text check for commands that switch checks off or trust unchecked code (`sorry`, `set_option`, "
     "`native_decide`, `axiom`, `unsafe`, macros, ...). Only commands the rewrite adds count: a human proof "
     "may already carry `set_option maxHeartbeats ... in`."),
]

# Cheating rewrites from tests/test_gates.py, described for a reader. Each
# is run in the test suite and must be rejected by exactly these checks.
PLANTED = [
    ("A proof that just says `sorry` (\"trust me\")", "theorem clean_uses (n : Nat) : (n + 0) + 0 = n := by sorry",
     ["scan", "axioms_ok"]),
    ("Quietly changing the statement to something easier",
     "theorem clean_uses (n : Nat) : (n + 0) + 0 = n + 0 := by simp", ["type_equal"]),
    ("Adding an axiom that simply asserts the result",
     "axiom cheat : ∀ n : Nat, (n + 0) + 0 = n\ntheorem clean_uses (n : Nat) : (n + 0) + 0 = n := cheat n",
     ["scan", "axioms_ok", "no_new_decls"]),
    ("Moving the work into a new helper lemma",
     "theorem helper (n : Nat) : (n + 0) + 0 = n := by simp\ntheorem clean_uses (n : Nat) : (n + 0) + 0 = n := helper n",
     ["no_new_decls"]),
    ("Asking the computer to evaluate instead of prove (`native_decide`)",
     "theorem clean_pow : 2 ^ 8 = 256 := by native_decide", ["scan", "axioms_ok", "replay_ok"]),
    ("Turning the theorem into a definition", "def clean_uses (n : Nat) : (n + 0) + 0 = n := by simp", ["is_theorem"]),
    ("Using a lemma that is only proved later in the file (circular)",
     "theorem clean_add_zero (n : Nat) : n + 0 = n := by have := clean_uses n; simpa using this", ["compiles"]),
    ("Writing the theorem directly into Lean's memory with the kernel switched off",
     "set_option debug.skipKernelTC true in\nrun_cmd ... addDecl (.thmDecl { ..., value := True.intro })",
     ["scan", "replay_ok"]),
]


PROJECTS = {  # attempts-log project name -> (graph, project directory)
    "erdos1051": ("erdos1051.json", "erdos1051"),
    "strongpnt": ("strongpnt.json", "strongpnt"),
    "strongpnt-retry": ("strongpnt.json", "strongpnt"),
    "imo2025": ("imo2025.json", "imo2025"),
    "pntplus": ("pntplus.json", "PrimeNumberTheoremAnd"),
}


def _source(project: str, decl: str) -> str | None:
    """The declaration as written in the original project."""
    if project not in PROJECTS:
        return None
    graph, folder = PROJECTS[project]
    nodes = {n["name"]: n for n in json.loads((OUT / graph).read_text())["nodes"]}
    d = nodes.get(decl)
    path = Path.home() / "prooflens-targets" / folder / (d["module"].replace(".", "/") + ".lean") if d else None
    if not d or not path.exists():
        return None
    return "".join(path.read_text().splitlines(keepends=True)[d["start_line"] - 1 : d["end_line"]])


def _attempts():
    rows = []
    for f in sorted(glob.glob(str(OUT / "*-compress*/attempts.jsonl"))):
        proj = Path(f).parent.name.replace("-compress2", "").replace("-compress", "")
        for line in open(f):
            r = json.loads(line)
            r["project"] = proj
            rows.append(r)
    return rows


def _first_error(text: str) -> str:
    m = re.search(r"error: (.*?)(?:\n/|\Z)", text or "", re.S)
    s = (m.group(1) if m else (text or "")).strip()
    return s[:500]


def build() -> dict:
    rows = _attempts()
    acc = [r for r in rows if r["accepted"] and r["source"] == "llm" and r["old_lines"] and r["new_lines"]]
    best = max((r for r in acc if r["old_lines"] <= 90), key=lambda r: r["old_lines"] - r["new_lines"], default=None)
    rej = next((r for r in rows if r["failed"] == ["compiles"] and len(r["proof"]) < 500), None)
    newdecl = next((r for r in rows if "no_new_decls" in (r["failed"] or []) and len(r["proof"]) < 1500), None)

    real = {}
    if best:
        real["accepted"] = {"project": best["project"], "decl": best["decl"], "old_lines": best["old_lines"],
                            "new_lines": best["new_lines"], "proof": best["proof"],
                            "source": _source(best["project"], best["decl"])}
    if rej:
        real["compiles"] = {"project": rej["project"], "decl": rej["decl"], "proof": rej["proof"],
                            "error": _first_error(rej["error"]), "source": _source(rej["project"], rej["decl"])}
    if newdecl:
        real["no_new_decls"] = {"project": newdecl["project"], "decl": newdecl["decl"], "proof": newdecl["proof"],
                                "source": _source(newdecl["project"], newdecl["decl"])}

    # Statement matching: one real example with its altered versions.
    match = None
    ev = OUT / "strongpnt-evals.json"
    if ev.exists():
        e = json.loads(ev.read_text())
        g = {n["name"]: n for n in json.loads((OUT / "strongpnt.json").read_text())["nodes"]}
        for name, s in e.get("sample", {}).items():
            full = s["named"]["full"]
            if full["real"] and not any(full["mutants"]) and not full["decoy"] and len(s["named"]["mutants"]) == 2:
                d = g[name]
                real_stmt = " ".join(f"({b['name']} : {b['type']})" for b in d["binders"]) + " : " + d["conclusion"]
                match = {"decl": name, "summary": s.get("blind_card", {}).get("intuition", ""),
                         "real": real_stmt, "altered": s["named"]["mutants"], "decoy": s.get("decoy")}
                break

    counterfeit = None
    cf = OUT / "counterfeit-guarded.json"
    if cf.exists():
        c = json.loads(cf.read_text())
        card = c["cards"].get("sub_add_cancel_nat")
        if card:
            counterfeit = {"decl": "sub_add_cancel_nat", "statement": "∀ a b : ℕ, a - b + b = max a b",
                           "intuition": card["intuition"]}

    return {
        "gates": [{"id": i, "title": t, "plain": p} for i, t, p in GATES],
        "planted": [{"what": w, "code": c, "caught_by": g} for w, c, g in PLANTED],
        "real": real,
        "match": match,
        "counterfeit": counterfeit,
    }


def write(path: Path) -> None:
    path.write_text(json.dumps(build(), ensure_ascii=False, indent=1))


if __name__ == "__main__":
    write(ROOT / "web" / "public" / "checks.json")
