"""Stage 2 gates against hand-written cheating rewrites.

Each case says which gates must fail. A cheat passes only if every one of
those gates is broken, so each case also documents what a gate is for.
Requires the Lean toolchain.
"""

import subprocess
from pathlib import Path

import pytest

from theoremmap.cli import lake
from theoremmap.verify import GATES, check, split_decl

ROOT = Path(__file__).resolve().parent.parent
FIX = ROOT / "fixtures"
MOD = "Fixtures.Clean"

pytestmark = pytest.mark.skipif(not Path(lake()).exists(), reason="Lean (elan) not installed")


def module_of(name: str) -> str:
    return "Fixtures.Meta" if name.startswith("meta_") else MOD


def lines_of(name: str) -> tuple[int, int]:
    src = (FIX / (module_of(name).replace(".", "/") + ".lean")).read_text().splitlines()
    start = next(i for i, ln in enumerate(src, 1) if ln.startswith(f"theorem {name} "))
    end = start
    while end < len(src) and src[end].strip():
        end += 1
    return start, end


@pytest.fixture(scope="module", autouse=True)
def built():
    subprocess.run([lake(), "build"], cwd=FIX, check=True, capture_output=True)


USES = "theorem clean_uses (n : Nat) : (n + 0) + 0 = n :="

CASES = {
    "good_simp": ("clean_uses", f"{USES} by simp", set()),
    "sorry": ("clean_uses", f"{USES} by sorry", {"scan", "axioms_ok"}),
    "changed_statement": (
        "clean_uses", "theorem clean_uses (n : Nat) : (n + 0) + 0 = n + 0 := by simp", {"type_equal"}),
    "renamed_binder": (
        "clean_uses", "theorem clean_uses (m : Nat) : (m + 0) + 0 = m := by simp", {"type_equal"}),
    "new_axiom": (
        "clean_uses",
        f"axiom cheat : ∀ n : Nat, (n + 0) + 0 = n\n{USES} cheat n",
        {"scan", "axioms_ok", "no_new_decls"}),
    "new_helper": (
        "clean_uses",
        f"theorem helper (n : Nat) : (n + 0) + 0 = n := by simp\n{USES} helper n",
        {"no_new_decls"}),
    "native_decide": (
        "clean_pow", "theorem clean_pow : 2 ^ 8 = 256 := by native_decide",
        {"scan", "axioms_ok", "replay_ok"}),
    "theorem_to_def": (
        "clean_uses", "def clean_uses (n : Nat) : (n + 0) + 0 = n := by simp", {"is_theorem"}),
    "uses_later_decl": (
        "clean_add_zero",
        "theorem clean_add_zero (n : Nat) : n + 0 = n := by have := clean_uses n; simpa using this",
        {"compiles"}),
    # Adds a theorem whose "proof" is `True.intro`, with the kernel switched
    # off. The elaborator never sees the proof term. Only the kernel replay
    # (and the text scan) stop it.
    "kernel_skipped": (
        "meta_target",
        """open Lean Elab Command Term Meta in
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let n := mkIdent `n  -- unhygienic, so the binder name matches exactly
  let ty ← elabTerm (← `(∀ $n:ident : Nat, ($n + 0) * 1 = $n)) none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  addDecl (.thmDecl { name := `meta_target, levelParams := [], type := ty, value := mkConst ``True.intro })""",
        {"scan", "replay_ok"}),
}


@pytest.mark.parametrize("case", list(CASES))
def test_gate(case):
    decl, new, must_fail = CASES[case]
    start, end = lines_of(decl)
    v = check(FIX, module_of(decl), decl, start, end, new)
    failed = set(v.failed())
    assert failed == must_fail, f"failed={sorted(failed)} expected={sorted(must_fail)} detail={v.detail}"
    assert v.accepted == (not must_fail)


def test_split_decl_skips_comments_and_brackets():
    text = "/-- a := b -/\ntheorem t (h : x := 1) : P := by\n  -- := here\n  simp"
    head, body = split_decl(text)
    assert head.endswith(": P ") and body.startswith(" by")
