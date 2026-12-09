"""Removing declarations: duplicate merging and the removal gate."""

import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from theoremmap.cli import lake
from theoremmap.prune import merge_duplicates, prune
from theoremmap.verify import check_module, module_path

FIX = Path(__file__).resolve().parent.parent / "fixtures"
MOD = "Fixtures.Clean"


def test_merge_duplicates_redirects_uses_not_own_body():
    src = (
        "theorem a : 1 = 1 := rfl\n"
        "theorem b : 1 = 1 := rfl\n"
        "theorem c : 1 = 1 := b\n"
        "theorem b' : 1 = 1 := b\n"
    )
    node = lambda line, h: {"kind": "theorem", "type_hash": h, "type_deps": [], "type": "1 = 1",
                            "start_line": line, "end_line": line}
    r = SimpleNamespace(nodes={"a": node(1, 7), "b": node(2, 7), "c": node(3, 7), "b'": node(4, 9)})
    new, redirect = merge_duplicates(src, r)
    assert redirect == {"b": "a", "c": "a"}
    assert new.splitlines() == [
        "theorem a : 1 = 1 := rfl",
        "theorem b : 1 = 1 := rfl",
        "theorem c : 1 = 1 := a",
        "theorem b' : 1 = 1 := a",
    ]


lean = pytest.mark.skipif(not Path(lake()).exists(), reason="Lean (elan) not installed")


@pytest.fixture(scope="module")
def built():
    subprocess.run([lake(), "build"], cwd=FIX, check=True, capture_output=True)


@lean
def test_prune_deletes_only_what_is_unused(built):
    src = module_path(FIX, MOD).read_text()
    new, unused, v = prune(FIX, MOD, src, keep=["clean_uses"], merge=False)
    assert unused == ["clean_double", "clean_double_eq", "clean_pow", "clean_pred"]
    assert "clean_add_zero" in new and "clean_double" not in new
    assert v.accepted, v.failed()
    assert sorted(v.detail["compare"]["removed"]) == unused


@lean
def test_removal_must_be_declared(built):
    src = module_path(FIX, MOD).read_text()
    new = src.replace("theorem clean_pow : 2 ^ 8 = 256 := by decide\n", "")
    assert not check_module(FIX, MOD, new).accepted
    assert check_module(FIX, MOD, new, deleted=("clean_pow",)).accepted


def test_merge_skips_duplicates_with_different_binders():
    src = "theorem a {x : Nat} : x = x := rfl\ntheorem b (x : Nat) : x = x := rfl\ntheorem c : 1 = 1 := b 1\n"
    node = lambda line, t: {"kind": "theorem", "type_hash": 5, "type_deps": [], "type": t,
                            "start_line": line, "end_line": line}
    r = SimpleNamespace(nodes={"a": node(1, "∀ {x : ℕ}, x = x"), "b": node(2, "∀ (x : ℕ), x = x"),
                               "c": node(3, "1 = 1")})
    new, redirect = merge_duplicates(src, r)
    assert redirect == {} and new == src


def test_textual_mentions_are_kept():
    from theoremmap.graph import Graph
    from theoremmap.prune import mentioned_in_kept_text

    src = ("theorem helper : True := trivial\n"
           "theorem main : 1 = 1 := by simp [helper]\n"
           "theorem dead : True := trivial\n")
    node = lambda line: {"module": "M", "start_line": line, "end_line": line}
    r = SimpleNamespace(nodes={"helper": node(1), "main": node(2), "dead": node(3)},
                        graph=Graph(["helper", "main", "dead"], {"helper": set(), "main": set(), "dead": set()}))
    assert mentioned_in_kept_text(r, {"M": src}, {"main"}) == {"main", "helper"}


def test_only_ordinary_declarations_are_deletable():
    from theoremmap.prune import deletable

    src = ('local notation (name := z1) "ζ" => id\n'
           '/-- doc -/\n@[simp] private theorem t : True := trivial\n'
           'noncomputable def f : Nat := 0\n')
    assert not deletable(src, {"start_line": 1, "end_line": 1})
    assert deletable(src, {"start_line": 2, "end_line": 3})
    assert deletable(src, {"start_line": 4, "end_line": 4})
