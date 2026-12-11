"""Pure-text helpers: no Lean, no model."""

import random

from theoremmap.compress import extract_proof
from theoremmap.evals import mutants, statement
from theoremmap.summarize import apply_renames, parse_card, strip_comments
from theoremmap.verify import normalize_proof, scan


def test_extract_proof_variants():
    assert extract_proof("```lean\nby simp\n```") == "by simp"
    assert extract_proof("```lean\ntheorem t : P := by\n  simp\n```") == " by\n  simp"
    assert extract_proof("```lean\nintro x\nsimp\n```").startswith("by\n")
    assert extract_proof("no code") is None


def test_normalize_proof_reindents():
    assert normalize_proof("by\nintro x\n  simp") == "by\n  intro x\n    simp"
    assert normalize_proof("by simp") == "by simp"


def test_scan_is_word_bounded():
    assert scan("by simp [sorry_free_lemma]") == []
    assert scan("by sorry") == ["sorry"]
    assert "set_option" in scan("set_option maxHeartbeats 0 in\n by simp")


def test_renames_whole_identifiers_only():
    r = {"foo": "L0000", "foo_bar": "L0001", "Ns.baz": "L0002"}
    assert apply_renames("foo foo_bar foo' Ns.baz x.foo", r) == "L0000 L0001 foo' L0002 x.foo"


def test_strip_comments():
    assert strip_comments("a -- c\n/- b\n -/d") == "a \nd"


def test_parse_card():
    assert parse_card('```json\n{"intuition":"i","idea":"d","statement_latex":"s"}\n```')["idea"] == "d"
    assert parse_card("```json\n{bad\n```") is None


def test_mutants_differ_from_real_and_are_distinct():
    d = {"binders": [{"name": "n", "type": "ℕ"}, {"name": "h", "type": "0 < n"}], "conclusion": "n ≤ n ^ 2"}
    real = statement(d["binders"], d["conclusion"])
    ms = mutants(d, random.Random(0))
    assert len(ms) == len(set(ms)) >= 3 and real not in ms


def test_scan_counts_only_added_tokens():
    from theoremmap.verify import added_forbidden

    old = "set_option maxHeartbeats 400000 in\ntheorem t : True := by\n  trivial\n"
    assert added_forbidden(old, old.replace("by\n  trivial", "trivial")) == []
    assert added_forbidden(old, "set_option debug.skipKernelTC true in\n" + old) == ["debug.", "set_option"]
    assert added_forbidden("theorem t : True := trivial", "theorem t : True := sorry") == ["sorry"]


def test_loads_keeps_single_backslash_latex():
    from theoremmap.llm import loads

    j = loads('{"t": "$\\operatorname{Re} s$ and $\\frac{1}{2}$ and $\\\\frac{a}{b}$"}')
    assert j["t"] == "$\\operatorname{Re} s$ and $\\frac{1}{2}$ and $\\frac{a}{b}$"
