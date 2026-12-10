"""Step detection for step-by-step compression."""

from theoremmap.stepwise import _with_block, find_steps


SRC = """theorem t : P := by
  have h : A := by
    tac1
    tac2
  calc x
      ≤ y := h1
    _ ≤ z := by
      tac3
      tac4
  have k :
      B := by
    tac5
    tac6
"""


def test_steps_and_splice_indentation():
    lines = SRC.splitlines(keepends=True)
    steps = {lines[s.head].strip(): s for s in find_steps(lines)}
    assert set(steps) == {"have h : A := by", "_ ≤ z := by", "B := by"}
    # replacement sits under its own header, more indented than it
    calc = _with_block(lines, steps["_ ≤ z := by"], ["simp"])
    assert "    _ ≤ z := by\n      simp\n" in "".join(calc)
    multi = _with_block(lines, steps["B := by"], ["simp"])
    assert "      B := by\n    simp\n" in "".join(multi)
