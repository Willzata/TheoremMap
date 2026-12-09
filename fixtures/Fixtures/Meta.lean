import Lean
/-! A module that imports `Lean`, like every Mathlib project does. This makes
metaprogramming cheats possible in a candidate proof (see tests/test_gates.py). -/

theorem meta_target (n : Nat) : (n + 0) * 1 = n := by
  rw [Nat.mul_one, Nat.add_zero]
