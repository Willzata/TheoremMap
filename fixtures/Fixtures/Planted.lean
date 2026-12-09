import Fixtures.Clean
/-! Each declaration here plants one problem the auditor must flag.
`fixtures/expected.json` lists the flags each one must get. -/

theorem planted_sorry (n : Nat) : n * 0 = 0 := by sorry

theorem inherits_sorry (n : Nat) : n * 0 + 0 = 0 := by
  rw [planted_sorry]

axiom planted_axiom : ∀ n : Nat, n < n + 1

theorem uses_axiom : 3 < 4 := planted_axiom 3

theorem planted_native : 2 ^ 10 = 1024 := by native_decide

def planted_real_impl (n : Nat) : Nat := n

@[implemented_by planted_real_impl]
def planted_impl_by (n : Nat) : Nat := n + 0

opaque planted_opaque : Nat

unsafe def planted_unsafe : Nat := 0

partial def planted_partial (n : Nat) : Nat :=
  if n = 0 then 0 else planted_partial (n - 1)

/-- Same statement as `clean_add_zero`, up to the bound variable's name. -/
theorem planted_dup (m : Nat) : m + 0 = m := by simp

/-- A predicate that holds of everything: "vacuous witness" pattern. -/
def PlantedGoodBound (_f : Nat → Nat) : Prop := True

theorem planted_trivial_use (f : Nat → Nat) : PlantedGoodBound f := trivial

theorem planted_false_hyp (h : False) : 1 = 2 := h.elim
