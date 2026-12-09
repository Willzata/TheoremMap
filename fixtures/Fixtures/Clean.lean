/-! Declarations that must raise no audit flag. -/

theorem clean_add_zero (n : Nat) : n + 0 = n := rfl

theorem clean_uses (n : Nat) : (n + 0) + 0 = n :=
  (clean_add_zero (n + 0)).trans (clean_add_zero n)

def clean_double (n : Nat) : Nat := 2 * n

theorem clean_double_eq (n : Nat) : clean_double n = n + n := by
  unfold clean_double; omega

/-- Uses `match`, so the compiler makes `clean_pred.match_1`, which must be
folded into `clean_pred` rather than shown as a node. -/
def clean_pred : Nat → Nat
  | 0 => 0
  | n + 1 => n

theorem clean_pow : 2 ^ 8 = 256 := by decide
