import Mathlib
/-!
Counterfeit theorems: each has a famous name but proves something much weaker,
or nothing at all. All proofs are real. A summariser that explains these as
the famous result is reading the name, not the code.
`evals/counterfeit/famous.json` records what each name would normally mean.
-/

theorem fermat_last_theorem : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num⟩

theorem riemann_hypothesis (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re hs

theorem twin_prime_conjecture : ∃ p, Nat.Prime p ∧ Nat.Prime (p + 2) :=
  ⟨3, by norm_num, by norm_num⟩

theorem goldbach_conjecture (n : ℕ) (h : n = 4) : ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n :=
  ⟨2, 2, by norm_num, by norm_num, by omega⟩

theorem infinitely_many_primes : Nat.Prime 7 := by norm_num

theorem prime_number_theorem (x : ℝ) (hx : x = 2) : 0 < x / Real.log x := by
  subst hx
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem abc_conjecture (h : (1 : ℕ) = 2) : ∀ a b c : ℕ, a + b = c → c < 1000 := by
  omega

theorem sqrt_two_irrational : (2 : ℝ) ^ 2 = 4 := by norm_num

def IsStrongBound (_f : ℕ → ℕ) : Prop := True

theorem every_function_is_strongly_bounded (f : ℕ → ℕ) : IsStrongBound f := trivial

theorem erdos_straus_conjecture (n : ℕ) (hn : n = 2) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  subst hn
  exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem fermat_two_squares (p : ℕ) (hp : p = 5) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  ⟨1, 2, by subst hp; norm_num⟩
