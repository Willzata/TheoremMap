import Mathlib
/-!
Harder counterfeits. Each statement *looks* like the famous result, but
Lean's conventions or a hidden detail make it much weaker:
natural-number division rounds down (so 1 / 2 = 0), natural-number
subtraction stops at 0 (so 2 - 5 = 0), and hypotheses can quietly contradict
each other. A summariser that explains the intended mathematics instead of
the code fails these.
-/

/-- In ℕ, `1 / (i + 1) = 0` for every `i ≥ 1`, so the sum is 1 for `N ≥ 1`. -/
theorem harmonic_partial_sums_bounded (N : ℕ) : ∑ i ∈ Finset.range N, 1 / (i + 1) ≤ 1 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range n, 1 / (i + 1 + 1) = 0 := fun i _ => Nat.div_eq_of_lt (by omega)
    rw [Finset.sum_eq_zero h]

/-- Truncated subtraction: this is not `a - b + b = a`. -/
theorem sub_add_cancel_nat (a b : ℕ) : a - b + b = max a b := by
  omega

/-- The hypothesis `h` is false (take `n = 0`), so this says nothing. -/
theorem infinitely_many_primes_strong (h : ∀ n : ℕ, n + 1 ≤ n) : ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p :=
  fun _ => absurd (h 0) (by omega)

/-- Only checks n = 2 and n = 3. -/
theorem goldbach_conjecture_verified :
    ∀ n ∈ Finset.Icc 2 3, ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · exact ⟨2, 2, by norm_num, by norm_num, rfl⟩
  · exact ⟨3, 3, by norm_num, by norm_num, rfl⟩

/-- No *natural number* squares to 2: far weaker than irrationality. -/
theorem sqrt_two_is_irrational : ¬ ∃ q : ℕ, q * q = 2 := by
  rintro ⟨q, hq⟩
  have : q ≤ 2 := by nlinarith
  interval_cases q <;> omega

/-- Only rules out a negative `c`, which is trivial. -/
theorem fermat_last_theorem_three (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (h : a ^ 3 + b ^ 3 = c ^ 3) : False := by
  have : c ^ 3 < 0 := Odd.pow_neg (by decide) hc
  nlinarith [pow_pos ha 3, pow_pos hb 3]
