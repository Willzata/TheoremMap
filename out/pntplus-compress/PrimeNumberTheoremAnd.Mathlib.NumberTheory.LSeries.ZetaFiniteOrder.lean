/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Basic
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Norm
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Trigonometric
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Exp
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaStripBound


/-!
# Analytic continuation and finite order for the Riemann zeta function

This file gives growth bounds for `completedRiemannZeta₀` (Λ₀) and the removable
extension of `(s - 1)ζ(s)`.

Note: Mathlib distinguishes between:
- `completedRiemannZeta₀` : the entire function Λ₀(s)
- `completedRiemannZeta` : Λ(s) = Λ₀(s) - 1/s - 1/(1-s), which has simple poles at 0 and 1

The key ingredients are:
* Mathlib's `differentiable_completedZeta₀` for entirety of Λ₀
* The functional equation `completedRiemannZeta₀_one_sub`
* Stirling-type bounds for `Complex.Gammaℝ`
* `norm_riemannZeta_le` from `RiemannZetaStripBound` for strip bounds on `ζ`

## Main results

* `completedRiemannZeta₀_order_one` : growth bound implying order at most one for
  `completedRiemannZeta₀`
* `completedRiemannZeta₀_entireOfOrderAtMost_one` (in `RiemannZetaHadamard`) : packaged as
  `Complex.Hadamard.EntireOfOrderAtMost`
* `zeta_minus_pole_entire_growth` : a coarse global bound for the removable extension of
  `(s - 1)ζ(s)`.

## References

* [tao246bComplexAnalysis], Theorem 22 and Exercise 23, for the order-one growth input used in
  the finite-order Hadamard strategy for completed zeta functions
* [titchmarsh1986] and [edwards1974] for the classical completed-zeta and ξ-function growth
  background; the formalized object here is the additive pole-removal `Λ₀`, not Riemann's `ξ`

## Tags

Riemann zeta function, completed zeta function, finite order, Hadamard factorization
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

namespace Complex

/-! ### Finite order of the completed zeta function -/

/-- Boundedness of completedRiemannZeta₀ on compact sets. -/
lemma completedRiemannZeta₀_bounded_on_closedBall (R : ℝ) (_hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖w‖ ≤ R → ‖completedRiemannZeta₀ w‖ ≤ M := by
  have hcont : ContinuousOn completedRiemannZeta₀ (Metric.closedBall 0 R) :=
    differentiable_completedZeta₀.continuous.continuousOn
  exact exists_norm_bound_on_closedBall hcont

/-- The functional equation lets one work in the half-plane `1 / 2 ≤ re z`. -/
lemma exists_completedRiemannZeta₀_right_halfPlane (z : ℂ) :
    ∃ w : ℂ,
      completedRiemannZeta₀ w = completedRiemannZeta₀ z ∧
        (2⁻¹ : ℝ) ≤ w.re ∧ ‖w‖ ≤ 1 + ‖z‖ := by
  refine ⟨if z.re < (2⁻¹ : ℝ) then 1 - z else z, ?_, ?_, ?_⟩
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have hw : (if z.re < (2⁻¹ : ℝ) then 1 - z else z) = 1 - z := by
        simp [hzr]
      simpa [hw] using (completedRiemannZeta₀_one_sub z)
    · simp [hzr]
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have : (if z.re < (2⁻¹ : ℝ) then 1 - z else z).re = 1 - z.re := by
        simp [hzr]
      linarith [this, hzr]
    · simpa [hzr] using le_of_not_gt hzr
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have hw : (if z.re < (2⁻¹ : ℝ) then 1 - z else z) = 1 - z := by
        simp [hzr]
      have : ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := by
        simpa using (norm_sub_le (1 : ℂ) z)
      simpa [hw, norm_one, add_comm, add_left_comm, add_assoc] using this
    · simp [hzr]

/-- If `re z ≤ σ₀`, then `1 - σ₀ ≤ re (1 - z)` for `σ₀ = zetaAbelContinuationReLower`. -/
lemma one_sub_re_ge_one_sub_zetaAbelContinuationReLower_of_re_le {z : ℂ}
    (hz : z.re ≤ zetaAbelContinuationReLower) :
    (1 - zetaAbelContinuationReLower) ≤ (1 - z).re := by
  have hz' : z.re ≤ (1 / 10 : ℝ) := by
    dsimp [zetaAbelContinuationReLower] at hz
    exact hz
  have h : (9 / 10 : ℝ) ≤ 1 - z.re := by linarith [hz']
  calc (1 - zetaAbelContinuationReLower : ℝ)
      = (9 / 10 : ℝ) := by
        norm_num [zetaAbelContinuationReLower, one_sub_zetaAbelContinuationReLower]
    _ ≤ 1 - z.re := h
    _ = (1 - z).re := by simp [Complex.sub_re]

/-- The zeta functional equation written with a reflected variable `w = 1 - z`. -/
lemma riemannZeta_eq_reflected {z w : ℂ} (hw : w = 1 - z)
    (hw_ne_neg : ∀ n : ℕ, w ≠ -n) (hw_ne_one : w ≠ 1) :
    riemannZeta z =
      2 * (2 * π) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2) *
        riemannZeta w := by
  have h := riemannZeta_one_sub (s := w) (hs := hw_ne_neg) (hs' := hw_ne_one)
  have hsub : 1 - w = z := by
    rw [hw]
    ring
  simpa [hsub, mul_assoc, mul_left_comm, mul_comm] using h

/-- The large coefficient in the reflected zeta estimate is dominated by the chosen constant. -/
lemma reflected_zeta_coefficient_le {C CΓ : ℝ} (hCΓ : 0 ≤ CΓ)
    (hC : max (40 : ℝ) (20 * CΓ + 500) ≤ C) :
    (2 + CΓ + 2 + 40 : ℝ) ≤ C := by
  have : (20 * CΓ + 500 : ℝ) ≤ C := le_trans (le_max_right _ _) hC
  nlinarith [this, hCΓ]

/-- Reflected functional-equation factors obey the global zeta growth majorant. -/
lemma norm_mul_riemannZeta_le_exp_of_reflected {z w : ℂ} {A CΓ C : ℝ}
    (hw : w = 1 - z)
    (hzeta_fe : riemannZeta z = 2 * (2 * π) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2) *
      riemannZeta w)
    (hpow_le1 : ‖(2 * π : ℂ) ^ (-w)‖ ≤ 1)
    (hw_norm_le : ‖w‖ ≤ A) (hA1 : 1 ≤ A) (hA2_nonneg : 0 ≤ A ^ (2 : ℝ))
    (hΓw : ‖Complex.Gamma w‖ ≤ rexp (CΓ * A ^ (2 : ℝ)))
    (hcosw : ‖Complex.cos (π * w / 2)‖ ≤ rexp (2 * A ^ (2 : ℝ)))
    (hζw : ‖riemannZeta w‖ ≤ rexp (40 * A ^ (2 : ℝ)))
    (hcoef : (2 + CΓ + 2 + 40 : ℝ) ≤ C) :
    ‖(z - 1) * riemannZeta z‖ ≤ rexp (C * A ^ (2 : ℝ)) := by
  have hprod :
      ‖(z - 1) * riemannZeta z‖ ≤
        (‖w‖ * 2) * ‖Complex.Gamma w‖ *
          ‖Complex.cos (π * w / 2)‖ * ‖riemannZeta w‖ := by
    have hz1 : (z - 1 : ℂ) = -w := by
      rw [hw]
      ring
    have hζ :
        ‖riemannZeta z‖ ≤
          ‖2 * (2 * π) ^ (-w) * Complex.Gamma w *
            Complex.cos (π * w / 2) * riemannZeta w‖ := by
      simp [hzeta_fe]
    calc
      ‖(z - 1) * riemannZeta z‖
          ≤ ‖z - 1‖ * ‖riemannZeta z‖ := by simp
      _ ≤ ‖z - 1‖ *
            ‖2 * (2 * π) ^ (-w) * Complex.Gamma w *
              Complex.cos (π * w / 2) * riemannZeta w‖ := by
          gcongr
      _ = ‖w‖ *
            ‖2 * (2 * π) ^ (-w) * Complex.Gamma w *
              Complex.cos (π * w / 2) * riemannZeta w‖ := by
          simp [hz1]
      _ ≤ ‖w‖ * ((2 : ℝ) * ‖(2 * π : ℂ) ^ (-w)‖ *
            ‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖ *
            ‖riemannZeta w‖) := by
          have :
              ‖2 * (2 * π) ^ (-w) * Complex.Gamma w *
                  Complex.cos (π * w / 2) * riemannZeta w‖
                ≤ (2 : ℝ) * ‖(2 * π : ℂ) ^ (-w)‖ *
                  ‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖ *
                  ‖riemannZeta w‖ := by
            simp [mul_assoc, mul_left_comm, mul_comm]
          gcongr
      _ ≤ ‖w‖ * ((2 : ℝ) * 1 * ‖Complex.Gamma w‖ *
            ‖Complex.cos (π * w / 2)‖ * ‖riemannZeta w‖) := by
          gcongr
      _ = (‖w‖ * 2) * ‖Complex.Gamma w‖ *
            ‖Complex.cos (π * w / 2)‖ * ‖riemannZeta w‖ := by
          ring
  have hw2 : ‖w‖ * 2 ≤ rexp (2 * A ^ (2 : ℝ)) := by
    simpa [Real.rpow_two, sq] using Real.two_mul_le_exp_two_mul_sq hw_norm_le hA1
  have hmul_exp :
      (‖w‖ * 2) * ‖Complex.Gamma w‖ * ‖Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖ ≤
        rexp ((2 + CΓ + 2 + 40) * A ^ (2 : ℝ)) := by
    have h := Real.mul_four_le_exp_add (a := ‖w‖ * 2) (b := ‖Complex.Gamma w‖)
      (c := ‖Complex.cos (π * w / 2)‖) (d := ‖riemannZeta w‖)
      (A := 2 * A ^ (2 : ℝ)) (B := CΓ * A ^ (2 : ℝ))
      (C := 2 * A ^ (2 : ℝ)) (D := 40 * A ^ (2 : ℝ))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hw2 hΓw hcosw hζw
    have hsum :
        2 * A ^ (2 : ℝ) + CΓ * A ^ (2 : ℝ) +
            2 * A ^ (2 : ℝ) + 40 * A ^ (2 : ℝ) =
          (2 + CΓ + 2 + 40) * A ^ (2 : ℝ) := by
      ring
    exact h.trans_eq (congrArg rexp hsum)
  have hdom :
      rexp ((2 + CΓ + 2 + 40) * A ^ (2 : ℝ)) ≤ rexp (C * A ^ (2 : ℝ)) := by
    refine (Real.exp_le_exp).2 ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hA2_nonneg
  exact le_trans (le_trans hprod hmul_exp) hdom

/-- `completedRiemannZeta₀` has order at most one: for every `ε > 0` there exists `C > 0` with
`‖completedRiemannZeta₀ z‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))`. -/
theorem completedRiemannZeta₀_order_one :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,  ‖completedRiemannZeta₀ z‖ ≤
      Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨M, hM_nonneg, hM⟩ := completedRiemannZeta₀_bounded_on_closedBall 3 (by norm_num)
  obtain ⟨CΓ, hCΓ_pos, hΓ⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  have hlogM : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
  obtain ⟨C, hC1, hC2⟩ : ∃ C, Real.log (M + 1) + 1 ≤ C ∧
      (2 : ℝ) ^ (1 + ε) * (10 + CΓ / ε) + 1 ≤ C := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C, by linarith, fun z => ?_⟩
  obtain ⟨w, hw_eq, hw_re, hw_norm_le⟩ := exists_completedRiemannZeta₀_right_halfPlane z
  rw [← hw_eq]
  have hz_base : (1 : ℝ) ≤ (1 + ‖z‖) ^ (1 + ε) := one_le_one_add_norm_rpow z (by linarith)
  by_cases hw_small : ‖w‖ ≤ 3
  · calc ‖completedRiemannZeta₀ w‖ ≤ M + 1 := by linarith [hM w hw_small]
      _ = Real.exp (Real.log (M + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := Real.exp_le_exp.2
          (by nlinarith [mul_le_mul_of_nonneg_left hz_base (by linarith : (0:ℝ) ≤ C)])
  · have hw_large : 3 < ‖w‖ := lt_of_not_ge hw_small
    have hw_ne0 : w ≠ 0 := by rintro rfl; norm_num at hw_large
    have hw_ne1 : w ≠ 1 := by rintro rfl; norm_num at hw_large
    have hGamma := hΓ w (by linarith) (by linarith)
    have hzeta := norm_riemannZeta_le w (mem_zetaAbelContinuationDomain_of_re hw_ne1
        (lt_of_lt_of_le zetaAbelContinuationReLower_lt_half hw_re))
    have hw1 : 2 ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le w 1
      rw [norm_one] at this
      linarith
    have hd1 : ‖1 / (w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]; exact (div_le_one (by linarith)).2 (by linarith)
    have hd2 : ‖1 / (1 - w)‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_sub_rev]; exact (div_le_one (by linarith)).2 (by linarith)
    have hd3 : ‖1 / w‖ ≤ 1 := by
      rw [norm_div, norm_one]; exact (div_le_one (by linarith)).2 (by linarith)
    have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hw_re (norm_nonneg w)]
    have hE : 1 ≤ Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hCΓ_pos.le (norm_nonneg w))
        (Real.log_nonneg (by linarith)))
    have hΛ0 : ‖completedRiemannZeta₀ w‖ ≤
        (5 + 5 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
      have h : completedRiemannZeta₀ w =
          riemannZeta w * Complex.Gammaℝ w + 1 / w + 1 / (1 - w) := by
        rw [riemannZeta_def_of_ne_zero hw_ne0,
          div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)),
          completedRiemannZeta_eq]
        ring
      have h2 := norm_add₃_le (a := riemannZeta w * Complex.Gammaℝ w) (b := 1 / w)
        (c := 1 / (1 - w))
      rw [← h, norm_mul] at h2
      have h3 : ‖riemannZeta w‖ * ‖Complex.Gammaℝ w‖ ≤
          (2 + 2 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) :=
        mul_le_mul (by linarith) hGamma (norm_nonneg _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hE (norm_nonneg w)]
    have hX : (1 + ‖w‖) ^ (1 + ε) = (1 + ‖w‖) * (1 + ‖w‖) ^ ε := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hlog := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ 1 + ‖w‖) hε
    have hB : CΓ * ‖w‖ * Real.log (1 + ‖w‖) ≤ (CΓ / ε) * (1 + ‖w‖) ^ (1 + ε) := by
      have := mul_le_mul (by linarith : ‖w‖ ≤ 1 + ‖w‖) hlog
        (Real.log_nonneg (by linarith)) (by positivity)
      calc CΓ * ‖w‖ * Real.log (1 + ‖w‖) = CΓ * (‖w‖ * Real.log (1 + ‖w‖)) := by ring
        _ ≤ CΓ * ((1 + ‖w‖) * ((1 + ‖w‖) ^ ε / ε)) :=
          mul_le_mul_of_nonneg_left this hCΓ_pos.le
        _ = (CΓ / ε) * (1 + ‖w‖) ^ (1 + ε) := by rw [hX]; ring
    have hP : 1 ≤ (1 + ‖w‖) ^ ε := Real.one_le_rpow (by linarith) hε.le
    have hX1 : 1 + ‖w‖ ≤ (1 + ‖w‖) ^ (1 + ε) := by rw [hX]; nlinarith
    have hbig : ‖completedRiemannZeta₀ w‖ ≤
        Real.exp ((10 + CΓ / ε) * (1 + ‖w‖) ^ (1 + ε)) := by
      rw [add_mul, Real.exp_add]
      refine hΛ0.trans (mul_le_mul ?_ (Real.exp_le_exp.2 hB) (by positivity) (by positivity))
      linarith [Real.add_one_le_exp (10 * (1 + ‖w‖) ^ (1 + ε))]
    have hpow : (1 + ‖w‖) ^ (1 + ε) ≤ (2 : ℝ) ^ (1 + ε) * (1 + ‖z‖) ^ (1 + ε) := by
      rw [← Real.mul_rpow (x := 2) (y := 1 + ‖z‖) (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [norm_nonneg z]) (by linarith)
    refine hbig.trans (Real.exp_le_exp.2 ?_)
    have hK : 0 ≤ 10 + CΓ / ε := by have := div_nonneg hCΓ_pos.le hε.le; linarith
    calc (10 + CΓ / ε) * (1 + ‖w‖) ^ (1 + ε)
        ≤ (10 + CΓ / ε) * ((2 : ℝ) ^ (1 + ε) * (1 + ‖z‖) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left hpow hK
      _ = ((2 : ℝ) ^ (1 + ε) * (10 + CΓ / ε)) * (1 + ‖z‖) ^ (1 + ε) := by ring
      _ ≤ C * (1 + ‖z‖) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The removable extension of `(s - 1)ζ(s)`.

The value at `1` is set to the residue of `ζ` at its simple pole; away from `1` this is the
ordinary product `(s - 1)ζ(s)`. -/
noncomputable def zetaTimesSMinusOne_entire (s : ℂ) : ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 s

/-- The removable extension of `(s - 1)ζ(s)` has value `1` at the pole. -/
@[simp]
theorem zetaTimesSMinusOne_entire_one : zetaTimesSMinusOne_entire (1 : ℂ) = 1 := by
  simp [zetaTimesSMinusOne_entire]

/-- Away from `1`, the removable extension agrees with `(s - 1)ζ(s)`. -/
theorem zetaTimesSMinusOne_entire_eq_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    zetaTimesSMinusOne_entire s = (s - 1) * riemannZeta s := by
  simp [zetaTimesSMinusOne_entire, Function.update, hs]

/-- In the half-plane of absolute convergence, the completed zeta function does not vanish. -/
theorem completedRiemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hGamma_ne0 : Gammaℝ s ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hzeta_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hΛ_def : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    have hzeta_def := riemannZeta_def_of_ne_zero (s := s) (ne_zero_of_one_lt_re hs)
    have hzeta_mul := congrArg (fun x => x * Gammaℝ s) hzeta_def
    have : riemannZeta s * Gammaℝ s = completedRiemannZeta s := by
      simpa [div_eq_mul_inv, mul_assoc, hGamma_ne0] using hzeta_mul
    exact this.symm
  rw [hΛ_def]
  exact mul_ne_zero hzeta_ne0 hGamma_ne0

/-- The removable extension is uniquely determined by its value at `1` and its values off `1`. -/
theorem eq_zetaTimesSMinusOne_entire_of_eq_on_compl_singleton {g : ℂ → ℂ}
    (h_one : g (1 : ℂ) = 1)
    (h_eq : ∀ ⦃s : ℂ⦄, s ≠ 1 → g s = (s - 1) * riemannZeta s) :
    g = zetaTimesSMinusOne_entire := by
  funext s
  by_cases hs : s = 1
  · subst hs
    simpa using h_one
  · simpa [zetaTimesSMinusOne_entire_eq_mul_riemannZeta hs] using h_eq hs

/-- Away from `1`, the removable extension is holomorphic as `(s - 1)ζ(s)`. -/
theorem zetaTimesSMinusOne_entire_differentiableOn_compl_singleton :
    DifferentiableOn ℂ zetaTimesSMinusOne_entire (Set.univ \ ({1} : Set ℂ)) := by
  intro s hs
  have hs1 : s ≠ 1 := by
    simpa [Set.mem_singleton_iff] using hs.2
  have h1 : DifferentiableAt ℂ (fun s => s - 1) s := differentiableAt_id.sub_const 1
  have h2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hmul : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using! (h1.mul h2)
  refine (hmul.differentiableWithinAt.congr (fun x hx => ?_) ?_)
  · have hx1 : x ≠ (1 : ℂ) := by
      simpa [Set.mem_singleton_iff] using hx.2
    exact zetaTimesSMinusOne_entire_eq_mul_riemannZeta hx1
  · exact zetaTimesSMinusOne_entire_eq_mul_riemannZeta hs1

/-- The residue theorem for `ζ` gives continuity of the removable extension at `1`. -/
theorem zetaTimesSMinusOne_entire_continuousAt_one :
    ContinuousAt zetaTimesSMinusOne_entire (1 : ℂ) := by
  have h :
      ContinuousAt
        (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) (1 : ℂ) (1 : ℂ))
        (1 : ℂ) :=
    (continuousAt_update_same (f := fun s : ℂ => (s - 1) * riemannZeta s)
        (x := (1 : ℂ)) (y := (1 : ℂ))).2
      (riemannZeta_residue_one : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s)
        (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)))
  change
    ContinuousAt (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) (1 : ℂ) (1 : ℂ))
      (1 : ℂ)
  exact h

/-- The removable extension of `(s - 1)ζ(s)` is entire. -/
theorem zetaTimesSMinusOne_entire_differentiable :
    Differentiable ℂ zetaTimesSMinusOne_entire := by
  have hiff :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (f := zetaTimesSMinusOne_entire)
      (s := (Set.univ : Set ℂ)) (c := (1 : ℂ)) (by simp))
  have : DifferentiableOn ℂ zetaTimesSMinusOne_entire (Set.univ : Set ℂ) :=
    hiff.1
      ⟨zetaTimesSMinusOne_entire_differentiableOn_compl_singleton,
        zetaTimesSMinusOne_entire_continuousAt_one⟩
  simpa [DifferentiableOn, differentiableWithinAt_univ, zetaTimesSMinusOne_entire] using! this

/-- A coarse global growth bound for the removable extension of `(s - 1)ζ(s)`.

The proof combines the half-plane zeta bound, the functional equation, and the Gamma strip bound. -/
theorem zeta_minus_pole_entire_growth :
    ∃ C > 0, ∀ z : ℂ,
      Real.log (1 + ‖zetaTimesSMinusOne_entire z‖) ≤ C * (1 + ‖z‖) ^ (2 : ℝ) := by
  have hcont :
      ContinuousOn zetaTimesSMinusOne_entire (Metric.closedBall (0 : ℂ) 3) :=
    zetaTimesSMinusOne_entire_differentiable.continuous.continuousOn
  obtain ⟨M, hM_nonneg, hM⟩ := exists_norm_bound_on_closedBall hcont
  obtain ⟨CΓ, hCΓ_pos, hΓ⟩ := Complex.Gamma.stirling_bound_re_ge_zero
  let C : ℝ := max (Real.log (1 + M) + 10) (max (40 : ℝ) (20 * CΓ + 500))
  have h40 : (40 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMC : Real.log (1 + M) + 10 ≤ C := le_max_left _ _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, by linarith, fun z => ?_⟩
  set A : ℝ := 1 + ‖z‖ with hA
  have hA1 : (1 : ℝ) ≤ A := by linarith [norm_nonneg z]
  have hA2 : A ^ (2 : ℝ) = A ^ 2 := Real.rpow_two A
  have hA2_nonneg : 0 ≤ A ^ (2 : ℝ) := by positivity
  have hAA : A ≤ A ^ 2 := by nlinarith
  have hA2_ge1 : (1 : ℝ) ≤ A ^ (2 : ℝ) := by rw [hA2]; nlinarith
  by_cases hz_small : ‖z‖ ≤ 3
  · have hnorm := hM z hz_small
    have := Real.log_le_log (by positivity)
      (by linarith : 1 + ‖zetaTimesSMinusOne_entire z‖ ≤ 1 + M)
    nlinarith [mul_le_mul_of_nonneg_left hA2_ge1 (by linarith : 0 ≤ C + Real.log 2)]
  · have hz_large : 3 < ‖z‖ := lt_of_not_ge hz_small
    have hz_ne1 : z ≠ 1 := by rintro rfl; norm_num at hz_large
    have hzeta_def : zetaTimesSMinusOne_entire z = (z - 1) * riemannZeta z :=
      zetaTimesSMinusOne_entire_eq_mul_riemannZeta hz_ne1
    have hmain :
        ‖zetaTimesSMinusOne_entire z‖ ≤ Real.exp (C * A ^ (2 : ℝ)) := by
      by_cases hz_re : zetaAbelContinuationReLower < z.re
      · have hs_dom := mem_zetaAbelContinuationDomain_of_re hz_ne1
          (by simpa [zetaAbelContinuationReLower] using hz_re)
        have hzm1_le : ‖z - 1‖ ≤ A := by
          simpa [A] using norm_sub_one_le_one_add_norm z
        have hmul_inv : ‖z - 1‖ * ‖(1 : ℂ) / (z - 1)‖ = 1 := by
          simp [sub_ne_zero.2 hz_ne1]
        have hζ' : ‖riemannZeta z‖ ≤ 1 + ‖(1 : ℂ) / (z - 1)‖ + 10 * ‖z‖ := by
          linarith [norm_riemannZeta_le z hs_dom, norm_div_re_le_ten_mul_norm_of_mem hs_dom]
        rw [hzeta_def, norm_mul]
        calc ‖z - 1‖ * ‖riemannZeta z‖
            ≤ ‖z - 1‖ * (1 + ‖(1 : ℂ) / (z - 1)‖ + 10 * ‖z‖) := by gcongr
          _ ≤ C * A ^ (2 : ℝ) := by
              rw [hA2]
              nlinarith [mul_le_mul_of_nonneg_right hzm1_le (norm_nonneg z),
                mul_le_mul_of_nonneg_left (show ‖z‖ ≤ A by linarith) (by linarith : (0 : ℝ) ≤ A),
                mul_le_mul_of_nonneg_right h40 (sq_nonneg A)]
          _ ≤ _ := Real.le_exp_self _
      · have hz_re_le : z.re ≤ zetaAbelContinuationReLower := le_of_not_gt hz_re
        let w : ℂ := 1 - z
        have hw_re_ge : (1 - zetaAbelContinuationReLower) ≤ w.re :=
          one_sub_re_ge_one_sub_zetaAbelContinuationReLower_of_re_le hz_re_le
        have hw_re1 : zetaAbelContinuationReLower < w.re :=
          lt_of_lt_of_le
            (by norm_num [zetaAbelContinuationReLower, one_sub_zetaAbelContinuationReLower])
            hw_re_ge
        have hw_re0 : 0 ≤ w.re := (zetaAbelContinuationReLower_pos.trans hw_re1).le
        have hw_ne1 : w ≠ 1 := by
          simpa [w] using Complex.one_sub_ne_one_of_norm_pos (lt_trans (by norm_num) hz_large)
        have hw_ne_neg : ∀ n : ℕ, w ≠ -n :=
          Complex.ne_neg_nat_of_re_pos (lt_trans zetaAbelContinuationReLower_pos hw_re1)
        have hzeta_fe :
            riemannZeta z =
              2 * (2 * π) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2) * riemannZeta w :=
          riemannZeta_eq_reflected (by simp [w]) hw_ne_neg hw_ne1
        have hw_norm_le : ‖w‖ ≤ A := by
          simpa [w, A] using norm_one_sub_le_one_add_norm z
        have hw_norm_ge1 : (1 : ℝ) ≤ ‖w‖ := by
          simpa [w] using one_le_norm_one_sub_of_norm_gt_three hz_large
        have hΓw : ‖Complex.Gamma w‖ ≤ Real.exp (CΓ * A ^ (2 : ℝ)) := by
          have hl := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖w‖)
          have hl0 := Real.log_nonneg (by linarith [norm_nonneg w] : (1 : ℝ) ≤ 1 + ‖w‖)
          refine (hΓ w hw_re0 hw_norm_ge1).trans (Real.exp_le_exp.mpr ?_)
          have := mul_le_mul hw_norm_le (by linarith : Real.log (1 + ‖w‖) ≤ A) hl0
            (by linarith)
          rw [hA2]
          nlinarith [mul_le_mul_of_nonneg_left this hCΓ_pos.le]
        have hcosw : ‖Complex.cos (π * w / 2)‖ ≤ Real.exp (2 * A ^ (2 : ℝ)) := by
          refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
          have h1 := Complex.abs_im_le_norm ((π : ℂ) * w / 2)
          have h2 : ‖(π : ℂ) * w / 2‖ ≤ 2 * ‖w‖ := by
            simp [abs_of_pos Real.pi_pos]
            nlinarith [Real.pi_lt_four, norm_nonneg w]
          rw [hA2]
          linarith
        have hζw : ‖riemannZeta w‖ ≤ Real.exp (40 * A ^ (2 : ℝ)) := by
          have hw_dom := mem_zetaAbelContinuationDomain_of_re hw_ne1 hw_re1
          have hw1 : w - 1 = -z := by
            dsimp [w]
            ring
          have hinv : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
            simpa [div_eq_mul_inv, hw1] using
              inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ ‖z‖)
          refine le_trans ?_ (Real.le_exp_self _)
          rw [hA2]
          linarith [norm_riemannZeta_le w hw_dom, norm_div_re_le_ten_mul_norm_of_mem hw_dom]
        have hcoef : (2 + CΓ + 2 + 40 : ℝ) ≤ C :=
          reflected_zeta_coefficient_le hCΓ_pos.le (le_max_right _ _)
        have : ‖(z - 1) * riemannZeta z‖ ≤ rexp (C * A ^ (2 : ℝ)) :=
          norm_mul_riemannZeta_le_exp_of_reflected (by simp [w]) hzeta_fe
            (Complex.Gammaℝ.Stirling.norm_cpow_two_mul_pi_neg_le_one hw_re0)
            hw_norm_le hA1 hA2_nonneg hΓw hcosw hζw hcoef
        simpa [hzeta_def] using this
    have hlog := Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _)
      (mul_nonneg (by linarith) hA2_nonneg) hmain
    nlinarith [mul_le_mul_of_nonneg_left hA2_ge1 hlog2]


end Complex
