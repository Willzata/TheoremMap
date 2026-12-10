import StrongPNT.PNT3_RiemannZeta
import StrongPNT.Z0

def zeroZ : Set ℂ := {s : ℂ | riemannZeta s = 0}

def ZetaZerosNearPoint (t : ℝ) : Set ℂ := { ρ : ℂ | ρ ∈ zeroZ ∧ ‖ρ - ((3/2 : ℂ) + t * Complex.I)‖ ≤ (5/6 : ℝ) }

lemma ZetaZerosNearPoint_finite (t : ℝ) : Set.Finite (ZetaZerosNearPoint t) := by
  let c : ℂ := (3/2 : ℂ) + t * Complex.I
  let R : ℝ := (5/6 : ℝ)
  have hRpos : 0 < R := by norm_num
  let H : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  have hd : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ H s := by
    intro s hs
    have hdiff : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    apply DifferentiableAt.congr_of_eventuallyEq hdiff
    filter_upwards [eventually_ne_nhds hs] with u hu using by
      simp [H, Function.update_of_ne hu]
  have hH_diff : Differentiable ℂ H := by
    intro s
    rcases eq_or_ne s 1 with rfl | hs
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with u hu using hd u hu
      · simpa [H, continuousAt_update_same] using riemannZeta_residue_one
    · exact hd s hs
  let g : ℂ → ℂ := fun z => H (z + c)
  have hcre : c.re = (3/2 : ℝ) := by
    simp [c, Complex.add_re, Complex.mul_re, Complex.I_re]
  have hc1 : c ≠ 1 := by
    intro h
    have := hcre
    rw [h, Complex.one_re] at this
    norm_num at this
  have hζc : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hcre]; norm_num)
  have hg : Differentiable ℂ g := fun z => by
    simpa [g] using (hH_diff (z + c)).comp z (differentiableAt_id.add_const c)
  have h0 : g 0 = (c - 1) * riemannZeta c := by
    show Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 (0 + c) = _
    rw [zero_add, Function.update_of_ne hc1]
  have hfin : Set.Finite {ρ : ℂ | ρ ∈ Metric.closedBall (0 : ℂ) R ∧ g ρ = 0} :=
    lem_Contra_finiteKR R hRpos (by norm_num) g
      ((Complex.analyticOnNhd_univ_iff_differentiable.2 hg).mono (Set.subset_univ _))
      ⟨0, by simp, by rw [h0]; exact mul_ne_zero (sub_ne_zero.mpr hc1) hζc⟩
  refine (hfin.image (fun ρ : ℂ => ρ + c)).subset ?_
  rintro ρ ⟨hzero, hdist⟩
  refine ⟨ρ - c, ⟨?_, ?_⟩, by simp⟩
  · simpa [Metric.mem_closedBall, Complex.dist_eq, c, sub_eq_add_neg] using hdist
  · have hz : riemannZeta ρ = 0 := hzero
    have hρ1 : ρ ≠ 1 := by
      rintro rfl
      exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
    show Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 ((ρ - c) + c) = 0
    rw [sub_add_cancel, Function.update_of_ne hρ1]
    simp [hz]

lemma lem_Re1zge0 (z : ℂ) : z.re > 0 → (1 / z).re > 0 := by
  intro h
  -- First show that z ≠ 0
  have hz_ne_zero : z ≠ 0 := by
    intro hz_eq_zero
    rw [hz_eq_zero] at h
    simp at h
  -- Use the fact that 1/z = z⁻¹
  rw [one_div]
  -- Apply the formula for real part of inverse
  rw [Complex.inv_re]
  -- Now we have z.re / normSq z, which is positive since both numerator and denominator are positive
  apply div_pos h
  -- normSq z > 0 since z ≠ 0
  rwa [Complex.normSq_pos]

lemma lem_sigmage1 (sigma t : ℝ) (hsigma : sigma > 1) : riemannZeta (sigma + t * Complex.I) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  simp [Complex.add_re, Complex.mul_re, Complex.I_re]
  linarith

lemma lem_sigmale1 (sigma1 t1 : ℝ) : riemannZeta (sigma1 + t1 * Complex.I) = 0 → sigma1 ≤ 1 := by
  intro h
  -- Use contrapositive of lem_sigmage1
  by_contra h_not_le
  -- h_not_le : ¬sigma1 ≤ 1, which means sigma1 > 1
  push_neg at h_not_le
  -- Now we have sigma1 > 1, so by lem_sigmage1, the zeta function is nonzero
  have h_nonzero := lem_sigmage1 sigma1 t1 h_not_le
  -- But this contradicts our hypothesis h that it equals zero
  exact h_nonzero h

lemma lem_sigmale1Zt (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) : rho1.re ≤ 1 := by
  -- From the definition of ZetaZerosNearPoint, we have rho1 ∈ zeroZ
  have h1 : rho1 ∈ zeroZ := h_rho1_in_Zt.1
  -- From the definition of zeroZ, this means riemannZeta rho1 = 0
  have h2 : riemannZeta rho1 = 0 := h1
  -- We can write rho1 as rho1.re + rho1.im * Complex.I
  have h3 : rho1 = rho1.re + rho1.im * Complex.I := by simp [Complex.re_add_im]
  -- Rewrite h2 using this representation
  rw [h3] at h2
  -- Now apply lem_sigmale1
  exact lem_sigmale1 rho1.re rho1.im h2

lemma lem_s_notin_Zt (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
  ((1 : ℂ) + δ + t * Complex.I) ∉ ZetaZerosNearPoint t := by
  intro hmem
  -- Extract the zeta zero condition from membership
  have h_zero : riemannZeta ((1 : ℂ) + δ + t * Complex.I) = 0 := hmem.1
  -- Apply lem_sigmage1 with sigma = 1 + δ > 1
  have h_gt : (1 : ℝ) + δ > 1 := by linarith [hδ]
  have h_nonzero := lem_sigmage1 (1 + δ) t h_gt
  -- Convert the coercion using ring homomorphism property
  have h_coercion : (1 : ℂ) + δ = ↑(1 + δ) := by simp [Complex.ofReal_add]
  -- Rewrite and get contradiction
  rw [h_coercion] at h_zero
  exact h_nonzero h_zero

lemma complex_abs_of_real (x : ℝ) : ‖(x : ℂ)‖ = abs x := by
  rw [Complex.norm_real, Real.norm_eq_abs]

lemma complex_add_real_imag_parts (a b : ℝ) (t : ℝ) :
  ((a : ℂ) + b + t * Complex.I).re = a + b ∧ ((a : ℂ) + b + t * Complex.I).im = t := by
  constructor
  -- Prove the real part equality
  · rw [Complex.add_re, Complex.add_re]
    -- Now we have (a : ℂ).re + (b : ℂ).re + (t * Complex.I).re = a + b
    simp [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  -- Prove the imaginary part equality
  · rw [Complex.add_im, Complex.add_im]
    -- Now we have (a : ℂ).im + (b : ℂ).im + (t * Complex.I).im = t
    simp [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]

lemma complex_abs_real_cast (r : ℝ) : ‖(r : ℂ)‖ = abs r := Complex.norm_real r

lemma isBigO_comp_principal_domain {α β E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : β → E} {g : β → F} {h : α → β} {l : Filter α} {s : Set β}
  (hfg : f =O[Filter.principal s] g)
  (h_domain : ∀ᶠ x in l, h x ∈ s) :
  (f ∘ h) =O[l] (g ∘ h) := by
  -- First establish that Filter.map h l ≤ Filter.principal s
  have h_le : Filter.map h l ≤ Filter.principal s := by
    intro t ht
    -- ht : t ∈ Filter.principal s, which means s ⊆ t
    rw [Filter.mem_principal] at ht
    -- We need to show t ∈ Filter.map h l, which means h⁻¹(t) ∈ l
    rw [Filter.mem_map]
    -- Convert h_domain to set membership form
    rw [Filter.eventually_iff] at h_domain
    -- Since s ⊆ t, we have {x | h x ∈ s} ⊆ {x | h x ∈ t}
    apply Filter.mem_of_superset h_domain
    intro x hx
    exact ht hx

  -- Apply monotonicity to get f =O[Filter.map h l] g
  have hfg_map : f =O[Filter.map h l] g := Asymptotics.IsBigO.mono hfg h_le

  -- Use the map theorem to convert to composition
  rwa [Asymptotics.isBigO_map] at hfg_map

lemma isBigOWith_comp_principal_domain {α β E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {C : ℝ} {f : β → E} {g : β → F} {h : α → β} {l : Filter α} {s : Set β}
  (hfg : Asymptotics.IsBigOWith C (Filter.principal s) f g)
  (h_domain : ∀ᶠ x in l, h x ∈ s) :
  Asymptotics.IsBigOWith C l (f ∘ h) (g ∘ h) := by
  -- The definition of IsBigOWith on a principal filter is a pointwise inequality on the set.
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_principal] at hfg
  -- The goal is an eventual inequality in the filter l.
  rw [Asymptotics.isBigOWith_iff]
  -- We know that eventually, h x is in s.
  filter_upwards [h_domain] with x hx_in_s
  -- For any such x, we can apply the inequality from hfg with y = h x.
  exact hfg (h x) hx_in_s

lemma s_in_D12 (delta : ℝ) (hdelta_pos : 0 < delta) (t : ℝ) (hdelta_lt : delta < 1) :
  ((1 : ℂ) + (delta : ℝ) + (t : ℝ) * Complex.I) ∈
    Metric.ball ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) (1 / 2) := by
  -- We need to show that the distance is less than 1/2
  rw [Metric.mem_ball]
  -- Calculate the difference
  have h1 : ((1 : ℂ) + (delta : ℝ) + (t : ℝ) * Complex.I) - ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) =
            (1 : ℂ) + (delta : ℝ) - (3 / 2 : ℂ) := by ring
  -- Simplify to get delta - 1/2
  have h2 : (1 : ℂ) + (delta : ℝ) - (3 / 2 : ℂ) = (delta - 1/2 : ℝ) := by
    simp [Complex.ofReal_add, Complex.ofReal_sub]
    ring
  -- Use the fact that norm of real number is absolute value
  rw [Complex.dist_eq, h1, h2, Complex.norm_real]
  -- Now we need |delta - 1/2| < 1/2
  rw [Real.norm_eq_abs]
  -- Since 0 < delta < 1, we have delta - 1/2 ∈ (-1/2, 1/2)
  have h3 : abs (delta - 1/2) < 1/2 := by
    rw [abs_lt]
    constructor
    · -- delta - 1/2 > -1/2, i.e., delta > 0
      linarith [hdelta_pos]
    · -- delta - 1/2 < 1/2, i.e., delta < 1
      linarith [hdelta_lt]
  exact h3

lemma zerosetKfRc_eq_ZetaZerosNearPoint (t : ℝ) :
  zerosetKfRc (5/6 : ℝ) ((3/2 : ℂ) + t * Complex.I) riemannZeta = ZetaZerosNearPoint t := by
  ext ρ; constructor
  · intro h
    rcases h with ⟨hball, hzero⟩
    refine ⟨?hz, ?hnorm⟩
    · simpa [zeroZ] using hzero
    · simpa [Metric.mem_closedBall, Complex.dist_eq, sub_eq_add_neg] using hball
  · intro h
    rcases h with ⟨hz, hnorm⟩
    refine ⟨?hball, ?hzero⟩
    · simpa [Metric.mem_closedBall, Complex.dist_eq, sub_eq_add_neg] using hnorm
    · simpa [zeroZ] using hz

lemma mem_closedBall_of_mem_ball {x c : ℂ} {r : ℝ} (hx : x ∈ Metric.ball c r) :
  x ∈ Metric.closedBall c r := by
  exact (Metric.ball_subset_closedBall) hx

lemma I_mul_real_eq_real_mul_I (t : ℝ) :
  (Complex.I : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I := by
  simpa using mul_comm (Complex.I : ℂ) (t : ℂ)

lemma center_eq_comm (t : ℝ) :
  ((3/2 : ℂ) + (Complex.I : ℂ) * (t : ℂ)) = ((3/2 : ℂ) + (t : ℂ) * Complex.I) := by
  have h : (Complex.I : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I := by
    simpa using mul_comm (Complex.I : ℂ) (t : ℂ)
  simp [h]

lemma log_abs_le_log_abs_add_two {t : ℝ} (ht : 2 < |t|) :
  Real.log (abs t) ≤ Real.log (abs t + 2) := by
  have hpos : 0 < |t| := lt_trans (by norm_num) ht
  have hle : |t| ≤ |t| + 2 := by nlinarith
  simpa using Real.log_le_log hpos hle

lemma s_notin_ZetaZerosNearPoint (δ t : ℝ) (hδ_pos : 0 < δ) :
  ((1 : ℂ) + δ + t * Complex.I) ∉ ZetaZerosNearPoint t := by
  intro hmem
  have hz0 : riemannZeta ((1 : ℂ) + δ + t * Complex.I) = 0 := hmem.1
  have : ((1 : ℂ) + δ + t * Complex.I).re = 1 + δ := by simp
  have hpos : (1 : ℝ) < 1 + δ := by linarith
  have hnonzero := lem_sigmage1 (1 + δ) t hpos
  exact hnonzero (by simpa using hz0)

lemma norm_sub_comm' (x y : ℂ) : ‖x - y‖ = ‖y - x‖ := by
  calc
    ‖x - y‖ = ‖-(x - y)‖ := by simpa using (norm_neg (x - y)).symm
    _ = ‖y - x‖ := by simp [neg_sub]

lemma s_in_closedBall_12 (δ t : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
  ((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I) ∈
    Metric.closedBall ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) (1 / 2) := by
  -- Compute the difference to the center
  have hdiff :
      ((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I) - ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)
        = ((1 : ℂ) + (δ : ℝ)) - (3 / 2 : ℂ) := by
    simp
  have hreal :
      ((1 : ℂ) + (δ : ℝ)) - (3 / 2 : ℂ) = ((δ - (1 / 2 : ℝ)) : ℂ) := by
    have h' : ((1 + δ : ℝ) - (3 / 2 : ℝ)) = δ - (1 / 2 : ℝ) := by
      calc
        (1 + δ) - (3 / 2 : ℝ) = δ + 1 - (3 / 2 : ℝ) := by ac_rfl
        _ = δ + (1 - (3 / 2 : ℝ)) := by simp [add_sub_assoc]
        _ = δ + (- (1 / 2 : ℝ)) := by norm_num
        _ = δ - (1 / 2 : ℝ) := by simp [sub_eq_add_neg]
    calc
      ((1 : ℂ) + (δ : ℝ)) - (3 / 2 : ℂ)
          = ((1 + δ : ℝ) : ℂ) - (3 / 2 : ℂ) := by
              simp [add_comm, add_left_comm, add_assoc]
      _ = (↑((1 + δ : ℝ) - (3 / 2 : ℝ)) : ℂ) := by
              simp [Complex.ofReal_sub]
      _ = ((δ - (1 / 2 : ℝ)) : ℂ) := by simp [h']
  have hnormle :
      ‖((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I) - ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
        ≤ (1 / 2 : ℝ) := by
    calc
      ‖((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I) - ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
          = ‖((1 : ℂ) + (δ : ℝ)) - (3 / 2 : ℂ)‖ := by simp [hdiff]
      _ = ‖((δ - (1 / 2 : ℝ)) : ℂ)‖ := by simp [hreal]
      _ = |δ - (1 / 2 : ℝ)| := by simpa using complex_abs_real_cast (δ - (1 / 2 : ℝ))
      _ ≤ 1 / 2 := by
        have hleft : - (1 / 2 : ℝ) ≤ δ - 1 / 2 := by linarith [hδ_pos]
        have hright : δ - 1 / 2 ≤ 1 / 2 := by linarith [hδ_lt]
        simpa using (abs_le.mpr ⟨hleft, hright⟩)
  -- Conclude membership in the closed ball
  simpa [Metric.mem_closedBall, Complex.dist_eq] using hnormle

lemma lem_explicit1deltat :
  ∃ C > 1,
      ∀ t : ℝ, 2 < |t| →
        ∀ δ : ℝ, 0 < δ ∧ δ < 1 →
          ‖Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t))
                  (fun rho1 : ℂ =>
                    ((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
                      (((1 : ℂ) + δ + t * Complex.I) - rho1))
                - logDerivZeta ((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I)‖
          ≤ C * Real.log (abs t + 2) := by
  classical
  let r1 : ℝ := (1/2 : ℝ)
  let r  : ℝ := (2/3 : ℝ)
  let R1 : ℝ := (5/6 : ℝ)
  let R  : ℝ := (9/10 : ℝ)
  let F : ℝ := (16 * r^2 / ((r - r1)^3) + 1 / ((R^2 / R1 - R1) * Real.log (R / R1)))
  obtain ⟨b, hb_gt1, hb_bound⟩ := zeta32upper
  obtain ⟨A, hA_gt1, hA_bound⟩ := zeta32lower_log
  let K : ℝ := 1 + (Real.log b + A) / Real.log 4
  refine ⟨max (F * K) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro t ht δ ⟨hδ_pos, hδ_lt1⟩
  let c_std : ℂ := ((3/2 : ℂ) + Complex.I * (t : ℂ))
  let c_comm : ℂ := ((3/2 : ℂ) + (t : ℝ) * Complex.I)
  have hcenter_eq : c_std = c_comm := by simpa [c_std, c_comm] using (center_eq_comm t)
  let s : ℂ := (1 : ℂ) + δ + t * Complex.I
  have hs_mem_std : s ∈ Metric.closedBall c_std r1 := by
    rw [hcenter_eq]; exact s_in_closedBall_12 δ t hδ_pos hδ_lt1
  have hzeros_eq : zerosetKfRc (5/6 : ℝ) c_std riemannZeta = ZetaZerosNearPoint t := by
    rw [hcenter_eq]; exact zerosetKfRc_eq_ZetaZerosNearPoint t
  have hfin_std : (zerosetKfRc (5/6 : ℝ) c_std riemannZeta).Finite := by
    rw [hzeros_eq]; exact ZetaZerosNearPoint_finite t
  have hs_notin : s ∉ zerosetKfRc (5/6 : ℝ) c_std riemannZeta := by
    rw [hzeros_eq]; exact s_notin_ZetaZerosNearPoint δ t hδ_pos
  have hbpos : 0 < b := by linarith
  have htpos : (0:ℝ) < |t| := by linarith
  have hB_gt1 : 1 < b * |t| := by nlinarith
  have hineq2 := log_Deriv_Expansion_Zeta t ht r1 r R1 R (by norm_num [r1, r, R1, R])
    (by norm_num [r1, r, R1, R]) (by norm_num [r1, r, R1, R]) (by norm_num [r1, r, R1, R])
    (by norm_num [r1, r, R1, R]) (by norm_num [r1, r, R1, R]) (by norm_num [r1, r, R1, R])
    (b * |t|) hB_gt1
    (fun z hz => hb_bound t ht z (Metric.closedBall_subset_closedBall (by norm_num [R] : R ≤ 1) hz))
    hfin_std s ⟨hs_mem_std, hs_notin⟩
  have hFinset_eq : hfin_std.toFinset = (ZetaZerosNearPoint_finite t).toFinset := by
    ext ρ; simp only [Set.Finite.mem_toFinset, hzeros_eq]
  have hLHS : ‖∑ ρ ∈ (ZetaZerosNearPoint_finite t).toFinset,
        ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (s - ρ) - logDerivZeta s‖
      ≤ F * Real.log (b * |t| / ‖riemannZeta c_std‖) := by
    rw [norm_sub_comm', ← hFinset_eq]; simpa [F] using hineq2
  have hnorm_pos : 0 < ‖riemannZeta c_std‖ := norm_pos_iff.mpr (zetacnot0 t)
  have hA' : -Real.log ‖riemannZeta c_std‖ ≤ A := by
    have := hA_bound t; rwa [one_div, Real.log_inv] at this
  have hlog : Real.log (b * |t| / ‖riemannZeta c_std‖)
      = Real.log b + Real.log |t| - Real.log ‖riemannZeta c_std‖ := by
    rw [Real.log_div (mul_pos hbpos htpos).ne' hnorm_pos.ne', Real.log_mul hbpos.ne' htpos.ne']
  have hY : Real.log 4 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlb : 0 < Real.log b := Real.log_pos hb_gt1
  have hq : Real.log b + A ≤ (Real.log b + A) / Real.log 4 * Real.log (|t| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl4]
    exact mul_le_mul_of_nonneg_left hY (by linarith)
  have hL : Real.log (b * |t| / ‖riemannZeta c_std‖) ≤ K * Real.log (|t| + 2) := by
    have := log_abs_le_log_abs_add_two ht
    rw [hlog]; simp only [K]; nlinarith
  have hF : 0 ≤ F := by
    have := Real.log_pos (show (1:ℝ) < 9/10/(5/6) by norm_num)
    simp only [F, r, r1, R, R1]
    exact add_nonneg (by norm_num) (one_div_nonneg.mpr (mul_nonneg (by norm_num) this.le))
  have hY0 : 0 ≤ Real.log (|t| + 2) := by linarith
  have hFK : F * K ≤ max (F * K) 2 := le_max_left _ _
  refine le_trans hLHS ?_
  nlinarith [mul_le_mul_of_nonneg_left hL hF, mul_le_mul_of_nonneg_right hFK hY0]


lemma lem_explicit1RealReal :
  ∃ C > 1,
      ∀ t : ℝ, 2 < |t| →
        ∀ δ : ℝ, 0 < δ ∧ δ < 1 →
          abs ((logDerivZeta ((1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I)).re
            - (Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t))
                (fun rho1 : ℂ =>
                  (((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
                    (((1 : ℂ) + δ + t * Complex.I) - rho1)).re)))
          ≤ C * Real.log (|t| + 2) := by
  rcases lem_explicit1deltat with ⟨C, hCpos, hE⟩
  refine ⟨C, hCpos, ?_⟩
  intro t ht δ hδ
  -- Abbreviations
  let s : ℂ := (1 : ℂ) + (δ : ℝ) + (t : ℝ) * Complex.I
  let S : Finset ℂ := Set.Finite.toFinset (ZetaZerosNearPoint_finite t)
  let g : ℂ → ℂ := fun rho1 : ℂ =>
    ((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (s - rho1)
  -- Complex bound from lem_explicit1deltat
  have ht' : ‖logDerivZeta s - ∑ rho1 ∈ S, g rho1‖
      ≤ C * Real.log (abs t + 2) := by
    -- Use lem_explicit1deltat with norm symmetry
    have h_app := hE t ht δ hδ
    rw [norm_sub_rev] at h_app
    exact h_app
  -- Real part of the difference
  have hleft_eq :
      abs ((logDerivZeta s).re - ∑ rho1 ∈ S, (g rho1).re)
        = abs ((logDerivZeta s - ∑ rho1 ∈ S, g rho1).re) := by
    simp [Complex.sub_re, Complex.re_sum]
  -- |Re z| ≤ |z|
  have hbound :
      abs ((logDerivZeta s - ∑ rho1 ∈ S, g rho1).re)
        ≤ ‖logDerivZeta s - ∑ rho1 ∈ S, g rho1‖ := by
    simpa using Complex.abs_re_le_norm (logDerivZeta s - ∑ rho1 ∈ S, g rho1)
  -- Combine
  have hfinal :
      abs ((logDerivZeta s - ∑ rho1 ∈ S, g rho1).re)
        ≤ C * Real.log (abs t + 2) :=
    le_trans hbound ht'
  -- Replace abbreviations and note |t| = abs t by rfl
  have hnorm : |t| = abs t := rfl
  simpa [s, S, g, hleft_eq, hnorm] using hfinal

-- Updated lem_explicit2Real
lemma lem_explicit2Real :
  ∃ C > 1,
      ∀ t : ℝ, 2 < |t| →
        ∀ δ : ℝ, 0 < δ ∧ δ < 1 →
          abs (
            (logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I)).re
            - (Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t)))
                (fun rho1 : ℂ =>
                  (((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
                    (((1 : ℂ) + δ + (2 * t) * Complex.I) - rho1)).re))
          )
          ≤ C * Real.log (abs (2 * t) + 2) := by
  rcases lem_explicit1RealReal with ⟨C, hCpos, hEv⟩
  refine ⟨C, hCpos, ?_⟩
  intro t ht δ hδ
  -- Apply hEv to (2*t)
  have h_2t : 2 < |2 * t| := by
    rw [abs_mul, abs_two]
    linarith [ht]
  have h_bound := hEv (2 * t) h_2t δ hδ
  -- Simplify the cast operations
  simp only [Complex.ofReal_mul] at h_bound
  exact h_bound

lemma lem_Realsum {α : Type*} (s : Finset α) (f : α → ℂ) : (Finset.sum s f).re = Finset.sum s (fun i => (f i).re) := by
  exact Complex.re_sum s f

lemma lem_Ztfinite (t : ℝ) : Set.Finite (ZetaZerosNearPoint t) := ZetaZerosNearPoint_finite t

lemma lem_sumrho1 (t : ℝ) (δ : ℝ) (hdelta_pos : δ > 0) (hdelta_lt1 : δ < 1) :
    (Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t))
        (fun rho1 : ℂ =>
                    ((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
                      (((1 : ℂ) + δ + t * Complex.I) - rho1))).re =
    Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t))
    (fun rho1 : ℂ =>
                    (((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
                      (((1 : ℂ) + δ + t * Complex.I) - rho1)).re) := by
  exact lem_Realsum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t)) _

lemma lem_sumrho2 (t : ℝ) (delta : ℝ) (hdelta : delta > 0) (hdelta_lt1 : delta < 1) :
    (Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t)))
        (fun rho1 : ℂ => ((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + (2 * t) * Complex.I) - rho1))).re =
    Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t)))
    (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + (2 * t) * Complex.I) - rho1)).re) := by
  rw [Complex.re_sum]

lemma lem_1deltatrho1 (delta : ℝ) (_hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (_h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :    ((1 : ℂ) + delta + t * Complex.I - rho1) = ((1 : ℝ) + delta - rho1.re) + (t - rho1.im) * Complex.I := by
  -- First, let's use the standard form of a complex number
  conv_lhs => rw [← Complex.re_add_im rho1]
  -- Now we have (1 : ℂ) + delta + t * Complex.I - (rho1.re + rho1.im * Complex.I)
  -- Let's expand this step by step
  simp only [sub_add_eq_sub_sub]
  -- Rearrange terms to group real and imaginary parts
  ring_nf
  -- Now we need to show the result matches the right-hand side
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma lem_Re1deltatrho1 (delta : ℝ) (hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :
((1 : ℂ) + delta + t * Complex.I - rho1).re = (1 : ℝ) + delta - rho1.re := by
  -- Apply lem_1deltatrho1 to rewrite the left side
  rw [lem_1deltatrho1 delta hdelta t rho1 h_rho1_in_Zt]
  -- Now we have ((1 : ℝ) + delta - rho1.re + (t - rho1.im) * Complex.I).re
  -- Take the real part
  rw [Complex.add_re]
  -- The real part of (a + b * I) is a
  rw [Complex.mul_I_re]
  -- Simplify
  simp

lemma lem_Re1delta1 (delta : ℝ) (_hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :
(1 : ℝ) + delta - rho1.re ≥ delta := by
  -- Apply lem_sigmale1Zt to get rho1.re ≤ 1
  have h_rho1_re_le_1 : rho1.re ≤ 1 := lem_sigmale1Zt t rho1 h_rho1_in_Zt
  -- This means 1 - rho1.re ≥ 0
  have h_nonneg : 1 - rho1.re ≥ 0 := by linarith
  -- Therefore 1 + delta - rho1.re = (1 - rho1.re) + delta ≥ 0 + delta = delta
  linarith

lemma lem_Re1deltatge (delta : ℝ) (hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :    ((1 : ℂ) + delta + t * Complex.I - rho1).re ≥ delta := by
  -- Apply lem_Re1deltatrho1 to rewrite the left side
  rw [lem_Re1deltatrho1 delta hdelta t rho1 h_rho1_in_Zt]
  -- Apply lem_Re1delta1 to get the desired inequality
  exact lem_Re1delta1 delta hdelta t rho1 h_rho1_in_Zt

lemma lem_Re1deltatneq0 (delta : ℝ) (hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :
((1 : ℂ) + delta + t * Complex.I - rho1).re > 0 := by
  -- Apply lem_Re1deltatge to get that the real part is ≥ delta
  have h_ge_delta : ((1 : ℂ) + delta + t * Complex.I - rho1).re ≥ delta := lem_Re1deltatge delta hdelta t rho1 h_rho1_in_Zt
  -- Since delta > 0 and the real part ≥ delta, we have the real part > 0
  linarith [hdelta]

lemma lem_Re1deltatge0 (delta : ℝ) (hdelta : delta > 0) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :
(1 / ((1 : ℂ) + delta + t * Complex.I - rho1)).re ≥ 0 := by
  -- Apply lem_Re1zge0 with z = (1 : ℂ) + delta + t * Complex.I - rho1
  apply le_of_lt
  apply lem_Re1zge0
  -- Apply lem_Re1deltatneq0 to get the positive real part
  exact lem_Re1deltatneq0 delta hdelta t rho1 h_rho1_in_Zt

lemma lem_Re1deltatge0m (delta : ℝ) (hdelta : delta > 0) (t : ℝ) (hdelta_lt_1 : delta < 1)
  (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint t) :
  (((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
    (((1 : ℂ) + delta + t * Complex.I) - rho1)).re ≥ 0 := by
  -- Set n = (analyticOrderAt riemannZeta rho1).toNat
  let n := (analyticOrderAt riemannZeta rho1).toNat
  let z := ((1 : ℂ) + delta + t * Complex.I) - rho1

  -- The key insight: (n : ℂ) / z = n • (1/z)
  -- And by Complex.re_nsmul: (n • w).re = n • w.re
  have h_eq : (n : ℂ) / z = n • (1/z) := by
    rw [nsmul_eq_mul]
    simp [div_eq_mul_inv]

  rw [h_eq, Complex.re_nsmul]

  -- Now we have n • (1/z).re ≥ 0
  -- Since (1/z).re ≥ 0 by lem_Re1deltatge0 and n ≥ 0 (natural number)
  apply nsmul_nonneg
  exact lem_Re1deltatge0 delta hdelta t rho1 h_rho1_in_Zt

lemma lem_Re1delta2tge0 (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) (t : ℝ) (rho1 : ℂ) (h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint (2 * t)) :
(((analyticOrderAt riemannZeta rho1).toNat : ℂ) / ((1 : ℂ) + delta + (2 * t) * Complex.I - rho1)).re ≥ 0 := by
  -- Apply lem_Re1deltatge0 with (2 * t) in place of t
  convert lem_Re1deltatge0m delta hdelta (2 * t) hdelta_lt_1 rho1 h_rho1_in_Zt
  simp

lemma lem_sumrho2ge (t : ℝ) (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) :
Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t))) (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / ((1 : ℂ) + delta + (2 * t) * Complex.I - rho1)).re) ≥ 0 := by
  apply Finset.sum_nonneg
  intro rho1 h_rho1_in_finset
  -- Convert membership in finite set to membership in original set
  have h_rho1_in_Zt : rho1 ∈ ZetaZerosNearPoint (2 * t) := by
    rwa [Set.Finite.mem_toFinset (ZetaZerosNearPoint_finite (2 * t))] at h_rho1_in_finset
  -- Apply lem_Re1delta2tge0
  exact lem_Re1delta2tge0 delta hdelta hdelta_lt_1 t rho1 h_rho1_in_Zt

lemma lem_sumrho2ge02 (t : ℝ) (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) :
    (Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t)))
(fun rho1 : ℂ => ((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + (2 * t) * Complex.I) - rho1))).re ≥ 0 := by
  -- Apply lem_sumrho2 to rewrite the real part of the sum as the sum of real parts
  rw [lem_sumrho2 t delta hdelta hdelta_lt_1]
  -- Apply lem_sumrho2ge to show the sum of real parts is ≥ 0
  exact lem_sumrho2ge t delta hdelta hdelta_lt_1

lemma lem_explicit2Real2 :
  ∃ C > 1,
      ∀ t : ℝ, 2 < |t| →
        ∀ δ : ℝ, 0 < δ ∧ δ < 1 →
          ((-logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I)).re)
          ≤ C * Real.log (abs (2 * t) + 2) := by
  rcases lem_explicit2Real with ⟨C, hCpos, hEv⟩
  refine ⟨C, hCpos, ?_⟩
  intro t ht δ hδ
  -- Abbreviations
  set s : ℂ := (1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I
  set S : Finset ℂ := Set.Finite.toFinset (ZetaZerosNearPoint_finite (2 * t))
  set Sre : ℝ :=
    Finset.sum S
      (fun rho1 : ℂ =>
        (((analyticOrderAt riemannZeta rho1).toNat : ℂ) /
          (s - rho1)).re)
  -- From lem_explicit2Real: bound on the difference of real parts
  have h_bound :
      abs ((logDerivZeta s).re - Sre)
        ≤ C * Real.log (abs (2 * t) + 2) := by
    simpa [s, S, Sre] using hEv t ht δ hδ
  -- Nonnegativity of the sum (using lem_sumrho2ge02 and lem_sumrho2)
  have hS_nonneg : 0 ≤ Sre := by
    -- Start from the nonnegativity of the real part of the complex sum
    have h0 := lem_sumrho2ge02 t δ hδ.1 hδ.2
    -- Rewrite to the sum of real parts
    -- lem_sumrho2 rewrites (sum complex).re to sum of reals
    simpa [s, S, Sre, lem_sumrho2 t δ hδ.1 hδ.2] using h0
  -- From |a - b| ≤ M get the left inequality
  have h_left : -(C * Real.log (abs (2 * t) + 2)) ≤ (logDerivZeta s).re - Sre :=
    (abs_le.mp h_bound).1
  -- Negate both sides to get -a + b ≤ M
  have h_neg : -((logDerivZeta s).re - Sre) ≤ C * Real.log (abs (2 * t) + 2) := by
    simpa using neg_le_neg h_left
  -- Subtract Sre from both sides to isolate - (logDerivZeta s).re
  have h_aux := sub_le_sub_right h_neg Sre
  have h_isol : - (logDerivZeta s).re ≤ C * Real.log (abs (2 * t) + 2) - Sre := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h_aux
  -- Drop the nonnegative term Sre on the right
  have h_drop : C * Real.log (abs (2 * t) + 2) - Sre ≤ C * Real.log (abs (2 * t) + 2) :=
    sub_le_self _ hS_nonneg
  -- Conclude
  have h_final := le_trans h_isol h_drop
  -- Rewrite - (logDerivZeta s).re as ((-logDerivZeta s).re)
  simpa [s, Complex.neg_re] using h_final

lemma lem_log2Olog : (fun t : ℝ => Real.log (2 * t)) =O[Filter.atTop] (fun t : ℝ => Real.log t) := by
  -- For large positive t, log(2*t) = log(2) + log(t)
  have h_eq : (fun t : ℝ => Real.log (2 * t)) =ᶠ[Filter.atTop] (fun t : ℝ => Real.log 2 + Real.log t) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt ht)]

  -- Show that log(2) + log(t) = O(log(t))
  have h_bigO : (fun t : ℝ => Real.log 2 + Real.log t) =O[Filter.atTop] (fun t : ℝ => Real.log t) := by
    -- log(2) + log(t) = O(log(t)) because:
    -- 1. log(2) = o(log(t)) (constants are little-o of log)
    -- 2. log(t) = O(log(t)) (trivially)
    -- 3. Therefore log(2) + log(t) = O(log(t))
    have h_const : (fun _ : ℝ => Real.log 2) =o[Filter.atTop] Real.log :=
      Real.isLittleO_const_log_atTop
    have h_self : Real.log =O[Filter.atTop] Real.log :=
      Asymptotics.isBigO_refl _ _
    -- little-o implies big-O
    have h_const_bigO : (fun _ : ℝ => Real.log 2) =O[Filter.atTop] Real.log :=
      Asymptotics.IsLittleO.isBigO h_const
    -- Sum of two big-O functions is big-O
    exact Asymptotics.IsBigO.add h_const_bigO h_self

  -- Apply transitivity: since log(2*t) =ᶠ log(2) + log(t) and log(2) + log(t) = O(log(t))
  -- we have log(2*t) = O(log(t))
  exact h_eq.trans_isBigO h_bigO

lemma lem_w2t (t : ℝ) : abs (2 * t) + 2 ≥ 0 := by
  have h1 : abs (2 * t) ≥ 0 := abs_nonneg (2 * t)
  linarith

lemma lem_log2Olog2 :
(fun t : ℝ => Real.log (abs (2 * t) + 4)) =O[Filter.atTop ⊔ Filter.atBot] (fun t : ℝ => Real.log (abs t + 2)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards with t
  have h0 := abs_nonneg t
  have h1 : Real.log (abs (2 * t) + 4) = Real.log 2 + Real.log (abs t + 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity), abs_mul, abs_two]
    congr 1; ring
  have h2 : Real.log 2 ≤ Real.log (abs t + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h1,
    abs_of_nonneg (by linarith : 0 ≤ Real.log 2 + Real.log (abs t + 2)),
    abs_of_nonneg (by linarith : 0 ≤ Real.log (abs t + 2))]
  linarith

lemma lem_Z2bound :
  ∃ C > 1,
     ∀ t : ℝ, 2 < |t| →
      ∀ δ, 0 < δ ∧ δ < 1 →
        (-(logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I))).re
          ≤ C * Real.log (abs t + 2) := by
  obtain ⟨C, hC, h⟩ := lem_explicit2Real2
  refine ⟨2 * C, by linarith, fun t ht δ hδ => ?_⟩
  have hl := Real.log_le_log (by positivity)
    (show |2 * t| + 2 ≤ (|t| + 2) ^ 2 by rw [abs_mul, abs_two]; nlinarith [abs_nonneg t])
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith [h t ht δ hδ, mul_le_mul_of_nonneg_left hl (by linarith : (0:ℝ) ≤ C)]


lemma lem_Z1split (delta : ℝ) (_hdelta : delta > 0) (hdelta : delta < 1) (rho : ℂ)
  (_h_rho_in_zeroZ : rho ∈ zeroZ)
  (h_rho_in_Zt : rho ∈ ZetaZerosNearPoint rho.im) :
    Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite rho.im))
      (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + rho.im * Complex.I) - rho1)).re) =
    (((analyticOrderAt riemannZeta rho).toNat : ℂ) / (((1 : ℂ) + delta + rho.im * Complex.I) - rho)).re +
    Finset.sum ((Set.Finite.toFinset (ZetaZerosNearPoint_finite rho.im)).erase rho)
      (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + rho.im * Complex.I) - rho1)).re) := by
  classical
  set s := Set.Finite.toFinset (ZetaZerosNearPoint_finite rho.im)
  set f := fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + rho.im * Complex.I) - rho1)).re
  have hmem : rho ∈ s := by
    simpa [s, Set.Finite.mem_toFinset (ZetaZerosNearPoint_finite rho.im)] using h_rho_in_Zt
  -- Use the decomposition theorem for sums over finite sets
  have h_decomp : ∑ x ∈ s, f x = f rho + ∑ x ∈ s.erase rho, f x := by
    rw [← Finset.insert_erase hmem]
    rw [Finset.sum_insert (Finset.notMem_erase rho s)]
    simp
  exact h_decomp


lemma re_ofReal_mul_eq (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := by
  calc
    ((a : ℂ) * z).re = ((a : ℂ).re) * z.re - ((a : ℂ).im) * z.im := by
      simp [Complex.mul_re]
    _ = a * z.re - 0 := by
      simp
    _ = a * z.re := by
      simp

lemma re_ofReal_div_eq (a : ℝ) (z : ℂ) : ((a : ℂ) / z).re = a * (1 / z).re := by
  simp [div_eq_mul_inv, Complex.re_ofReal_mul]

lemma re_ofReal_div_ge_one (a : ℝ) (z : ℂ) (ha : 1 ≤ a) (hz : 0 ≤ (1 / z).re) : ((a : ℂ) / z).re ≥ (1 / z).re := by
  have hrepr : ((a : ℂ) / z).re = a * (1 / z).re := by
    simp [div_eq_mul_inv, Complex.mul_re]
  have hmul : (1 : ℝ) * (1 / z).re ≤ a * (1 / z).re :=
    mul_le_mul_of_nonneg_right ha hz
  calc
    ((a : ℂ) / z).re = a * (1 / z).re := hrepr
    _ ≥ 1 * (1 / z).re := by exact hmul
    _ = (1 / z).re := by simp [one_mul]

lemma analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  -- Use characterization: analytic at s iff differentiable near s
  refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
  -- riemannZeta is differentiable at all points ≠ 1, and points near s are eventually ≠ 1
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact differentiableAt_riemannZeta hz

lemma riemannZeta_not_eventually_zero_of_ne_one {s : ℂ} (hs : s ≠ 1) :
  ¬ (∀ᶠ z in nhds s, riemannZeta z = 0) := by
  intro hEvZero
  let H : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  have hd : ∀ t ≠ (1:ℂ), DifferentiableAt ℂ H t := fun t ht =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta ht)).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds ht] with u hu; simp [H, Function.update_of_ne hu])
  have hH_diff : Differentiable ℂ H := by
    intro z
    rcases eq_or_ne z 1 with rfl | hz
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with t ht using hd t ht
      · simpa [H, continuousAt_update_same] using riemannZeta_residue_one
    · exact hd z hz
  have hEv_H0 : ∀ᶠ z in nhds s, H z = 0 := by
    filter_upwards [hEvZero, eventually_ne_nhds hs] with z hz h
    simp [H, Function.update_of_ne h, hz]
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hH_diff)
    (fun z _ => (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z))
    isPreconnected_univ (Set.mem_univ s) hEv_H0
  have h2 := hEqOn (Set.mem_univ (2:ℂ))
  rw [show H 2 = (2 - 1) * riemannZeta 2 from by
    simp [H, Function.update_of_ne (by norm_num : (2:ℂ) ≠ 1)]] at h2
  exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_le_re (by simp)) h2

lemma analyticOrderAt_pos_toNat_of_zero_of_analytic_not_eventually_zero {f : ℂ → ℂ} {z0 : ℂ}
  (hf : AnalyticAt ℂ f z0) (hzero : f z0 = 0)
  (hnot : ¬ (∀ᶠ z in nhds z0, f z = 0)) :
  1 ≤ (analyticOrderAt f z0).toNat := by
  classical
  -- The analytic order is nonzero since f z0 = 0
  have hne0 : analyticOrderAt f z0 ≠ 0 := by
    intro h0
    have hzne : f z0 ≠ 0 := (AnalyticAt.analyticOrderAt_eq_zero hf).1 h0
    exact hzne hzero
  -- The analytic order is not top since f is not eventually zero near z0
  have hneTop : analyticOrderAt f z0 ≠ ⊤ := by
    intro htop
    have hall : (∀ᶠ z in nhds z0, f z = 0) := (analyticOrderAt_eq_top).1 htop
    exact hnot hall
  -- Hence it is a finite natural number n
  rcases WithTop.ne_top_iff_exists.mp hneTop with ⟨n, hn⟩
  -- Moreover, it is not zero
  have hn_ne_zero : n ≠ 0 := by
    intro hn0
    apply hne0
    -- rewrite analyticOrderAt in terms of n
    simp [hn.symm, hn0]
  -- Therefore 1 ≤ n
  have hposn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn_ne_zero)
  -- Conclude for toNat; rewrite using hn
  simpa [hn.symm] using hposn

lemma lem_Z1splitge (delta : ℝ) (hdelta_pos : delta > 0) (hdelta : delta < 1) (rho : ℂ)
  (h_rho_in_zeroZ : rho ∈ zeroZ) (h_rho_in_Zt : rho ∈ ZetaZerosNearPoint rho.im) :
    Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite rho.im)) (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + rho.im * Complex.I) - rho1)).re) ≥
(1 / (((1 : ℂ) + delta + rho.im * Complex.I) - rho)).re := by
  classical
  have key : ∀ r ∈ ZetaZerosNearPoint rho.im,
      (1 / (((1 : ℂ) + delta + rho.im * Complex.I) - r)).re ≤
        (((analyticOrderAt riemannZeta r).toNat : ℂ) /
          (((1 : ℂ) + delta + rho.im * Complex.I) - r)).re := by
    intro r hr
    have hz : riemannZeta r = 0 := hr.1
    have hne : r ≠ 1 := by
      rintro rfl
      exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
    have h1 : (1 : ℝ) ≤ ((analyticOrderAt riemannZeta r).toNat : ℝ) := by
      exact_mod_cast analyticOrderAt_pos_toNat_of_zero_of_analytic_not_eventually_zero
        (analyticAt_riemannZeta_of_ne_one hne) hz (riemannZeta_not_eventually_zero_of_ne_one hne)
    simpa [ge_iff_le] using
      re_ofReal_div_ge_one _ _ h1 (lem_Re1deltatge0 delta hdelta_pos rho.im r hr)
  rw [lem_Z1split delta hdelta_pos hdelta rho h_rho_in_zeroZ h_rho_in_Zt]
  refine le_add_of_le_of_nonneg (key rho h_rho_in_Zt) (Finset.sum_nonneg fun r hm => ?_)
  have hr : r ∈ ZetaZerosNearPoint rho.im :=
    (Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hm)
  exact (lem_Re1deltatge0 delta hdelta_pos rho.im r hr).trans (key r hr)


lemma lem_1deltatrho0 (delta : ℝ) (_hdelta : delta > 0) (rho : ℂ) (_h_rho_in_zeroZ : rho ∈ zeroZ) :
((1 : ℂ) + delta + rho.im * Complex.I - rho) = ((1 : ℝ) + delta - rho.re) := by
  -- The key insight: rho = rho.re + rho.im * Complex.I
  -- So: (1 + delta + rho.im * I) - rho = (1 + delta + rho.im * I) - (rho.re + rho.im * I)
  --     = 1 + delta + rho.im * I - rho.re - rho.im * I
  --     = 1 + delta - rho.re
  calc (1 : ℂ) + delta + rho.im * Complex.I - rho
    = (1 : ℂ) + delta + rho.im * Complex.I - (rho.re + rho.im * Complex.I) := by rw [Complex.re_add_im]
  _ = (1 : ℂ) + delta - rho.re := by ring
  _ = ((1 : ℝ) + delta - rho.re : ℂ) := by norm_cast

lemma lem_1delsigReal (delta : ℝ) (hdelta_pos : delta > 0) (hdelta : delta < 1) (rho : ℂ) (h_rho_in_zeroZ : rho ∈ zeroZ) :
(1 / ((1 : ℂ) + delta + rho.im * Complex.I - rho)).re = 1 / ((1 : ℝ) + delta - rho.re) := by
  rw [lem_1deltatrho0 delta hdelta_pos rho h_rho_in_zeroZ]
  -- After applying lem_1deltatrho0, we have:
  -- (1 / (↑1 + ↑delta - ↑rho.re)).re = 1 / (1 + delta - rho.re)

  -- The key is to rewrite (↑1 + ↑delta - ↑rho.re) as ↑(1 + delta - rho.re)
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_one]
  -- Now we have (1 / ↑(1 + delta - rho.re)).re = 1 / (1 + delta - rho.re)

  -- Apply Complex.div_ofReal_re
  rw [Complex.div_ofReal_re]
  -- This gives us (1 : ℂ).re / (1 + delta - rho.re) = 1 / (1 + delta - rho.re)
  rw [Complex.ofReal_re]

lemma lem_11delsiginR (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) (sigma : ℝ) (hsigma : sigma ≤ 1) :
(1 / ((1 : ℂ) + delta - sigma)).im = 0 := by
  -- First show that 1 + delta - sigma is a positive real number
  have h_pos : 1 + delta - sigma > 0 := by
    calc 1 + delta - sigma
      = (1 - sigma) + delta := by ring
      _ ≥ 0 + delta := by linarith [hsigma]
      _ = delta := by simp
      _ > 0 := hdelta

  -- The expression (1 : ℂ) + delta - sigma equals the real number (1 + delta - sigma : ℝ)
  have h_eq : (1 : ℂ) + delta - sigma = (1 + delta - sigma : ℝ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]

  -- Rewrite using this equality
  rw [h_eq]

  -- Use the formula for division by a real number
  rw [Complex.div_ofReal_im]

  -- The imaginary part of 1 is 0
  rw [Complex.one_im]

  -- 0 divided by anything nonzero is 0
  simp [ne_of_gt h_pos]

lemma lem_11delsiginR2 (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) (rho : ℂ) (h_rho_in_zeroZ : rho ∈ zeroZ) :
(1 / ((1 : ℂ) + delta - rho.re)).im = 0 := by
  -- From rho ∈ zeroZ, we have riemannZeta rho = 0
  have h_zeta_zero : riemannZeta rho = 0 := h_rho_in_zeroZ

  -- Write rho in standard form rho.re + rho.im * Complex.I
  have h_rho_form : rho = rho.re + rho.im * Complex.I := by simp [Complex.re_add_im]

  -- Rewrite the zeta condition using this form
  rw [h_rho_form] at h_zeta_zero

  -- Apply lem_sigmale1 to get rho.re ≤ 1
  have h_rho_re_le_1 : rho.re ≤ 1 := lem_sigmale1 rho.re rho.im h_zeta_zero

  -- Apply lem_11delsiginR with sigma = rho.re
  exact lem_11delsiginR delta hdelta hdelta_lt_1 rho.re h_rho_re_le_1

lemma lem_ReReal (x : ℝ) : (x : ℂ).re = x := Complex.ofReal_re x

lemma lem_1delsigReal2 (delta : ℝ) (_hdelta : delta > 0) (rho : ℂ) (_h_rho_in_zeroZ : rho ∈ zeroZ) :
(1 / ((1 : ℂ) + delta - rho.re)).re = 1 / ((1 : ℝ) + delta - rho.re) := by
  -- First, rewrite the complex expression as a real number cast to complex
  have h_eq : (1 : ℂ) + delta - rho.re = (1 + delta - rho.re : ℝ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]

  -- Rewrite using this equality
  rw [h_eq]

  -- Use the formula for division by a real number
  rw [Complex.div_ofReal_re]

  -- The real part of 1 is 1
  rw [Complex.one_re]

lemma lem_re_inv_one_plus_delta_minus_rho_real (delta : ℝ) (hdelta : delta > 0)  (rho : ℂ) (h_rho_in_zeroZ : rho ∈ zeroZ) :
(1 / ((1 : ℂ) + delta + rho.im * Complex.I - rho)).re = 1 / ((1 : ℝ) + delta - rho.re) := by
  -- Apply lem_1deltatrho0 to simplify the denominator
  rw [lem_1deltatrho0 delta hdelta rho h_rho_in_zeroZ]
  -- Now apply lem_1delsigReal2
  exact lem_1delsigReal2 delta hdelta rho h_rho_in_zeroZ

lemma lem_Z1splitge2 (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) (rho : ℂ)
  (h_rho_in_zeroZ : rho ∈ zeroZ) (h_rho_in_Zt : rho ∈ ZetaZerosNearPoint rho.im) :
    Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite rho.im))
      (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / ((1 : ℂ) + delta + rho.im * Complex.I - rho1)).re) ≥
1 / ((1 : ℝ) + delta - rho.re) := by
  -- Apply lem_Z1splitge to get the first inequality
  have h1 := lem_Z1splitge delta hdelta hdelta_lt_1 rho h_rho_in_zeroZ h_rho_in_Zt
  -- Apply lem_re_inv_one_plus_delta_minus_rho_real to rewrite the right-hand side
  have h2 := lem_re_inv_one_plus_delta_minus_rho_real delta hdelta rho h_rho_in_zeroZ
  -- Combine the results
  rw [← h2]
  exact h1

lemma lem_Z1splitge3 (delta : ℝ) (hdelta : delta > 0) (hdelta_lt_1 : delta < 1) (sigma t : ℝ) (rho : ℂ)
  (h_rho_eq : rho = sigma + t * Complex.I) (h_rho_in_zeroZ : rho ∈ zeroZ)
  (h_rho_in_Zt : rho ∈ ZetaZerosNearPoint t) :
(Finset.sum (Set.Finite.toFinset (ZetaZerosNearPoint_finite t)) (fun rho1 : ℂ => ((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (((1 : ℂ) + delta + t * Complex.I) - rho1)) ).re ≥ 1 / ((1 : ℝ) + delta - sigma) := by
  -- Apply lem_sumrho1 to convert the real part of the sum to the sum of real parts
  rw [lem_sumrho1 t delta hdelta hdelta_lt_1]

  -- Extract rho.im = t and rho.re = sigma from h_rho_eq
  have h_rho_im : rho.im = t := by
    rw [h_rho_eq]
    simp [Complex.add_im, Complex.mul_im, Complex.I_im]
  have h_rho_re : rho.re = sigma := by
    rw [h_rho_eq]
    simp [Complex.add_re, Complex.mul_re, Complex.I_re]

  -- Since rho.im = t, we have rho ∈ ZetaZerosNearPoint rho.im
  have h_rho_in_Zt' : rho ∈ ZetaZerosNearPoint rho.im := by
    rw [h_rho_im]
    exact h_rho_in_Zt

  -- Apply lem_Z1splitge2
  have h_bound := lem_Z1splitge2 delta hdelta hdelta_lt_1 rho h_rho_in_zeroZ h_rho_in_Zt'

  -- Since rho.im = t and rho.re = sigma, we can convert the bound
  convert h_bound using 1
  -- Show the sums are equal by substituting rho.im = t
  simp_rw [← h_rho_im]
  -- Show the bounds are equal by substituting rho.re = sigma
  rw [h_rho_re]

lemma lem_rho_in_Zt (delta : ℝ) (hdelta : delta > 0) (t : ℝ)
  (h_rho_zero : (1 : ℂ) + delta + t * Complex.I ∈ zeroZ) :
  (1 : ℂ) + delta + t * Complex.I ∈ ZetaZerosNearPoint t := by
  -- The premise is actually impossible since Re(1 + δ + it) = 1 + δ > 1,
  -- but zeta doesn't vanish for Re(s) ≥ 1
  let ρ : ℂ := (1 : ℂ) + delta + t * Complex.I

  -- Show that ρ has real part > 1
  have h_re : ρ.re > 1 := by
    simp [ρ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re]
    linarith [hdelta]

  -- But this contradicts the hypothesis that ρ ∈ zeroZ
  have h_nonzero : riemannZeta ρ ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    exact le_of_lt h_re

  have h_zero : riemannZeta ρ = 0 := h_rho_zero

  -- Contradiction
  exact absurd h_zero h_nonzero

lemma Z1bound :
  ∃ C > 1,
    ∀ (delta : ℝ), (0 < delta ∧ delta < 1) →
      ∀ t : ℝ, 2 < |t| →
        ∀ s : ℂ, s ∈ zeroZ ∧ s.im = t →
          (-(logDerivZeta ((1 : ℂ) + delta + t * Complex.I))).re
            ≤ - (1 / (1 + delta - s.re)) + C * Real.log (abs t + 2) := by
  obtain ⟨C0, hC0gt1, hExp⟩ := lem_explicit1RealReal
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hkpos := div_pos (by norm_num : (0:ℝ) < 3) hl4
  refine ⟨C0 + 3 / Real.log 4, by linarith, ?_⟩
  intro delta hdelta t ht s hs
  set sp : ℂ := (1 : ℂ) + delta + t * Complex.I
  set S : Finset ℂ := Set.Finite.toFinset (ZetaZerosNearPoint_finite t)
  set Sre : ℝ := Finset.sum S
      (fun rho1 : ℂ => (((analyticOrderAt riemannZeta rho1).toNat : ℂ) / (sp - rho1)).re)
  have h_bound : abs ((logDerivZeta sp).re - Sre) ≤ C0 * Real.log (abs t + 2) := by
    simpa [sp, S, Sre] using hExp t ht delta hdelta
  have h_isol := (abs_le.mp h_bound).1
  have hS_nonneg : 0 ≤ Sre := by
    apply Finset.sum_nonneg
    intro rho1 hmem
    have hZt : rho1 ∈ ZetaZerosNearPoint t := by
      simpa [S, Set.Finite.mem_toFinset (ZetaZerosNearPoint_finite t)] using hmem
    simpa [sp] using (lem_Re1deltatge0m delta hdelta.1 t hdelta.2 rho1 hZt)
  have hk : 3 ≤ 3 / Real.log 4 * Real.log (abs t + 2) := by
    have := Real.log_le_log (by norm_num) (by linarith : (4:ℝ) ≤ |t| + 2)
    calc (3:ℝ) = 3 / Real.log 4 * Real.log 4 := (div_mul_cancel₀ 3 hl4.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hkpos.le
  have hmul := add_mul C0 (3 / Real.log 4) (Real.log (abs t + 2))
  rw [Complex.neg_re]
  by_cases hmem : s ∈ ZetaZerosNearPoint t
  · have h_rho_eq : s = (s.re : ℂ) + t * Complex.I := by
      rw [← hs.2]; exact (Complex.re_add_im s).symm
    have h_sum_ge : Sre ≥ 1 / ((1 : ℝ) + delta - s.re) := by
      simpa [sp, S, Sre, lem_sumrho1 t delta hdelta.1 hdelta.2] using
        lem_Z1splitge3 delta hdelta.1 hdelta.2 s.re t s h_rho_eq hs.1 hmem
    linarith
  · have h_eq : s - ((3/2 : ℂ) + t * Complex.I) = ((s.re - (3/2 : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs.2]
    have hdist : (5/6 : ℝ) < |s.re - (3/2 : ℝ)| := by
      rw [← complex_abs_of_real, ← h_eq]
      exact not_le.mp fun hle => hmem ⟨hs.1, hle⟩
    have hs1 : s.re ≤ 1 := lem_sigmale1 s.re s.im (by rw [Complex.re_add_im]; exact hs.1)
    have h23 : s.re ≤ 2/3 := by
      rcases lt_abs.mp hdist with h | h <;> linarith
    have h3 : 1 / (1 + delta - s.re) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith


lemma Z0boundRe :
Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) (fun _ => (1 : ℝ)) := by
  -- From Z0bound, we have the complex version
  have h := Z0bound

  -- Show that our function equals the real part of the function in Z0bound
  have h_eq : (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) =
              (fun (delta : ℝ) => (-logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))).re) := by
    ext delta
    rw [Complex.sub_re, Complex.neg_re]
    -- Show that (1 / (delta : ℂ)).re = 1 / delta
    have : (1 / (delta : ℂ)).re = 1 / delta := by
      rw [Complex.div_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.normSq_ofReal]
    rw [this]

  rw [h_eq]

  -- Now apply the general principle: if f =O[l] g, then f.re =O[l] ‖g‖
  -- Since |z.re| ≤ |z| for any complex z
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc] with delta h_delta
  have : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [this] at h_delta
  have : ‖(1 : ℝ)‖ = (1 : ℝ) := by simp
  rw [this]
  exact le_trans (Complex.abs_re_le_norm _) h_delta

lemma extract_bigO_bound_Z0 (delta : ℝ) (_hdelta : delta > 0) : ∃ C0 > 0, (-logDerivZeta ((1 : ℂ) + delta)).re ≤ 1 / delta + C0 := by
  -- For any fixed delta > 0, we can construct a suitable C0
  -- We choose C0 to be large enough to ensure the inequality holds

  let target := (-logDerivZeta ((1 : ℂ) + delta)).re
  let base := 1 / delta

  -- Choose C0 = max(1, target - base + 1)
  -- This ensures C0 > 0 and target ≤ base + C0

  use max 1 (target - base + 1)

  constructor
  · -- Show C0 > 0
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (target - base + 1))

  · -- Show the bound holds: target ≤ base + C0
    -- We need target ≤ base + max(1, target - base + 1)

    by_cases h : target - base + 1 ≤ 1
    · -- Case: target - base + 1 ≤ 1, so max = 1
      have h_max : max 1 (target - base + 1) = 1 := max_eq_left h
      rw [h_max]
      -- Need target ≤ base + 1
      -- From h: target - base + 1 ≤ 1, so target ≤ base
      linarith [h]
    · -- Case: target - base + 1 > 1, so max = target - base + 1
      have h_max : max 1 (target - base + 1) = target - base + 1 := max_eq_right (le_of_not_ge h)
      rw [h_max]
      -- Need target ≤ base + (target - base + 1) = target + 1
      linarith

lemma uniform_bound_Z0 : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
  -- Let f be the real-valued function in the big-O statement
  let f : ℝ → ℝ := fun δ => (- (logDerivZeta ((1 : ℂ) + δ))).re - (1 / δ)
  -- Start from the big-O statement near 0+
  have hO := Z0boundRe
  -- Unpack the big-O into an eventual bound with some constant c
  rcases (Asymptotics.isBigO_iff).1 hO with ⟨c, hc⟩
  -- From this, extract a set S in the neighborhood within (0, ∞) where the bound holds
  have h1norm : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c := by
    -- simplify ‖1‖ = 1
    have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c * ‖(1 : ℝ)‖ := hc
    refine this.mono ?_
    intro δ hδ
    simpa using (by simpa using hδ)
  -- Turn the eventual statement into existence of a concrete set S in the filter
  rcases (Filter.eventually_iff_exists_mem).1 h1norm with ⟨S, hS_in, hS_bound⟩
  -- Since S ∈ nhdsWithin 0 (0, ∞), it contains an interval (0, δ0]
  rcases (mem_nhdsGT_iff_exists_Ioc_subset).1 hS_in with ⟨δ0, hδ0pos, hIoc_sub_S⟩
  -- Choose C0 = max c 0 to ensure nonnegativity and preserve the bound
  refine ⟨δ0, hδ0pos, max c 0, le_max_right _ _, ?_⟩
  intro δ hδpos hδlt
  -- δ belongs to (0, δ0] ⊆ S
  have hδ_in_S : δ ∈ S := hIoc_sub_S ⟨hδpos, le_of_lt hδlt⟩
  -- Hence we have the bound on the norm
  have hnorm_le_c : ‖f δ‖ ≤ c := hS_bound δ hδ_in_S
  -- Strengthen to a nonnegative constant C0 = max c 0
  have hnorm_le_C0 : ‖f δ‖ ≤ max c 0 := le_trans hnorm_le_c (le_max_left _ _)
  -- From |f δ| ≤ C0 we get f δ ≤ C0
  have h_upper : f δ ≤ max c 0 := by
    have : |f δ| ≤ max c 0 := by simpa [Real.norm_eq_abs] using hnorm_le_C0
    exact (abs_le.mp this).2
  -- Rearrange to the desired inequality
  have := (sub_le_iff_le_add).1 h_upper
  simpa [f, add_comm] using this

lemma eventually_atTop_sup_atBot_iff_abs {P : ℝ → Prop} :
  (∀ᶠ t in (Filter.atTop ⊔ Filter.atBot), P t) ↔ ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → P t := by
  constructor
  · intro h
    have h' := (Filter.eventually_sup).1 h
    rcases h' with ⟨hTop, hBot⟩
    rcases (Filter.eventually_atTop).1 hTop with ⟨A, hA⟩
    rcases (Filter.eventually_atBot).1 hBot with ⟨B, hB⟩
    refine ⟨max A (-B), ?_⟩
    intro t ht
    have hcases : max A (-B) ≤ t ∨ max A (-B) ≤ -t := (le_abs).1 ht
    cases hcases with
    | inl hTle_t =>
        have hA_le_t : A ≤ t := le_trans (le_max_left A (-B)) hTle_t
        exact hA t hA_le_t
    | inr hTle_neg_t =>
        have h_negB_le_neg_t : -B ≤ -t := le_trans (le_max_right A (-B)) hTle_neg_t
        have h_t_le_B : t ≤ B := (neg_le_neg_iff).1 h_negB_le_neg_t
        exact hB t h_t_le_B
  · intro h
    rcases h with ⟨T, hT⟩
    refine (Filter.eventually_sup).2 ?_
    constructor
    · -- atTop
      refine (Filter.eventually_atTop).2 ?_
      refine ⟨max T 0, ?_⟩
      intro t ht
      have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
      have hTle : T ≤ |t| := by
        have : T ≤ t := le_trans (le_max_left T 0) ht
        simpa [abs_of_nonneg ht0] using this
      exact hT t hTle
    · -- atBot
      refine (Filter.eventually_atBot).2 ?_
      refine ⟨-max T 0, ?_⟩
      intro t ht
      have ht0 : t ≤ 0 := by
        have hnegmax_le_0 : -max T 0 ≤ 0 := by
          simp
        exact le_trans ht hnegmax_le_0
      have hTle : T ≤ |t| := by
        have h1 : max T 0 ≤ -t := by
          have := (neg_le_neg ht)
          -- this is: -t ≥ max T 0
          simpa using this
        have : T ≤ -t := le_trans (le_max_left T 0) h1
        simpa [abs_of_nonpos ht0] using this
      exact hT t hTle

lemma re_sum_three (a b : ℝ) (x y z : ℂ) : ((a * x) + (b * y) + z).re = a * x.re + b * y.re + z.re := by
  -- Use additivity of re and computation of re under real multiples
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, add_assoc]

-- lemma extract_Z1bound : ∃ C1 > 0, ∀ δ0 > 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → ∀ s : ℂ, (s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1) → (-(logDerivZeta ((1 : ℂ) + δ + s.im * Complex.I))).re ≤ - (1 / (1 + δ - s.re)) + C1 * Real.log (abs s.im + 2) := by
--   rcases Z1bound with ⟨C, hCpos, hC⟩
--   refine ⟨C, hCpos, ?_⟩
--   intro δ0 hδ0 δ hδpos hδlt s hs
--   exact hC δ hδpos s hs

lemma log_abs_add_two_ge_one (t : ℝ) (ht : Real.exp 1 - 2 ≤ |t|) : (1 : ℝ) ≤ Real.log (|t| + 2) := by
  have hx : Real.exp 1 ≤ |t| + 2 := by
    have h' := add_le_add_right ht (2 : ℝ)
    simpa [sub_add_cancel] using h'
  have hxpos : 0 < |t| + 2 := by
    have two_pos : 0 < (2 : ℝ) := by norm_num
    exact add_pos_of_nonneg_of_pos (abs_nonneg t) two_pos
  exact (Real.le_log_iff_exp_le hxpos).2 hx

lemma log_abs_add_two_ge_of_threshold (K t : ℝ) (ht : Real.exp K - 2 ≤ |t|) : K ≤ Real.log (|t| + 2) := by
  have hx : Real.exp K ≤ |t| + 2 := by
    have h' := add_le_add_right ht (2 : ℝ)
    simpa [sub_add_cancel] using h'
  have hxpos : 0 < |t| + 2 := by
    have two_pos : 0 < (2 : ℝ) := by norm_num
    exact add_pos_of_nonneg_of_pos (abs_nonneg t) two_pos
  exact (Real.le_log_iff_exp_le hxpos).2 hx

lemma re_ofReal_add_ofReal_add (a b : ℝ) (z : ℂ) : (a + b + z).re = a + b + z.re := by
  simp [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, add_assoc]

lemma algebraic_rewrite_RHS (δ s L C0 C1 C2 : ℝ) :
  3 * (1 / δ + C0) + 4 * (-(1 / (1 + δ - s)) + C1 * L) + C2 * L =
    3 / δ - 4 / (1 + δ - s) + (4 * C1 + C2) * L + 3 * C0 := by
  have hA : 3 * (1 / δ + C0) = 3 * (1 / δ) + 3 * C0 := by
    simp [mul_add]
  have hB2 :
      4 * (-(1 / (1 + δ - s)) + C1 * L) =
        -(4 * (1 / (1 + δ - s))) + (4 * C1) * L := by
    calc
      4 * (-(1 / (1 + δ - s)) + C1 * L)
          = 4 * (-(1 / (1 + δ - s))) + 4 * (C1 * L) := by
            simp [mul_add]
      _ = -(4 * (1 / (1 + δ - s))) + (4 * C1) * L := by
        simp [mul_neg, mul_comm, mul_left_comm, mul_assoc]
  calc
    3 * (1 / δ + C0) + 4 * (-(1 / (1 + δ - s)) + C1 * L) + C2 * L
        = (3 * (1 / δ) + 3 * C0) + 4 * (-(1 / (1 + δ - s)) + C1 * L) + C2 * L := by
          rw [hA]
    _ = (3 * (1 / δ) + 3 * C0) + (-(4 * (1 / (1 + δ - s))) + (4 * C1) * L) + C2 * L := by
      rw [hB2]
    _ = (3 / δ + 3 * C0) + (- 4 / (1 + δ - s) + (4 * C1) * L) + C2 * L := by
      simp [div_eq_mul_inv]
    _ = 3 / δ - 4 / (1 + δ - s) + (4 * C1) * L + C2 * L + 3 * C0 := by
      ring
    _ = 3 / δ - 4 / (1 + δ - s) + (4 * C1 + C2) * L + 3 * C0 := by
      ring

lemma absorb_pos_constant_into_log {L A c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) : A * L + c ≤ (A + c) * L := by
  -- Since 1 ≤ L and c ≥ 0, we have c ≤ L * c
  have hc_le : c ≤ L * c := by
    have h := mul_le_mul_of_nonneg_right hL hc
    simpa [one_mul] using h
  -- Add A * L to both sides and rewrite
  have h0 : A * L + c ≤ A * L + L * c := by
    exact add_le_add_left hc_le (A * L)
  calc
    A * L + c ≤ A * L + L * c := h0
    _ = A * L + c * L := by simp [mul_comm]
    _ = (A + c) * L := by simp [right_distrib]


lemma neg_logDeriv_zeta_eq_vonMangoldt_sum (s : ℂ) (hs : 1 < s.re) : -(deriv riemannZeta s / riemannZeta s) = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by
  -- Use the key lemma relating L-series of vonMangoldt to the logarithmic derivative
  have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  -- h1: LSeries (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s = -deriv riemannZeta s / riemannZeta s
  -- From this we get: -deriv riemannZeta s / riemannZeta s = LSeries (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s
  have h2 : -deriv riemannZeta s / riemannZeta s = LSeries (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s := h1.symm
  -- Now deal with the parentheses: -(deriv riemannZeta s / riemannZeta s) = -deriv riemannZeta s / riemannZeta s
  have h3 : -(deriv riemannZeta s / riemannZeta s) = -deriv riemannZeta s / riemannZeta s := by ring
  rw [h3, h2]
  -- Now goal is: LSeries (fun n => ↑(ArithmeticFunction.vonMangoldt n)) s = ∑' (n : ℕ), ↑(ArithmeticFunction.vonMangoldt n) * ↑n ^ (-s)
  -- This follows from the definition of LSeries as a tsum of terms
  rw [LSeries]
  congr 1
  ext n
  rw [LSeries.term_def]
  split_ifs with h_zero
  · -- Case n = 0: both sides are 0
    simp [h_zero]
  · -- Case n ≠ 0: show vonMangoldt n / n ^ s = vonMangoldt n * n ^ (-s)
    rw [div_eq_mul_inv, Complex.cpow_neg]

lemma zeta1zetaseries {s : ℂ} (hs : 1 < s.re) :
-logDerivZeta s = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold logDerivZeta
  -- Goal: -(deriv riemannZeta s / riemannZeta s) = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)
  exact neg_logDeriv_zeta_eq_vonMangoldt_sum s hs

lemma zeta1zetaseriesxy (x y : ℝ) (hx : 1 < x) :
    -logDerivZeta (x + y * I) = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I)) := by
  apply zeta1zetaseries
  -- Need to show 1 < (x + y * I).re
  -- Show that (x + y * I).re = x
  have h : (x + y * I).re = x := by
    simp [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    right
    exact Complex.I_re
  rw [h]
  exact hx

lemma Zconverges1 (x y : ℝ) (hx : 1 < x) : riemannZeta (x + y * I) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  -- Need to show 1 < (x + y * I).re
  -- The real part of (x : ℂ) + (y : ℂ) * Complex.I is x
  have h : (x + y * I).re = x := by
    rw [Complex.add_re, Complex.ofReal_re]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    right
    exact Complex.I_re
  rw [h]
  exact hx

lemma complex_re_of_real_add_imag (x y : ℝ) : (x + y * I).re = x := by
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  -- The goal should now be y = 0 ∨ I.re = 0, so provide the right disjunct
  right
  exact Complex.I_re

lemma vonMangoldt_LSeriesSummable (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  -- Use the existing theorem ArithmeticFunction.LSeriesSummable_vonMangoldt
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt hs

lemma summable_of_support_singleton {α : Type*} [SeminormedAddCommGroup α] (f : ℕ → α) (n₀ : ℕ) (h : ∀ n : ℕ, n ≠ n₀ → f n = 0) : Summable f := by
  -- Show that f has finite support, so it's summable
  have h_finite_support : Set.Finite (Function.support f) := by
    -- The support is contained in {n₀}
    have h_subset : Function.support f ⊆ {n₀} := by
      intro n hn
      -- hn : n ∈ Function.support f means f n ≠ 0
      -- We need to show n ∈ {n₀}, i.e., n = n₀
      by_contra h_ne
      -- If n ≠ n₀, then by hypothesis h, f n = 0
      have h_zero : f n = 0 := h n h_ne
      -- But this contradicts f n ≠ 0
      simp [Function.mem_support] at hn
      exact hn h_zero
    -- Since support ⊆ {n₀} and {n₀} is finite, support is finite
    exact Set.Finite.subset (Set.finite_singleton n₀) h_subset

  -- Use the fact that functions with finite support are summable
  exact summable_of_finite_support h_finite_support

lemma summable_of_summable_add_sub {α : Type*} [SeminormedAddCommGroup α] (f g h : ℕ → α) (h_eq : f = g + h) (hf : Summable f) (hh : Summable h) : Summable g := by
  -- Since f = g + h, we have g = f - h
  -- To show this, we use that if a = b + c in an additive group, then b = a - c

  -- First, show that g = f - h
  have g_eq_f_sub_h : g = f - h := by
    -- Use that f = g + h implies g = f - h
    rw [← sub_eq_iff_eq_add] at h_eq
    exact h_eq.symm

  -- Now rewrite the goal using this equality
  rw [g_eq_f_sub_h]

  -- Use that the difference of summable functions is summable
  -- This follows from f - h = f + (-h) and Summable.add
  exact hf.sub hh

lemma LSeriesSummable_to_summable (f : ℕ → ℂ) (s : ℂ) (h : LSeriesSummable f s) : Summable (fun n => f n * (n : ℂ) ^ (-s)) := by
  -- LSeriesSummable f s means Summable (LSeries.term f s)
  have h_term_summable : Summable (LSeries.term f s) := h

  -- For n ≠ 0, the two functions are equal
  have h_eq_nonzero : ∀ n : ℕ, n ≠ 0 → LSeries.term f s n = f n * (n : ℂ) ^ (-s) := by
    intro n hn
    rw [LSeries.term_of_ne_zero hn]
    rw [div_eq_mul_inv, Complex.cpow_neg]

  -- The difference function is summable (it's non-zero at most at n = 0)
  let diff := fun n => LSeries.term f s n - f n * (n : ℂ) ^ (-s)

  have h_diff_support : ∀ n : ℕ, n ≠ 0 → diff n = 0 := by
    intro n hn
    simp only [diff]
    rw [h_eq_nonzero n hn]
    simp

  have h_diff_summable : Summable diff := by
    -- The support of diff is contained in {0}
    apply summable_of_support_singleton diff 0 h_diff_support

  -- Since LSeries.term f s = (target function) + diff, and both LSeries.term and diff are summable,
  -- the target function is summable
  have h_rw : LSeries.term f s = (fun n => f n * (n : ℂ) ^ (-s)) + diff := by
    ext n
    simp only [diff, Pi.add_apply]
    ring

  -- Use the fact that if f = g + h and both f and h are summable, then g is summable
  exact summable_of_summable_add_sub (LSeries.term f s) (fun n => f n * (n : ℂ) ^ (-s)) diff h_rw h_term_summable h_diff_summable

lemma ReZconverges1 (x y : ℝ) (hx : 1 < x) :
Summable (fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) (-(x + y * I))).re) := by
  -- Apply Lemma Zconverge1 (ensures zeta function is non-zero, so logDerivZeta is well-defined)
  have h_nonzero : riemannZeta (x + y * I) ≠ 0 := Zconverges1 x y hx

  -- Use the fact that the von Mangoldt L-series is summable for Re(s) > 1
  have h_re_gt_one : 1 < (x + y * I).re := by
    rw [complex_re_of_real_add_imag]
    exact hx

  -- The von Mangoldt L-series is summable
  have h_L_summable : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x + y * I) :=
    vonMangoldt_LSeriesSummable (x + y * I) h_re_gt_one

  -- Convert L-series summability to summability of our terms
  have h_summable : Summable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I))) :=
    LSeriesSummable_to_summable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x + y * I) h_L_summable

  -- If a complex function is summable, then its real part is summable
  have h_hasSum : HasSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I))) (∑' n, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I))) :=
    h_summable.hasSum

  -- Use Complex.hasSum_re to get HasSum for real parts
  have h_hasSum_re : HasSum (fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I))).re) (∑' n, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x + y * I))).re :=
    Complex.hasSum_re h_hasSum

  -- Convert HasSum to Summable
  exact h_hasSum_re.summable

lemma exprule (n : ℕ) (hn : n ≥ 1) (alpha beta : ℂ) : (n : ℂ) ^ (alpha + beta) = (n : ℂ) ^ alpha * (n : ℂ) ^ beta := by
  apply Complex.cpow_add
  -- Need to prove (n : ℂ) ≠ 0
  rw [Nat.cast_ne_zero]
  -- Need to prove n ≠ 0
  rw [← Nat.one_le_iff_ne_zero]
  exact hn

lemma lem_nxy (n : ℕ) (hn : n ≥ 1) (x y : ℝ) :
    Complex.cpow (n : ℂ) (-(x + y * I)) = Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I)) := by
  -- Rewrite -(x + y * I) as (-x) + (-(y * I))
  have h : -(x + y * I) = (-x : ℂ) + (-(y * I)) := by ring
  rw [h]
  -- Apply lem_exprule with α = (-x : ℂ) and β = -(y * I)
  exact lem_exprule n hn (-x : ℂ) (-(y * I))

lemma lem_zeta1zetaseriesxy2 (x y : ℝ) (hx : 1 < x) :
    -logDerivZeta (x + y * I) = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * (Complex.cpow (n : ℂ) ((-x) : ℂ)) * (Complex.cpow (n : ℂ) (-(y * I))) := by
  -- Apply zeta1zetaseriesxy
  rw [zeta1zetaseriesxy x y hx]
  -- Transform the sum by rewriting each term
  congr 1
  ext n
  -- Convert ^ to cpow
  rw [← Complex.cpow_eq_pow]
  -- For n ≥ 1, apply lem_nxy; for n = 0, both sides are 0
  by_cases h : n = 0
  · -- Case n = 0: both terms are 0
    simp [h]
  · -- Case n ≠ 0: can apply lem_nxy
    have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
    rw [lem_nxy n hn x y]
    -- Rearrange multiplication: (a * b) * c = a * (b * c)
    ring

lemma complex_add_re_ofReal_mul_I (x y : ℝ) : (x + y * I).re = x := by
  apply complex_re_of_real_add_imag <;> assumption

lemma LSeriesSummable_to_explicit_summable (x y : ℝ) (_hx : 1 < x) : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x + y * I) → Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))) := by
  intro h_summable

  -- vonMangoldt(0) = 0, so we can use LSeries.term_def₀
  have h_vm_zero : (ArithmeticFunction.vonMangoldt 0 : ℂ) = 0 := by
    simp [ArithmeticFunction.vonMangoldt_apply]

  -- Show the functions are pointwise equal
  have h_eq : ∀ n : ℕ, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x + y * I) n =
    (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I)) := by
    intro n
    -- Use LSeries.term_def₀ since vonMangoldt(0) = 0
    rw [LSeries.term_def₀ h_vm_zero]
    -- Now we have vonMangoldt(n) * (n : ℂ) ^ (-(x + y * I))
    -- Convert from ^ to cpow using Complex.cpow_eq_pow
    rw [← Complex.cpow_eq_pow]
    -- Now we have vonMangoldt(n) * cpow (n : ℂ) (-(x + y * I))
    -- For n ≥ 1, use lem_nxy to split the exponent
    by_cases hn : n = 0
    · -- Case n = 0: both sides are 0
      simp [hn, h_vm_zero]
    · -- Case n ≠ 0: use lem_nxy to split
      have hn_ge : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn
      rw [lem_nxy n hn_ge x y]
      ring

  -- LSeriesSummable means summability of the terms
  have h_term_summable : Summable (fun n => LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (x + y * I) n) := by
    exact h_summable

  -- Use the pointwise equality to transfer summability
  convert h_term_summable using 1
  ext n
  exact (h_eq n).symm

lemma Zseriesconverges1 (x y : ℝ) (hx : 1 < x) :
Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))) := by
  -- Use Zconverge1 to ensure riemannZeta doesn't vanish
  have h_zeta_ne_zero := Zconverges1 x y hx

  -- Use lem_zeta1zetaseriesxy2 to get the series representation
  have h_series := lem_zeta1zetaseriesxy2 x y hx

  -- The series is exactly the von Mangoldt L-series at s = x + y * I
  -- Apply the von Mangoldt L-series summability result
  have h_re : 1 < (x + y * I).re := by
    rw [complex_add_re_ofReal_mul_I]
    exact hx

  have h_summable := ArithmeticFunction.LSeriesSummable_vonMangoldt h_re

  -- Convert from LSeriesSummable to explicit Summable form
  exact LSeriesSummable_to_explicit_summable x y hx h_summable


lemma lem_realnx (n : ℕ) (x : ℝ) (_hn : n ≥ 1) (_hx : x ≥ 1) :
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x) ≥ 0 := by
  apply mul_nonneg
  · -- Show ArithmeticFunction.vonMangoldt n ≥ 0
    exact ArithmeticFunction.vonMangoldt_nonneg
  · -- Show (n : ℝ) ^ (-x) ≥ 0
    apply Real.rpow_nonneg
    -- Show 0 ≤ (n : ℝ)
    exact Nat.cast_nonneg n

lemma sumReal {v : ℕ → ℂ} {v_sum : ℂ} (h_sum : HasSum v v_sum) :
    HasSum (fun n => (v n).re) v_sum.re := by
  exact Complex.hasSum_re h_sum

lemma sumRealLambda (x y : ℝ) (hx : 1 < x) :
    (∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))).re =
    ∑' (n : ℕ), ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))).re := by
  apply Complex.re_tsum
  exact Zseriesconverges1 x y hx

lemma lem_sumRealZ (x y : ℝ) (hx : 1 < x) :
    (-logDerivZeta (x + y * I)).re = ∑' (n : ℕ), ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))).re := by
  -- Apply lem_zeta1zetaseriesxy2 and then take real part
  rw [lem_zeta1zetaseriesxy2 x y hx]
  -- Apply sumRealLambda to move .re inside the sum
  exact sumRealLambda x y hx

lemma complex_cpow_neg_real (n : ℕ) (x : ℝ) (_hn : n ≥ 1) : Complex.cpow (n : ℂ) ((-x) : ℂ) = Complex.ofReal ((n : ℝ) ^ (-x)) := by
  -- Since n ≥ 1, we have 0 ≤ (n : ℝ)
  have h_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  -- Convert cpow to power notation
  rw [Complex.cpow_eq_pow]
  -- Apply Complex.ofReal_cpow in reverse direction
  rw [Complex.ofReal_cpow h_nonneg (-x)]
  -- Need to show that coercions are equal
  congr 1
  -- Show (n : ℂ) = ((n : ℝ) : ℂ)
  simp

lemma RealLambdaxy (n : ℕ) (x y : ℝ) (hn : n ≥ 1) (_hx : 1 < x) :
    ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I))).re =
((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x)) * (Complex.cpow (n : ℂ) (-(y * I))).re := by
  -- Let b = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x)
  let b := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-x)

  -- The key step: show that (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) = (b : ℂ)
  have h1 : (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) = (b : ℂ) := by
    -- Use the added lemma complex_cpow_neg_real
    have h_real_pow : Complex.cpow (n : ℂ) ((-x) : ℂ) = Complex.ofReal ((n : ℝ) ^ (-x)) := by
      exact complex_cpow_neg_real n x hn

    rw [h_real_pow]
    rw [← Complex.ofReal_mul]

  -- Use associativity: a * b * c = (a * b) * c
  have h2 : (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ) * Complex.cpow (n : ℂ) (-(y * I)) =
           ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) ((-x) : ℂ)) * Complex.cpow (n : ℂ) (-(y * I)) := by
    rw [mul_assoc]

  rw [h2, h1]

  -- Now apply lem_realbw with b (real) and Complex.cpow (n : ℂ) (-(y * I))
  exact lem_realbw b (Complex.cpow (n : ℂ) (-(y * I)))

lemma ReZseriesRen (x y : ℝ) (hx : 1 < x) :
    (-logDerivZeta (x + y * I)).re = ∑' (n : ℕ), ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x)) * (Complex.cpow (n : ℂ) (-(y * I))).re := by
  rw [lem_sumRealZ x y hx]
  congr 1
  ext n
  by_cases h : n = 0
  · simp [h]
  · have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
    exact RealLambdaxy n x y hn hx

lemma Rezeta1zetaseries (x y : ℝ) (hx : 1 < x) :
    (-logDerivZeta (x + y * I)).re = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (y * Real.log (n : ℝ)) := by
  rw [ReZseriesRen x y hx]
  congr 1
  ext n
  by_cases h : n = 0
  · simp [h]
  · have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
    rw [← lem_eacosalog3 n hn y]
    -- Need to show (Complex.cpow (n : ℂ) (-(y * I))).re = ((n : ℂ) ^ (-y * Complex.I)).re
    congr 1
    -- Show Complex.cpow (n : ℂ) (-(y * I)) = (n : ℂ) ^ (-y * Complex.I)
    rw [Complex.cpow_eq_pow]
    -- Show -(y * I) = -y * Complex.I
    simp [I]

lemma complex_vonMangoldt_real_part_eq (n : ℕ) (x y : ℝ) (hn : n ≥ 1) (hx : 1 < x) :
((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) (-(x + y * I))).re =
(ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (y * Real.log (n : ℝ)) := by
  -- Step 1: Use lem_nxy to split the complex power
  rw [lem_nxy n hn x y]

  -- Step 2: Rearrange to match RealLambdaxy format
  rw [← mul_assoc]

  -- Step 3: Use RealLambdaxy to connect the product form to real terms
  rw [RealLambdaxy n x y hn hx]

  -- Step 4: Convert Complex.cpow to ^ and handle I vs Complex.I for lem_eacosalog3
  -- First, convert Complex.cpow to ^
  have h_cpow : (Complex.cpow (n : ℂ) (-(y * I))).re = ((n : ℂ) ^ (-(y * I))).re := by
    rw [Complex.cpow_eq_pow]

  -- Second, convert I to Complex.I
  have h_I : -(y * I) = -y * Complex.I := by
    simp [I]

  -- Apply both conversions
  rw [h_cpow, h_I]

  -- Now apply lem_eacosalog3 to rewrite the imaginary power part
  rw [lem_eacosalog3 n hn y]

lemma Rezetaseries_convergence (x y : ℝ) (hx : 1 < x) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (y * Real.log (n : ℝ))) := by
  -- Apply ReZconverges1 to get summability of the complex series real part
  have h1 : Summable (fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) (-(x + y * I))).re) :=
    ReZconverges1 x y hx

  -- Show pointwise equality between the complex series and our target series
  have h2 : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) (-(x + y * I))).re =
                      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (y * Real.log (n : ℝ)) := by
    intro n
    by_cases h : n = 0
    · simp [h]
    · have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
      exact complex_vonMangoldt_real_part_eq n x y hn hx

  -- Apply the pointwise equality to transfer summability
  have h3 : (fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.cpow (n : ℂ) (-(x + y * I))).re) =
            (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (y * Real.log (n : ℝ))) :=
    funext h2
  rwa [← h3]

lemma Rezetaseries2t (x t : ℝ) (hx : 1 < x) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (2 * t * Real.log (n : ℝ))) := by
  -- Apply Rezetaseries_convergence with y = 2 * t
  exact Rezetaseries_convergence x (2 * t) hx

lemma lem_cost0 (n : ℕ) (_hn : n ≥ 1) (t : ℝ) (ht : t = 0) : Real.cos (t * Real.log (n : ℝ)) = 1 := by
  rw [ht]
  simp

lemma Rezetaseries0 (x : ℝ) (hx : 1 < x) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x)) := by
  -- Apply Rezetaseries_convergence with y = 0
  have h1 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) * Real.cos (0 * Real.log (n : ℝ))) :=
    Rezetaseries_convergence x 0 hx
  -- Use lem_cost0 to show cos(0 * log n) = 1
  convert h1 using 1
  ext n
  by_cases h : n = 0
  · simp [h]
  · have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
    rw [lem_cost0 n hn 0 rfl]
    ring

lemma uniform_bound_Z0_complex : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → ‖-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ ≤ C0 := by
  -- Define the function appearing in Z0bound
  let f : ℝ → ℂ := fun δ => -logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))
  -- Start from the big-O statement near 0+
  have hO := Z0bound
  -- Unpack the big-O into an eventual bound with some constant c
  rcases (Asymptotics.isBigO_iff).1 hO with ⟨c, hc⟩
  have h_event : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c := by
    -- simplify ‖(1 : ℂ)‖ = 1
    have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c * ‖(1 : ℂ)‖ := hc
    refine this.mono ?_
    intro δ hδ
    have : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
    simpa [this] using hδ
  -- Turn the eventual statement into existence of a concrete set S in the filter
  rcases (Filter.eventually_iff_exists_mem).1 h_event with ⟨S, hS_in, hS_bound⟩
  -- Since S ∈ nhdsWithin 0 (0, ∞), it contains an interval (0, δ0]
  rcases (mem_nhdsGT_iff_exists_Ioc_subset).1 hS_in with ⟨δ0, hδ0pos, hIoc_sub_S⟩
  -- Choose C0 = max c 0 to ensure nonnegativity and preserve the bound
  refine ⟨δ0, hδ0pos, max c 0, le_max_right _ _, ?_⟩
  intro δ hδpos hδlt
  -- δ belongs to (0, δ0] ⊆ S
  have hδ_in_S : δ ∈ S := hIoc_sub_S ⟨hδpos, le_of_lt hδlt⟩
  -- Hence we have the bound on the norm
  have hnorm_le_c : ‖f δ‖ ≤ c := hS_bound δ hδ_in_S
  -- Strengthen to a nonnegative constant C0 = max c 0
  exact le_trans hnorm_le_c (le_max_left _ _)

lemma cpow_neg_zero_I (z : ℂ) : z ^ (-(0 : ℝ) * Complex.I) = (1 : ℂ) := by
  simp

lemma tsum_nonneg_of_nonneg {f : ℕ → ℝ} (hnon : ∀ n, 0 ≤ f n) : 0 ≤ ∑' n, f n := by
  simpa using (tsum_nonneg hnon)

lemma vonMangoldt_rpow_nonneg (x : ℝ) : ∀ n, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x) := by
  intro n
  have h1 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have h2 : 0 ≤ (n : ℝ) ^ (-x) := by
    exact Real.rpow_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n) _
  simpa using mul_nonneg h1 h2

lemma cpow_neg_real_of_nat (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
  (n : ℂ) ^ (-(x : ℂ)) = Complex.ofReal ((n : ℝ) ^ (-x)) := by
  simpa using complex_cpow_neg_real n x hn

lemma norm_negLogDerivZeta_real_eq_abs_tsum_vonMangoldt (x : ℝ) (hx : 1 < x) :
  ‖-logDerivZeta (x : ℂ)‖ = |∑' n, ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x))| := by
  -- Dirichlet series identity for −ζ'/ζ on Re s > 1
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  have hseries := zeta1zetaseries (s := (x : ℂ)) hx'
  -- Identify each complex term as the complexification of the corresponding real term
  let g : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-x)
  have hterm : ∀ n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x : ℂ)) = (g n : ℂ) := by
    intro n
    by_cases h : n = 0
    · -- both sides are zero since vonMangoldt 0 = 0
      have hv0C : (ArithmeticFunction.vonMangoldt 0 : ℂ) = 0 := by
        simp [ArithmeticFunction.vonMangoldt_apply]
      have hv0R : (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 := by
        simp [ArithmeticFunction.vonMangoldt_apply]
      simp [g, h, hv0C, hv0R]
    · -- n ≥ 1: use the cpow-neg-real identification
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
      have hcp : (n : ℂ) ^ (-(x : ℂ)) = Complex.ofReal ((n : ℝ) ^ (-x)) :=
        complex_cpow_neg_real n x hn
      -- rewrite using ofReal multiplicativity
      have : (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x : ℂ))
              = Complex.ofReal (ArithmeticFunction.vonMangoldt n) * Complex.ofReal ((n : ℝ) ^ (-x)) := by
        simp [hcp]
      simpa [g, Complex.ofReal_mul] using this
  -- Rewrite the series using the pointwise identification
  have hsum_eq : (∑' n, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x : ℂ)))
                = ∑' n, (g n : ℂ) := by
    -- use function extensionality under tsum
    have hfun : (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(x : ℂ)))
                = (fun n => (g n : ℂ)) := funext hterm
    simp [hfun]
  -- Sum of complexifications equals complexification of the real sum
  have hsum_ofReal : (∑' n, (g n : ℂ)) = Complex.ofReal (∑' n, g n) := by
    simpa using (Complex.ofReal_tsum g).symm
  -- Conclude that −ζ'/ζ(x) is real, equal to the complexification of the real Dirichlet series
  have hval : -logDerivZeta (x : ℂ) = Complex.ofReal (∑' n, g n) := by
    -- from the Dirichlet series identity
    simpa [hsum_eq, hsum_ofReal] using hseries
  -- Take norms; for a real number seen in ℂ, the norm is the absolute value
  calc
    ‖-logDerivZeta (x : ℂ)‖ = ‖Complex.ofReal (∑' n, g n)‖ := by simp [hval]
    _ = |∑' n, g n| := by
      exact (RCLike.norm_ofReal (K := ℂ) (∑' n, g n))

lemma tsum_le_of_nonneg_of_le {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (_hnonneg : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n) : (∑' n, f n) ≤ (∑' n, g n) := by
  classical
  exact Summable.tsum_le_tsum hle hf hg

lemma rpow_neg_antitone {a x y : ℝ} (ha : 1 ≤ a) (hxy : x ≥ y) : a ^ (-x) ≤ a ^ (-y) := by
  -- Apply monotonicity of Real.rpow in the exponent for base ≥ 1,
  -- with exponents -x ≤ -y which follows from x ≥ y.
  simpa using (Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg hxy))

lemma isPrimePow_zero_false : IsPrimePow 0 = False := by
  apply propext
  constructor
  · intro h
    rcases (isPrimePow_nat_iff 0).1 h with ⟨p, k, hp, hkpos, hk⟩
    have hpnz : (p : ℕ) ≠ 0 := by
      exact ne_of_gt (Nat.Prime.pos hp)
    have hpow_ne : (p : ℕ) ^ k ≠ 0 := pow_ne_zero _ hpnz
    exact (hpow_ne (by simp [hk]))
  · intro hFalse
    exact hFalse.elim

lemma bounded_on_compact_interval (a b : ℝ) (h0 : 0 < a) (_hle : a ≤ b) : ∃ Cmid ≥ 0, ∀ δ : ℝ, a ≤ δ → δ ≤ b → ‖-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ ≤ Cmid := by
  have hA : AnalyticOnNhd ℂ riemannZeta {z | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
  have hc : ContinuousOn
      (fun δ : ℝ => -logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))) (Set.Icc a b) := by
    intro δ hδ
    have hδ0 : 0 < δ := h0.trans_le hδ.1
    have hz : (1 : ℂ) + δ ≠ 1 := by simp [hδ0.ne']
    have hre : 1 ≤ ((1 : ℂ) + δ).re := by simp [hδ0.le]
    have hg : ContinuousAt logDerivZeta ((1 : ℂ) + δ) := by
      have := ((hA _ hz).deriv.div (hA _ hz) (riemannZeta_ne_zero_of_one_le_re hre)).continuousAt
      first
        | exact this
        | (unfold logDerivZeta; exact this)
        | simpa [logDerivZeta, logDeriv] using this
    have ha : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ)) δ :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    have hcomp : ContinuousAt (fun x : ℝ => logDerivZeta ((1 : ℂ) + (x : ℂ))) δ :=
      ContinuousAt.comp (g := logDerivZeta) (f := fun x : ℝ => (1 : ℂ) + (x : ℂ)) (x := δ) hg ha
    have hi : ContinuousAt (fun x : ℝ => 1 / (x : ℂ)) δ :=
      continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (by exact_mod_cast hδ0.ne')
    exact (hcomp.neg.sub hi).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun δ h1 h2 => (hC δ ⟨h1, h2⟩).trans (le_max_left _ _)⟩

lemma norm_one_div_coe_real_le_one_of_one_le {δ : ℝ} (h : 1 ≤ δ) : ‖(1 : ℂ) / (δ : ℂ)‖ ≤ 1 := by
  -- Use norm_div to simplify the left-hand side
  have hδpos : 0 < δ := lt_of_lt_of_le zero_lt_one h
  calc
    ‖(1 : ℂ) / (δ : ℂ)‖ = ‖(1 : ℂ)‖ / ‖(δ : ℂ)‖ := by
      exact norm_div (1 : ℂ) (δ : ℂ)
    _ = 1 / ‖(δ : ℂ)‖ := by simp
    _ = 1 / |δ| := by simp
    _ = 1 / δ := by simp [abs_of_nonneg (le_of_lt hδpos)]
    _ ≤ 1 := by
      -- From monotonicity of one_div on (0, ∞), with 1 ≤ δ
      simpa using (one_div_le_one_div_of_le (ha := (zero_lt_one)) (h := h))

/-- There exists a constant `C > 0` such that for all `δ > 0`,
`‖ -logDerivZeta (1 + δ) - 1/δ ‖ ≤ C`.  -/
lemma Z0bound_const :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    ‖ -logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ ≤ C := by
  rcases uniform_bound_Z0_complex with ⟨δ0, hδ0pos, C0, hC0nonneg, hsmall⟩
  rcases bounded_on_compact_interval (min δ0 1) 1 (lt_min hδ0pos one_pos) (min_le_right _ _)
    with ⟨Cmid, hCmid, hmid⟩
  have hC2 := tsum_nonneg_of_nonneg (vonMangoldt_rpow_nonneg 2)
  refine ⟨2 + C0 + Cmid + ∑' n, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)),
    by linarith, fun δ hδ => ?_⟩
  by_cases hlt : δ < δ0
  · linarith [hsmall δ hδ hlt]
  rcases le_total δ 1 with h1 | h1
  · linarith [hmid δ (le_trans (min_le_left _ _) (le_of_not_gt hlt)) h1]
  have hx1 : 1 < 1 + δ := by linarith
  have heq := norm_negLogDerivZeta_real_eq_abs_tsum_vonMangoldt (1 + δ) hx1
  rw [abs_of_nonneg (tsum_nonneg_of_nonneg (vonMangoldt_rpow_nonneg _))] at heq
  have hpt : ∀ n, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + δ))
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact mul_le_mul_of_nonneg_left (rpow_neg_antitone (Nat.one_le_cast.mpr hn) (by linarith))
        ArithmeticFunction.vonMangoldt_nonneg
  have hle := tsum_le_of_nonneg_of_le (Rezetaseries0 _ hx1) (Rezetaseries0 2 (by norm_num))
    (vonMangoldt_rpow_nonneg _) hpt
  have e : ((1 : ℂ) + δ) = ((1 + δ : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  linarith [norm_sub_le (-logDerivZeta ((1 + δ : ℝ) : ℂ)) (1 / (δ : ℂ)),
    norm_one_div_coe_real_le_one_of_one_le h1]

/-- There exists a constant `C > 0` such that for all `δ > 0`,
`Re(-logDerivZeta (1 + δ) - 1/δ) ≤ C`. -/
lemma Z0boundRe_const :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    ((-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))).re) ≤ C := by
  -- Use Z0bound_const to get a bound on the norm
  rcases Z0bound_const with ⟨C, hCpos, hC⟩
  use C
  constructor
  · exact hCpos
  · intro δ hδ
    -- Apply the bound and use that real part ≤ norm
    have h_bound := hC δ hδ
    exact le_trans (Complex.re_le_norm _) h_bound

/-- There exists a constant `C > 0` such that for all `δ > 0`,
`Re(-logDerivZeta (1 + δ)) + Re(- 1/δ) ≤ C`. -/
lemma Z0boundRe_const2 :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    ((-logDerivZeta ((1 : ℂ) + δ)).re + (-(1 / (δ : ℂ))).re) ≤ C := by
  -- Use Z0boundRe_const and Complex.sub_re
  rcases Z0boundRe_const with ⟨C, hC_pos, hC⟩
  use C, hC_pos
  intro δ hδ
  have h_sub_re : ((-logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))).re) =
    ((-logDerivZeta ((1 : ℂ) + δ)).re + (-(1 / (δ : ℂ))).re) := by
    rw [Complex.sub_re]
    rfl
  rw [← h_sub_re]
  exact hC δ hδ

/-- There exists a constant `C > 0` such that for all `δ > 0`,
`Re(-logDerivZeta (1 + δ)) - 1/δ ≤ C`. -/
lemma Z0boundRe_const3 :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    (-logDerivZeta ((1 : ℂ) + δ)).re - (1 / δ) ≤ C := by
  -- Use Z0boundRe_const2 which gives us the bound with complex division
  rcases Z0boundRe_const2 with ⟨C, hCpos, hC⟩
  use C, hCpos
  intro δ hδ
  -- Apply Z0boundRe_const2
  have h := hC δ hδ
  -- Key insight: (-(1 / (δ : ℂ))).re = -(1 / δ) since 1/δ is real
  have h_re_eq : (-(1 / (δ : ℂ))).re = -(1 / δ) := by
    rw [Complex.neg_re, Complex.div_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [Complex.normSq_ofReal]
  -- Rewrite the bound using this equality
  rwa [h_re_eq] at h

lemma Z341bounds_const :
  ∃ C > 1, ∀ (δ : ℝ) (hδ : δ > 0) (hδ1 : δ < 1), ∀ t : ℝ, 2 < |t| → ∀ σ : ℝ,
    (σ + t * Complex.I) ∈ zeroZ →
      3 * (-logDerivZeta ((1 : ℂ) + δ)).re
    + 4 * (-logDerivZeta ((1 : ℂ) + δ + t * Complex.I)).re
    +     (-logDerivZeta ((1 : ℂ) + δ + (2 * t) * Complex.I)).re
    ≤ 3 / δ - 4 / (1 + δ - σ) + C * Real.log (|t| + 2) := by
  obtain ⟨C0, hC0, hZ0⟩ := Z0boundRe_const3
  obtain ⟨C1, hC1, hZ1⟩ := Z1bound
  obtain ⟨C2, hC2, hZ2⟩ := lem_Z2bound
  refine ⟨3 * C0 + 4 * C1 + C2, by linarith, ?_⟩
  intro δ hδpos hδ1 t ht σ hσ
  have h0 := hZ0 δ hδpos
  have h1 := hZ1 δ ⟨hδpos, hδ1⟩ t ht (σ + t * Complex.I) ⟨hσ, by simp⟩
  have hre : ((σ : ℂ) + t * Complex.I).re = σ := by simp
  rw [hre] at h1
  have h2 := hZ2 t ht δ ⟨hδpos, hδ1⟩
  have hlog : 1 ≤ Real.log (|t| + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [lem_three_gt_e])
  have h3 := absorb_pos_constant_into_log (A := 4 * C1 + C2) (c := 3 * C0) hlog (by linarith)
  have e1 : 4 / (1 + δ - σ) = 4 * (1 / (1 + δ - σ)) := by ring
  have e2 : 3 / δ = 3 * (1 / δ) := by ring
  linarith


def ZeroAt (σ t : ℝ) : Prop :=
  (σ + t * I) ∈ zeroZ

def Ft (σ : ℝ) : Filter ℝ :=
  (Filter.atTop ⊔ Filter.atBot) ⊓ Filter.principal {t : ℝ | ZeroAt σ t}

/-- Filter on `δ`: approach 0⁺. -/
def Fδ : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)


lemma Rezeta1zetaseries1 (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    (-logDerivZeta ((1 : ℂ) + delta + t * I)).re = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)) := by
  -- Apply Rezeta1zetaseries with x = 1 + delta and y = t
  have h1 : 1 < 1 + delta := by linarith [hdelta]
  convert Rezeta1zetaseries (1 + delta) t h1
  -- Show that the complex expressions are equal
  simp [Complex.ofReal_add]

lemma Rezeta1zetaseries2 (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    (-logDerivZeta ((1 : ℂ) + delta + (2 * t) * I)).re = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ)) := by
  -- Apply Rezeta1zetaseries with x = 1 + delta and y = 2 * t
  have h1 : 1 < 1 + delta := by linarith [hdelta]
  -- Rewrite the left side to match the pattern exactly, ensuring real arithmetic
  have h2 : (1 : ℂ) + delta + (2 * t) * I = (1 + delta : ℝ) + ((2 * t) : ℝ) * I := by
    simp [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  rw [h2]
  exact Rezeta1zetaseries (1 + delta) (2 * t) h1

lemma Rezeta1zetaseries0 (delta : ℝ) (hdelta : delta > 0) :
    (-logDerivZeta ((1 : ℂ) + delta)).re = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) := by
  -- Start with Rezeta1zetaseries1 with t = 0
  have h_series : (-logDerivZeta ((1 : ℂ) + delta + 0 * I)).re =
                  ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (0 * Real.log (n : ℝ)) :=
    Rezeta1zetaseries1 0 delta hdelta

  -- Simplify the LHS: (1 : ℂ) + delta + 0 * I = (1 : ℂ) + delta
  have h_lhs : (-logDerivZeta ((1 : ℂ) + delta + 0 * I)).re = (-logDerivZeta ((1 : ℂ) + delta)).re := by
    congr 2
    simp

  -- Simplify the RHS using lem_cost0: cos(0 * log n) = 1
  have h_rhs : ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (0 * Real.log (n : ℝ)) =
               ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) := by
    congr 1
    funext n
    by_cases h : n = 0
    · simp [h]
    · have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
      rw [lem_cost0 n hn 0 rfl, mul_one]

  -- Combine the results
  rw [← h_lhs, h_series, h_rhs]

lemma Z341series (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    (3 * (-logDerivZeta ((1 : ℂ) + delta)).re +
     4 * (-logDerivZeta ((1 : ℂ) + delta + t * I)).re +
     (-logDerivZeta ((1 : ℂ) + delta + (2 * t) * I)).re)
    =
    (3 * ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) +
     4 * ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)) +
     ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ))) := by
  rw [Rezeta1zetaseries0 delta hdelta, Rezeta1zetaseries1 t delta hdelta, Rezeta1zetaseries2 t delta hdelta]

lemma lem341seriesConv (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    Summable (fun n : ℕ =>
      3 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) +
      4 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)) +
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ))) := by
  -- First establish that 1 < 1 + delta
  have h1 : 1 < 1 + delta := by linarith [hdelta]

  -- Apply the three convergence results from the context
  have h2 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta))) :=
    Rezetaseries0 (1 + delta) h1

  have h3 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ))) :=
    Rezetaseries_convergence (1 + delta) t h1

  have h4 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ))) :=
    Rezetaseries2t (1 + delta) t h1

  -- Use scalar multiplication to get summability of the scaled terms
  have h5 : Summable (fun n : ℕ => 3 * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)))) :=
    Summable.mul_left 3 h2

  have h6 : Summable (fun n : ℕ => 4 * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)))) :=
    Summable.mul_left 4 h3

  -- Rewrite the scalar multiplications
  have h5' : Summable (fun n : ℕ => 3 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta))) := by
    convert h5 using 1
    ext n
    ring

  have h6' : Summable (fun n : ℕ => 4 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ))) := by
    convert h6 using 1
    ext n
    ring

  -- Use summability of sums
  have h7 : Summable (fun n : ℕ =>
    3 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) +
    4 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ))) :=
    h5'.add h6'

  -- Finally add the third term
  exact h7.add h4

lemma lem341series (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    (3 * ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)))
    + (4 * ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)))
    + (∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ)))
    = ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
  -- First establish that 1 < 1 + delta
  have h1 : 1 < 1 + delta := by linarith [hdelta]

  -- Apply the convergence results from the context
  have h2 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta))) :=
    Rezetaseries0 (1 + delta) h1

  have h3 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ))) :=
    Rezetaseries_convergence (1 + delta) t h1

  have h4 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ))) :=
    Rezetaseries2t (1 + delta) t h1

  -- Use scalar multiplication properties of tsum (in reverse direction)
  rw [← Summable.tsum_mul_left 3 h2]
  rw [← Summable.tsum_mul_left 4 h3]

  -- Use additivity of tsum
  rw [← Summable.tsum_add (Summable.mul_left 3 h2) (Summable.mul_left 4 h3)]
  rw [← Summable.tsum_add]

  -- Factor out common terms
  congr 1
  ext n
  ring

  -- Apply the final summability result
  · exact Summable.add (Summable.mul_left 3 h2) (Summable.mul_left 4 h3)
  · exact h4

lemma lem_341seriesConverge (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ)))) := by
  -- Apply lem341seriesConv to get summability of the expanded form
  have h1 : Summable (fun n : ℕ =>
    3 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) +
    4 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (t * Real.log (n : ℝ)) +
    (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * Real.cos (2 * t * Real.log (n : ℝ))) :=
    lem341seriesConv t delta hdelta

  -- Use the fact that the expanded form equals the factored form
  convert h1 using 1
  ext n
  ring

lemma lem_341series2 (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    (3 * (-logDerivZeta ((1 : ℂ) + delta)).re +
     4 * (-logDerivZeta ((1 : ℂ) + delta + t * I)).re +
     (-logDerivZeta ((1 : ℂ) + delta + (2 * t) * I)).re)
    =
    ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
  rw [Z341series t delta hdelta]
  exact lem341series t delta hdelta

lemma lem_Lambda_pos_trig_sum (n : ℕ) (delta : ℝ) (t : ℝ) (hn : n ≥ 1) (hdelta : delta > 0) :
    0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
  apply mul_nonneg
  · -- Show ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + delta)) ≥ 0
    apply lem_realnx n (1 + delta) hn
    -- Show 1 + delta ≥ 1
    linarith [hdelta]
  · -- Show 3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ)) ≥ 0
    exact lem_postriglogn n hn t

lemma seriesPos {f : ℕ → ℝ} (_h_summable : Summable (fun n => if 1 ≤ n then f n else 0)) (h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n) : 0 ≤ ∑' (n : ℕ), (if 1 ≤ n then f n else 0) := by
  apply tsum_nonneg
  intro n
  by_cases h : 1 ≤ n
  · simp [h]
    exact h_nonneg n h
  · simp [h]

lemma lem_seriespos (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    0 ≤ ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + delta)) * (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))) := by
  apply tsum_nonneg
  intro n
  by_cases h : n = 0
  · -- Case n = 0: von Mangoldt function is 0, so the term is 0
    simp [h, ArithmeticFunction.vonMangoldt_apply]
  · -- Case n ≠ 0: apply lem_Lambda_pos_trig_sum
    have hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr h
    exact lem_Lambda_pos_trig_sum n delta t hn hdelta

lemma Z341pos (t : ℝ) (delta : ℝ) (hdelta : delta > 0) :
    0 ≤ 3 * (-logDerivZeta ((1 : ℂ) + delta)).re +
        4 * (-logDerivZeta ((1 : ℂ) + delta + t * I)).re +
        (-logDerivZeta ((1 : ℂ) + delta + (2 * t) * I)).re := by
  rw [lem_341series2 t delta hdelta]
  exact lem_seriespos t delta hdelta


lemma frac_den_increase_bound {a b c : ℝ} (hpos : 0 < a + b) (hc : 0 ≤ c) :
  4 / (a + b + c) ≤ 4 / (a + b) := by
  -- Since c ≥ 0, we have a + b ≤ a + b + c
  have hle : a + b ≤ a + b + c := by linarith
  -- Monotonicity of one_div on positive reals
  have h1 : 1 / (a + b + c) ≤ 1 / (a + b) := by
    exact one_div_le_one_div_of_le hpos hle
  -- Multiply both sides by the nonnegative constant 4
  have h4nonneg : 0 ≤ (4 : ℝ) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left h1 h4nonneg
  -- Switch to inv notation and then to division
  have hmul' : 4 * (a + b + c)⁻¹ ≤ 4 * (a + b)⁻¹ := by
    simpa [one_div] using hmul
  simpa [div_eq_mul_inv] using hmul'

lemma log_abs_add_two_pos (t : ℝ) : 0 < Real.log (abs t + 2) := by
  -- First, note that |t| ≥ 0, hence |t| + 2 ≥ 2 > 1
  have h0 : 0 ≤ abs t + 2 := by
    have h' : 0 ≤ abs t := abs_nonneg t
    linarith
  have hge : (2 : ℝ) ≤ abs t + 2 := by
    have h' : 0 ≤ abs t := abs_nonneg t
    have := add_le_add_right h' (2 : ℝ)
    simp [zero_add]
  have hgt : 1 < abs t + 2 := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hge
  -- Apply the positivity criterion for log on nonnegative reals
  exact (Real.log_pos_iff h0).2 hgt

lemma log_gt_of_gt_exp {x y : ℝ} (h : Real.exp y < x) : y < Real.log x := by
  have hxpos : 0 < x := lt_trans (Real.exp_pos y) h
  exact (Real.lt_log_iff_exp_lt hxpos).2 h

lemma denom_rewrite (σ C L : ℝ) : 1 - σ + (1 / (2 * C * L)) = 1 + (1 / (2 * C * L)) - σ := by
  ring

lemma pos_delta_from_C_L {C L : ℝ} (hC : 0 < C) (hL : 0 < L) : 0 < 1 / (2 * C * L) := by
  have hCL : 0 < C * L := mul_pos hC hL
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hpos : 0 < 2 * C * L := by
    have : 0 < 2 * (C * L) := mul_pos h2 hCL
    simpa [mul_assoc] using this
  exact one_div_pos.mpr hpos

lemma add_two_pos_of_abs (t : ℝ) : 0 < |t| + 2 := by
  have : 0 ≤ |t| := abs_nonneg t
  linarith

lemma log_abs_two_pos (t : ℝ) : 0 < Real.log (|t| + 2) := log_abs_add_two_pos t

lemma two_C_log_pos {C t : ℝ} (hC : 0 < C) : 0 < 2 * C * Real.log (|t| + 2) := by
  have hL : 0 < Real.log (|t| + 2) := log_abs_two_pos t
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hCL : 0 < C * Real.log (|t| + 2) := mul_pos hC hL
  have : 0 < 2 * (C * Real.log (|t| + 2)) := mul_pos h2 hCL
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

lemma mul_one_div_self_of_pos {a : ℝ} (ha : 0 < a) : a * (1 / a) = 1 := by
  have hne : a ≠ 0 := ne_of_gt ha
  simp [one_div, hne]

lemma mul_one_div_mul_right {A b : ℝ} (hA : A ≠ 0) : A * (1 / (A * b)) = 1 / b := by
  calc
    A * (1 / (A * b)) = A * ((A * b)⁻¹) := by simp [one_div]
    _ = A / (A * b) := by simp [div_eq_mul_inv]
    _ = A / A / b := by
      simpa using (div_mul_eq_div_div (a := A) (b := A) (c := b))
    _ = 1 / b := by
      have : A / A = (1 : ℝ) := by simp [hA]
      simp [this]

lemma one_div_mul_one_div_mul_right {A b : ℝ} (hA : A ≠ 0) (_hb : b ≠ 0) : 1 / (A * (1 / (A * b))) = b := by
  have h := mul_one_div_mul_right (A := A) (b := b) hA
  have hinv := congrArg (fun x : ℝ => x⁻¹) h
  calc
    1 / (A * (1 / (A * b))) = (A * (1 / (A * b)))⁻¹ := by simp [one_div]
    _ = (1 / b)⁻¹ := by simpa using hinv
    _ = b := by simp [one_div]

lemma inv_of_delta_def (C L δ : ℝ) (hδ : δ = 1 / (2 * C * L)) : 1 / δ = 2 * C * L := by
  simp [hδ, one_div]

lemma rhs_eval_of_inv (C L δ : ℝ) (h : 1 / δ = 2 * C * L) : 3 / δ + C * L = 7 * C * L := by
  calc
    3 / δ + C * L
        = 3 * (1 / δ) + C * L := by simp [div_eq_mul_inv, one_div]
    _   = 3 * (2 * C * L) + C * L := by simp [h]
    _   = 6 * C * L + C * L := by ring
    _   = 7 * C * L := by ring

lemma lem341tsC :
    ∃ C > 1, ∀ s : ℂ,
        (s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1) →
          2 < |s.im| →
    4 / (1 - s.re + 1 / (2 * C * Real.log (abs s.im + 2))) ≤ 7 * C * Real.log (abs s.im + 2) := by
  obtain ⟨C, hC, hb⟩ := Z341bounds_const
  refine ⟨C, hC, fun s hs hT => ?_⟩
  set L := Real.log (|s.im| + 2) with hL
  have hLpos : 0 < L := log_abs_two_pos s.im
  have hL1 : 1 < L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [lem_three_gt_e])
  have hCL : 1 < 2 * C * L := by nlinarith
  have hδ : 0 < 1 / (2 * C * L) := pos_delta_from_C_L (by linarith) hLpos
  have hδ1 : 1 / (2 * C * L) < 1 := by rw [div_lt_one (by linarith)]; exact hCL
  have hmem : (s.re + s.im * Complex.I : ℂ) ∈ zeroZ := by
    simpa [Complex.re_add_im] using hs.1
  have h1 := hb _ hδ hδ1 s.im hT s.re hmem
  have h2 := Z341pos s.im _ hδ
  have h4 : 0 ≤ 3 / (1 / (2 * C * L)) - 4 / (1 + 1 / (2 * C * L) - s.re) + C * L :=
    le_trans h2 h1
  have h3 := rhs_eval_of_inv C L (1 / (2 * C * L)) (by simp)
  have e : 1 - s.re + 1 / (2 * C * L) = 1 + 1 / (2 * C * L) - s.re := by ring
  rw [e, ← h3]
  linarith

lemma zeta_zero_re_lt_one (s : ℂ) (hs : s ∈ zeroZ) : s.re < 1 := by
  -- Proof by contradiction
  by_contra h
  -- h : ¬s.re < 1, which means s.re ≥ 1
  push_neg at h
  -- Since s ∈ zeroZ, zeroZ should be the set of zeros, so riemannZeta s = 0
  -- This should follow from the definition of zeroZ as the zero set
  have h_zero : riemannZeta s = 0 := hs
  -- But by riemannZeta_ne_zero_of_one_le_re, if s.re ≥ 1 then riemannZeta s ≠ 0
  have h_nonzero : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re h
  -- This gives us a contradiction
  exact h_nonzero h_zero

lemma div_le_to_le_mul (x y z : ℝ) (hy : 0 < y) (h : x / y ≤ z) : x ≤ z * y := by
  rwa [div_le_iff₀ hy] at h

lemma le_mul_to_le_div (x y z : ℝ) (hy : 0 < y) (h : x ≤ z * y) : x / y ≤ z := by
  rw [div_le_iff₀ hy]
  exact h

lemma reciprocal_div_inequality (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : 4 / a ≤ b) : a ≥ 4 / b := by
  -- From 4/a ≤ b, multiply both sides by a > 0 to get 4 ≤ b * a
  have h1 : 4 ≤ b * a := div_le_to_le_mul 4 a b ha h
  -- Use commutativity to get 4 ≤ a * b
  have h2 : 4 ≤ a * b := by
    rwa [mul_comm] at h1
  -- From 4 ≤ a * b, divide both sides by b > 0 to get 4/b ≤ a
  have h3 : 4 / b ≤ a := le_mul_to_le_div 4 b a hb h2
  -- This is exactly what we want to prove (a ≥ 4/b is the same as 4/b ≤ a)
  exact h3


lemma lem341tsC2 :
    ∃ C > 1, ∀ s : ℂ,
        (s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1) →
          2 < |s.im| →
          1 - s.re + 1 / (2 * C * Real.log (abs s.im + 2)) ≥ 4 / (7 * C * Real.log (abs s.im + 2)) := by
  -- Obtain the constant and bound from lem341tsC
  rcases lem341tsC with ⟨C, hCpos, hT⟩
  refine ⟨C, hCpos, ?_⟩
  intro s hs hTs
  -- Define a and b to apply reciprocal_div_inequality
  set a := 1 - s.re + 1 / (2 * C * Real.log (abs s.im + 2)) with ha
  set b := 7 * C * Real.log (abs s.im + 2) with hb
  have hineq : 4 / a ≤ b := by
    simpa [ha, hb] using hT s hs hTs
  -- Show b &gt; 0
  have h_abs_nonneg : 0 ≤ |s.im| := abs_nonneg _
  have h_two_le : (2 : ℝ) ≤ |s.im| + 2 := by
    have h' : (2 : ℝ) + 0 ≤ 2 + |s.im| := add_le_add_left h_abs_nonneg 2
    simp [add_comm]
  have h_one_lt : (1 : ℝ) < |s.im| + 2 := lt_of_lt_of_le one_lt_two h_two_le
  have hx0 : 0 ≤ |s.im| + 2 := by linarith [h_abs_nonneg]
  have hlogpos : 0 < Real.log (|s.im| + 2) := (Real.log_pos_iff hx0).2 h_one_lt
  have h7pos : 0 < (7 : ℝ) := by exact_mod_cast (by decide : (0 : ℕ) < 7)
  have hbpos : 0 < b := by
    have h7Cpos : 0 < 7 * C := by linarith
    exact mul_pos h7Cpos hlogpos
  -- Show a &gt; 0
  rcases hs with ⟨_, hRepos, hRelt⟩
  have h1 : 0 < 1 - s.re := sub_pos.mpr hRelt
  have h2pos : 0 < (2 : ℝ) := lt_trans zero_lt_one one_lt_two
  have h2Cpos : 0 < (2 : ℝ) * C := by linarith
  have hdenpos : 0 < 2 * C * Real.log (|s.im| + 2) := mul_pos h2Cpos hlogpos
  have hinvpos : 0 < 1 / (2 * C * Real.log (|s.im| + 2)) := one_div_pos.mpr hdenpos
  have hapos : 0 < a := by
    have := add_pos h1 hinvpos
    simpa [ha] using this
  -- Apply reciprocal_div_inequality to flip the inequality
  have hres := reciprocal_div_inequality a b hapos hbpos hineq
  simpa [ha, hb] using hres

lemma simplify_4_7_2 (C L : ℝ) : 4 / (7 * C * L) - 1 / (2 * C * L) = 1 / (14 * C * L) := by
  -- Regroup the products in the denominators
  have h1 : (4 : ℝ) / (7 * (C * L)) = (4 : ℝ) / (7 : ℝ) / (C * L) := by
    simpa using (div_mul_eq_div_div (a := (4 : ℝ)) (b := (7 : ℝ)) (c := C * L))
  have h2 : (1 : ℝ) / (2 * (C * L)) = (1 : ℝ) / (2 : ℝ) / (C * L) := by
    simpa using (div_mul_eq_div_div (a := (1 : ℝ)) (b := (2 : ℝ)) (c := C * L))
  -- Compute the scalar difference (4/7 - 1/2) = 1/14
  have h3' : ((4 : ℝ) / (7 : ℝ)) - (2 : ℝ)⁻¹ = (14 : ℝ)⁻¹ := by
    have h3 : ((4 : ℝ) / (7 : ℝ)) - ((1 : ℝ) / (2 : ℝ)) = (1 : ℝ) / (14 : ℝ) := by
      norm_num
    simpa [one_div] using h3
  calc
    4 / (7 * C * L) - 1 / (2 * C * L)
        = (4 : ℝ) / (7 * (C * L)) - (1 : ℝ) / (2 * (C * L)) := by
          simp [mul_assoc]
    _ = (4 : ℝ) / (7 : ℝ) / (C * L) - (1 : ℝ) / (2 : ℝ) / (C * L) := by
          simp [h1, h2]
    _ = (((4 : ℝ) / (7 : ℝ)) - ((1 : ℝ) / (2 : ℝ))) / (C * L) := by
          simpa using (sub_div (a := ((4 : ℝ) / (7 : ℝ))) (b := ((1 : ℝ) / (2 : ℝ))) (c := C * L)).symm
    _ = (((4 : ℝ) / (7 : ℝ)) - (2 : ℝ)⁻¹) / (C * L) := by
          simp [one_div]
    _ = (14 : ℝ)⁻¹ / (C * L) := by
          simp [h3']
    _ = 1 / (14 * (C * L)) := by
          simpa [mul_comm, mul_left_comm, mul_assoc, one_div] using
            (div_mul_eq_div_div (a := (1 : ℝ)) (b := (14 : ℝ)) (c := C * L)).symm
    _ = 1 / (14 * C * L) := by simp [mul_assoc]

lemma fraction_diff_lower_bound (C L a : ℝ) : 4 / (7 * C * L) ≤ a + 1 / (2 * C * L) → 1 / (14 * C * L) ≤ a := by
  intro h
  have h' : 4 / (7 * C * L) - 1 / (2 * C * L) ≤ a := (sub_le_iff_le_add).mpr h
  have hdiff : 1 / (14 * C * L) = 4 / (7 * C * L) - 1 / (2 * C * L) := by
    symm
    exact simplify_4_7_2 C L
  calc
    1 / (14 * C * L)
        = 4 / (7 * C * L) - 1 / (2 * C * L) := hdiff
    _ ≤ a := h'

lemma lem341tsC3 :
    ∃ C > 1, ∀ s : ℂ,
        (s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1) →
          2 < |s.im| →
    1 - s.re ≥ 1 / (14 * C * Real.log (abs s.im + 2)) := by
  obtain ⟨C, hCpos, hT⟩ := lem341tsC2
  refine ⟨C, hCpos, ?_⟩
  intro s hs hTle
  have h := hT s hs hTle
  -- Convert the inequality to the form required by fraction_diff_lower_bound
  have h' : 4 / (7 * C * Real.log (abs s.im + 2)) ≤
      (1 - s.re) + 1 / (2 * C * Real.log (abs s.im + 2)) := by
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using h
  -- Apply the algebraic rearrangement lemma
  have h'' := fraction_diff_lower_bound C (Real.log (abs s.im + 2)) (1 - s.re) h'
  -- Conclude
  simpa [ge_iff_le, mul_comm, mul_left_comm, mul_assoc] using h''



lemma zerofree :
    ∃ c, c > 0 ∧ c < 1 ∧ ∀ s : ℂ,
        (s ∈ zeroZ ∧ 0 < s.re ∧ s.re < 1) →
          2 < |s.im| → s.re ≤ 1 - c / (Real.log (abs s.im + 2)) := by
  -- Obtain the inequality from lem341tsC3
  rcases lem341tsC3 with ⟨C0, hC0pos, hT⟩
  -- Define the final constant C := 1 / (14 * C0)
  set C : ℝ := 1 / (14 * C0) with hCdef
  -- Show C > 0
  have h14pos : 0 < (14 : ℝ) := by norm_num
  have hC0pos' : 0 < C0 := lt_trans zero_lt_one hC0pos
  have hCpos : 0 < C := by
    have hdenpos : 0 < 14 * C0 := mul_pos h14pos hC0pos'
    exact one_div_pos.mpr hdenpos
  -- Show C < 1: Since C0 > 1, we have 14 * C0 > 14 > 1, so C = 1/(14*C0) < 1
  have hClt1 : C < 1 := by
    have h14C0_pos : 0 < 14 * C0 := mul_pos h14pos hC0pos'
    have h14C0_gt_1 : 1 < 14 * C0 := by
      have h14_gt_1 : (1 : ℝ) < 14 := by norm_num
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ < 14 * 1 := by exact mul_lt_mul_of_pos_right h14_gt_1 zero_lt_one
        _ < 14 * C0 := by exact mul_lt_mul_of_pos_left hC0pos h14pos
    rw [hCdef]
    rw [div_lt_one_iff]
    left
    exact ⟨h14C0_pos, h14C0_gt_1⟩
  -- Provide constants and prove the desired bound
  refine ⟨C, hCpos, hClt1, ?_⟩
  intro s hs hTle
  -- Let L denote the logarithm term
  set L := Real.log (abs s.im + 2) with hLdef
  -- From lem341tsC3 we have: 1 / (14 * C0 * L) ≤ 1 - s.re
  have hb0 := hT s hs hTle
  -- Rewrite the bound to match C / L on the left
  have hb' : C / L ≤ 1 - s.re := by
    simpa [hLdef, hCdef, one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hb0
  -- Rearranging gives the desired inequality
  have : s.re ≤ 1 - C / L := by linarith
  simpa [hLdef] using this


/--
For $t\in\R$ and $\delta >0$, define
$\mathcal{Y}_t(\delta) = \{\rho_1\in\C : \zeta(\rho_1) = 0 \,\text{and} \, |\rho_1-(1-\delta+it)|\le \delta/2\}.$
-/
def Yt (t : ℝ) (δ : ℝ) : Set ℂ :=
  { ρ_1 : ℂ | riemannZeta ρ_1 = 0 ∧ ‖ρ_1 - (1 - δ + t * Complex.I)‖ ≤ 2 * δ }

-- The constant a from the zerofree lemma
noncomputable def zerofree_constant : ℝ := Classical.choose zerofree

lemma zerofree_constant_pos : 0 < zerofree_constant :=
  (Classical.choose_spec zerofree).1

lemma zerofree_constant_lt_one : zerofree_constant < 1 :=
  (Classical.choose_spec zerofree).2.1

noncomputable def deltaz (z : ℂ) : ℝ := (zerofree_constant / 20) / Real.log (|z.im| + 2)

noncomputable def deltaz_t (t : ℝ) : ℝ := deltaz (t * Complex.I)

-- For z∈ℂ we have 0<δ(z)<1/9. For t∈ℝ we have 0<δ_t<1/9.
lemma lem_delta19 :
  (∀ z : ℂ, |z.im| > 2 → (0 < deltaz z ∧ deltaz z < 1/9)) ∧
  (∀ t : ℝ, |t| > 2 → (0 < deltaz_t t ∧ deltaz_t t < 1/9)) := by
  have h : ∀ z : ℂ, |z.im| > 2 → (0 < deltaz z ∧ deltaz z < 1/9) := by
    intro z hz
    have hL := Real.log_lt_log (Real.exp_pos 1)
      (show Real.exp 1 < |z.im| + 2 by linarith [lem_three_gt_e])
    rw [Real.log_exp] at hL
    have hc := zerofree_constant_pos
    have hc1 := zerofree_constant_lt_one
    unfold deltaz
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨h, fun t ht => h (t * Complex.I) (by simpa using ht)⟩

lemma closedBall_compact_complex (c : ℂ) (r : ℝ) :
    IsCompact (Metric.closedBall c r) := by
  -- Complex numbers form a proper space where all closed balls are compact
  exact ProperSpace.isCompact_closedBall c r

lemma riemannZeta_no_zeros_accumulate_at_one :
  ∀ Z : Set ℂ, (∀ z ∈ Z, riemannZeta z = 0) → ¬AccPt 1 (Filter.principal Z) := by
  intro Z hZ
  -- Prove by contradiction
  by_contra h_acc

  -- The key fact from the informal proof: riemannZeta has a simple pole at 1 with residue 1
  -- This means (s - 1) * riemannZeta s → 1 as s → 1 (s ≠ 1)
  have h_residue := riemannZeta_residue_one

  -- From the residue formula, for ε = 1/2, there exists δ > 0 such that
  -- for all s with s ≠ 1 and dist(s, 1) < δ, we have dist((s - 1) * riemannZeta s, 1) < 1/2
  rw [Metric.tendsto_nhdsWithin_nhds] at h_residue
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := h_residue (1/2) (by norm_num : (0 : ℝ) < 1/2)

  -- AccPt 1 (principal Z) means 1 is an accumulation point of Z
  -- By accPt_iff_nhds, for every neighborhood U of 1, there exists y ∈ U ∩ Z with y ≠ 1
  rw [accPt_iff_nhds] at h_acc

  -- Apply this to the ball of radius δ around 1
  obtain ⟨y, ⟨hy_ball, hy_Z⟩, hy_ne⟩ := h_acc (Metric.ball 1 δ) (Metric.ball_mem_nhds 1 hδ_pos)

  -- y is a zero of riemannZeta
  have hy_zero : riemannZeta y = 0 := hZ y hy_Z

  -- y is in the complement of {1}, i.e., y ≠ 1
  have hy_in_compl : y ∈ ({1} : Set ℂ)ᶜ := by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hy_ne

  have hy_dist : dist y 1 < δ := hy_ball

  -- Apply the residue bound
  have h_bound := hδ_bound hy_in_compl hy_dist

  -- We have dist((y - 1) * riemannZeta y, 1) < 1/2
  -- But riemannZeta y = 0, so (y - 1) * riemannZeta y = 0
  -- Thus dist(0, 1) < 1/2
  rw [hy_zero, mul_zero] at h_bound

  -- Now dist(0, 1) in ℂ equals |0 - 1| = |-1| = |1| = 1
  have h_dist_eq : dist (0 : ℂ) (1 : ℂ) = 1 := by
    rw [Complex.dist_eq]
    norm_num

  rw [h_dist_eq] at h_bound
  -- This gives 1 < 1/2, which is a contradiction
  norm_num at h_bound

lemma complex_minus_singleton_connected : IsPreconnected ({s : ℂ | s ≠ 1} : Set ℂ) := by
  -- The set {s : ℂ | s ≠ 1} is the complement of the singleton {1}
  have h_eq : {s : ℂ | s ≠ 1} = ({1} : Set ℂ)ᶜ := by
    ext x
    simp [Set.mem_compl_iff, Set.mem_singleton_iff]

  -- Rewrite using this equality
  rw [h_eq]

  -- ℂ is a 2-dimensional real vector space, so rank ℝ ℂ = 2 > 1
  have h_rank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    -- Now need to show 1 < 2 in Cardinal
    norm_num

  -- Apply the theorem that complement of singleton is connected in dimension > 1
  have h_connected := isConnected_compl_singleton_of_one_lt_rank h_rank (1 : ℂ)

  -- IsConnected implies IsPreconnected
  exact h_connected.isPreconnected

lemma eventually_eq_zero_implies_frequently_eq_zero_punctured (f : ℂ → ℂ) (z₀ : ℂ) :
  (∀ᶠ z in nhds z₀, f z = 0) → (∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0) := by
  intro h_eventually
  -- Following the informal proof:
  -- If f is eventually zero in a neighborhood of z₀, there exists an open set U
  -- containing z₀ where f is zero. Since U is open and contains z₀, it must contain
  -- infinitely many points different from z₀. All these points satisfy f(z) = 0
  -- and are in the punctured neighborhood, so f is frequently zero there.

  -- The punctured neighborhood is NeBot (non-trivial) for complex numbers
  -- Using the standard notation 𝓝[≠] for punctured neighborhoods
  have h_nebot : Filter.NeBot (nhdsWithin z₀ {z₀}ᶜ) := by
    -- Complex numbers form a normed field, so punctured neighborhoods are NeBot
    exact NormedField.nhdsNE_neBot z₀

  -- Since nhdsWithin z₀ {z₀}ᶜ ≤ nhds z₀, if f is eventually zero in nhds z₀,
  -- it's also eventually zero in nhdsWithin z₀ {z₀}ᶜ
  have h_eventually_punctured : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 := by
    -- Use the fact that nhdsWithin is smaller than nhds
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds h_eventually

  -- In a NeBot filter, if something is eventually true, it's frequently true
  exact h_eventually_punctured.frequently

lemma riemannZeta_zeros_finite_of_compact (K : Set ℂ) (hK : IsCompact K) :
    {z ∈ K | riemannZeta z = 0}.Finite := by
  by_contra h
  obtain ⟨z₀, -, hacc⟩ := lem_bolzano_weierstrass hK h (fun z hz => hz.1)
  by_cases h1 : z₀ = 1
  · subst h1
    exact riemannZeta_no_zeros_accumulate_at_one _ (fun z hz => hz.2) hacc
  obtain h0 | hne := (zetaanalOnnot1 z₀ h1).eventually_eq_zero_or_eventually_ne_zero
  · have := zetaanalOnnot1.eqOn_zero_of_preconnected_of_frequently_eq_zero
      complex_minus_singleton_connected h1
      (eventually_eq_zero_implies_frequently_eq_zero_punctured _ _ h0)
      (show (0:ℂ) ∈ {s | s ≠ 1} by simp)
    rw [riemannZeta_zero] at this
    norm_num at this
  · unfold AccPt at hacc
    exact hacc.ne (Filter.eventually_false_iff_eq_bot.mp
      (Filter.eventually_inf_principal.mpr (hne.mono fun z hz hzZ => hz hzZ.2)))

-- For z∈ℂ, if Re(z) > 1 - 9δ(z) then ζ(z)≠0
lemma lem_ZFRdelta :
  ∀ z : ℂ, 2 < |z.im| → z.re > 1 - 9 * deltaz z → riemannZeta z ≠ 0 := by
  intro z him hre
  by_cases h1 : 1 ≤ z.re
  · simpa using riemannZeta_ne_zero_of_one_le_re h1
  obtain ⟨hδ_pos, hδ_lt⟩ := (lem_delta19).1 z him
  intro hzero
  have hbound : z.re ≤ 1 - zerofree_constant / Real.log (|z.im| + 2) :=
    (Classical.choose_spec zerofree).2.2 z
      ⟨by simpa [zeroZ] using hzero, by linarith, lt_of_not_ge h1⟩ him
  have hLpos : 0 < Real.log (|z.im| + 2) := Real.log_pos (by linarith [abs_nonneg z.im])
  have h9d_eq : 9 * deltaz z
      = ((9 : ℝ) / 20) * (zerofree_constant / Real.log (|z.im| + 2)) := by
    simp [deltaz, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have := div_pos zerofree_constant_pos hLpos
  linarith

-- lem_ZFRinD: For t∈ℝ with |t|>3, c=3/2+it and z=σ+it with 1-δ_t ≤ σ ≤ 3/2, we have z∈ D̄_{2/3}(c)

lemma complex_re_add_I_mul_real (a t : ℝ) : (((a : ℂ) + Complex.I * t).re) = a := by
  -- re((a:ℂ) + I * t) = a + re(I * t) and re(I * t) = -im(t) = 0
  have h1 : ((Complex.I * (t : ℂ)).re) = -((t : ℂ).im) := by
    simp
  have ht_im : ((t : ℂ).im) = 0 := by simp
  simp [Complex.add_re, Complex.ofReal_re, h1, ht_im]

lemma complex_im_add_I_mul_real (a t : ℝ) : (((a : ℂ) + Complex.I * t).im) = t := by
  -- im((a:ℂ) + I * t) = im(I * t) and im(I * t) = re(t) = t
  have h1 : ((Complex.I * (t : ℂ)).im) = ((t : ℂ).re) := by
    simp
  have ht_re : ((t : ℂ).re) = t := by simp
  simp [Complex.add_im, Complex.ofReal_im, h1, ht_re]

lemma complex_sub_ofReal_I_real_eq_ofReal (z : ℂ) (a t : ℝ) (him : z.im = t) :
  z - ((a : ℂ) + Complex.I * t) = ((z.re - a) : ℂ) := by
  apply Complex.ext
  · simp [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
  · simp [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_mul_im, him]

lemma lem_ZFRinD (t : ℝ) (ht : |t| > 2) (z : ℂ) :
    let c := (3/2 : ℂ) + I * t
    1 - deltaz_t t ≤ Complex.re z ∧ Complex.re z ≤ 3/2 ∧ Complex.im z = t →
    z ∈ Metric.closedBall c (2/3) := by
  intro c h
  rcases h with ⟨h_low, hrest⟩
  rcases hrest with ⟨h_high, him⟩
  have hsub : z - c = ((z.re - (3/2)) : ℂ) := by
    simpa [c] using complex_sub_ofReal_I_real_eq_ofReal z (3/2) t him
  have h1 : dist z c = ‖((z.re - (3/2)) : ℂ)‖ := by
    simp [dist_eq_norm, hsub]
  have h2 : ‖((z.re - (3/2)) : ℂ)‖ = ‖z.re - (3/2)‖ := by
    simpa using (Complex.norm_real (z.re - (3/2)))
  have hdist_abs : dist z c = |z.re - (3/2)| := by
    have h4 : dist z c = ‖z.re - (3/2)‖ := h1.trans h2
    simpa [Real.norm_eq_abs] using h4
  have hnonpos : z.re - (3/2) ≤ 0 := sub_nonpos_of_le h_high
  have habs : |z.re - (3/2)| = 3/2 - z.re := by
    have := abs_of_nonpos hnonpos
    simpa [neg_sub] using this
  have hdist_eq : dist z c = 3/2 - z.re := hdist_abs.trans habs
  have h_le : dist z c ≤ 1/2 + deltaz_t t := by
    calc
      dist z c = 3/2 - z.re := hdist_eq
      _ ≤ 3/2 - (1 - deltaz_t t) := by linarith
      _ = 1/2 + deltaz_t t := by ring
  have hδlt : deltaz_t t < 1/9 := (lem_delta19.2 t ht).2
  have h12δ_lt : (1/2 : ℝ) + deltaz_t t < (1/2 : ℝ) + 1/9 := by
    have := add_lt_add_right hδlt (1/2 : ℝ)
    simpa [add_comm, add_left_comm, add_assoc] using this
  have h123_lt : (1/2 : ℝ) + 1/9 < (2/3 : ℝ) := by norm_num
  have h_lt : (1/2 : ℝ) + deltaz_t t < (2/3 : ℝ) := lt_trans h12δ_lt h123_lt
  have hdist_le : dist z c ≤ 2/3 := le_trans h_le (le_of_lt h_lt)
  exact (Metric.mem_closedBall).2 hdist_le

-- lem_ZFRnotK: For t∈ℝ with |t|>3, c=3/2+it and z=σ+it with 1-δ_t ≤ σ ≤ 3/2, we have z∉ K_ζ(5/6;c)
lemma lem_ZFRnotK (t : ℝ) (ht : |t| > 2) (z : ℂ) :
    let c := (3/2 : ℂ) + I * t
    1 - deltaz_t t ≤ Complex.re z ∧ Complex.re z ≤ 3/2 ∧ Complex.im z = t →
    z ∉ zerosetKfRc (5/6) c riemannZeta := by
  intro c ⟨h_ge, h_le, h_im⟩ h_mem
  have h_delta_eq : deltaz z = deltaz_t t := by
    rw [deltaz_t, deltaz]
    congr 1
    congr 1
    rw [h_im]
    simp only [Complex.mul_I_im, Complex.ofReal_re]
  have h_im_gt : |z.im| > 2 := by rw [h_im]; exact ht
  have h_pos := (lem_delta19.1 z h_im_gt).1
  exact lem_ZFRdelta z h_im_gt (by linarith) h_mem.2

-- lem_Zeta_Expansion_ZFR: Zeta expansion in the zero-free region
lemma lem_Zeta_Expansion_ZFR :
    ∃ C_1 : ℝ, C_1 > 1 ∧
    ∀ t : ℝ, |t| > 3 →
      let c := (3/2 : ℂ) + I * t;
      ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
      ∀ z : ℂ, 1 - deltaz_t t ≤ Complex.re z ∧ Complex.re z ≤ 3/2 ∧ Complex.im z = t →
        ‖(deriv riemannZeta z / riemannZeta z) -
          (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ))‖
        ≤ C_1 * Real.log |t| := by
  obtain ⟨C, hC_gt_one, hC_expansion⟩ :=
    Zeta1_Zeta_Expansion (2/3) (3/4)
    (by norm_num : (0 : ℝ) < 2/3)
    (by norm_num : (2/3 : ℝ) < 3/4)
    (by norm_num : (3/4 : ℝ) < 5/6)
  let C_1 := C * (1 / ((3/4 : ℝ) - 2/3)^3 + 1)
  have hC_1_gt_1 : C_1 > 1 := by
    have h_coeff : (1 : ℝ) / ((3/4 : ℝ) - 2/3)^3 + 1 > 1 := by
      have h_pos : ((3/4 : ℝ) - 2/3)^3 > 0 := by norm_num
      have h_div_pos : (1 : ℝ) / ((3/4 : ℝ) - 2/3)^3 > 0 := div_pos one_pos h_pos
      linarith
    have h_ge_1 : (1 : ℝ) ≤ C := le_of_lt hC_gt_one
    exact one_lt_mul_of_le_of_lt h_ge_1 h_coeff
  refine ⟨C_1, hC_1_gt_1, ?_⟩
  intro t ht c hfin z hz
  have ht2 : |t| > 2 := by linarith
  have hz_in_ball : z ∈ Metric.closedBall c (2/3) := by
    simpa [c] using (lem_ZFRinD t ht2 z hz)
  have hz_not_in_K : z ∉ zerosetKfRc (5/6) c riemannZeta := by
    simpa [c] using (lem_ZFRnotK t ht2 z hz)
  have hz_in_diff : z ∈ Metric.closedBall c (2/3) \ zerosetKfRc (5/6) c riemannZeta :=
    ⟨hz_in_ball, hz_not_in_K⟩
  have h_expansion := hC_expansion t ht hfin z hz_in_diff
  rw [show logDerivZeta z = deriv riemannZeta z / riemannZeta z from rfl] at h_expansion
  exact h_expansion

-- lem_abszrhoReRe: For z,ρ∈ℂ we have |z-ρ| ≥ Re(z) - Re(ρ)
lemma lem_abszrhoReRe (z ρ : ℂ) : ‖z - ρ‖ ≥ z.re - ρ.re := by
  have h1 : (z - ρ).re ≤ ‖z - ρ‖ := Complex.re_le_norm (z - ρ)
  have h2 : (z - ρ).re = z.re - ρ.re := Complex.sub_re z ρ
  rw [← h2]
  exact h1

-- lem_Rerhotodeltarho: For ρ∈ K_ζ(5/6;c) we have Re(ρ) ≤ 1 - 9δ(ρ)
lemma lem_Rerhotodeltarho {ρ : ℂ} :
  ∀ t : ℝ, |t| > 3 → ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) (3/2+ t* Complex.I) riemannZeta) → ρ.re ≤ 1 - 9 * deltaz ρ := by
  intro t ht h_mem
  have h_dist : dist ρ (3/2 + t * Complex.I) ≤ 5/6 := Metric.mem_closedBall.mp h_mem.1
  have h1 : |ρ.im - t| ≤ 5/6 := by
    have h := Complex.abs_im_le_norm (ρ - (3/2 + t * Complex.I))
    have h_im_eq : (ρ - (3/2 + t * Complex.I)).im = ρ.im - t := by
      simp [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im]
    rw [h_im_eq, ← Complex.dist_eq] at h
    linarith
  have h_im : 2 < |ρ.im| := by
    have := abs_sub_abs_le_abs_sub t ρ.im
    rw [abs_sub_comm] at this
    linarith
  exact le_of_not_gt fun h => lem_ZFRdelta ρ h_im h h_mem.2

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have |Im(z)| ≤ |t|+2δ_t
lemma lem_DImt2d :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (3/2 + t * Complex.I) (5/6),
    |z.im| ≤ |t| + 5/6 := by
  intro t ht z hz
  -- z is in the closed ball, so ‖z - (3/2 + t * Complex.I)‖ ≤ 5/6
  rw [Metric.mem_closedBall] at hz
  -- The center has imaginary part t
  have center_im : (3/2 + t * Complex.I).im = t := by simp [Complex.add_im, Complex.one_im, Complex.mul_im]
  -- So (z - center).im = z.im - t
  have diff_im : (z - (3/2 + t * Complex.I)).im = z.im - t := by
    rw [Complex.sub_im, center_im]
  -- We know |z.im - t| ≤ ‖z - center‖
  have h1 : |z.im - t| ≤ ‖z - (3/2 + t * Complex.I)‖ := by
    rw [← diff_im]
    exact Complex.abs_im_le_norm _
  -- Combining with the ball constraint
  have h2 : |z.im - t| ≤ 5/6 := le_trans h1 hz
  -- Use triangle inequality: since z.im = (z.im - t) + t, we have |z.im| ≤ |z.im - t| + |t|
  have h3 : |z.im| ≤ |z.im - t| + |t| := by
    conv_lhs => rw [show z.im = (z.im - t) + t by ring]
    exact abs_add (z.im - t) t
  linarith

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have |Im(z)|+2 ≤ (|t|+2)²
lemma lem_DIMt2 :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (3/2 + t * Complex.I) (5/6),
    |z.im| + 2 ≤ (|t| + 2)^3 := by
  intro t ht z hz
  -- From the previous lemma, |z.im| ≤ |t| + 5/6
  have h1' := lem_DImt2d t ht z hz
  -- Add 2 to both sides and simplify
  have h1a : |z.im| + 2 ≤ |t| + 17/6 := by
    simpa [show |t| + 5/6 + 2 = |t| + 17/6 by ring] using add_le_add_right h1' 2
  -- Bound |t| + 17/6 by |t| + 3
  have h17le3 : |t| + 17/6 ≤ |t| + 3 := by
    have : (17 : ℝ) / 6 ≤ 3 := by norm_num
    exact add_le_add_left this _
  -- Show |t| + 3 ≤ (|t| + 2)^3 by expanding and using nonnegativity
  have h_nonneg_poly : 0 ≤ |t|^3 + 6 * |t|^2 + 11 * |t| + 5 := by
    have h0 : 0 ≤ |t|^3 := by exact pow_nonneg (abs_nonneg _) 3
    have h1 : 0 ≤ 6 * |t|^2 := by
      have : 0 ≤ (6 : ℝ) := by norm_num
      exact mul_nonneg this (sq_nonneg _)
    have h2 : 0 ≤ 11 * |t| := by
      have : 0 ≤ (11 : ℝ) := by norm_num
      exact mul_nonneg this (abs_nonneg _)
    have h3 : 0 ≤ (5 : ℝ) := by norm_num
    exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3
  have h_add : |t| + 3 ≤ (|t| + 3) + (|t|^3 + 6 * |t|^2 + 11 * |t| + 5) := by
    simpa using (le_add_of_nonneg_right (a := |t| + 3) h_nonneg_poly)
  have h_expand : (|t| + 2)^3 = (|t| + 3) + (|t|^3 + 6 * |t|^2 + 11 * |t| + 5) := by
    ring
  have h3 : |t| + 3 ≤ (|t| + 2)^3 := by
    simpa [h_expand] using h_add
  -- Chain the inequalities
  exact le_trans (le_trans h1a h17le3) h3

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have log(|Im(z)|+2) ≤ 2log(|t|+2)
lemma lem_DlogImlog :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (3/2 + t * Complex.I) (5/6),
    Real.log (|z.im| + 2) ≤ 3 * Real.log (|t| + 2) := by
  intro t ht z hz
  -- From lem_DIMt2 we have the key inequality on the arguments of the logs
  have h1 : |z.im| + 2 ≤ (|t| + 2)^3 := lem_DIMt2 t ht z hz
  -- Positivity of the left argument of log
  have h2 : 0 < |z.im| + 2 := by
    have : 0 ≤ |z.im| := abs_nonneg _
    linarith
  -- Monotonicity of log
  have hlog := Real.log_le_log h2 h1
  -- Rewrite the RHS using log_pow
  simpa [Real.log_pow] using hlog

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have 1/log(|t|+2) ≤ 2/log(|Im(z)|+2)
lemma lem_D1logtlog :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (3/2 + t * Complex.I) (5/6),
    (1 : ℝ) / Real.log (|t| + 2) ≤ 3 / Real.log (|z.im| + 2) := by
  intro t ht z hz
  have h1 := lem_DlogImlog t ht z hz
  -- We need log(|t| + 2) > 0 and log(|z.im| + 2) > 0
  have ht_pos : |t| + 2 > 1 := by linarith [abs_nonneg t]
  have hz_pos : |z.im| + 2 > 1 := by linarith [abs_nonneg z.im]
  have log_t_pos : Real.log (|t| + 2) > 0 := Real.log_pos ht_pos
  have log_z_pos : Real.log (|z.im| + 2) > 0 := Real.log_pos hz_pos
  -- From h1: log(|z.im| + 2) ≤ 2 * log(|t| + 2)
  -- We want: 1/log(|t| + 2) ≤ 2/log(|z.im| + 2)
  -- Cross multiply: 1 * log(|z.im| + 2) ≤ 2 * log(|t| + 2)
  rw [div_le_div_iff₀ log_t_pos log_z_pos]
  simp only [one_mul]
  exact h1

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have δ_t ≤ 2δ(z)
lemma lem_Ddt2dz :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (3/2 + t * Complex.I) (5/6),
    deltaz_t t ≤ 3 * deltaz z := by
  intro t ht z hz
  have h := lem_D1logtlog t ht z hz
  have hpos : 0 ≤ zerofree_constant / 20 := by
    have ha : 0 < zerofree_constant := zerofree_constant_pos
    have h9 : 0 < (20 : ℝ) := by norm_num
    exact div_nonneg (le_of_lt ha) (le_of_lt h9)
  have h2 := mul_le_mul_of_nonneg_left h hpos
  calc
    deltaz_t t
        = (zerofree_constant / 20) / Real.log (|t| + 2) := by
            simp [deltaz_t, deltaz, Complex.mul_I_im]
    _ = (zerofree_constant / 20) * (1 / Real.log (|t| + 2)) := by simp [div_eq_mul_inv]
    _ ≤ (zerofree_constant / 20) * (3 / Real.log (|z.im| + 2)) := h2
    _ = 3 * ((zerofree_constant / 20) * (1 / Real.log (|z.im| + 2))) := by
            simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ = 3 * deltaz z := by simp [deltaz, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma lem_deltarhotodeltat (t : ℝ) (ht : |t| > 3) (ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) → deltaz ρ ≥ (1/3) * deltaz_t t := by
  intro c hρK
  rcases hρK with ⟨hball, _hzero⟩
  have hball' : ρ ∈ Metric.closedBall ((3/2 : ℂ) + t * Complex.I) (5/6) := by
    simpa [c, mul_comm] using hball
  have hmain : deltaz_t t ≤ 3 * deltaz ρ := lem_Ddt2dz t ht ρ hball'
  have hthird_nonneg : 0 ≤ (1/3 : ℝ) := by norm_num
  have h_mul : (1/3 : ℝ) * deltaz_t t ≤ (1/3 : ℝ) * (3 * deltaz ρ) :=
    mul_le_mul_of_nonneg_left hmain hthird_nonneg
  have h_simplify : (1/3 : ℝ) * (3 * deltaz ρ) = deltaz ρ := by
    ring
  have : (1/3 : ℝ) * deltaz_t t ≤ deltaz ρ := by
    simpa [h_simplify] using h_mul
  simpa [mul_comm] using this

-- lem_Rerhotodeltat: For ρ∈ K_ζ(5/6;c) we have Re(ρ) ≤ 1 - 3δ_t
lemma lem_Rerhotodeltat (t : ℝ) (ht : |t| > 3) (ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) → ρ.re ≤ 1 - 3 * deltaz_t t := by
  intros c h_rho_in
  -- Apply lem_Rerhotodeltarho to get Re(ρ) ≤ 1 - 9 * δ(ρ)
  have h1 : ρ.re ≤ 1 - 9 * deltaz ρ :=
    lem_Rerhotodeltarho (ρ := ρ) t ht (by simpa [c, mul_comm] using h_rho_in)
  -- Apply lem_deltarhotodeltat to get δ(ρ) ≥ (1/3) * δ_t
  have h2 : deltaz ρ ≥ (1/3) * deltaz_t t := lem_deltarhotodeltat t ht ρ h_rho_in
  -- From h2, we get 9 * δ(ρ) ≥ 9 * (1/3) * δ_t = 3 * δ_t
  have h3 : 9 * deltaz ρ ≥ 3 * deltaz_t t := by
    calc
      9 * deltaz ρ
          ≥ 9 * ((1/3) * deltaz_t t) := by
                exact mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 9)
      _ = 9 * (1/3) * deltaz_t t := by ring
      _ = 3 * deltaz_t t := by norm_num
  -- Therefore 1 - 9 * δ(ρ) ≤ 1 - 3 * δ_t
  have h4 : 1 - 9 * deltaz ρ ≤ 1 - 3 * deltaz_t t := by
    linarith [h3]
  -- By transitivity: Re(ρ) ≤ 1 - 9 * δ(ρ) ≤ 1 - 3 * δ_t
  exact le_trans h1 h4

-- lem_RezRerho: Re(z) - Re(ρ) ≥ 2δ_t
lemma lem_RezRerho (t : ℝ) (ht : |t| > 3) (z ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) →
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    z.re - ρ.re ≥ 2 * deltaz_t t := by
  intro c  -- introduce the let binding
  intro h_rho_mem  -- introduce the membership hypothesis
  intro h_z  -- introduce the z conditions
  -- Use lem_Rerhotodeltat to get upper bound on ρ.re
  have h_rho_bound := lem_Rerhotodeltat t ht ρ h_rho_mem
  -- Extract lower bound on z.re from hypothesis
  have h_z_lower := h_z.1
  -- Calculate: z.re - ρ.re ≥ (1 - deltaz_t t) - (1 - 3 * deltaz_t t) = 2 * deltaz_t t
  linarith [h_z_lower, h_rho_bound]

-- lem_abszrhodelta: |z-ρ| ≥ 2δ_t
lemma lem_abszrhodelta (t : ℝ) (ht : |t| > 3) (z ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) →
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    ‖z - ρ‖ ≥ 2 * deltaz_t t := by
  intro c h_rho_in_K h_z_conditions
  -- Use lem_RezRerho to get z.re - ρ.re ≥ 2 * deltaz_t t
  have h1 : z.re - ρ.re ≥ 2 * deltaz_t t := (lem_RezRerho t ht z ρ) h_rho_in_K h_z_conditions
  -- Use lem_abszrhoReRe to get ‖z - ρ‖ ≥ z.re - ρ.re
  have h2 : ‖z - ρ‖ ≥ z.re - ρ.re := lem_abszrhoReRe z ρ
  -- Combine by transitivity: 2 * deltaz_t t ≤ z.re - ρ.re ≤ ‖z - ρ‖
  exact le_trans h1 h2

-- lem_abszrhodeltanot0: |z-ρ| > 0
lemma lem_abszrhodeltanot0 (t : ℝ) (ht : |t| > 3) (z ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) →
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    ‖z - ρ‖ > 0 := by
  intro c hmem hbounds
  -- Apply lem_abszrhodelta to get ‖z - ρ‖ ≥ 2 * deltaz_t t
  have h1 := lem_abszrhodelta t ht z ρ hmem hbounds
  -- Apply lem_delta19 to get 0 < deltaz_t t
  have h2 := lem_delta19.2 t (by linarith [ht] : |t| > 2)
  have h3 : 0 < deltaz_t t := h2.1
  -- Since 0 < deltaz_t t, we have 0 < 2 * deltaz_t t
  have h4 : 0 < 2 * deltaz_t t := by
    linarith [h3]
  -- Combine: ‖z - ρ‖ ≥ 2 * deltaz_t t > 0, therefore ‖z - ρ‖ > 0
  linarith [h1, h4]

-- lem_1abszrho: 1/|z-ρ| ≤ 1/(2δ_t)
lemma lem_1abszrho (t : ℝ) (ht : |t| > 3) (z ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) →
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    1 / ‖z - ρ‖ ≤ 1 / (2 * deltaz_t t) := by
  intro c hρ hz
  -- Apply one_div_le_one_div_of_le with the needed conditions
  apply one_div_le_one_div_of_le
  -- First need to prove 0 < 2 * deltaz_t t
  · have h_delta_pos : 0 < deltaz_t t := by
      have h_delta19 := lem_delta19
      exact (h_delta19.2 t (by linarith [ht] : |t| > 2)).1
    linarith [h_delta_pos]
  -- Second need to prove 2 * deltaz_t t ≤ ‖z - ρ‖
  · exact lem_abszrhodelta t ht z ρ hρ hz

lemma lem_m_rho_zeta_nat (t : ℝ) (ht : |t| > 3) (ρ : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) → ∃ n : ℕ, (analyticOrderAt riemannZeta ρ) = n := by
  intro c hρK
  classical
  -- From |t| > 3 we get |t| > 1
  have ht1 : |t| > 1 := lt_trans (by norm_num) ht
  -- Since 5/6 ≤ 1, we have ρ ∈ closedBall c 1
  have hρ_in_ball1 : ρ ∈ Metric.closedBall c 1 := by
    have hρ_le : dist ρ c ≤ (5 / 6 : ℝ) := by simpa [Metric.mem_closedBall] using hρK.1
    have : dist ρ c ≤ (1 : ℝ) := le_trans hρ_le (by norm_num)
    simpa [Metric.mem_closedBall] using this
  -- Hence ρ ≠ 1
  have hρ_ne_one : ρ ≠ (1 : ℂ) := (D1cinTt_pre t ht1) ρ hρ_in_ball1
  -- ζ is analytic at ρ (since ρ ≠ 1)
  have hζ_analytic_at_ρ : AnalyticAt ℂ riemannZeta ρ := zetaanalOnnot1 ρ hρ_ne_one
  -- ζ is not eventually zero near ρ; otherwise identity theorem gives a contradiction with ζ(c) ≠ 0
  have h_not_eventually_zero : ¬ (∀ᶠ z in nhds ρ, riemannZeta z = 0) := by
    by_contra h_ev
    -- Frequently zero on punctured neighborhood
    have h_freq := eventually_eq_zero_implies_frequently_eq_zero_punctured riemannZeta ρ h_ev
    -- Apply the identity theorem on the preconnected set {s : ℂ | s ≠ 1}
    have h_zero_on_S :=
      zetaanalOnnot1.eqOn_zero_of_preconnected_of_frequently_eq_zero
        complex_minus_singleton_connected hρ_ne_one h_freq
    -- But ζ(c) ≠ 0; also c ∈ {s ≠ 1}
    have hc_in_ball1 : c ∈ Metric.closedBall c 1 := by
      have : dist c c ≤ (1 : ℝ) := by simp [dist_self]
      simp [Metric.mem_closedBall]
    have hc_ne_one : c ≠ (1 : ℂ) := (D1cinTt_pre t ht1) c hc_in_ball1
    have hc_in_S : c ∈ {s : ℂ | s ≠ 1} := by simpa [Set.mem_setOf_eq] using hc_ne_one
    have hζc_zero : riemannZeta c = 0 := h_zero_on_S hc_in_S
    exact (zetacnot0 t) hζc_zero
  -- Therefore the order is finite (not top)
  have hfinite : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hiff : analyticOrderAt riemannZeta ρ = ⊤ ↔ ∀ᶠ z in nhds ρ, riemannZeta z = 0 :=
      analyticOrderAt_eq_top (f := riemannZeta) (z₀ := ρ)
    have : ∀ᶠ z in nhds ρ, riemannZeta z = 0 := hiff.mp htop
    exact h_not_eventually_zero this
  -- Conclude existence of a natural number n with the desired equality
  refine ⟨(analyticOrderAt riemannZeta ρ).toNat, ?_⟩
  simpa using (ENat.coe_toNat hfinite).symm

lemma lem_finiteKzeta (t : ℝ) (ht : |t| > 3) :
    let c := (3/2 : ℂ) + I * t
    (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite := by
  intro c
  have hK : IsCompact (Metric.closedBall c (5 / (6 : ℝ))) :=
    closedBall_compact_complex c (5 / (6 : ℝ))
  simpa [zerosetKfRc] using
    (riemannZeta_zeros_finite_of_compact (Metric.closedBall c (5 / (6 : ℝ))) hK)

lemma lem_triangle_ZFR (t : ℝ) (ht : |t| > 3) (z : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    ‖(∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ))‖ ≤
    (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) := by
  -- Introduce variables correctly: c (center), hfin (finiteness proof), hz_cond (conditions on z)
  intros c hfin hz_cond

  -- Apply triangle inequality: ||∑ f_i|| ≤ ∑ ||f_i||
  apply le_trans (norm_sum_le _ _)

  -- Show each term satisfies the bound: ||m_ρ / (z-ρ)|| ≤ m_ρ / ||z-ρ||
  apply Finset.sum_le_sum
  intro ρ hρ

  -- Apply norm_div
  rw [norm_div]

  -- The norm of a natural number cast to ℂ equals the real cast
  rw [Complex.norm_natCast]

-- lem_Zeta_Triangle_ZFR: Triangle inequality bound for zeta'/zeta
lemma lem_Zeta_Triangle_ZFR :
    ∃ C_1 : ℝ, C_1 > 1 ∧
    ∀ t : ℝ, |t| > 3 →
      let c := (3/2 : ℂ) + I * t
      ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
      ∀ z : ℂ, 1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
        ‖deriv riemannZeta z / riemannZeta z‖ ≤
        ‖(∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ))‖ +
        C_1 * Real.log |t| := by
  obtain ⟨C1, hC1, hbound⟩ := lem_Zeta_Expansion_ZFR
  refine ⟨C1, hC1, ?_⟩
  intro t ht c hfin z hz
  -- Let S denote the finite sum over zeros
  let S := (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℂ) / (z - ρ))
  have hbound1 := hbound t ht hfin z hz
  have htri : ‖deriv riemannZeta z / riemannZeta z‖ ≤ ‖(deriv riemannZeta z / riemannZeta z) - S‖ + ‖S‖ := by
    have hn := norm_add_le ((deriv riemannZeta z / riemannZeta z) - S) S
    have hrewrite : (deriv riemannZeta z / riemannZeta z) - S + S = (deriv riemannZeta z / riemannZeta z) := by
      simp [sub_eq_add_neg]
    simpa [S, hrewrite] using hn
  have hsum := add_le_add_right hbound1 ‖S‖
  have : ‖deriv riemannZeta z / riemannZeta z‖ ≤ C1 * Real.log |t| + ‖S‖ := le_trans htri hsum
  simpa [S, add_comm] using this

-- lem_sumK1abs: Sum bound
lemma lem_sumK1abs (t : ℝ) (ht : |t| > 3) (z : ℂ) :
    let c := (3/2 : ℂ) + I * t
    ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
    (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) ≤
    (1 / (2 * deltaz_t t)) * (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) := by
  intro c hfin hzcond
  -- Pointwise bound using lem_1abszrho
  have hptwise : ∀ ρ ∈ hfin.toFinset,
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖ ≤
      (1 / (2 * deltaz_t t)) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
    intro ρ hρmem
    have hρ_in : ρ ∈ (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta) :=
      (Set.Finite.mem_toFinset (hs := hfin)).1 hρmem
    have hbase : 1 / ‖z - ρ‖ ≤ 1 / (2 * deltaz_t t) :=
      lem_1abszrho t ht z ρ hρ_in hzcond
    have hnonneg : 0 ≤ ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      exact_mod_cast (Nat.zero_le ((analyticOrderAt riemannZeta ρ).toNat))
    have := mul_le_mul_of_nonneg_left hbase hnonneg
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hsum := Finset.sum_le_sum hptwise
  -- Rewrite the right-hand side sum as a constant times the sum
  have hrw :=
    (Finset.mul_sum (s := hfin.toFinset)
      (f := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ))
      (a := (1 / (2 * deltaz_t t))))
  have hsum2 := hsum
  -- Use the rewriting equality in the desired direction
  rw [← hrw] at hsum2
  -- Finish
  simpa [div_eq_mul_inv] using hsum2

lemma helper_analyticOnNhd_shift_div (f : ℂ → ℂ) (c : ℂ)
    (h : ∀ z ∈ Metric.closedBall c 1, AnalyticAt ℂ f z)
    (hc : f c ≠ 0) :
    AnalyticOnNhd ℂ (fun z => f (z + c) / f c) (Metric.closedBall (0 : ℂ) 1) := by
  -- Unfold the definition of AnalyticOnNhd on a set: pointwise AnalyticAt on the set
  intro z hz
  -- From hz : z ∈ closedBall 0 1, we get ‖z‖ ≤ 1
  have hz_norm : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  -- Hence z + c belongs to the translated ball: dist (z + c) c ≤ 1
  have hz_addc_mem : z + c ∈ Metric.closedBall c 1 := by
    -- Show dist (z + c) c ≤ 1 from ‖z‖ ≤ 1
    have : dist (z + c) c ≤ 1 := by
      simpa [dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hz_norm
    simpa [Metric.mem_closedBall] using this
  -- f is analytic at z + c by the hypothesis h
  have h_f_at : AnalyticAt ℂ f (z + c) := h (z + c) hz_addc_mem
  -- The translation z ↦ z + c is analytic at z
  have h_addc : AnalyticAt ℂ (fun w => w + c) z := by
    simpa using (analyticAt_id.add analyticAt_const)
  -- Therefore, the composition z ↦ f (z + c) is analytic at z
  have h_comp : AnalyticAt ℂ (fun w => f (w + c)) z :=
    (AnalyticAt.comp' h_f_at h_addc)
  -- Multiplication by the constant (1 / f c) is analytic; hence division by f c is analytic
  have h_mul_const : AnalyticAt ℂ (fun w => (1 / f c) * f (w + c)) z :=
    (analyticAt_const.mul h_comp)
  -- Rewrite to the desired form
  simpa [div_eq_mul_inv, mul_comm] using h_mul_const

lemma helper_finite_zeros_shift (r : ℝ) (hr : r > 0) (c : ℂ) (f : ℂ → ℂ)
    (hc : f c ≠ 0)
    (h_analytic : AnalyticOnNhd ℂ f (Metric.closedBall c 1))
    (hfin : (zerosetKfRc r c f).Finite) :
    (zerosetKfRc r (0 : ℂ) (fun z => f (z + c) / f c)).Finite :=
by
  classical
  let g : ℂ → ℂ := fun z => f (z + c) / f c
  have hEq :
      zerosetKfRc r (0 : ℂ) g = (fun ρ : ℂ => ρ - c) '' zerosetKfRc r c f := by
    apply Set.Subset.antisymm
    · intro x hx
      -- x ∈ closedBall 0 r and g x = 0
      have hx_ball : dist x (0 : ℂ) ≤ r := by
        simpa [Metric.mem_closedBall] using hx.1
      -- hence x + c ∈ closedBall c r
      have hx_ball' : dist (x + c) c ≤ r := by
        simpa [Complex.dist_eq, add_sub_cancel] using hx_ball
      -- and f (x + c) = 0 from g x = 0 and hc
      have hx_zero : f (x + c) = 0 := by
        rcases (div_eq_zero_iff).mp (by simpa [g] using hx.2) with hnum | hden
        · exact hnum
        · exact (hc hden).elim
      refine ⟨x + c, ?_, ?_⟩
      · exact ⟨by simpa [Metric.mem_closedBall] using hx_ball', hx_zero⟩
      · simp
    · intro x hx
      rcases hx with ⟨ρ, hρ, rfl⟩
      -- ρ ∈ closedBall c r and f ρ = 0
      have hρ_ball : dist ρ c ≤ r := by
        simpa [Metric.mem_closedBall] using hρ.1
      refine ⟨?_, ?_⟩
      · -- membership in closedBall 0 r
        simpa [Metric.mem_closedBall, Complex.dist_eq] using hρ_ball
      · -- g (ρ - c) = 0
        have : f ρ = 0 := hρ.2
        simp [g, sub_add_cancel, this]
  -- The target set equals an image of a finite set, hence finite
  have himage : ((fun ρ : ℂ => ρ - c) '' zerosetKfRc r c f).Finite :=
    hfin.image (fun ρ : ℂ => ρ - c)
  simpa [g, hEq] using himage

lemma helper_bound_shifted (B R : ℝ) (hB : 1 < B) (hRpos : 0 < R) (hRlt1 : R < 1)
    (c : ℂ) (f : ℂ → ℂ) (hc : f c ≠ 0)
    (h_bound : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖(fun w => f (w + c) / f c) z‖ ≤ B / ‖f c‖ :=
by
  intro z hz
  -- From z ∈ closedBall 0 R, we get ‖z‖ ≤ R
  have hz_norm : ‖z‖ ≤ R := by
    have hz' : dist z (0 : ℂ) ≤ R := by simpa [Metric.mem_closedBall] using hz
    simpa [Complex.dist_eq] using hz'
  -- Hence z + c ∈ closedBall c R
  have hz_ballc : z + c ∈ Metric.closedBall c R := by
    simpa [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel] using hz_norm
  -- Apply the bound on f over the translated ball
  have hfb : ‖f (z + c)‖ ≤ B := h_bound (z + c) hz_ballc
  -- Since f c ≠ 0, its norm is positive
  have hpos : 0 < ‖f c‖ := (norm_pos_iff).2 hc
  -- Divide the inequality by ‖f c‖
  have hdiv : ‖f (z + c)‖ / ‖f c‖ ≤ B / ‖f c‖ := (div_le_div_iff_of_pos_right hpos).2 hfb
  -- Rewrite the left-hand side using norm_div
  have hnorm_eq : ‖(fun w => f (w + c) / f c) z‖ = ‖f (z + c)‖ / ‖f c‖ := by
    change ‖f (z + c) / f c‖ = ‖f (z + c)‖ / ‖f c‖
    simp
  simpa [hnorm_eq] using hdiv

lemma helper_g_zero_eq_one (f : ℂ → ℂ) (c : ℂ) (hc : f c ≠ 0) :
  (fun z => f (z + c) / f c) 0 = 1 := by
  simp [hc]

lemma helper_zerosetKfR_eq_center0 (r : ℝ) (hr : r > 0) (f : ℂ → ℂ) :
  zerosetKfR r hr f = zerosetKfRc r (0 : ℂ) f := by
  ext ρ; simp [zerosetKfR, zerosetKfRc]

lemma helper_sum_nonneg_nat (ι : Type*) (s : Finset ι) (f : ι → ℕ) :
  0 ≤ ∑ i ∈ s, ((f i : ℝ)) := by
  classical
  have h : ∀ i ∈ s, (0 : ℝ) ≤ (f i : ℝ) := by
    intro i hi
    exact_mod_cast (Nat.zero_le (f i))
  simpa using Finset.sum_nonneg h

lemma helper_one_le_Bdivfc2 (B R : ℝ) (hB : 1 < B) (hRpos : 0 < R) (hRlt1 : R < 1)
  (f : ℂ → ℂ) (c : ℂ) (hc : f c ≠ 0)
  (h_bound : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ B) :
  1 ≤ B / ‖f c‖ :=
by
  have hc_in : c ∈ Metric.closedBall c R := by
    have h0le : (0 : ℝ) ≤ R := le_of_lt hRpos
    simpa [Metric.mem_closedBall, dist_self] using h0le
  have hfc_le : ‖f c‖ ≤ B := h_bound c hc_in
  have hfc_pos : 0 < ‖f c‖ := (norm_pos_iff.mpr hc)
  have hdiv := (div_le_div_iff_of_pos_right (c := ‖f c‖) hfc_pos).mpr hfc_le
  simpa [div_self (ne_of_gt hfc_pos)] using hdiv

lemma helper_sum_over_equal_finite_sets {α : Type*} (S T : Set α)
  (hS : S.Finite) (hT : T.Finite) (hST : S = T) (φ : α → ℝ) :
  (∑ x ∈ hS.toFinset, φ x) = (∑ x ∈ hT.toFinset, φ x) := by
  classical
  have hfin_eq : hS.toFinset = hT.toFinset := by
    ext x
    constructor
    · intro hx
      have hxS : x ∈ S := by
        have hmem : x ∈ hS.toFinset ↔ x ∈ S := by
          simp
        exact hmem.mp hx
      have hxT : x ∈ T := by simpa [hST] using hxS
      have hmemT : x ∈ hT.toFinset ↔ x ∈ T := by
        simp
      exact hmemT.mpr hxT
    · intro hx
      have hxT : x ∈ T := by
        have hmemT : x ∈ hT.toFinset ↔ x ∈ T := by
          simp
        exact hmemT.mp hx
      have hxS : x ∈ S := by simpa [hST] using hxT
      have hmemS : x ∈ hS.toFinset ↔ x ∈ S := by
        simp
      exact hmemS.mpr hxS
  simp [hfin_eq]

lemma helper_apply_jensen_to_g
  (B R R1 : ℝ) (hB : 1 < B)
  (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
  (g : ℂ → ℂ)
  (h_g_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ g z)
  (hg0_ne : g 0 ≠ 0)
  (hg0_one : g 0 = 1)
  (hfin_g : (zerosetKfR R1 (by linarith) g).Finite)
  (hg_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B) :
  (∑ ρ ∈ hfin_g.toFinset, ((analyticOrderAt g ρ).toNat : ℝ)) ≤ Real.log B / Real.log (R / R1) := by
  classical
  -- For each zero σ, obtain local factorization data
  have h_exists : ∀ σ ∈ zerosetKfR R1 (by linarith) g,
      ∃ hσ : ℂ → ℂ, AnalyticAt ℂ hσ σ ∧ hσ σ ≠ 0 ∧
        ∀ᶠ z in nhds σ, g z = (z - σ) ^ (analyticOrderAt g σ).toNat * hσ z := by
    intro σ hσ
    exact lem_analytic_zero_factor R R1 hR1_pos hR1_lt_R hR_lt_1 g h_g_analytic hg0_ne σ hσ
  -- Define a choice of local factors h_σ(σ)
  let h_σ : ℂ → (ℂ → ℂ) :=
    fun σ => dite (σ ∈ zerosetKfR R1 (by linarith) g)
      (fun h => Classical.choose (h_exists σ h))
      (fun _ => fun _ => (1 : ℂ))
  -- Prove the specification for h_σ on zeros
  have h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) g,
      AnalyticAt ℂ (h_σ σ) σ ∧ (h_σ σ) σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, g z = (z - σ) ^ (analyticOrderAt g σ).toNat * (h_σ σ) z := by
    intro σ hσin
    have hx := h_exists σ hσin
    dsimp [h_σ]
    -- Use the chosen witness at σ
    simpa [hσin] using (Classical.choose_spec hx)
  -- Apply the Jensen-type bound lemma
  have hbound :=
    lem_sum_m_rho_bound B R R1 hB hR1_pos hR1_lt_R hR_lt_1
      g h_g_analytic hg0_ne hg0_one hfin_g (h_σ := h_σ) hg_le_B h_σ_spec
  -- Rewrite to the desired division form
  simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbound

lemma helper_sum_f_equals_sum_g
  (r : ℝ) (hr : r > 0) (c : ℂ) (f : ℂ → ℂ) (hc : f c ≠ 0)
  (h_analytic : AnalyticOnNhd ℂ f (Metric.closedBall c 1))
  (hfin : (zerosetKfRc r c f).Finite) :
  (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt f ρ).toNat : ℝ))
  =
  (∑ ρ' ∈ ((hfin.image (fun ρ => ρ - c)).toFinset),
      ((analyticOrderAt (fun z => f (z + c) / f c) ρ').toNat : ℝ)) := by
  classical
  rw [Set.Finite.toFinset_image (fun ρ => ρ - c) hfin,
    Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hm := (Set.Finite.mem_toFinset hfin).1 hρ
  have := fc_m_order r hr c f hc h_analytic (ρ' := ρ - c)
    ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hm.1, by simp [hm.2, hc]⟩
  simp [this]

lemma helper_zero_set_shift_eq
  (r : ℝ) (hr : r > 0) (c : ℂ) (f : ℂ → ℂ) (hc : f c ≠ 0)
  (h_analytic : AnalyticOnNhd ℂ f (Metric.closedBall c 1)) :
  zerosetKfRc r (0 : ℂ) (fun z => f (z + c) / f c)
  = (fun ρ => ρ - c) '' (zerosetKfRc r c f) := by
  simpa using fc_zeros r hr c f hc h_analytic

lemma helper_fin_zero_g_is_image
  (r : ℝ) (hr : r > 0) (c : ℂ) (f : ℂ → ℂ) (hc : f c ≠ 0)
  (h_analytic : AnalyticOnNhd ℂ f (Metric.closedBall c 1))
  (hfin : (zerosetKfRc r c f).Finite) :
  (zerosetKfRc r (0 : ℂ) (fun z => f (z + c) / f c)).Finite := by
  apply helper_finite_zeros_shift <;> assumption

lemma helper_AnalyticOnNhd_to_pointwise {S : Set ℂ} {f : ℂ → ℂ}
  (h : AnalyticOnNhd ℂ f S) : ∀ z ∈ S, AnalyticAt ℂ f z := by
  intro z hz
  exact h z hz

lemma jensen_sum_bound_strict
  (B R R1 : ℝ) (hB : 1 < B)
  (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
  (g : ℂ → ℂ)
  (h_g_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ g z)
  (hg0_ne : g 0 ≠ 0)
  (hg0_one : g 0 = 1)
  (hfin_g : (zerosetKfR R1 (by linarith) g).Finite)
  (hg_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B) :
  (∑ ρ ∈ hfin_g.toFinset, ((analyticOrderAt g ρ).toNat : ℝ)) ≤
    Real.log B / Real.log (R / R1) := by
  apply helper_apply_jensen_to_g <;> assumption

lemma no_zero_of_bound_one_and_center_one
  (R : ℝ) (hR_lt_1 : R < 1)
  (g : ℂ → ℂ)
  (h_g_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ g z)
  (hg0_one : g 0 = 1)
  (hg_le_one : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ 1) :
  ∀ z ∈ Metric.closedBall (0 : ℂ) R, g z ≠ 0 := by
  intro z hz
  rcases le_or_lt R 0 with hR | hR
  · have hz' : ‖z‖ ≤ R := by simpa using hz
    have : z = 0 := norm_le_zero_iff.mp (hz'.trans hR)
    simp [this, hg0_one]
  · have hsub : ∀ x ∈ Metric.closedBall (0 : ℂ) R, x ∈ Metric.closedBall (0 : ℂ) 1 :=
      fun x hx => Metric.closedBall_subset_closedBall hR_lt_1.le hx
    have hdcc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) :=
      DiffContOnCl.mk_ball
        (fun x hx => (h_g_analytic x (hsub x (Metric.ball_subset_closedBall hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => (h_g_analytic x (hsub x hx)).continuousAt.continuousWithinAt)
    have hIsMax : IsMaxOn (fun z => ‖g z‖) (Metric.ball (0 : ℂ) R) 0 := by
      intro y hy
      simpa [hg0_one] using hg_le_one y (by simpa using hy : ‖y‖ < R).le
    have hEq := Complex.eqOn_closedBall_of_isMaxOn_norm (z := (0 : ℂ)) (r := R) hdcc hIsMax hz
    simp [hEq, hg0_one]

lemma helper_sum_over_equal_finite_sets_orders
  {S T : Set ℂ} (g : ℂ → ℂ)
  (hS : S.Finite) (hT : T.Finite) (hST : S = T) :
  (∑ x ∈ hS.toFinset, ((analyticOrderAt g x).toNat : ℝ))
  = (∑ x ∈ hT.toFinset, ((analyticOrderAt g x).toNat : ℝ)) := by
  classical
  have hF : hS.toFinset = hT.toFinset := by
    ext x
    simp [Set.Finite.mem_toFinset, hST]
  simp [hF]

lemma helper_mem_closedBall_zero_iff_norm_le (z : ℂ) (R : ℝ) :
  z ∈ Metric.closedBall (0 : ℂ) R ↔ ‖z‖ ≤ R := by
  simp [Metric.mem_closedBall, dist_eq_norm]

lemma helper_bound_on_ball_to_norm_imp
  {R : ℝ} {g : ℂ → ℂ} {M : ℝ}
  (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) :
  ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ M := by
  intro z hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R := by
    have : dist z (0 : ℂ) ≤ R := by
      simpa [dist_eq_norm] using hz
    simpa [Metric.mem_closedBall] using this
  exact hg z hz'

lemma helper_pointwise_to_AnalyticOnNhd {S : Set ℂ} {f : ℂ → ℂ}
  (h : ∀ z ∈ S, AnalyticAt ℂ f z) : AnalyticOnNhd ℂ f S := by
  simpa using h

lemma lem_sum_m_rho_bound_c (B R R1 : ℝ) (hB : 1 < B)
  (hR1_pos : 0 < R1)
  (hR1_lt_R : R1 < R)
  (hR_lt_1 : R < 1)
  (f : ℂ → ℂ)
  (c : ℂ)
  (h_f_analytic : ∀ z ∈ Metric.closedBall c 1, AnalyticAt ℂ f z)
  (h_f_nonzero_at_zero : f c ≠ 0)
  (hf_le_B : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ B)
  (hfin : (zerosetKfRc R1 c f).Finite) :
      ∑ ρ ∈ hfin.toFinset, ((analyticOrderAt f ρ).toNat : ℝ) ≤ Real.log (B / ‖f c‖) / Real.log (R / R1) := by
  classical
  let g : ℂ → ℂ := fun z => f (z + c) / f c
  have h_g_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ g z :=
    helper_AnalyticOnNhd_to_pointwise
      (helper_analyticOnNhd_shift_div f c h_f_analytic h_f_nonzero_at_zero)
  have hg0_one : g 0 = 1 := helper_g_zero_eq_one f c h_f_nonzero_at_zero
  have hAnal_f : AnalyticOnNhd ℂ f (Metric.closedBall c 1) :=
    helper_pointwise_to_AnalyticOnNhd h_f_analytic
  have hST_g_img : zerosetKfR R1 hR1_pos g = (fun ρ => ρ - c) '' (zerosetKfRc R1 c f) := by
    rw [helper_zerosetKfR_eq_center0 R1 hR1_pos g]
    exact helper_zero_set_shift_eq R1 hR1_pos c f h_f_nonzero_at_zero hAnal_f
  have hfin_g : (zerosetKfR R1 hR1_pos g).Finite := by
    rw [hST_g_img]; exact hfin.image _
  have hg_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B / ‖f c‖ :=
    helper_bound_on_ball_to_norm_imp (R := R) (g := g) (M := B / ‖f c‖)
      (helper_bound_shifted B R hB (hR1_pos.trans hR1_lt_R) hR_lt_1 c f
        h_f_nonzero_at_zero (fun z hz => hf_le_B z <| by simpa using hz))
  have hfc_pos : 0 < ‖f c‖ := (norm_pos_iff).2 h_f_nonzero_at_zero
  have hBdiv_ge_one : 1 ≤ B / ‖f c‖ := (one_le_div hfc_pos).2
    (hf_le_B c (Metric.mem_closedBall_self (hR1_pos.trans hR1_lt_R).le))
  have hsum : ∑ ρ ∈ hfin.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)
      = ∑ ρ ∈ hfin_g.toFinset, ((analyticOrderAt g ρ).toNat : ℝ) :=
    (helper_sum_f_equals_sum_g R1 hR1_pos c f h_f_nonzero_at_zero hAnal_f hfin).trans
      (helper_sum_over_equal_finite_sets_orders _ _ hfin_g hST_g_img.symm)
  rw [hsum]
  rcases hBdiv_ge_one.lt_or_eq with h1 | h1
  · exact jensen_sum_bound_strict _ R R1 h1 hR1_pos hR1_lt_R hR_lt_1 g h_g_analytic
      (by simp [hg0_one]) hg0_one hfin_g hg_le_B
  · have hS_empty : zerosetKfR R1 hR1_pos g = (∅ : Set ℂ) := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hzball, hzzero⟩
      have hzR1 : ‖z‖ ≤ R1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzball
      have hzR : z ∈ Metric.closedBall (0 : ℂ) R := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      exact no_zero_of_bound_one_and_center_one R hR_lt_1 g h_g_analytic hg0_one
        (fun z hz => (hg_le_B z hz).trans h1.ge) z hzR hzzero
    rw [helper_sum_over_equal_finite_sets_orders g hfin_g Set.finite_empty hS_empty, ← h1]
    simp

lemma lem_sum_m_rho_zeta :
    ∃ C_2 > 1, ∀ (t : ℝ) (ht : |t| > 3),
    let c := (3/2 : ℂ) + I * t;
    ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
      ∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C_2 * Real.log |t| := by
  classical
  -- Constants from auxiliary bounds
  obtain ⟨b, hb_gt1, hb_bound⟩ := zeta32upper
  obtain ⟨a, ha_pos, ha_bound⟩ := zeta_low_332
  -- Radii
  let R1 : ℝ := 5 / 6
  let R : ℝ := 8 / 9
  let logRatio : ℝ := Real.log (R / R1)
  -- Define constant from b and a
  let u : ℝ := Real.log (b / a)
  let C2 : ℝ := max 2 ((1 + |u|) / logRatio)
  have hC2_gt_one : 1 < C2 := by
    have htwo_lt : (1 : ℝ) < 2 := by norm_num
    have hle : (2 : ℝ) ≤ C2 := by
      have := le_max_left (2 : ℝ) ((1 + |u|) / logRatio)
      simp [C2]
    exact lt_of_lt_of_le htwo_lt hle
  refine ⟨C2, hC2_gt_one, ?_⟩
  intro t ht c hfin
  -- Numeric facts about radii
  have hR1_pos : 0 < R1 := by dsimp [R1]; norm_num
  have hR1_lt_R : R1 < R := by dsimp [R1, R]; norm_num
  have hR_lt_1 : R < 1 := by dsimp [R]; norm_num
  have hR_le_one : R ≤ (1 : ℝ) := by dsimp [R]; norm_num
  -- Analyticity on closedBall c 1: ζ is analytic off {1}, and the ball avoids 1 for |t|>1
  have ht1 : |t| > 1 := lt_trans (by norm_num) ht
  have h_f_analytic : ∀ z ∈ Metric.closedBall c 1, AnalyticAt ℂ riemannZeta z := by
    intro z hz
    have hz_ne_one : z ≠ (1 : ℂ) := (D1cinTt_pre t ht1) z (by simpa [c] using hz)
    exact zetaanalOnnot1 z hz_ne_one
  -- Nonzero at center
  have h_nonzero : riemannZeta c ≠ 0 := by simpa [c] using zetacnot0 t
  -- Upper bound on |ζ| on closedBall c R with B = b * |t|
  have ht2 : |t| > 2 := by linarith
  have h_upper_on_ball1 : ∀ z ∈ Metric.closedBall c 1, ‖riemannZeta z‖ < b * |t| := by
    have h := hb_bound t ht2
    intro z hz; simpa [c] using h z (by simpa [c] using hz)
  have hf_le_B : ∀ z ∈ Metric.closedBall c R, ‖riemannZeta z‖ ≤ b * |t| := by
    intro z hz
    have hz1 : z ∈ Metric.closedBall c 1 :=
      (Metric.closedBall_subset_closedBall hR_le_one) hz
    exact le_of_lt (h_upper_on_ball1 z hz1)
  -- Show B = b * |t| > 1
  have hb_pos : 0 < b := lt_trans (by norm_num) hb_gt1
  have htabove1 : (1 : ℝ) ≤ |t| := le_of_lt ht1
  have hb_le_B : b ≤ b * |t| := by
    have := mul_le_mul_of_nonneg_left htabove1 (le_of_lt hb_pos)
    simpa [one_mul] using this
  have hBpos : 1 < b * |t| := lt_of_lt_of_le hb_gt1 hb_le_B
  -- Apply the Jensen-type bound centered at c, with R1=5/6, R=8/9
  have h_sum_bound :=
    lem_sum_m_rho_bound_c (B := b * |t|) (R := R) (R1 := R1)
      (hB := hBpos)
      (hR1_pos := hR1_pos)
      (hR1_lt_R := hR1_lt_R)
      (hR_lt_1 := hR_lt_1)
      (f := riemannZeta) (c := c)
      (h_f_analytic := h_f_analytic)
      (h_f_nonzero_at_zero := h_nonzero)
      (hf_le_B := hf_le_B)
      (hfin := hfin)
  -- Positivity of logRatio
  have hlogRatio_pos : 0 < logRatio := by
    have : 1 < R / R1 := by dsimp [R, R1]; norm_num
    exact Real.log_pos this
  -- Lower bound for |ζ c|
  have h_zeta_ge_a : a ≤ ‖riemannZeta c‖ := by
    simpa [c, mul_comm] using ha_bound t
  -- Now convert RHS to a multiple of log |t|
  -- First, bound the log of the quotient using a ≤ ‖ζ c‖
  have ht_abs_pos : 0 < |t| := lt_trans (by norm_num) ht
  have hζ_norm_pos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr h_nonzero
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have ht_abs_ne : (|t| : ℝ) ≠ 0 := ne_of_gt ht_abs_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hlog_split1 :
      Real.log ((b * |t|) / ‖riemannZeta c‖)
        = (Real.log b + Real.log |t|) - Real.log ‖riemannZeta c‖ := by
    have : Real.log (b * |t|) = Real.log b + Real.log |t| :=
      Real.log_mul hb_ne ht_abs_ne
    have :
        Real.log ((b * |t|) / ‖riemannZeta c‖)
          = Real.log (b * |t|) - Real.log ‖riemannZeta c‖ :=
      Real.log_div (by exact mul_ne_zero hb_ne ht_abs_ne) (ne_of_gt hζ_norm_pos)
    simp [this, Real.log_mul hb_ne ht_abs_ne]
  have hlog_div_eq : Real.log (b / a) = Real.log b - Real.log a :=
    Real.log_div hb_ne ha_ne
  have hlog_a_le : Real.log a ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log (by exact ha_pos) (by exact h_zeta_ge_a)
  have hneg : -(Real.log ‖riemannZeta c‖) ≤ -Real.log a := by
    simpa using (neg_le_neg hlog_a_le)
  have hRHS_le_const :
      Real.log ((b * |t|) / ‖riemannZeta c‖)
        ≤ Real.log |t| + Real.log (b / a) := by
    -- Rewrite LHS and RHS and use hneg
    have :
        (Real.log b + Real.log |t|) - Real.log ‖riemannZeta c‖
          ≤ (Real.log b + Real.log |t|) - Real.log a := by
      simpa [sub_eq_add_neg] using add_le_add_left hneg (Real.log b + Real.log |t|)
    simpa [hlog_split1, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, hlog_div_eq]
      using this
  -- Divide by positive logRatio
  have hRHS1 :
      Real.log ((b * |t|) / ‖riemannZeta c‖) / logRatio
        ≤ (Real.log |t| + Real.log (b / a)) / logRatio := by
    exact div_le_div_of_nonneg_right hRHS_le_const (le_of_lt hlogRatio_pos)
  -- Bound additive constant by |u|
  have hlogt_ge_one : (1 : ℝ) ≤ Real.log |t| := by
    -- log |t| ≥ log 3 ≥ 1
    have h3le : (3 : ℝ) ≤ |t| := le_of_lt ht
    have hlog3_le : Real.log 3 ≤ Real.log |t| := Real.log_le_log (by norm_num) h3le
    have h_exp_le : Real.exp (1 : ℝ) ≤ 3 := le_of_lt lem_three_gt_e
    have hlog3_ge_one : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num : 0 < (3 : ℝ))).mpr h_exp_le
    exact le_trans hlog3_ge_one hlog3_le
  have hadd_le : Real.log |t| + Real.log (b / a) ≤ (1 + |u|) * Real.log |t| := by
    have haux1 : Real.log (b / a) ≤ |u| := by simpa [u] using le_abs_self (Real.log (b / a))
    have haux2 : |u| ≤ |u| * Real.log |t| := by
      have hnonneg : 0 ≤ |u| := abs_nonneg _
      have h1le : (1 : ℝ) ≤ Real.log |t| := hlogt_ge_one
      simpa [one_mul] using (mul_le_mul_of_nonneg_left h1le hnonneg)
    calc
      Real.log |t| + Real.log (b / a)
          ≤ Real.log |t| + |u| := by exact add_le_add_left haux1 _
      _ ≤ Real.log |t| + (|u| * Real.log |t|) := by exact add_le_add_left haux2 _
      _ = (1 + |u|) * Real.log |t| := by ring
  have hRHS2 :
      (Real.log |t| + Real.log (b / a)) / logRatio
        ≤ ((1 + |u|) / logRatio) * Real.log |t| := by
    have := div_le_div_of_nonneg_right hadd_le (le_of_lt hlogRatio_pos)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hfinal :
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ))
        ≤ ((1 + |u|) / logRatio) * Real.log |t| := by
    have := le_trans h_sum_bound hRHS1
    exact le_trans this hRHS2
  -- Compare with C2 * log |t|
  have hC2_ge : ((1 + |u|) / logRatio) ≤ C2 := by
    have := le_max_right (2 : ℝ) ((1 + |u|) / logRatio)
    simp [C2]
  have hlogt_nonneg : 0 ≤ Real.log |t| := le_trans (by norm_num) hlogt_ge_one
  have hscale := mul_le_mul_of_nonneg_right hC2_ge hlogt_nonneg
  exact le_trans hfinal hscale

lemma lem_sumKdeltatlogt :
  ∃ C_3 > 1, ∀ (t : ℝ) (ht : |t| > 3),
  let c := (3/2 : ℂ) + I * t;
  ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    ∀ z : ℂ, 1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) ≤
      (C_3 / (deltaz_t t)) * Real.log |t| := by
  -- Extract C_2 from lem_sum_m_rho_zeta
  obtain ⟨C_2, hC_2_pos, hC_2_bound⟩ := lem_sum_m_rho_zeta

  -- Use C_3 = C_2
  use C_2

  constructor
  · -- Prove C_3 > 1, which follows from C_2 > 1
    exact hC_2_pos

  · -- Main proof
    intro t ht c hfin z hz

    -- Apply lem_sumK1abs to get the first bound
    have h1 := lem_sumK1abs t ht z hfin hz

    -- Apply lem_sum_m_rho_zeta to get the second bound
    have h2 := hC_2_bound t ht hfin

    -- Get positivity of deltaz_t t
    have ht2 : |t| > 2 := by linarith [ht]
    have h_delta_pos : 0 < deltaz_t t := (lem_delta19.2 t ht2).1

    -- Show that |t| ≥ 1 for log nonnegative
    have h_t_ge_one : (1 : ℝ) ≤ |t| := by linarith [ht]

    -- Combine the bounds
    calc
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖)
        ≤ (1 / (2 * deltaz_t t)) * (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) := h1
      _ ≤ (1 / (2 * deltaz_t t)) * (C_2 * Real.log |t|) := by
          apply mul_le_mul_of_nonneg_left h2
          apply div_nonneg (by norm_num)
          apply mul_nonneg (by norm_num) (le_of_lt h_delta_pos)
      _ = (C_2 / (2 * deltaz_t t)) * Real.log |t| := by ring
      _ ≤ (C_2 / deltaz_t t) * Real.log |t| := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg h_t_ge_one)
          -- Show C_2 / (2 * deltaz_t t) ≤ C_2 / deltaz_t t
          apply div_le_div_of_nonneg_left (le_of_lt (lt_trans zero_lt_one hC_2_pos))
          · exact h_delta_pos
          · -- Show deltaz_t t ≤ 2 * deltaz_t t
            calc deltaz_t t
              = 1 * deltaz_t t := by rw [one_mul]
            _ ≤ 2 * deltaz_t t := by
              apply mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt h_delta_pos)

lemma lem_sumKlogt2 :
  ∃ C_4 > 1, ∀ (t : ℝ) (ht : |t| > 3),
  let c := (3/2 : ℂ) + I * t
  ∀ (hfin : (zerosetKfRc (5 / (6 : ℝ)) c riemannZeta).Finite),
    ∀ z : ℂ, 1 - deltaz_t t ≤ z.re ∧ z.re ≤ 3/2 ∧ z.im = t →
      (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖) ≤
      C_4 * Real.log |t|^2 := by
  -- Apply lem_sumKdeltatlogt to get C_3
  obtain ⟨C_3, hC_3_gt, hC_3⟩ := lem_sumKdeltatlogt

  -- Define C_4 large enough to absorb constant factors
  use max (100 * C_3 / zerofree_constant) 2

  constructor
  · exact lt_max_of_lt_right (by norm_num : (2 : ℝ) > 1)

  · intro t ht c hfin z hz
    -- Apply the bound from lem_sumKdeltatlogt
    have h_bound := hC_3 t ht hfin z hz

    -- Essential positivity conditions
    have h_t_pos : 0 < |t| := by linarith [ht, abs_nonneg t]
    have h_log_t_pos : 0 < Real.log |t| := Real.log_pos (by linarith [ht] : (1 : ℝ) < |t|)
    have hC_3_pos : 0 < C_3 := lt_trans zero_lt_one hC_3_gt
    have h_zerofree_pos : 0 < zerofree_constant := zerofree_constant_pos

    -- Key bound: log(|t| + 2) ≤ 2 * log|t| for |t| > 3
    have h_log_bound : Real.log (|t| + 2) ≤ 2 * Real.log |t| := by
      have h_ineq : |t| + 2 ≤ 2 * |t| := by linarith [ht]
      have h_log_ineq := Real.log_le_log (by linarith [abs_nonneg t] : 0 < |t| + 2) h_ineq
      rw [Real.log_mul (by norm_num) (ne_of_gt h_t_pos)] at h_log_ineq
      have h_log2_bound : Real.log 2 ≤ Real.log |t| :=
        Real.log_le_log (by norm_num) (by linarith [ht] : (2 : ℝ) ≤ |t|)
      linarith [h_log_ineq]

    -- Use the definition of deltaz_t to bound the key ratio
    have h_deltaz_eq : deltaz_t t = (zerofree_constant / 20) / Real.log (|t| + 2) := by
      simp [deltaz_t, deltaz, Complex.mul_I_im]

    -- The key insight: bound C_3 / deltaz_t t * log|t| using the definition and log bound
    have h_main_bound : C_3 / deltaz_t t * Real.log |t| ≤
                        40 * C_3 / zerofree_constant * (Real.log |t|)^2 := by
      -- Substitute deltaz_t definition
      rw [h_deltaz_eq]

      -- Use basic division properties to rewrite
      have h_div_rewrite : C_3 / ((zerofree_constant / 20) / Real.log (|t| + 2)) =
                          C_3 * Real.log (|t| + 2) * 20 / zerofree_constant := by
        field_simp [ne_of_gt h_zerofree_pos, ne_of_gt (Real.log_pos (by linarith [abs_nonneg t] : (1 : ℝ) < |t| + 2))]
        ring

      rw [h_div_rewrite]
      -- Now bound using the logarithm inequality
      have h_pos_factor : 0 ≤ C_3 * 20 / zerofree_constant :=
        div_nonneg (mul_nonneg (le_of_lt hC_3_pos) (by norm_num)) (le_of_lt h_zerofree_pos)

      calc C_3 * Real.log (|t| + 2) * 20 / zerofree_constant * Real.log |t|
          = C_3 * 20 / zerofree_constant * Real.log (|t| + 2) * Real.log |t| := by ring
      _ ≤ C_3 * 20 / zerofree_constant * (2 * Real.log |t|) * Real.log |t| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_log_bound h_pos_factor)
                (le_of_lt h_log_t_pos)
      _ = 40 * C_3 / zerofree_constant * (Real.log |t|)^2 := by simp [pow_two]; ring

    -- Final bound using C_4 definition
    calc (∑ ρ ∈ hfin.toFinset, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ‖z - ρ‖)
        ≤ C_3 / deltaz_t t * Real.log |t| := h_bound
    _ ≤ 40 * C_3 / zerofree_constant * (Real.log |t|)^2 := h_main_bound
    _ ≤ max (100 * C_3 / zerofree_constant) 2 * (Real.log |t|)^2 := by
        have h_factor_bound : 40 * C_3 / zerofree_constant ≤ max (100 * C_3 / zerofree_constant) 2 := by
          have h_coeff_ineq : 40 * C_3 ≤ 100 * C_3 := by
            -- Use mul_le_mul_of_nonneg_right: if a ≤ b and 0 ≤ c, then a * c ≤ b * c
            have h_coeff : (40 : ℝ) ≤ 100 := by norm_num
            exact mul_le_mul_of_nonneg_right h_coeff (le_of_lt hC_3_pos)
          have h_div_ineq : 40 * C_3 / zerofree_constant ≤ 100 * C_3 / zerofree_constant := by
            -- Apply division monotonicity
            exact div_le_div_of_nonneg_right h_coeff_ineq (le_of_lt h_zerofree_pos)
          exact le_trans h_div_ineq (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right h_factor_bound (sq_nonneg _)


lemma lem_logDerivZetalogt0 :
  ∃ C > 1,
  ∀ (t : ℝ) (ht : |t| > 3),
    ∀ s : ℂ, (1 - deltaz_t t) ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |t|^2 := by
  obtain ⟨C_1, hC_1_gt, hC_1⟩ := lem_Zeta_Triangle_ZFR
  obtain ⟨C_4, hC_4_gt, hC_4⟩ := lem_sumKlogt2
  refine ⟨C_1 + C_4, by linarith, fun t ht s hs => ?_⟩
  have hfin := lem_finiteKzeta t ht
  have h1 := hC_1 t ht hfin s hs
  have h2 := lem_triangle_ZFR t ht s hfin hs
  have h3 := hC_4 t ht hfin s hs
  have hL : (1 : ℝ) ≤ Real.log |t| := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [lem_three_gt_e])
  have h4 : Real.log |t| ≤ Real.log |t| ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ C_1)
  nlinarith

lemma lem_logDerivZetalogt2 :
  ∃ A: ℝ, A > 0 ∧ A < 1 ∧
  ∃ C > 1,
  ∀ (t : ℝ) (ht : |t| > 3),
    ∀ s : ℂ, (1 - A / Real.log (abs t + 2) ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t) →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |t|^2 := by
  obtain ⟨C, hC_gt, hC_bound⟩ := lem_logDerivZetalogt0
  refine ⟨zerofree_constant / 20, ?Apos, ?Alt1, ⟨C, hC_gt, ?_⟩⟩
  · -- A > 0
    exact div_pos zerofree_constant_pos (by norm_num)
  · -- A < 1
    have hlt : zerofree_constant / 20 < (1 : ℝ) / 20 :=
      div_lt_div_of_pos_right zerofree_constant_lt_one (by norm_num)
    have : (1 : ℝ) / 20 < 1 := by norm_num
    exact lt_trans hlt this
  · -- Main bound from lem_logDerivZetalogt0 using that deltaz_t t = A / log(|t|+2)
    intro t ht s hs
    have hδ : 1 - deltaz_t t ≤ s.re ∧ s.re ≤ 3/2 ∧ s.im = t := by
      simpa [deltaz_t, deltaz, Complex.mul_I_im] using hs
    exact hC_bound t ht s hδ

-- Let t∈ℝ. If z∈ D̄_{2δ_t}(1-δ_t+it) then Re(z) > 1-4δ_t
lemma lem_rhoDRe4 :
  ∀ t : ℝ, ∀ z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t),
    z.re > 1 - 4 * deltaz_t t := by
  intro t z hz
  have h_pos : 0 < deltaz_t t := by
    have : 0 < (zerofree_constant / 20) / Real.log (|t| + 2) :=
      div_pos (div_pos zerofree_constant_pos (by norm_num))
        (Real.log_pos (by linarith [abs_nonneg t]))
    simpa [deltaz_t, deltaz, Complex.mul_I_im] using this
  have h : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
  simp [Complex.sub_re, Complex.add_re] at h2
  linarith

-- For t∈ℝ with |t|>3 and z∈ D̄_{2δ_t}(1-δ_t+it), we have Re(z) ≥ 1 - 6δ(z)

lemma helper_absIm_le_add_smallball (t : ℝ) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  |z.im| ≤ |t| + 2 * deltaz_t t := by
  -- From membership in the closed ball, we get a bound on the norm of the difference
  have hnorm : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
  -- The imaginary part of the difference is bounded by its norm
  have h_im_diff : |(z - (1 - deltaz_t t + t * Complex.I)).im| ≤ 2 * deltaz_t t :=
    le_trans (Complex.abs_im_le_norm _) hnorm
  -- Compute the imaginary part of the center
  have center_im : (1 - deltaz_t t + t * Complex.I).im = t := by
    simp [Complex.add_im, Complex.mul_im]
  -- Rewrite the imaginary part of the difference
  have diff_im : (z - (1 - deltaz_t t + t * Complex.I)).im = z.im - t := by
    simp [Complex.sub_im, center_im]
  -- Thus |z.im - t| ≤ 2 δ_t
  have h_im_sub : |z.im - t| ≤ 2 * deltaz_t t := by
    simpa [diff_im] using h_im_diff
  -- Triangle inequality: |z.im| ≤ |z.im - t| + |t|
  have tri : |z.im| ≤ |z.im - t| + |t| := by
    simpa [sub_eq_add_neg] using (abs_add (z.im - t) t)
  -- Combine the bounds
  have : |z.im - t| + |t| ≤ 2 * deltaz_t t + |t| := add_le_add_right h_im_sub _
  have hfinal : |z.im| ≤ 2 * deltaz_t t + |t| := le_trans tri this
  simpa [add_comm] using hfinal

lemma helper_log_le_two_log_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  Real.log (|z.im| + 2) ≤ 2 * Real.log (|t| + 2) := by
  -- First, bound the imaginary part using the small ball condition
  have h_abs : |z.im| ≤ |t| + 2 * deltaz_t t :=
    helper_absIm_le_add_smallball t z hz
  -- Define a := |t| + 2
  set a : ℝ := |t| + 2
  have h1 : |z.im| + 2 ≤ a + 2 * deltaz_t t := by
    have := add_le_add_right h_abs (2 : ℝ)
    simpa [a, add_comm, add_left_comm, add_assoc] using this
  -- From |t| > 3, we get |t| > 2 hence δ_t < 1/9
  have ht2 : |t| > 2 := by linarith
  have hδ : 0 < deltaz_t t ∧ deltaz_t t < 1 / 9 := (lem_delta19).2 t ht2
  have hδlt : deltaz_t t < 1 / 9 := hδ.2
  -- Hence 2 * δ_t ≤ 1
  have h_two_delta_le_one : 2 * deltaz_t t ≤ 1 := by
    have hle : deltaz_t t ≤ 1 / 9 := le_of_lt hδlt
    have hmul : 2 * deltaz_t t ≤ 2 * (1 / 9 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    have : 2 * (1 / 9 : ℝ) ≤ 1 := by norm_num
    exact le_trans hmul this
  have h2 : a + 2 * deltaz_t t ≤ a + 1 := add_le_add_left h_two_delta_le_one a
  -- Show a + 1 ≤ a^2 using a ≥ 2
  have ha_ge_two : (2 : ℝ) ≤ a := by
    have : 0 ≤ |t| := abs_nonneg t
    linarith [this]
  have ha_ge_one : (1 : ℝ) ≤ a := le_trans (by norm_num) ha_ge_two
  have h_a_plus_one_le_two_a : a + 1 ≤ a + a := by
    simpa using add_le_add_left ha_ge_one a
  have h_nonneg_a : 0 ≤ a := le_trans (by norm_num) ha_ge_two
  have h_2a_le_a2 : (2 : ℝ) * a ≤ a ^ 2 := by
    have : (2 : ℝ) * a ≤ a * a := mul_le_mul_of_nonneg_right ha_ge_two h_nonneg_a
    simpa [pow_two] using this
  have h_a1_le_a2 : a + 1 ≤ a ^ 2 :=
    le_trans h_a_plus_one_le_two_a (by simpa [two_mul] using h_2a_le_a2)
  -- Combine the bounds to get |z.im| + 2 ≤ a^2
  have h_total : |z.im| + 2 ≤ a ^ 2 := le_trans (le_trans h1 h2) h_a1_le_a2
  -- Take logarithms
  have hxpos : 0 < |z.im| + 2 := by
    have : 0 ≤ |z.im| := abs_nonneg _
    linarith
  have hlog := Real.log_le_log hxpos h_total
  calc
    Real.log (|z.im| + 2) ≤ Real.log (a ^ 2) := hlog
    _ = (2 : ℝ) * Real.log a := by simp
    _ = 2 * Real.log (|t| + 2) := by simp [a]

lemma helper_one_div_log_le_two_div_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  (1 : ℝ) / Real.log (|t| + 2) ≤ 2 / Real.log (|z.im| + 2) := by
  have hδ := ((lem_delta19).2 t (by linarith)).2
  have hn : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
  have h1 : |z.im - t| ≤ 2 * deltaz_t t := by
    have := (Complex.abs_im_le_norm (z - (1 - deltaz_t t + t * Complex.I))).trans hn
    simpa using this
  have h3 := abs_sub_abs_le_abs_sub z.im t
  have ht0 := abs_nonneg t
  have hz0 := abs_nonneg z.im
  have hl : Real.log (|z.im| + 2) ≤ Real.log (2 * (|t| + 2)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  have h2 : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
  rw [div_le_div_iff₀ (Real.log_pos (by linarith)) (Real.log_pos (by linarith))]
  linarith

lemma helper_deltaz_t_le_two_deltaz_smallball (t : ℝ) (ht : |t| > 3) (z : ℂ)
  (hz : z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t)) :
  deltaz_t t ≤ 2 * deltaz z := by
  -- Use the key helper lemma to get the reciprocal inequality
  have h_recip := helper_one_div_log_le_two_div_smallball t ht z hz

  -- Multiply both sides by the positive constant (zerofree_constant / 20)
  have hpos_const : 0 ≤ zerofree_constant / 20 := by
    have hpos : 0 < zerofree_constant := zerofree_constant_pos
    have h20 : 0 < (20 : ℝ) := by norm_num
    exact div_nonneg (le_of_lt hpos) (le_of_lt h20)

  have h_mul := mul_le_mul_of_nonneg_left h_recip hpos_const

  calc
    deltaz_t t
        = (zerofree_constant / 20) / Real.log (|t| + 2) := by
              simp [deltaz_t, deltaz, Complex.mul_I_im]
    _ = (zerofree_constant / 20) * (1 / Real.log (|t| + 2)) := by
              simp [div_eq_mul_inv]
    _ ≤ (zerofree_constant / 20) * (2 / Real.log (|z.im| + 2)) := by
              simpa [one_div, div_eq_mul_inv] using h_mul
    _ = 2 * ((zerofree_constant / 20) * (1 / Real.log (|z.im| + 2))) := by
              ring
    _ = 2 * deltaz z := by
              simp [deltaz, div_eq_mul_inv]

lemma lem_DRez6dz :
  ∀ t : ℝ, |t| > 3 → ∀ z ∈ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t),
    z.re ≥ 1 - 6 * deltaz z := by
  intro t ht z hz
  -- From membership in the closed ball: ‖z - (1 - δ_t + t*I)‖ ≤ 2 δ_t
  have h_ball : ‖z - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
  -- Real part of the difference is bounded by the norm
  have h_re_absle : |(z - (1 - deltaz_t t + t * Complex.I)).re| ≤ 2 * deltaz_t t :=
    (Complex.abs_re_le_norm _).trans h_ball
  have h_re_absle' : |z.re - (1 - deltaz_t t)| ≤ 2 * deltaz_t t := by
    simpa [Complex.sub_re] using h_re_absle
  -- Hence z.re - (1 - δ_t) ≥ -2 δ_t
  have h_lower : z.re - (1 - deltaz_t t) ≥ -(2 * deltaz_t t) := by
    have := (abs_le).1 h_re_absle'
    exact this.1
  -- Therefore z.re ≥ 1 - 3 δ_t
  have h3 : z.re ≥ 1 - 3 * deltaz_t t := by
    linarith
  -- From helper: δ_t ≤ 2 δ(z)
  have h_dt_le : deltaz_t t ≤ 2 * deltaz z :=
    helper_deltaz_t_le_two_deltaz_smallball t ht z hz
  -- Multiply by 3 to get 3 δ_t ≤ 6 δ(z)
  have h_mult : 3 * deltaz_t t ≤ 6 * deltaz z := by
    have h := mul_le_mul_of_nonneg_left h_dt_le (by norm_num : (0 : ℝ) ≤ 3)
    calc
      3 * deltaz_t t ≤ 3 * (2 * deltaz z) := h
      _ = 6 * deltaz z := by ring
  -- Thus 1 - 3 δ_t ≥ 1 - 6 δ(z)
  have h_final : 1 - 3 * deltaz_t t ≥ 1 - 6 * deltaz z := by
    linarith [h_mult]
  -- Combine the inequalities: 1 - 6 δ(z) ≤ 1 - 3 δ_t ≤ z.re
  exact le_trans h_final h3


-- For t∈ℝ with |t|>3 we have Y_t(δ_t) ⊂ D̄_{2δ_t}(1-δ_t+it)
lemma lem_YinD :
  ∀ t : ℝ, |t| > 3 →
    Yt t (deltaz_t t) ⊆ Metric.closedBall (1 - deltaz_t t + t * Complex.I) (2 * deltaz_t t) := by
  intro t ht z hz
  rcases hz with ⟨hzero, habs⟩
  have hdist : dist z (1 - deltaz_t t + t * Complex.I) ≤ 2 * deltaz_t t := by
    simpa [Complex.dist_eq] using habs
  exact Metric.mem_closedBall.mpr hdist

theorem lem_rhoYzero (t : ℝ) (δ : ℝ) (ρ_1 : ℂ) (h_rho_1_in_Yt : ρ_1 ∈ Yt t δ) :
    riemannZeta ρ_1 = 0 := by
  -- Unfold the definition of Yt
  unfold Yt at h_rho_1_in_Yt
  -- h_rho_1_in_Yt : riemannZeta ρ_1 = 0 ∧ norm (ρ_1 - (1 - δ + t * Complex.I)) ≤ 2 * δ
  exact h_rho_1_in_Yt.1

theorem lem_absReabs (w : ℂ) : |w.re| ≤ ‖w‖ := by
  exact Complex.abs_re_le_norm w

theorem lem_zRe (t : ℝ) (δ : ℝ) (z : ℂ) : |(z - (1 - δ + t * Complex.I)).re| ≤ ‖(z - (1 - δ + t * Complex.I))‖ := by
  apply lem_absReabs

theorem lem_zRe2 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |(z - (1 - δ + t * Complex.I)).re| ≤ 2 * δ := by
  have h1 : |(z - (1 - δ + t * Complex.I)).re| ≤ ‖(z - (1 - δ + t * Complex.I))‖ := lem_zRe t δ z
  exact le_trans h1 h_le

theorem lem_Rezit (t : ℝ) (δ : ℝ) (z : ℂ) :
    (z - (1 - δ + t * Complex.I)).re = z.re - (1 - δ) := by
  rw [Complex.sub_re]
  -- Goal: (1 - δ + t * Complex.I).re = 1 - δ
  rw [Complex.add_re]
  -- Goal: (1 - δ).re + (t * Complex.I).re = 1 - δ
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  -- Goal: 1 - δ + (t * Complex.I).re = 1 - δ
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  -- Goal: 1 - δ + (t * 0 - 0 * 1) = 1 - δ
  simp

theorem lem_zRe3 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |z.re - (1 - δ)| ≤ 2 * δ := by
  -- Control the real part by the absolute value
  have h1 : |(z - (1 - δ + t * Complex.I)).re| ≤ 2 * δ :=
    lem_zRe2 t δ z h_le
  -- Rewrite the real part explicitly
  have hRe : (z - (1 - δ + t * Complex.I)).re = z.re - (1 - δ) :=
    lem_Rezit t δ z
  simpa [hRe] using h1

/--
Let $a\in\R$ and $b>0$. If $|a|\le b$ then $a\ge -b$.
-/
theorem lem_negleabs (a : ℝ) (b : ℝ) (h_abs : |a| ≤ b) : a ≥ -b := by
  rw [abs_le] at h_abs
  exact h_abs.1

/--
Let $\delta >0$ and $z\in \C$. If $|\Re(z)-(1-\delta)| \le \delta/2$ then $\Re(z)-(1-\delta) \ge -\delta/2$
-/
theorem lem_absrez1d (δ : ℝ) (z : ℂ)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re - (1 - δ) ≥ - (2 * δ) := by
  exact lem_negleabs (z.re - (1 - δ)) (2 * δ) h_le
/--
Let $\delta >0$ and $z\in \C$. If $|\Re(z)-(1-\delta)| \le \delta/2$ then $\Re(z) \ge 1-\frac{3}{2}\delta$
-/
theorem lem_absrez1d2 (δ : ℝ) (z : ℂ)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re ≥ 1 - 3 * δ := by
  -- From |a| ≤ b we get a ≥ -b for real a
  have hneg : z.re - (1 - δ) ≥ - (2 * δ) :=
    lem_absrez1d δ z h_le
  -- Rearrange to obtain the desired lower bound
  have : z.re ≥ 1 - δ - 2 * δ := by linarith
  -- 1 - δ - 2 * δ >= 1 - (3/2) * δ
  convert this using 1
  ring
theorem lem_absrez1d3 (δ : ℝ) (z : ℂ) (hδ : δ > 0)
    (h_le : |z.re - (1 - δ)| ≤ 2 * δ) :
    z.re > 1 - 4 * δ := by
  have h1 : z.re ≥ 1 - 3 * δ := lem_absrez1d2 δ z h_le
  linarith [h1, hδ]

theorem lem_zRe4 (t : ℝ) (δ : ℝ) (hδ : δ > 0) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    z.re > 1 - 4 * δ := by
  have h1 : |z.re - (1 - δ)| ≤ 2 * δ := lem_zRe3 t δ z h_le
  exact lem_absrez1d3 δ z hδ h1

lemma riemannZeta_no_zeros_left_halfplane_off_real_axis (s : ℂ) (h_re : s.re ≤ 0) (h_im : s.im ≠ 0) : riemannZeta s ≠ 0 := by
  -- Use proof by contradiction
  intro h_zero

  -- Verify conditions for the functional equation
  have hs_not_neg_nat : ∀ n : ℕ, s ≠ -n := by
    intro n h_eq
    -- If s = -n, then s.im = 0, contradicting h_im
    have : s.im = 0 := by
      rw [h_eq]
      rw [Complex.neg_im]
      simp
    exact h_im this

  have hs_not_one : s ≠ 1 := by
    intro h_eq
    -- If s = 1, then s.re = 1 > 0, contradicting h_re
    have : s.re = 1 := by
      rw [h_eq]
      exact Complex.one_re
    linarith [h_re, this]

  -- Apply the functional equation: ζ(1-s) = factor * ζ(s)
  have functional_eq := riemannZeta_one_sub hs_not_neg_nat hs_not_one

  -- Substitute our assumption that ζ(s) = 0
  rw [h_zero] at functional_eq
  simp at functional_eq

  -- Now we have ζ(1-s) = 0, but this contradicts the zero-free region
  -- Since s.re ≤ 0, we have (1-s).re = 1 - s.re ≥ 1
  have h1s_re_ge_1 : (1 - s).re ≥ 1 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [h_re]

  -- Therefore ζ(1-s) ≠ 0 by the zero-free region theorem
  have h1s_nonzero : riemannZeta (1 - s) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    exact h1s_re_ge_1

  -- This contradicts the functional equation result
  exact h1s_nonzero functional_eq

lemma lem_Imzit (t : ℝ) (δ : ℝ) (z : ℂ) :
    (z - (1 - δ + t * Complex.I)).im = z.im - t := by
  have him : (1 - δ + t * Complex.I).im = t := by
    simp [Complex.add_im, Complex.mul_im]
  simp [Complex.sub_im, him]

lemma lem_zIm2 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |(z - (1 - δ + t * Complex.I)).im| ≤ 2 * δ := by
  have : |(z - (1 - δ + t * Complex.I)).im| ≤ ‖(z - (1 - δ + t * Complex.I))‖ :=
    Complex.abs_im_le_norm (z - (1 - δ + t * Complex.I))
  exact le_trans this h_le

lemma lem_zIm3 (t : ℝ) (δ : ℝ) (z : ℂ)
    (h_le : ‖(z - (1 - δ + t * Complex.I))‖ ≤ 2 * δ) :
    |z.im - t| ≤ 2 * δ := by
  have h1 : |(z - (1 - δ + t * Complex.I)).im| ≤ 2 * δ :=
    lem_zIm2 t δ z h_le
  have him : (z - (1 - δ + t * Complex.I)).im = z.im - t :=
    lem_Imzit t δ z
  simpa [him] using h1

lemma abs_le_add_of_abs_sub_le {a b ε : ℝ} (h : |a - b| ≤ ε) :
  |a| ≤ |b| + ε := by
  calc
    |a| = |b + (a - b)| := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    _ ≤ |b| + |a - b| := by
      simpa [sub_eq_add_neg] using abs_add b (a - b)
    _ ≤ |b| + ε := by
      exact add_le_add_left h _

-- lemma exists_T_growth (c : ℝ) (hc : 0 < c) :
--   ∀ t : ℝ, |t| > 3 →
--     (Real.log (|t| + 2))^2 * (|t| + 2) > 3 * c / 4 := by
--   refine ⟨max (Real.exp 1) (3 * c / 4), ?_⟩
--   intro t ht
--   have hpos : 0 < |t| + 2 := by
--     have : (0 : ℝ) ≤ |t| := abs_nonneg t
--     linarith
--   have habsp : |t| < |t| + 2 := by
--     have : (0 : ℝ) < 2 := by norm_num
--     linarith
--   have hexp_lt_abs : Real.exp 1 < 3 := by
--     simpa using lem_three_gt_e
--   have hexp_lt_abs_plus : Real.exp 1 < |t| + 2 := lt_trans hexp_lt_abs habsp
--   have hltlog : 1 < Real.log (|t| + 2) :=
--     (Real.lt_log_iff_exp_lt hpos).mpr hexp_lt_abs_plus
--   have hlog_pos : 0 < Real.log (|t| + 2) := lt_trans (by norm_num) hltlog
--   have hone_lt_sq : 1 < (Real.log (|t| + 2))^2 := by
--     have hlog_lt_sq : Real.log (|t| + 2) < (Real.log (|t| + 2))^2 := by
--       have : 1 * Real.log (|t| + 2) < Real.log (|t| + 2) * Real.log (|t| + 2) :=
--         mul_lt_mul_of_pos_right hltlog hlog_pos
--       simpa [one_mul, pow_two] using this
--     exact lt_trans hltlog hlog_lt_sq
--   have hprod_gt_absplus : (|t| + 2) < (Real.log (|t| + 2))^2 * (|t| + 2) := by
--     have : 1 * (|t| + 2) < (Real.log (|t| + 2))^2 * (|t| + 2) :=
--       mul_lt_mul_of_pos_right hone_lt_sq hpos
--     simpa [one_mul] using this
--   have hc_le_T : 3 * c / 4 ≤ max (Real.exp 1) (3 * c / 4) := le_max_right _ _
--   have h3c4_lt_abs : 3 * c / 4 < |t| := lt_of_le_of_lt hc_le_T ht
--   have h1 : 3 * c / 4 < |t| + 2 := lt_trans h3c4_lt_abs habsp
--   have hchain : 3 * c / 4 < (Real.log (|t| + 2))^2 * (|t| + 2) := lt_trans h1 hprod_gt_absplus
--   exact hchain

lemma log_add_lt_log_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
  Real.log (x + y) < Real.log x + y / x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hxy_pos : 0 < x + y := add_pos hx hy
  have hxy_ne : x + y ≠ 0 := ne_of_gt hxy_pos
  have hy_div_pos : 0 < y / x := div_pos hy hx
  have hdiv_eq : (x + y) / x = 1 + y / x := by
    have : (x + y) / x = x / x + y / x := by simp [add_div]
    simpa [div_self hxne] using this
  have hgt1 : 1 < (x + y) / x := by
    have : 1 < 1 + y / x := by linarith [hy_div_pos]
    simpa [hdiv_eq] using this
  have hposu : 0 < (x + y) / x := lt_trans zero_lt_one hgt1
  have hne1 : (x + y) / x ≠ 1 := ne_of_gt hgt1
  have hloglt : Real.log ((x + y) / x) < (x + y) / x - 1 :=
    Real.log_lt_sub_one_of_pos hposu hne1
  have hrhs : (x + y) / x - 1 = y / x := by
    have : (1 + y / x) - 1 = y / x := by
      simp
    simp [hdiv_eq]
  have hldiv : Real.log ((x + y) / x) = Real.log (x + y) - Real.log x :=
    Real.log_div hxy_ne hxne
  have hcore : Real.log (x + y) - Real.log x < y / x := by
    simpa [hldiv, hrhs] using hloglt
  have := add_lt_add_right hcore (Real.log x)
  simpa [sub_add_cancel, add_comm, add_left_comm, add_assoc] using this

-- lemma exists_T_im_large (c T0 : ℝ) (hc : 0 < c) :
--   ∃ T : ℝ, T > 0 ∧ ∀ t : ℝ, |t| > T → |t| - (c / 4) / Real.log (|t| + 2) ≥ T0 := by
--   refine ⟨max (T0 + 1) (Real.exp (c / 4)), ?_, ?_⟩
--   · have hpos : 0 < Real.exp (c / 4) := by simpa using Real.exp_pos (c / 4)
--     exact lt_of_lt_of_le hpos (le_max_right _ _)
--   · intro t ht
--     have hpos_arg : 0 < |t| + 2 := by
--       have : (0 : ℝ) ≤ |t| := abs_nonneg t
--       linarith
--     -- |t| is large
--     have habs_gt : |t| > T0 + 1 := lt_of_le_of_lt (le_max_left _ _) ht
--     -- log(|t|+2) is large
--     have hexp_le_T : Real.exp (c / 4) ≤ max (T0 + 1) (Real.exp (c / 4)) := by
--       exact le_max_right _ _
--     have hexp_lt_abs : Real.exp (c / 4) < 3 := lt_of_le_of_lt hexp_le_T ht
--     have habs_lt_abs_plus : |t| < |t| + 2 := by
--       have : (0 : ℝ) < 2 := by norm_num
--       linarith
--     have hexp_lt_abs_plus : Real.exp (c / 4) < |t| + 2 := lt_trans hexp_lt_abs habs_lt_abs_plus
--     have hlog_gt : c / 4 < Real.log (|t| + 2) :=
--       (Real.lt_log_iff_exp_lt hpos).mpr hexp_lt_abs_plus
--     have hc4pos : 0 < c / 4 := by
--       have : 0 < (4 : ℝ) := by norm_num
--       exact div_pos hc this
--     have hlog_pos : 0 < Real.log (|t| + 2) := lt_trans hc4pos hlog_gt
--     have hfrac_lt_one : (c / 4) / Real.log (|t| + 2) < 1 :=
--       (div_lt_one hlog_pos).2 hlog_gt
--     -- conclude
--     have hgt : |t| - (c / 4) / Real.log (|t| + 2) > T0 := by
--       have : |t| - (c / 4) / Real.log (|t| + 2) > (T0 + 1) - 1 := by
--         linarith [habs_gt, hfrac_lt_one]
--       simpa using this
--     exact le_of_lt hgt

lemma abs_le_add_of_abs_sub_le' {a b ε : ℝ} (h : |a - b| ≤ ε) :
  |a| ≤ |b| + ε := by
  apply abs_le_add_of_abs_sub_le <;> assumption

lemma delta_half_eq (c t : ℝ) :
  ((c / 2) / Real.log (|t| + 2)) / 2 = (c / 4) / Real.log (|t| + 2) := by
  -- Rewrite divisions as multiplications by inverses and use ring on rational coefficients
  have hx :
      ((c * (1 / 2)) * ((Real.log (|t| + 2))⁻¹)) * (1 / 2)
        = (c * (1 / 4)) * ((Real.log (|t| + 2))⁻¹) := by
    ring
  simpa [div_eq_mul_inv] using hx

lemma log_abs_im_le (t t1 δ : ℝ) (h : |t1 - t| ≤ δ) :
  Real.log (|t1| + 2) ≤ Real.log (|t| + 2) + δ / (|t| + 2) := by
  -- Positivity of the arguments to log
  have hx1pos : 0 < |t1| + 2 := by
    have : (0 : ℝ) ≤ |t1| := abs_nonneg t1
    linarith
  have hxpos : 0 < |t| + 2 := by
    have : (0 : ℝ) ≤ |t| := abs_nonneg t
    linarith
  have hxnonneg : 0 ≤ |t| + 2 := le_of_lt hxpos
  -- Triangle inequality to compare |t1| with |t| + |t1 - t|
  have habs : |t1| ≤ |t| + |t1 - t| := by
    have htri : |(t1 - t) + t| ≤ |t1 - t| + |t| := abs_add (t1 - t) t
    simpa [sub_add_cancel, add_comm] using htri
  -- Add 2 to both sides and rearrange
  have hxy : |t1| + 2 ≤ (|t| + 2) + |t1 - t| := by
    have := add_le_add_right habs 2
    simpa [add_comm, add_left_comm, add_assoc] using this
  -- Monotonicity of log
  have hlog1 : Real.log (|t1| + 2) ≤ Real.log ((|t| + 2) + |t1 - t|) :=
    Real.log_le_log hx1pos hxy
  -- Upper bound log(x + y) ≤ log x + y/x for x > 0 and y ≥ 0
  have hy_nonneg : 0 ≤ |t1 - t| := abs_nonneg (t1 - t)
  have hlog2 : Real.log ((|t| + 2) + |t1 - t|)
      ≤ Real.log (|t| + 2) + |t1 - t| / (|t| + 2) := by
    by_cases hpos :  0 < |t1 - t|
    · exact le_of_lt (log_add_lt_log_add_div hxpos hpos)
    · have heq : |t1 - t| = 0 := le_antisymm (le_of_not_gt hpos) hy_nonneg
      have : Real.log (|t| + 2) ≤ Real.log (|t| + 2) := le_rfl
      simp [heq]
  -- Use |t1 - t| ≤ δ and divide by positive denominator
  have hdiv : |t1 - t| / (|t| + 2) ≤ δ / (|t| + 2) :=
    div_le_div_of_nonneg_right h hxnonneg
  have hadd := add_le_add_left hdiv (Real.log (|t| + 2))
  exact le_trans (le_trans hlog1 hlog2) hadd

lemma combine_re_bounds_to_c_over_log_le {ρre c δ L1 : ℝ}
  (h_ge : ρre ≥ 1 - (3 / 2) * δ) (h_le : ρre ≤ 1 - c / L1) :
  c / L1 ≤ (3 / 2) * δ := by
  -- Combine the two bounds on ρre
  have h : 1 - (3 / 2) * δ ≤ 1 - c / L1 := le_trans h_ge h_le
  -- Subtract 1 from both sides
  have h' := sub_le_sub_right h (1 : ℝ)
  -- Simplify
  have h'' : -((3 / 2) * δ) ≤ -(c / L1) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'
  -- Negate the inequality
  simpa using (neg_le_neg_iff.mp h'')

lemma core_contradiction2 {L t c δ : ℝ}
  (hLpos : 0 < L) (hpos : 0 < |t| + 2)
  (hδ : δ = (c / 2) / L)
  (h : L ≤ (3 / 2) * δ / (|t| + 2)) :
  L ^ 2 * (|t| + 2) ≤ 3 * c / 4 := by
  -- Multiply both sides by (|t| + 2) > 0
  have h1' := (mul_le_mul_of_nonneg_right h (le_of_lt hpos))
  -- Simplify the right-hand side
  have hbne : (|t| + 2) ≠ 0 := ne_of_gt hpos
  have rhs_eq : ((3 / 2) * δ / (|t| + 2)) * (|t| + 2) = (3 / 2) * δ := by
    calc
      ((3 / 2) * δ / (|t| + 2)) * (|t| + 2)
          = ((3 / 2) * δ) * ((1 / (|t| + 2)) * (|t| + 2)) := by
            simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      _ = ((3 / 2) * δ) * 1 := by
            simp [hbne]
      _ = (3 / 2) * δ := by
            ring
  have h1 : L * (|t| + 2) ≤ (3 / 2) * δ := by
    simpa [rhs_eq] using h1'
  -- Multiply both sides by L > 0
  have h2 := (mul_le_mul_of_nonneg_left h1 (le_of_lt hLpos))
  have h3 : L ^ 2 * (|t| + 2) ≤ (3 / 2) * (δ * L) := by
    simpa [pow_two, mul_left_comm, mul_assoc, mul_comm] using h2
  -- Use δ = (c/2)/L to rewrite δ * L = c / 2
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hδL : δ * L = c / 2 := by
    calc
      δ * L = ((c / 2) / L) * L := by simp [hδ]
      _ = (c / 2) * ((L⁻¹) * L) := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      _ = (c / 2) * 1 := by
        simp [hLne]
      _ = c / 2 := by simp
  have h4 : L ^ 2 * (|t| + 2) ≤ (3 / 2) * (c / 2) := by
    simpa [hδL] using h3
  -- Simplify (3/2)*(c/2) = 3*c/4
  have h5 : (3 / 2 : ℝ) * (c / 2) = 3 * c / 4 := by
    ring
  simpa [h5] using h4

lemma abs_lower_bound_sub (x y : ℝ) : |x| ≥ |y| - |x - y| := by
  -- From |y - x| ≤ |y - x|, apply the helper inequality
  have h' : |y| ≤ |x| + |y - x| := by
    have htriv : |y - x| ≤ |y - x| := le_rfl
    simpa [sub_eq_add_neg] using
      (abs_le_add_of_abs_sub_le' (a := y) (b := x) (ε := |y - x|) htriv)
  -- Rewrite |y - x| as |x - y|
  have h1 : |y| ≤ |x| + |x - y| := by simpa [abs_sub_comm] using h'
  -- Rearrange to get the desired bound
  simpa [ge_iff_le] using (sub_le_iff_le_add).2 h1

lemma abs_im_ge_T0_from_close {t : ℝ} {ρ : ℂ} {δ T0 : ℝ}
  (hclose : |ρ.im - t| ≤ 2 * δ) (hineq : |t| - 2 * δ ≥ T0) :
  T0 ≤ |ρ.im| := by
  have h1 : |ρ.im| ≥ |t| - |ρ.im - t| := by
    simpa [sub_eq_add_neg, abs_sub_comm] using (abs_lower_bound_sub ρ.im t)
  have : |ρ.im| ≥ |t| - 2 * δ := by
    exact ge_trans h1 (by
      -- from |ρ.im - t| ≤ δ/2, deduce |t| - |ρ.im - t| ≥ |t| - δ/2
      gcongr)
  exact le_trans hineq this

lemma lem_Kzetaempty :
  ∀ t : ℝ, |t| > 3 →
    Yt t (deltaz_t t) = ∅ := by
  intro t ht
  rw [Set.eq_empty_iff_forall_notMem]
  intro ρ h
  have h_norm : ‖ρ - (1 - deltaz_t t + t * Complex.I)‖ ≤ 2 * deltaz_t t := h.2
  have hi := lem_zIm3 t (deltaz_t t) ρ h_norm
  have hd := (lem_delta19.2 t (by linarith)).2
  have htri := abs_lower_bound_sub ρ.im t
  have him : 2 < |ρ.im| := by linarith
  have hre := lem_DRez6dz t ht ρ (Metric.mem_closedBall.mpr h_norm)
  exact lem_ZFRdelta ρ him (by linarith [(lem_delta19.1 ρ him).1])
    (lem_rhoYzero t _ ρ h)

lemma Yt_subset_closedBall (t : ℝ) (δ : ℝ) :
    Yt t δ ⊆ Metric.closedBall (1 - δ + t * Complex.I) (2 * δ) := by
  -- Show subset by taking an arbitrary element
  intro ρ_1 hρ_1
  -- hρ_1 tells us ρ_1 is in Yt t δ
  -- Unfold the definition of Yt
  unfold Yt at hρ_1
  -- Extract the second condition: |ρ_1 - (1 - δ + t * Complex.I)| ≤ 2 * δ
  obtain ⟨_, h_abs⟩ := hρ_1
  -- Show membership in closed ball
  rw [Metric.mem_closedBall]
  -- The distance in ℂ is given by Complex.abs
  rw [Complex.dist_eq]
  -- This is exactly our condition
  exact h_abs

lemma Yt_finite (t : ℝ) (δ : ℝ) : (Yt t δ).Finite := by
  -- Yt t δ is a subset of the closed ball
  have h_subset := Yt_subset_closedBall t δ

  -- The closed ball is compact
  let K := Metric.closedBall (1 - δ + t * Complex.I) (2 * δ)
  have h_compact : IsCompact K := closedBall_compact_complex (1 - δ + t * Complex.I) (2 * δ)

  -- The zeros of riemannZeta in this compact set are finite
  have h_zeros_finite := riemannZeta_zeros_finite_of_compact K h_compact

  -- Show that Yt t δ is a subset of {z ∈ K | riemannZeta z = 0}
  have h_sub : Yt t δ ⊆ {z ∈ K | riemannZeta z = 0} := by
    intro ρ hρ
    -- hρ tells us ρ ∈ Yt t δ
    -- From the definition of Yt, we get riemannZeta ρ = 0 and ρ is in the closed ball
    constructor
    · -- ρ is in K (the closed ball)
      exact h_subset hρ
    · -- riemannZeta ρ = 0
      unfold Yt at hρ
      exact hρ.1

  -- A subset of a finite set is finite
  exact Set.Finite.subset h_zeros_finite h_sub

/--
For any $g:\C\to\C$, if $S=\emptyset$ then
$\sum_{s\in S}g(s) = 0$
-/
lemma lem_sumempty (g : ℂ → ℂ) : (∑ s ∈ (∅ : Finset ℂ), g s) = 0 := by
  rfl

lemma lem_Ksumempty :
  ∀ t : ℝ, |t| > 3 →
    (∑ ρ_1 ∈ (Yt_finite t (deltaz_t t)).toFinset, ((analyticOrderAt riemannZeta ρ_1).toNat : ℂ) / (1 - (deltaz_t t) + t * Complex.I - ρ_1)) = 0 := by
  intro t ht
  -- Apply lem_Kzetaempty to show Yt t (deltaz_t t) = ∅
  have h_empty : Yt t (deltaz_t t) = ∅ := lem_Kzetaempty t ht
  -- Since Yt_finite is the finite proof of Yt t δ being finite, when Yt is empty, the toFinset is also empty
  have h_finset_empty : (Yt_finite t (deltaz_t t)).toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]
    exact h_empty
  -- Apply lem_sumempty
  rw [h_finset_empty]
  exact lem_sumempty _

lemma norm_div_cast_vonMangoldt (s : ℂ) :
  (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
  = (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
  funext n
  simp [norm_div, Complex.norm_real, Real.norm_eq_abs]

lemma ArithmeticFunction.summable_vonMangoldt_norm_rw {s : ℂ} :
  Summable (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
  ↔ Summable (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
  classical
  have hfun :
      (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
        = (fun n : ℕ => (|ArithmeticFunction.vonMangoldt n|) / ‖(n : ℂ) ^ s‖) := by
    funext n
    simp [norm_div, Complex.norm_real, div_eq_mul_inv]
  simp [hfun]

lemma lem_norm_cpow_nat (n : ℕ) (s : ℂ) (hn : 1 ≤ n) : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hpos : 0 < (n : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by exact_mod_cast hn)
  simpa using (Complex.norm_cpow_eq_rpow_re_of_pos (x := (n : ℝ)) hpos s)

lemma lem_vonMangoldt_nonneg (n : ℕ) : 0 ≤ (ArithmeticFunction.vonMangoldt n) := by
  simp

lemma lem_term_real_nonneg (n : ℕ) (σ : ℝ) (hσ : 1 < σ) : ∃ r ≥ (0:ℝ), ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r : ℂ) := by
  -- Define the real number r to be the real quotient
  let r : ℝ := (ArithmeticFunction.vonMangoldt n) / ((n : ℝ) ^ σ)
  refine ⟨r, ?_, ?_⟩
  · -- Show r ≥ 0 using nonnegativity of vonMangoldt and nonnegativity of the denominator
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_nonneg : 0 ≤ (n : ℝ) ^ σ := by
      simpa using (Real.rpow_nonneg hbase_nonneg σ)
    -- r = vonMangoldt n * ((n:ℝ)^σ)⁻¹ ≥ 0
    have hv_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt n) := by
      simp
    have : 0 ≤ (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ σ)⁻¹ :=
      mul_nonneg hv_nonneg (inv_nonneg.mpr hden_nonneg)
    simpa [r, div_eq_mul_inv] using this
  · -- Show the complex quotient equals (r : ℂ)
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_eq : (((n : ℝ) ^ σ : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      simpa using (Complex.ofReal_cpow (x := (n : ℝ)) (hx := hbase_nonneg) (y := σ))
    calc
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ)))
          = ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
              simp [hden_eq.symm]
      _ = (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) : ℝ) := by
              simp
      _ = (r : ℂ) := by rfl

lemma lem_tsum_norm_vonMangoldt_depends_on_Re (s : ℂ) (σ : ℝ) (hσ : σ = s.re) (hs : 1 < s.re) :
  (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖) =
  (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  classical
  -- Show pointwise equality of the summands
  have hfun : (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s)‖)
            = (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
    funext n
    by_cases h0 : n = 0
    · -- At n = 0 the numerator is zero so both sides are zero
      subst h0
      simp [ArithmeticFunction.vonMangoldt, norm_div]
    · -- For n ≥ 1, the base (n:ℂ) has argument 0, so the norm only depends on the real part
      have hn0C : (n : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.cast_ne_zero.mpr h0)
      have harg : Complex.arg (n : ℂ) = 0 := by
        have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        simp
      -- Denominator norms
      have hden_s : ‖(n : ℂ) ^ s‖ = ‖(n : ℂ)‖ ^ s.re := by
        -- general formula specialized using arg = 0
        simpa [harg, Real.exp_zero, div_one] using
          (Complex.norm_cpow_of_ne_zero (z := (n : ℂ)) (w := s) hn0C)
      have hden_σ : ‖(n : ℂ) ^ (σ : ℂ)‖ = ‖(n : ℂ)‖ ^ σ := by
        simp
      -- Conclude by rewriting both sides
      simp [norm_div, hden_s, hden_σ, hσ]
  -- Apply congruence of tsums under pointwise equality
  have htsum := congrArg (fun f : ℕ → ℝ => (∑' n, f n)) hfun
  simpa using htsum

lemma helper_LSeries_vonMangoldt_tsum (σ : ℝ) (hσ : 1 < σ) :
  (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) =
  - deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have h0 : ((fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) 0) = 0 := by simp
  simpa [LSeries, LSeries.term_def₀ (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) h0,
        Complex.cpow_neg, div_eq_mul_inv] using
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (σ : ℂ)) hs)

lemma summable_ofReal_iff {f : ℕ → ℝ} : Summable (fun n => (f n : ℂ)) ↔ Summable f := by
  simp

lemma helper_summable_of_summable_norm {u : ℕ → ℂ}
  (h : Summable (fun n => ‖u n‖)) : Summable u := by
  simpa using (Summable.of_norm (f := u) h)

lemma helper_norm_tsum_eq_tsum_norm_of_nonneg_real {u : ℕ → ℂ} {r : ℕ → ℝ}
  (h : ∀ n, u n = (r n : ℂ)) (hr : ∀ n, 0 ≤ r n) (hu : Summable u) :
  ‖(∑' n, u n)‖ = ∑' n, ‖u n‖ := by
  classical
  -- Relate the complex sum to the real sum via ofReal
  have hsum_eq_ofReal : (∑' n, (r n : ℂ)) = ((∑' n, r n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_tsum r).symm
  have hrewrite_u : ‖∑' n, u n‖ = ‖∑' n, (r n : ℂ)‖ := by
    have hfun : u = (fun n => (r n : ℂ)) := funext h
    simp [hfun]
  have hnorm_abs : ‖((∑' n, r n : ℝ) : ℂ)‖ = |∑' n, r n| := by
    simp [Real.norm_eq_abs]
  -- Compute the left side as |∑ r n|
  have hLHS : ‖∑' n, u n‖ = |∑' n, r n| := by
    simp [hrewrite_u, hsum_eq_ofReal, hnorm_abs]
  -- Since r n ≥ 0, the sum is nonnegative, so abs is redundant
  have hsum_nonneg : 0 ≤ ∑' n, r n := tsum_nonneg hr
  have habs_sum : |∑' n, r n| = ∑' n, r n := abs_of_nonneg hsum_nonneg
  -- For the RHS, rewrite termwise
  have hfunEq : (fun n => ‖u n‖) = (fun n => ‖(r n : ℂ)‖) := by
    funext n; simp [h n]
  have hfunEq2 : (fun n => ‖(r n : ℂ)‖) = (fun n => r n) := by
    funext n
    have : ‖(r n : ℂ)‖ = ‖r n‖ := by simp
    have : ‖r n‖ = |r n| := by simp
    have : |r n| = r n := abs_of_nonneg (hr n)
    simp [this]
  have hsum_norms1 : (∑' n, ‖u n‖) = ∑' n, ‖(r n : ℂ)‖ :=
    congrArg (fun f : ℕ → ℝ => ∑' n, f n) hfunEq
  have hsum_norms2 : (∑' n, ‖(r n : ℂ)‖) = ∑' n, r n :=
    congrArg (fun f : ℕ → ℝ => ∑' n, f n) hfunEq2
  have hRHS : (∑' n, ‖u n‖) = ∑' n, r n := hsum_norms1.trans hsum_norms2
  -- Conclude equality of the two sides
  calc
    ‖(∑' n, u n)‖ = |∑' n, r n| := hLHS
    _ = ∑' n, r n := habs_sum
    _ = ∑' n, ‖u n‖ := by simp [hRHS]

lemma lem_norm_logDeriv_le_tsum (s : ℂ) (hs : 1 < s.re) :
  ‖deriv riemannZeta s / riemannZeta s‖ ≤ ∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)‖ := by
  classical
  -- Define f(n) = Λ(n) as complex-valued coefficients
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  -- Summability of the L-series terms on Re s > 1
  have hsum_term : Summable (fun n : ℕ => LSeries.term f s n) := by
    simpa [f] using (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs)
  -- Hence the sum of norms is summable as well in ℂ (finite-dimensional over ℝ)
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term f s n‖) :=
    (summable_norm_iff).mpr hsum_term
  -- Identification of the L-series with the negative logarithmic derivative
  have hEq : (∑' n : ℕ, LSeries.term f s n) = - deriv riemannZeta s / riemannZeta s := by
    simpa [f] using (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs)
  -- Pointwise identification of the norm of the L-series term with the explicit quotient
  have hpoint : (fun n : ℕ => ‖LSeries.term f s n‖)
                = (fun n : ℕ => ‖f n / ((n : ℂ) ^ s)‖) := by
    funext n
    by_cases h0 : n = 0
    · -- At n = 0, both sides are 0
      subst h0
      -- Use that Λ(0) = 0 since it is a ZeroHom
      have hf0r : ArithmeticFunction.vonMangoldt 0 = 0 := by
        simp
      have hf0 : f 0 = 0 := by simp [f, hf0r]
      simp [LSeries.term, f, hf0]
    · -- For n ≠ 0, the term is exactly f n / (n^s)
      simp [LSeries.term, f, h0]
  -- Apply the inequality ‖tsum f‖ ≤ ∑ ‖f‖ and rewrite
  calc
    ‖deriv riemannZeta s / riemannZeta s‖
        = ‖- deriv riemannZeta s / riemannZeta s‖ := by simp [norm_neg]
    _ = ‖∑' n : ℕ, LSeries.term f s n‖ := by simp [hEq]
    _ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ :=
          norm_tsum_le_tsum_norm (f := fun n : ℕ => LSeries.term f s n) hsum_norm
    _ = ∑' n : ℕ, ‖f n / ((n : ℂ) ^ s)‖ := by simp [hpoint]
    _ = ∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)‖ := rfl

lemma lem_tsum_norm_vonMangoldt_depends_on_Re_cast (s : ℂ) (σ : ℝ)
  (hσ : σ = s.re) (hs : 1 < s.re) :
  (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ s)‖)
    = (∑' n : ℕ, ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  apply lem_tsum_norm_vonMangoldt_depends_on_Re <;> assumption

lemma helper_norm_neg_logDeriv_eq_tsum_norm (σ : ℝ) (hσ : 1 < σ) :
  ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ =
    (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hterm : ∀ n, LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) σ n
      = ((‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖ : ℝ) : ℂ) := by
    intro n
    obtain ⟨r, hr, h⟩ := lem_term_real_nonneg n σ hσ
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · simp only [LSeries.term_of_ne_zero h0]
      rw [h]
      simp [abs_of_nonneg hr]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  simp only [hterm]
  rw [← Complex.ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun n => norm_nonneg _)]

theorem lem_zetacenterbd :
  ∀ t : ℝ,
    ∀ σ : ℝ,
      σ ≥ 3/2 →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤
      ‖deriv riemannZeta σ / riemannZeta σ‖ := by
  intro t σ hσ
  have hs : 1 < (Complex.mk σ t).re := by show (1:ℝ) < σ; linarith
  have h := helper_norm_neg_logDeriv_eq_tsum_norm σ (by linarith)
  rw [neg_div, norm_neg] at h
  rw [h, ← lem_tsum_norm_vonMangoldt_depends_on_Re_cast _ σ rfl hs]
  exact lem_norm_logDeriv_le_tsum _ hs

lemma lem_logDerivZetalogt32 :
  ∃ C : ℝ, C > 1 ∧
  ∀ t : ℝ, |t| > 3 →
    ∀ σ : ℝ,
      σ ≥ 3/2 →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤ C := by
  obtain ⟨C0, h1, hb⟩ := Z0bound_const
  refine ⟨C0 + 2, by linarith, fun t ht σ hσ => (lem_zetacenterbd t σ hσ).trans ?_⟩
  have hZ := hb (σ - 1) (by linarith)
  have hδ : ‖(1 / ((σ - 1 : ℝ) : ℂ))‖ ≤ 2 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_iff₀ (by linarith)]
    linarith
  have hσ' : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = σ := by push_cast; ring
  rw [hσ'] at hZ
  have := norm_sub_norm_le (-logDerivZeta σ) (1 / ((σ - 1 : ℝ) : ℂ))
  simp only [logDerivZeta, norm_neg] at this hZ
  linarith

theorem thm_final_result :
  ∃ A : ℝ, A > 0 ∧ A < 1 ∧
  ∃ C : ℝ, C > 1 ∧
  ∀ t : ℝ, |t| > 3 →
    ∀ σ : ℝ,
      σ ≥ 1 - A / Real.log (abs t + 2) →
      ‖deriv riemannZeta (Complex.mk σ t) / riemannZeta (Complex.mk σ t)‖ ≤ C * (Real.log (abs t)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem_logDerivZetalogt0
  obtain ⟨C₃₂, hC₃₂_pos, hC₃₂⟩ := lem_logDerivZetalogt32
  refine ⟨zerofree_constant / 20, by linarith [zerofree_constant_pos],
    by linarith [zerofree_constant_lt_one], max C₀ C₃₂, lt_max_of_lt_left hC₀_pos, ?_⟩
  intro t ht σ hσ
  have h_eq : zerofree_constant / 20 / Real.log (abs t + 2) = deltaz_t t := by
    unfold deltaz_t deltaz
    simp [Complex.mul_I_im]
  have hlog : 1 ≤ Real.log |t| :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [lem_three_gt_e])
  have hsq : 1 ≤ Real.log |t| ^ 2 := by nlinarith
  by_cases h : σ ≥ 3/2
  · have := hC₃₂ t ht σ h
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0:ℝ) ≤ C₃₂),
      mul_le_mul_of_nonneg_right (le_max_right C₀ C₃₂) (by linarith : (0:ℝ) ≤ Real.log |t| ^ 2)]
  · have h_conditions : 1 - deltaz_t t ≤ σ ∧ σ ≤ 3/2 ∧ t = t :=
      ⟨by rw [← h_eq]; exact hσ, by linarith, rfl⟩
    have := hC₀ t ht ⟨σ, t⟩ h_conditions
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₀ C₃₂) (sq_nonneg (Real.log |t|))]


lemma ZetaZeroFree_p :
    ∃ (A : ℝ) (_ : A ∈ Set.Ioc 0 (1 / 2)),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Set.Ico (1 - A / Real.log |t| ^ 1) 1),
    riemannZeta (σ + t * Complex.I) ≠ 0 := by
  obtain ⟨c, hc_pos, hc_lt_one, hbound⟩ := zerofree
  refine ⟨min (1/2) (c/2), ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩, ?_⟩
  intro σ t ht hσ hzero
  set A := min (1/2 : ℝ) (c/2)
  have hA1 : A ≤ 1/2 := min_le_left _ _
  have hA2 : A ≤ c/2 := min_le_right _ _
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 := Real.log_two_gt_d9
  have hLpos : 0 < Real.log |t| := by linarith
  have hLp_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith)
  have hLp : Real.log (|t| + 2) < 2 * Real.log |t| := by
    have := Real.log_lt_log (by linarith : (0:ℝ) < |t| + 2)
      (show |t| + 2 < |t| ^ 2 by nlinarith)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h1 : A / Real.log |t| ≤ c / 2 / Real.log |t| :=
    div_le_div_of_nonneg_right hA2 hLpos.le
  have h2 : c / 2 / Real.log |t| < c / Real.log (|t| + 2) := by
    rw [div_div]; exact div_lt_div_of_pos_left hc_pos hLp_pos hLp
  have h3 : A / Real.log |t| ≤ 1 / 2 / Real.log |t| :=
    div_le_div_of_nonneg_right hA1 hLpos.le
  have h4 : 1 / 2 / Real.log |t| < 1 := by rw [div_lt_one hLpos]; linarith
  have hlow := hσ.1
  rw [pow_one] at hlow
  have hσpos : 0 < σ := by linarith
  have hs : (⟨σ, t⟩ : ℂ) ∈ zeroZ := by
    have : riemannZeta ⟨σ, t⟩ = 0 := by simpa [Complex.mk_eq_add_mul_I] using hzero
    simpa [zeroZ] using this
  have : σ ≤ 1 - c / Real.log (|t| + 2) :=
    hbound ⟨σ, t⟩ ⟨hs, hσpos, hσ.2⟩ (show 2 < |t| by linarith)
  linarith

open Set Function Filter Complex Real
lemma LogDerivZetaBndUnif2 :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ 1)), ‖(deriv riemannZeta) (σ + t * Complex.I) / riemannZeta (σ + t * Complex.I)‖ ≤
      C * Real.log |t| ^ 2 := by
  obtain ⟨c, hc, hc2, K, hK, hfinal⟩ := thm_final_result
  refine ⟨min (1/2 : ℝ) (c/2), ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩, K,
    by linarith, ?_⟩
  intro σ t ht hσ
  have h_eq : (σ : ℂ) + t * Complex.I = Complex.mk σ t := by
    rw [Complex.mk_eq_add_mul_I]
  rw [h_eq]
  apply hfinal t ht σ
  simp only [Set.mem_Ici, pow_one] at hσ
  have hL : 0 < Real.log |t| := Real.log_pos (by linarith)
  have hL'pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith)
  have hsq : Real.log (|t| ^ 2) = 2 * Real.log |t| := by simp
  have hL' : Real.log (|t| + 2) < 2 * Real.log |t| := by
    rw [← hsq]; exact Real.log_lt_log (by positivity) (by nlinarith)
  have h1 : min (1/2 : ℝ) (c/2) / Real.log |t| ≤ (c/2) / Real.log |t| :=
    div_le_div_of_nonneg_right (min_le_right _ _) hL.le
  have h2 : (c/2) / Real.log |t| < c / Real.log (|t| + 2) := by
    rw [div_div]
    first
      | exact div_lt_div_of_pos_left hc hL'pos hL'
      | gcongr
  linarith

#print axioms ZetaZeroFree_p
#print axioms LogDerivZetaBndUnif2
