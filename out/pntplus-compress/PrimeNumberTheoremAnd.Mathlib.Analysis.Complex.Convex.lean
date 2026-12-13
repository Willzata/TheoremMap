/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Convex

/-!
# Path-connected half-planes

This file proves that a right half-plane remains path-connected after removing one point.
The lemma is used to choose logarithms on punctured half-planes in complex-analysis arguments.
-/

@[expose] public section

namespace Complex

theorem isPathConnected_halfSpace_re_gt_diff_singleton (a : ℝ) (p : ℂ) (hp : a < p.re) :
    IsPathConnected ({z : ℂ | a < z.re} \ ({p} : Set ℂ)) := by
  let S1 : Set ℂ := {z | a < z.re} ∩ {z | z.im < p.im}
  let S2 : Set ℂ := {z | a < z.re} ∩ {z | z.re < p.re}
  let S3 : Set ℂ := {z | a < z.re} ∩ {z | p.im < z.im}
  let S4 : Set ℂ := {z | p.re < z.re}
  have m1 : (⟨(a + p.re) / 2, p.im - 1⟩ : ℂ) ∈ S1 ∩ S2 := by
    simp only [S1, S2, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have m2 : (⟨p.re + 1, p.im - 1⟩ : ℂ) ∈ S1 ∩ S4 := by
    simp only [S1, S4, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have m3 : (⟨p.re + 1, p.im + 1⟩ : ℂ) ∈ S3 ∩ S4 := by
    simp only [S3, S4, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have h1 : IsPathConnected S1 :=
    ((convex_halfSpace_re_gt a).inter (convex_halfSpace_im_lt p.im)).isPathConnected ⟨_, m1.1⟩
  have h2 : IsPathConnected S2 :=
    ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt p.re)).isPathConnected ⟨_, m1.2⟩
  have h3 : IsPathConnected S3 :=
    ((convex_halfSpace_re_gt a).inter (convex_halfSpace_im_gt p.im)).isPathConnected ⟨_, m3.1⟩
  have h4 : IsPathConnected S4 := (convex_halfSpace_re_gt p.re).isPathConnected ⟨_, m3.2⟩
  have hU := (h1.union h2 ⟨_, m1⟩).union (h3.union h4 ⟨_, m3⟩)
    ⟨_, Or.inl m2.1, Or.inr m2.2⟩
  convert hU using 1
  ext z
  simp only [S1, S2, S3, S4, Set.mem_diff, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hne⟩
    rcases lt_trichotomy z.re p.re with h | h | h
    · tauto
    · rcases lt_trichotomy z.im p.im with h' | h' | h'
      · tauto
      · exact absurd (Complex.ext h h') hne
      · tauto
    · tauto
  · rintro ((⟨hz, h⟩ | ⟨hz, h⟩) | (⟨hz, h⟩ | h))
    all_goals
      refine ⟨by linarith, ?_⟩
      rintro rfl
      linarith


end Complex
