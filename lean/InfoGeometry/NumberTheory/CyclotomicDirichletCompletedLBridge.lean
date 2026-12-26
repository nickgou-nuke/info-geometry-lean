/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.NumberTheory.GaloisGroupsAndRiemannHypotheses
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Constructive Cyclotomic–Dirichlet `CompletedArtinLSystem` & Critical-Strip Localization

This module upgrades the abstract `CompletedArtinLSystem` interface in
`InfoGeometry.NumberTheory.GaloisGroupsAndRiemannHypotheses` from an assumption-carrying
structure to a **constructively instantiated** theorem for every primitive Dirichlet
character `χ : DirichletCharacter ℂ N` (and hence every cyclotomic Galois character
via `galoisToDirichlet`):

1. **Global Conjugation Symmetry (`completedLFunction_inv_conj`)**:
   `DirichletCharacter.completedLFunction χ⁻¹ (star s) = star (DirichletCharacter.completedLFunction χ s)`
   for all `s : ℂ` and every primitive `χ` (proved via `completedRiemannZeta_conj` for `N = 1`
   and via `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` from `1 < s.re` for `N ≠ 1`).
2. **Symmetric Conductor Normalization (`symCompletedL`)**:
   `symCompletedL χ s := (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s`,
   satisfying both `symCompletedL_one_sub` and `symCompletedL_schwarz_dual`, yielding a
   constructive `dirichletCompletedArtinLSystem hχ : CompletedArtinLSystem`.
3. **Unconditional Critical-Strip Localization (`completedLFunction_zero_in_criticalStrip`)**:
   Every zero of `completedLFunction χ s` (with `s ≠ 0, 1` when `N = 1`) satisfies
   `0 < s.re ∧ s.re < 1` and is paired with `1 - star s`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.NumberTheory.CyclotomicDirichletCompletedLBridge

open Complex DirichletCharacter Filter Topology
open scoped BigOperators
open GaloisGroupsAndRiemannHypotheses

private theorem dirichletChar_inv_apply_nat {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ⁻¹ (n : ZMod N) = star (χ (n : ZMod N)) := by
  by_cases hu : IsUnit (n : ZMod N)
  · let u := hu.unit
    have hu_eq : ((u : (ZMod N)ˣ) : ZMod N) = (n : ZMod N) := hu.unit_spec
    have h1 : χ 1 = 1 := map_one χ
    have hnorm : ‖χ (u : ZMod N)‖ = 1 :=
      (dirichletChar_unit_norm_and_conj N χ u h1).1
    have hne : χ (u : ZMod N) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    have hconj_mul : star (χ (u : ZMod N)) * χ (u : ZMod N) = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, hnorm]
      simp
    have hmul : χ⁻¹ (u : ZMod N) * χ (u : ZMod N) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    rw [← hu_eq]
    exact mul_right_cancel₀ hne (hmul.trans hconj_mul.symm)
  · have hz1 : χ (n : ZMod N) = 0 := MulChar.map_nonunit χ hu
    have hz2 : χ⁻¹ (n : ZMod N) = 0 := MulChar.map_nonunit χ⁻¹ hu
    simp [hz1, hz2]

private theorem dirichletChar_inv_even_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : χ⁻¹.Even ↔ χ.Even := by
  have hev : ∀ ψ : DirichletCharacter ℂ N, ψ.Even ↔ ψ (-1) = 1 := fun _ => Iff.rfl
  rw [hev, hev]
  have hmul : (χ⁻¹ * χ) (-1) = 1 := by
    rw [inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  rw [MulChar.mul_apply] at hmul
  constructor
  · intro h
    rw [h, one_mul] at hmul
    exact hmul
  · intro h
    rw [h, mul_one] at hmul
    exact hmul

private theorem gammaFactor_inv_conj {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ⁻¹.gammaFactor (star s) = star (χ.gammaFactor s) := by
  unfold DirichletCharacter.gammaFactor
  by_cases he : χ.Even
  · have he' : χ⁻¹.Even := (dirichletChar_inv_even_iff χ).mpr he
    simp only [he, he', ↓reduceIte]
    exact Complex.Gammaℝ_conj s
  · have he' : ¬ χ⁻¹.Even := fun h => he ((dirichletChar_inv_even_iff χ).mp h)
    simp only [he, he', ↓reduceIte]
    have hstar : star s + 1 = star (s + 1) := by simp
    rw [hstar]
    exact Complex.Gammaℝ_conj (s + 1)

private theorem lSeries_dirichlet_inv_conj {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun n => χ⁻¹ (n : ZMod N)) (star s) =
      star (LSeries (fun n => χ (n : ZMod N)) s) := by
  rw [LSeries, LSeries, RCLike.star_def, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte, map_div₀]
    rw [dirichletChar_inv_apply_nat χ n, RCLike.star_def]
    congr 1
    have harg : (n : ℂ).arg = 0 := by simp
    have hconj := Complex.conj_cpow (n : ℂ) s (by rw [harg]; positivity)
    rw [Complex.conj_natCast] at hconj
    have h2 := congrArg (starRingEnd ℂ) hconj
    simpa [Complex.conj_conj] using h2.symm

private theorem completedLFunction_inv_conj_gt {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) {z : ℂ} (hz : 1 < z.re) :
    star (completedLFunction χ (star z)) = completedLFunction χ⁻¹ z := by
  have hz_pos : 0 < z.re := by linarith only [hz]
  have hz_star : 1 < (star z).re := by simpa using hz
  have hz_star_pos : 0 < (star z).re := by linarith only [hz_star]
  have hG_eq : completedLFunction χ⁻¹ z =
      LSeries (fun n => χ⁻¹ (n : ZMod N)) z * χ⁻¹.gammaFactor z := by
    have hL := LFunction_eq_LSeries χ⁻¹ hz
    have hD := LFunction_eq_completed_div_gammaFactor χ⁻¹ z (.inr hN)
    have hgnz : χ⁻¹.gammaFactor z ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Gammaℝ_ne_zero_of_re_pos hz_pos
      · exact Gammaℝ_ne_zero_of_re_pos (by simp [Complex.add_re]; linarith only [hz_pos])
    rw [← hL, hD, div_mul_cancel₀ _ hgnz]
  have hF_eq : completedLFunction χ (star z) =
      LSeries (fun n => χ (n : ZMod N)) (star z) * χ.gammaFactor (star z) := by
    have hL := LFunction_eq_LSeries χ hz_star
    have hD := LFunction_eq_completed_div_gammaFactor χ (star z) (.inr hN)
    have hgnz : χ.gammaFactor (star z) ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Gammaℝ_ne_zero_of_re_pos hz_star_pos
      · exact Gammaℝ_ne_zero_of_re_pos (by simp [Complex.add_re]; linarith only [hz_pos])
    rw [← hL, hD, div_mul_cancel₀ _ hgnz]
  rw [hF_eq, hG_eq, RCLike.star_def, map_mul]
  have hl : star (LSeries (fun n => χ (n : ZMod N)) (star z)) =
      LSeries (fun n => χ⁻¹ (n : ZMod N)) z := by
    have hls := lSeries_dirichlet_inv_conj χ (star z)
    rw [star_involutive] at hls
    exact hls.symm
  have hg : star (χ.gammaFactor (star z)) = χ⁻¹.gammaFactor z := by
    have hgs := gammaFactor_inv_conj χ (star z)
    rw [star_involutive] at hgs
    exact hgs.symm
  change star (LSeries (fun n => χ (n : ZMod N)) (star z)) * star (χ.gammaFactor (star z)) =
    LSeries (fun n => χ⁻¹ (n : ZMod N)) z * χ⁻¹.gammaFactor z
  rw [hl, hg]

/-- **Global conjugation symmetry** of the completed Dirichlet L-function for every
primitive character `χ` (resolving Mathlib's `completedLFunction_conj` for primitive characters). -/
theorem completedLFunction_inv_conj {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    completedLFunction χ⁻¹ (star s) = star (completedLFunction χ s) := by
  rcases eq_or_ne N 1 with rfl | hN
  · have hχ1 : χ = 1 := Subsingleton.elim _ _
    subst hχ1
    simp only [inv_one, completedLFunction_modOne_eq]
    exact completedRiemannZeta_conj s
  · have hχne : χ ≠ 1 := by
      intro h
      apply hN
      rw [IsPrimitive, h, conductor_one] at hχ
      exact hχ.symm
    have hχ0 : χ 0 = 0 := χ.map_zero' hN
    have hχinv0 : χ⁻¹ 0 = 0 := χ⁻¹.map_zero' hN
    have hχsum : ∑ j, χ j = 0 := χ.sum_eq_zero_of_ne_one hχne
    have hχinvsum : ∑ j, χ⁻¹ j = 0 :=
      χ⁻¹.sum_eq_zero_of_ne_one (fun h => hχne (inv_eq_one.mp h))
    have hF_diff : Differentiable ℂ (fun z => star (completedLFunction χ (star z))) := by
      intro z
      have hd : DifferentiableAt ℂ (completedLFunction χ) (star z) :=
        ZMod.differentiable_completedLFunction hχ0 hχsum (star z)
      have hd' := hd.conj_conj
      change DifferentiableAt ℂ (fun w => (starRingEnd ℂ) (completedLFunction χ ((starRingEnd ℂ) w)))
        ((starRingEnd ℂ) ((starRingEnd ℂ) z)) at hd'
      rwa [Complex.conj_conj] at hd'
    have hG_diff : Differentiable ℂ (fun z => completedLFunction χ⁻¹ z) :=
      ZMod.differentiable_completedLFunction hχinv0 hχinvsum
    have hF_an : AnalyticOnNhd ℂ (fun z => star (completedLFunction χ (star z))) Set.univ :=
      DifferentiableOn.analyticOnNhd hF_diff.differentiableOn isOpen_univ
    have hG_an : AnalyticOnNhd ℂ (fun z => completedLFunction χ⁻¹ z) Set.univ :=
      DifferentiableOn.analyticOnNhd hG_diff.differentiableOn isOpen_univ
    have heq : Set.EqOn (fun z => star (completedLFunction χ (star z)))
        (fun z => completedLFunction χ⁻¹ z) Set.univ :=
      hF_an.eqOn_of_preconnected_of_eventuallyEq
        hG_an isPreconnected_univ (Set.mem_univ (2 : ℂ))
        (Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
          fun z hz => completedLFunction_inv_conj_gt hN (by simpa using hz))
    have hres := heq (Set.mem_univ (star s))
    dsimp only at hres
    rw [star_involutive s] at hres
    exact hres.symm

/-- Symmetric conductor-normalized completed Dirichlet L-function:
`Λ_sym(χ, s) = N^{s/2} * Λ(χ, s)`. -/
def symCompletedL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * completedLFunction χ s

theorem symCompletedL_one_sub {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    symCompletedL χ (1 - s) = rootNumber χ * symCompletedL χ⁻¹ s := by
  unfold symCompletedL
  rw [hχ.completedLFunction_one_sub s]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpow : (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) = (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1
    ring
  calc
    (N : ℂ) ^ ((1 - s) / 2) * ((N : ℂ) ^ (s - 1 / 2) * rootNumber χ * completedLFunction χ⁻¹ s)
        = ((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) *
            (rootNumber χ * completedLFunction χ⁻¹ s) := by ring
    _ = (N : ℂ) ^ (s / 2) * (rootNumber χ * completedLFunction χ⁻¹ s) := by rw [hpow]
    _ = rootNumber χ * ((N : ℂ) ^ (s / 2) * completedLFunction χ⁻¹ s) := by ring

theorem symCompletedL_schwarz_dual {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    symCompletedL χ⁻¹ (star s) = star (symCompletedL χ s) := by
  unfold symCompletedL
  rw [completedLFunction_inv_conj hχ s, RCLike.star_def, map_mul]
  congr 1
  have harg : (N : ℂ).arg = 0 := by simp
  have hcpow := Complex.conj_cpow (N : ℂ) (s / 2) (by rw [harg]; positivity)
  rw [Complex.conj_natCast] at hcpow
  have h2 := congrArg (starRingEnd ℂ) hcpow
  simpa [RCLike.star_def, map_div₀, map_ofNat, Complex.conj_conj] using h2.symm

/-- **Constructive `CompletedArtinLSystem` realization** for every primitive Dirichlet
character `χ` (and hence every cyclotomic 1-dimensional Galois character). -/
def dirichletCompletedArtinLSystem {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) : CompletedArtinLSystem where
  Λ := symCompletedL χ
  Λdual := symCompletedL χ⁻¹
  rootNumber := rootNumber χ
  rootNumber_unit := norm_rootNumber hχ
  functional_eq := symCompletedL_one_sub hχ
  schwarz_dual := symCompletedL_schwarz_dual hχ

theorem dirichlet_completedL_norm_criticalMirror {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    ‖symCompletedL χ (criticalMirror s)‖ = ‖symCompletedL χ s‖ :=
  (completedArtinL_potential_symmetric_and_zero_mirror
    (dirichletCompletedArtinLSystem hχ) s).1

theorem dirichlet_completedL_zero_mirror {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    symCompletedL χ s = 0 ↔ symCompletedL χ (criticalMirror s) = 0 :=
  (completedArtinL_potential_symmetric_and_zero_mirror
    (dirichletCompletedArtinLSystem hχ) s).2.1

theorem dirichlet_hardyZ_real_on_criticalLine {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {θ : ℝ}
    (hphase : Complex.exp (2 * (θ : ℂ) * Complex.I) = rootNumber χ) (t : ℝ) :
    (Complex.exp (-((θ : ℂ) * Complex.I)) *
      symCompletedL χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = 0 :=
  completedArtinL_hardyZ_real_on_criticalLine (dirichletCompletedArtinLSystem hχ) hphase t

/-- **Unconditional critical-strip localization** for zeros of primitive completed
Dirichlet L-functions: every zero of `completedLFunction χ` (outside `s = 0, 1` when `N = 1`)
lies strictly in `0 < s.re < 1`. -/
theorem completedLFunction_zero_in_criticalStrip {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hz : completedLFunction χ s = 0)
    (hs1 : χ ≠ 1 ∨ s ≠ 1) (hs0 : χ ≠ 1 ∨ s ≠ 0) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact completedLFunction_ne_zero_of_one_le_re χ hs1 hge hz
  have hgt0 : 0 < s.re := by
    by_contra hle
    push Not at hle
    have h1_re : 1 ≤ (1 - s).re := by
      simp only [sub_re, one_re]
      linarith
    have hinv_ne1 : χ⁻¹ ≠ 1 ∨ 1 - s ≠ 1 := by
      rcases hs0 with h | h
      · exact .inl (fun heq => h (inv_eq_one.mp heq))
      · exact .inr (fun heq => h (by linear_combination -heq))
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    have h1s : 1 - (1 - s) = s := by ring
    rw [h1s] at hfe
    have hnz : completedLFunction χ⁻¹ (1 - s) ≠ 0 :=
      completedLFunction_ne_zero_of_one_le_re χ⁻¹ hinv_ne1 h1_re
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hcpow : (N : ℂ) ^ (1 - s - 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl hN)
    rw [hz] at hfe
    exact absurd hfe.symm (mul_ne_zero (mul_ne_zero hcpow (rootNumber_ne_zero hχ)) hnz)
  exact ⟨hgt0, hlt1⟩

end InfoGeometry.NumberTheory.CyclotomicDirichletCompletedLBridge
