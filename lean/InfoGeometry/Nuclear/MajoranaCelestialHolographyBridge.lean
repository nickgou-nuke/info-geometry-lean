/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
import InfoGeometry.Algebra.TwoSheetDeWittPeirceProjectiveBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.DeWittPeirceChiralBridge
import InfoGeometry.Analysis.BipolarFundamentalMonodromy

/-!
# Majorana Celestial Holography Bridge

Unifies the complex-analytic Majorana star / de Rham / logarithmic monodromy layer
(`PuncturedCelestialDeRhamMonodromy`), the two-sheet Bloch–Peirce and projective ray
invariance layer (`TwoSheetDeWittPeirceProjectiveBridge`), general degree-`n` Vieta
constellation reconstruction and `SU(2)` Möbius covariance (`MajoranaSpinCoherentVietaBridge`),
the 5-graded tripotent degenerate limit (`FiveGradedSplit55TripotentAndSuperPoincare`),
relativistic Nambu–Dirac / doubled-real Krein RHB splits (`RelativisticNambuPeirceKreinRHB`),
Peirce–DeWitt sheet-swap holonomy (`DeWittPeirceChiralBridge`), and the native exponential
fundamental-group monodromy representation (`BipolarFundamentalMonodromy`).

## Main Results
1. **Degenerate Tripotent Limit (`P0 = 0`)**:
   - `tripotentFrame_to_chiralPeirceSystem` and `tripotentFrame_to_chiralPeirceSystem_grades`:
     any `TripotentFrame A` with `F.Pp + F.Pm = 1` (`F.P0 = 0`) induces a `ChiralPeirceSystem A`
     with `gradeP1 = 0`, `gradeM1 = 0`, `grade0 = body`, and `gradeP2 + gradeM2 = soul`.
2. **General Degree-`n` Vieta & Spin-Coherent Logarithmic 1-Forms**:
   - `majoranaPoly_vietaKet_logDeriv`, `majoranaPoly_vietaKet_circleIntegral`,
     `majoranaPoly_spin1_vieta_logDeriv`, `majoranaPoly_spin1_vieta_circleIntegral`,
     `majoranaPoly_spinCoherent_logDeriv`, `majoranaPoly_spinCoherent_circleIntegral`,
     and `majoranaPoly_projectiveSpace_ray_logDeriv_invariant`.
3. **`SU(2)` Möbius Bloch–Peirce Covariance & Stereographic Identification**:
   - `mobiusSU2_blochPeirce_covariance`, `mobiusSU2_blochPeirceCP1_covariance`,
     `blochPeirce_grading_matches_stereoS2_and_blochVec`, and
     `blochPeirceHom_grading_matches_blochVec`.
4. **Relativistic Nambu–Dirac & Doubled-Real Krein Two-Sheet Splits**:
   - `diracBeta4_chiralPeirce`, `nambuTauZ4_chiralPeirce`, `rhb_even_odd_pairing_in_body_soul`,
     `rhbBlock4_nambu_body_soul`, `kreinEtaConj_twoSheet_chiralPeirce`, and
     `parakahler_swaps_krein_sheets`.
5. **Fundamental-Group Monodromy & Holographic Projective Nucleus Synthesis**:
   - `expMonodromy_majorana_loop_bridge` and `holographic_projective_nucleus_summary`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.MajoranaCelestialHolographyBridge

open Complex Matrix
open scoped BigOperators ComplexConjugate Matrix
open InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
open InfoGeometry.Algebra.TwoSheetDeWittPeirceProjectiveBridge
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Algebra.PeirceDeWittChiralSplit
open InfoGeometry.Algebra.DeWittPeirceChiralBridge
open InfoGeometry.Analysis.BipolarFundamentalMonodromy
open InfoGeometry.QuantumGeometry.Projective

section NoncommWitnesses

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` for T16 completeness. -/
theorem celestial_matrix2_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit noncommutativity witness on `Matrix (Fin 4) (Fin 4) A` for T16 completeness. -/
theorem celestial_matrix4_noncomm_witness {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 4) (Fin 4) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) A => M 0 2) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h02

end NoncommWitnesses

section DegenerateTripotentLimit

/-- In a `TripotentFrame A`, the middle idempotent `F.P0` vanishes if and only if
`F.Pp + F.Pm = 1`. -/
theorem tripotentFrame_P0_eq_zero_iff {A : Type*} [Ring A] (F : TripotentFrame A) :
    F.P0 = 0 ↔ F.Pp + F.Pm = 1 := by
  unfold TripotentFrame.P0
  constructor
  · intro h
    calc
      F.Pp + F.Pm = 1 - (1 - F.Pp - F.Pm) := by noncomm_ring
      _ = 1 - 0 := by rw [h]
      _ = 1 := by noncomm_ring
  · intro h
    calc
      1 - F.Pp - F.Pm = 1 - (F.Pp + F.Pm) := by noncomm_ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1

/-- Any `TripotentFrame A` satisfying `F.Pp + F.Pm = 1` (`P0 = 0` limit) induces a
`ChiralPeirceSystem A` with `PL = F.Pp` and `PR = F.Pm`. -/
@[instance_reducible]
def tripotentFrame_to_chiralPeirceSystem {A : Type*} [Ring A] (F : TripotentFrame A)
    (hsum : F.Pp + F.Pm = 1) : ChiralPeirceSystem A where
  PL := F.Pp
  PR := F.Pm
  h_PL_sq := F.hpp
  h_PR_sq := F.hmm
  h_sum := hsum
  h_PL_PR := F.hpm

@[simp]
lemma tripotentFrame_to_chiralPeirceSystem_PL {A : Type*} [Ring A] (F : TripotentFrame A)
    (hsum : F.Pp + F.Pm = 1) :
    (tripotentFrame_to_chiralPeirceSystem F hsum).PL = F.Pp := rfl

@[simp]
lemma tripotentFrame_to_chiralPeirceSystem_PR {A : Type*} [Ring A] (F : TripotentFrame A)
    (hsum : F.Pp + F.Pm = 1) :
    (tripotentFrame_to_chiralPeirceSystem F hsum).PR = F.Pm := rfl

/-- Conversely, every `ChiralPeirceSystem A` embeds as a `TripotentFrame A` with `P0 = 0`. -/
def chiralPeirceSystem_to_tripotentFrame {A : Type*} [Ring A] (S : ChiralPeirceSystem A) :
    TripotentFrame A where
  Pp := S.PL
  Pm := S.PR
  hpp := S.h_PL_sq
  hmm := S.h_PR_sq
  hpm := S.h_PL_PR
  hmp := @PR_PL_ortho A _ S

/-- In the `P0 = 0` (`F.Pp + F.Pm = 1`) limit of a `TripotentFrame A`, the 5-graded
decomposition collapses to the two-sheet DeWitt–Peirce split: `gradeP1 = 0`, `gradeM1 = 0`,
`grade0 = body`, `gradeP2 = soul_LR`, `gradeM2 = soul_RL`, `gradeP2 + gradeM2 = soul`, and
`F.J = G` with `F.J² = 1`. -/
theorem tripotentFrame_to_chiralPeirceSystem_grades {A : Type*} [Ring A]
    (F : TripotentFrame A) (hsum : F.Pp + F.Pm = 1) (X : A) :
    let S := tripotentFrame_to_chiralPeirceSystem F hsum
    F.P0 = 0 ∧
    F.J = G (S := S) ∧
    F.J * F.J = 1 ∧
    F.gradeP1 X = 0 ∧
    F.gradeM1 X = 0 ∧
    F.grade0 X = body (S := S) X ∧
    F.gradeP2 X = soul_LR (S := S) X ∧
    F.gradeM2 X = soul_RL (S := S) X ∧
    F.gradeP2 X + F.gradeM2 X = soul (S := S) X := by
  intro S
  have hP0 : F.P0 = 0 := (tripotentFrame_P0_eq_zero_iff F).mpr hsum
  have hJ : F.J = G (S := S) := rfl
  refine ⟨hP0, hJ, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [hJ]
    exact G_sq (S := S)
  · simp [TripotentFrame.gradeP1, hP0]
  · simp [TripotentFrame.gradeM1, hP0]
  · simp [TripotentFrame.grade0, body, S, hP0]

end DegenerateTripotentLimit

section VietaAndSpinCoherentLogDeriv

/-- General degree-`n` Vieta polynomial `majoranaPoly n (vietaKet n r)` equals
`majoranaStarPoly 1 r`. -/
theorem majoranaPoly_vietaKet_eq_majoranaStarPoly (n : ℕ) (r : Fin n → ℂ) :
    majoranaPoly n (vietaKet n r) = majoranaStarPoly 1 r := by
  ext z
  rw [majoranaPoly_vietaKet, majoranaStarPoly, one_mul]

/-- Scalar-scaled Vieta ket `c • vietaKet n r` reproduces `majoranaStarPoly c r`. -/
theorem majoranaPoly_smul_vietaKet_eq_majoranaStarPoly (n : ℕ) (c : ℂ) (r : Fin n → ℂ) :
    majoranaPoly n (c • vietaKet n r) = majoranaStarPoly c r := by
  ext z
  unfold majoranaPoly majoranaStarPoly
  have hlin :
      (∑ k : Fin (n + 1),
          (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * (c * vietaKet n r k) *
            z ^ (n - k.val)) =
        c * ∑ k : Fin (n + 1),
          (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * vietaKet n r k *
            z ^ (n - k.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  change c * majoranaPoly n (vietaKet n r) z = c * ∏ m : Fin n, (z - r m)
  rw [majoranaPoly_vietaKet]

/-- **General Degree-`n` Vieta Logarithmic Derivative**:
away from the Majorana roots `r : Fin n → ℂ`,
`logDeriv (majoranaPoly n (vietaKet n r)) z = ∑ m, (z - r m)⁻¹`. -/
theorem majoranaPoly_vietaKet_logDeriv (n : ℕ) (r : Fin n → ℂ) (z : ℂ)
    (hz : ∀ m : Fin n, z ≠ r m) :
    logDeriv (majoranaPoly n (vietaKet n r)) z = ∑ m : Fin n, (z - r m)⁻¹ := by
  rw [majoranaPoly_vietaKet_eq_majoranaStarPoly]
  exact logDeriv_majoranaStarPoly 1 one_ne_zero r z hz

open Classical in
/-- **General Degree-`n` Vieta Circle Integral Period**:
for any circle `C(c, R)` (`0 ≤ R`) avoiding the roots `r`, the contour integral of
`logDeriv (majoranaPoly n (vietaKet n r))` equals `2πi` times the enclosed root count. -/
theorem majoranaPoly_vietaKet_circleIntegral (n : ℕ) (r : Fin n → ℂ) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (havoid : ∀ m : Fin n, r m ∉ Metric.sphere c R) :
    (∮ z in C(c, R), logDeriv (majoranaPoly n (vietaKet n r)) z) =
      2 * Real.pi * Complex.I *
        ((Finset.univ.filter (fun m : Fin n => r m ∈ Metric.ball c R)).card : ℂ) := by
  rw [majoranaPoly_vietaKet_eq_majoranaStarPoly]
  exact circleIntegral_logDeriv_majoranaStarPoly 1 one_ne_zero r c hR havoid

/-- **Spin-1 Vieta Logarithmic Derivative Corollary** via `majoranaPoly_spin1_vieta`. -/
theorem majoranaPoly_spin1_vieta_logDeriv (r₁ r₂ z : ℂ) (hz₁ : z ≠ r₁) (hz₂ : z ≠ r₂) :
    logDeriv (majoranaPoly 2 (spin1VietaKet r₁ r₂)) z = (z - r₁)⁻¹ + (z - r₂)⁻¹ := by
  have hfun : majoranaPoly 2 (spin1VietaKet r₁ r₂) = majoranaStarPoly 1 ![r₁, r₂] := by
    ext w
    rw [majoranaPoly_spin1_vieta, majoranaStarPoly, one_mul, Fin.prod_univ_two]
    rfl
  rw [hfun, logDeriv_majoranaStarPoly 1 one_ne_zero ![r₁, r₂] z]
  · simp [Fin.sum_univ_two]
  · intro m
    fin_cases m
    · exact hz₁
    · exact hz₂

open Classical in
/-- **Spin-1 Vieta Circle Integral Corollary** via `majoranaPoly_spin1_vieta`. -/
theorem majoranaPoly_spin1_vieta_circleIntegral (r₁ r₂ c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h₁ : r₁ ∉ Metric.sphere c R) (h₂ : r₂ ∉ Metric.sphere c R) :
    (∮ z in C(c, R), logDeriv (majoranaPoly 2 (spin1VietaKet r₁ r₂)) z) =
      2 * Real.pi * Complex.I *
        ((if r₁ ∈ Metric.ball c R then (1 : ℂ) else 0) +
          (if r₂ ∈ Metric.ball c R then (1 : ℂ) else 0)) := by
  have hfun : majoranaPoly 2 (spin1VietaKet r₁ r₂) = majoranaStarPoly 1 ![r₁, r₂] := by
    ext w
    rw [majoranaPoly_spin1_vieta, majoranaStarPoly, one_mul, Fin.prod_univ_two]
    rfl
  have havoid : ∀ m : Fin 2, (![r₁, r₂] : Fin 2 → ℂ) m ∉ Metric.sphere c R := by
    intro m
    fin_cases m
    · exact h₁
    · exact h₂
  rw [hfun, circleIntegral_logDeriv_majoranaStarPoly 1 one_ne_zero ![r₁, r₂] c hR havoid]
  have hcard :
      ((Finset.univ.filter (fun m : Fin 2 => (![r₁, r₂] : Fin 2 → ℂ) m ∈ Metric.ball c R)).card : ℂ) =
        (if r₁ ∈ Metric.ball c R then (1 : ℂ) else 0) +
          (if r₂ ∈ Metric.ball c R then (1 : ℂ) else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp
  rw [hcard]

/-- **Spin-Coherent Logarithmic Derivative**:
for `spinCoherentUnnorm n α`, `logDeriv (majoranaPoly n (spinCoherentUnnorm n α)) z = n / (z - α)`
for all `z ≠ α`. -/
theorem majoranaPoly_spinCoherent_logDeriv (n : ℕ) (α z : ℂ) (hz : z ≠ α) :
    logDeriv (majoranaPoly n (spinCoherentUnnorm n α)) z = (n : ℂ) * (z - α)⁻¹ := by
  rw [← vietaKet_const n α, majoranaPoly_vietaKet_logDeriv n (fun _ => α) z (fun _ => hz)]
  simp [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- **Spin-Coherent Circle Integral Period**:
for any circle `C(c, R)` (`0 ≤ R`) avoiding `α`, the contour integral of
`logDeriv (majoranaPoly n (spinCoherentUnnorm n α))` is `2πi n` when `α ∈ ball c R` and `0`
otherwise. -/
theorem majoranaPoly_spinCoherent_circleIntegral (n : ℕ) (α c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (havoid : α ∉ Metric.sphere c R) :
    (∮ z in C(c, R), logDeriv (majoranaPoly n (spinCoherentUnnorm n α)) z) =
      if α ∈ Metric.ball c R then 2 * Real.pi * Complex.I * (n : ℂ) else 0 := by
  rw [← vietaKet_const n α,
    majoranaPoly_vietaKet_circleIntegral n (fun _ => α) c hR (fun _ => havoid)]
  by_cases hmem : α ∈ Metric.ball c R
  · simp [hmem]
  · simp [hmem]

/-- Enclosed spin-coherent circle period equals `2πi n`. -/
theorem majoranaPoly_spinCoherent_circleIntegral_mem_ball (n : ℕ) (α c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hball : α ∈ Metric.ball c R) :
    (∮ z in C(c, R), logDeriv (majoranaPoly n (spinCoherentUnnorm n α)) z) =
      2 * Real.pi * Complex.I * (n : ℂ) := by
  have havoid : α ∉ Metric.sphere c R := by
    intro hsph
    have hlt := Metric.mem_ball.mp hball
    have heq := Metric.mem_sphere.mp hsph
    linarith
  rw [majoranaPoly_spinCoherent_circleIntegral n α c hR havoid]
  simp [hball]

/-- **Projective-Ray Invariance of `majoranaPoly`**:
for `ψ₁, ψ₂ : EuclideanSpace ℂ (Fin (n + 1))` representing the same projective ray in
`ProjectiveSpace (EuclideanSpace ℂ (Fin (n + 1)))`, their Majorana logarithmic derivatives
agree identically everywhere on `ℂ`. -/
theorem majoranaPoly_projectiveSpace_ray_logDeriv_invariant (n : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin (n + 1))} (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0)
    (hray : toProjective (rayNormalizedState ψ₁ h₁) =
      toProjective (rayNormalizedState ψ₂ h₂)) (z : ℂ) :
    logDeriv (majoranaPoly n (fun k => ψ₁ k)) z =
      logDeriv (majoranaPoly n (fun k => ψ₂ k)) z := by
  refine projectiveSpace_ray_logDeriv_invariant n
    (fun φ w => majoranaPoly n (fun k => φ k) w) ?_ h₁ h₂ hray z
  intro c φ w
  unfold majoranaPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

end VietaAndSpinCoherentLogDeriv

section MobiusBlochPeirceCovariance

/-- `SU(2)` spinor matrix realizing the Möbius map `mobiusSU2 a b z = (a z + b) / (-b̄ z + ā)`
on homogeneous spinors `(z₂, z₁)ᵀ`. -/
def mobiusSU2Matrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star a, -star b; b, a]

private lemma conj_mul_self_eq_normSq_complex (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma self_mul_conj_eq_normSq_complex (z : ℂ) :
    z * starRingEnd ℂ z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

/-- Whenever `|a|² + |b|² = 1`, `mobiusSU2Matrix a b` is unitary (`U Uᴴ = Uᴴ U = 1`) and has
determinant `1` (`SU(2)`). -/
theorem mobiusSU2Matrix_unitary {a b : ℂ} (hdet : Complex.normSq a + Complex.normSq b = 1) :
    mobiusSU2Matrix a b * (mobiusSU2Matrix a b)ᴴ = 1 ∧
      (mobiusSU2Matrix a b)ᴴ * mobiusSU2Matrix a b = 1 ∧
      Matrix.det (mobiusSU2Matrix a b) = 1 := by
  have hnormC : (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) = 1 := by
    exact_mod_cast hdet
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mobiusSU2Matrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · rw [conj_mul_self_eq_normSq_complex, conj_mul_self_eq_normSq_complex]
      exact hnormC
    · ring
    · ring
    · rw [self_mul_conj_eq_normSq_complex, self_mul_conj_eq_normSq_complex, add_comm]
      exact hnormC
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mobiusSU2Matrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · rw [self_mul_conj_eq_normSq_complex, conj_mul_self_eq_normSq_complex]
      exact hnormC
    · ring
    · ring
    · simp_rw [self_mul_conj_eq_normSq_complex, conj_mul_self_eq_normSq_complex]
      rw [add_comm]
      exact hnormC
  · rw [Matrix.det_fin_two]
    simp [mobiusSU2Matrix]
    simp_rw [conj_mul_self_eq_normSq_complex]
    exact hnormC

private lemma mobius_hom_normSq_identity (a b z₁ z₂ : ℂ) :
    Complex.normSq (a * z₁ + b * z₂) + Complex.normSq (-star b * z₁ + star a * z₂) =
      (Complex.normSq a + Complex.normSq b) * (Complex.normSq z₁ + Complex.normSq z₂) := by
  have ha : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hb : Complex.normSq b = b.re ^ 2 + b.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hz₁ : Complex.normSq z₁ = z₁.re ^ 2 + z₁.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hz₂ : Complex.normSq z₂ = z₂.re ^ 2 + z₂.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.neg_im, Complex.mul_im]
  rw [ha, hb, hz₁, hz₂]
  ring

private lemma mobiusSU2Matrix_conj_blochPeircePlusHom {a b : ℂ}
    (hdet : Complex.normSq a + Complex.normSq b = 1) (z₁ z₂ : ℂ) :
    mobiusSU2Matrix a b * blochPeircePlusHom (z₁, z₂) * (mobiusSU2Matrix a b)ᴴ =
      blochPeircePlusHom (a * z₁ + b * z₂, -star b * z₁ + star a * z₂) := by
  have hden_eq :
      (Complex.normSq (a * z₁ + b * z₂) + Complex.normSq (-star b * z₁ + star a * z₂) : ℂ) =
        (Complex.normSq z₁ + Complex.normSq z₂ : ℂ) := by
    exact_mod_cast (by rw [mobius_hom_normSq_identity, hdet, one_mul])
  have hmul :
      mobiusSU2Matrix a b *
          !![(Complex.normSq z₂ : ℂ), z₂ * star z₁; star z₂ * z₁, (Complex.normSq z₁ : ℂ)] *
          (mobiusSU2Matrix a b)ᴴ =
        !![(Complex.normSq (-star b * z₁ + star a * z₂) : ℂ),
            (-star b * z₁ + star a * z₂) * star (a * z₁ + b * z₂);
           star (-star b * z₁ + star a * z₂) * (a * z₁ + b * z₂),
            (Complex.normSq (a * z₁ + b * z₂) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [mobiusSU2Matrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  unfold blochPeircePlusHom
  rw [Matrix.mul_smul, Matrix.smul_mul, hmul, hden_eq]

/-- **`SU(2)` Möbius Covariance on `CP1`**:
conjugating `blochPeircePlusCP1 p` and `blochPeirceMinusCP1 p` by `mobiusSU2Matrix a b` equals
the Bloch–Peirce projectors of the transformed `CP1` point, without denominator restrictions. -/
theorem mobiusSU2_blochPeirceCP1_covariance {a b : ℂ}
    (hdet : Complex.normSq a + Complex.normSq b = 1) (p : InfoGeometry.CP1) :
    let U := mobiusSU2Matrix a b
    let z₁' := a * p.z1 + b * p.z2
    let z₂' := -star b * p.z1 + star a * p.z2
    have hnz : z₁' ≠ 0 ∨ z₂' ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0 : Complex.normSq z₁' + Complex.normSq z₂' = 0 := by
        rw [hboth.1, hboth.2, Complex.normSq_zero, add_zero]
      have hid := mobius_hom_normSq_identity a b p.z1 p.z2
      rw [hdet, one_mul] at hid
      have _ : Complex.normSq p.z1 + Complex.normSq p.z2 = 0 := by
        change Complex.normSq z₁' + Complex.normSq z₂' = 0 at h0
        linarith
      rcases p.not_both_zero with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg p.z2]
      · linarith [Complex.normSq_nonneg p.z1, Complex.normSq_pos.mpr h2]
    let p' : InfoGeometry.CP1 := { z1 := z₁', z2 := z₂', not_both_zero := hnz }
    U * blochPeircePlusCP1 p * Uᴴ = blochPeircePlusCP1 p' ∧
    U * blochPeirceMinusCP1 p * Uᴴ = blochPeirceMinusCP1 p' := by
  intro U z₁' z₂' hnz p'
  have hunit := (mobiusSU2Matrix_unitary hdet).1
  have hplus : U * blochPeircePlusCP1 p * Uᴴ = blochPeircePlusCP1 p' :=
    mobiusSU2Matrix_conj_blochPeircePlusHom hdet p.z1 p.z2
  have hsum_p : blochPeircePlusCP1 p + blochPeirceMinusCP1 p = 1 :=
    (blochPeirceCP1_laws p).2.2.2.1
  have hsum_p' : blochPeircePlusCP1 p' + blochPeirceMinusCP1 p' = 1 :=
    (blochPeirceCP1_laws p').2.2.2.1
  have hminus_p : blochPeirceMinusCP1 p = 1 - blochPeircePlusCP1 p :=
    eq_sub_of_add_eq' hsum_p
  have hminus_p' : blochPeirceMinusCP1 p' = 1 - blochPeircePlusCP1 p' :=
    eq_sub_of_add_eq' hsum_p'
  refine ⟨hplus, ?_⟩
  rw [hminus_p, hminus_p', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hunit, hplus]

/-- **`SU(2)` Möbius Bloch–Peirce Covariance**:
for `|a|² + |b|² = 1` and `-b̄ z + ā ≠ 0`, conjugating the Bloch–Peirce projectors `(P₊(z), P₋(z))`
and grading `P₊(z) - P₋(z)` by `mobiusSU2Matrix a b` equals those at `mobiusSU2 a b z`. -/
theorem mobiusSU2_blochPeirce_covariance {a b z : ℂ}
    (hdet : Complex.normSq a + Complex.normSq b = 1) (hz : -star b * z + star a ≠ 0) :
    let U := mobiusSU2Matrix a b
    let z' := mobiusSU2 a b z
    U * blochPeircePlus z * Uᴴ = blochPeircePlus z' ∧
    U * blochPeirceMinus z * Uᴴ = blochPeirceMinus z' ∧
    U * (blochPeircePlus z - blochPeirceMinus z) * Uᴴ =
      blochPeircePlus z' - blochPeirceMinus z' := by
  intro U z'
  let p : InfoGeometry.CP1 := { z1 := z, z2 := 1, not_both_zero := Or.inr one_ne_zero }
  have hp_eq := blochPeirceCP1_eq_affine p one_ne_zero
  have hp_plus : blochPeircePlusCP1 p = blochPeircePlus z := by
    rw [hp_eq.1]
    simp [p]
  have hp_minus : blochPeirceMinusCP1 p = blochPeirceMinus z := by
    rw [hp_eq.2]
    simp [p]
  have hcov := mobiusSU2_blochPeirceCP1_covariance hdet p
  dsimp only at hcov
  have hnz' : a * z + b ≠ 0 ∨ -star b * z + star a ≠ 0 := Or.inr hz
  let p' : InfoGeometry.CP1 :=
    { z1 := a * z + b, z2 := -star b * z + star a, not_both_zero := hnz' }
  have hp'_eq := blochPeirceCP1_eq_affine p' hz
  have hp'_plus : blochPeircePlusCP1 p' = blochPeircePlus z' := by
    rw [hp'_eq.1]
    simp [p', z', mobiusSU2]
  have hp'_minus : blochPeirceMinusCP1 p' = blochPeirceMinus z' := by
    rw [hp'_eq.2]
    simp [p', z', mobiusSU2]
  have hcov_plus : U * blochPeircePlus z * Uᴴ = blochPeircePlus z' := by
    calc
      U * blochPeircePlus z * Uᴴ = U * blochPeircePlusCP1 p * Uᴴ := by rw [hp_plus]
      _ = blochPeircePlusCP1 p' := by simpa [U, p, p'] using hcov.1
      _ = blochPeircePlus z' := hp'_plus
  have hcov_minus : U * blochPeirceMinus z * Uᴴ = blochPeirceMinus z' := by
    calc
      U * blochPeirceMinus z * Uᴴ = U * blochPeirceMinusCP1 p * Uᴴ := by rw [hp_minus]
      _ = blochPeirceMinusCP1 p' := by simpa [U, p, p'] using hcov.2
      _ = blochPeirceMinus z' := hp'_minus
  refine ⟨hcov_plus, hcov_minus, ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, hcov_plus, hcov_minus]

/-- **Bloch–Peirce Grading Matches `stereoS2` and `blochVec`**:
connects M2's `blochPeirce_grading_eq_pauli` directly to `MajoranaSpinCoherentVietaBridge.stereoS2`
and `blochVec α β` (for `|α|² + |β|² = 1`, `α ≠ 0`, `z = β / α`). -/
theorem blochPeirce_grading_matches_stereoS2_and_blochVec (z : ℂ) :
    let n := stereoS2 z
    blochPeircePlus z - blochPeirceMinus z =
      (n.1 : ℂ) • blochPauliX + (n.2.1 : ℂ) • blochPauliY + (n.2.2 : ℂ) • blochPauliZ ∧
    (∀ {α β : ℂ}, Complex.normSq α + Complex.normSq β = 1 → α ≠ 0 → z = β / α →
      let b := blochVec α β
      blochPeircePlus z - blochPeirceMinus z =
        (b.1 : ℂ) • blochPauliX + (b.2.1 : ℂ) • blochPauliY + (b.2.2 : ℂ) • blochPauliZ) := by
  have hpauli := blochPeirce_grading_eq_pauli z
  have hstereo :
      blochPeircePlus z - blochPeirceMinus z =
        ((stereoS2 z).1 : ℂ) • blochPauliX + ((stereoS2 z).2.1 : ℂ) • blochPauliY +
          ((stereoS2 z).2.2 : ℂ) • blochPauliZ := by
    simpa [stereoS2] using hpauli
  refine ⟨hstereo, ?_⟩
  intro α β hnorm hα hz
  dsimp only
  have hst := hstereo
  rw [hz, ← blochVec_eq_stereoS2_ratio hnorm hα] at hst
  rw [hz]
  exact hst

/-- **Global Homogeneous Bloch–Peirce Grading Identity (including South Pole `α = 0`)**:
for any normalized qubit `(α, β)` (`|α|² + |β|² = 1`), `blochPeircePlusHom (β, α) - blochPeirceMinusHom (β, α)`
equals `(blochVec α β) · σ`. -/
theorem blochPeirceHom_grading_matches_blochVec {α β : ℂ}
    (hnorm : Complex.normSq α + Complex.normSq β = 1) :
    let b := blochVec α β
    blochPeircePlusHom (β, α) - blochPeirceMinusHom (β, α) =
      (b.1 : ℂ) • blochPauliX + (b.2.1 : ℂ) • blochPauliY + (b.2.2 : ℂ) • blochPauliZ := by
  have hdenom : (Complex.normSq β + Complex.normSq α : ℂ) = 1 := by
    exact_mod_cast (by linarith [hnorm] : Complex.normSq β + Complex.normSq α = 1)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [blochPeircePlusHom, blochPeirceMinusHom, blochVec, blochPauliX, blochPauliY,
      blochPauliZ, hdenom]
  · simp [blochPeircePlusHom, blochPeirceMinusHom, blochVec, blochPauliX, blochPauliY,
      blochPauliZ, hdenom]
    apply Complex.ext <;> (simp; ring)
  · simp [blochPeircePlusHom, blochPeirceMinusHom, blochVec, blochPauliX, blochPauliY,
      blochPauliZ, hdenom]
    apply Complex.ext <;> (simp; ring)
  · simp [blochPeircePlusHom, blochPeirceMinusHom, blochVec, blochPauliX, blochPauliY,
      blochPauliZ, hdenom]

end MobiusBlochPeirceCovariance

section RelativisticNambuDiracAndKreinPeirce

/-- Two-sheet DeWitt–Peirce system on `Matrix (Fin 4) (Fin 4) A` induced by the Dirac
involution `beta4 = diag(1, -1, 1, -1)`: `PL = pPP + pPM`, `PR = pMP + pMM`. -/
@[instance_reducible]
def diracBeta4_chiralPeirce {A : Type*} [Ring A] :
    ChiralPeirceSystem (Matrix (Fin 4) (Fin 4) A) where
  PL := pPP + pPM
  PR := pMP + pMM
  h_PL_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPP, pPM, Matrix.mul_apply, Fin.sum_univ_four]
  h_PR_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pMP, pMM, Matrix.mul_apply, Fin.sum_univ_four]
  h_sum := by
    calc
      (pPP + pPM : Matrix (Fin 4) (Fin 4) A) + (pMP + pMM) =
          pPP + pMP + pPM + pMM := by abel
      _ = 1 := peirce4_complete
  h_PL_PR := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPP, pPM, pMP, pMM, Matrix.mul_apply, Fin.sum_univ_four]

@[simp]
lemma diracBeta4_chiralPeirce_PL {A : Type*} [Ring A] :
    (diracBeta4_chiralPeirce (A := A)).PL = pPP + pPM := rfl

@[simp]
lemma diracBeta4_chiralPeirce_PR {A : Type*} [Ring A] :
    (diracBeta4_chiralPeirce (A := A)).PR = pMP + pMM := rfl

/-- Two-sheet DeWitt–Peirce system on `Matrix (Fin 4) (Fin 4) A` induced by the Nambu
particle/hole involution `tauZ4 = diag(1, 1, -1, -1)`: `PL = pPP + pMP`, `PR = pPM + pMM`. -/
@[instance_reducible]
def nambuTauZ4_chiralPeirce {A : Type*} [Ring A] :
    ChiralPeirceSystem (Matrix (Fin 4) (Fin 4) A) where
  PL := pPP + pMP
  PR := pPM + pMM
  h_PL_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPP, pMP, Matrix.mul_apply, Fin.sum_univ_four]
  h_PR_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPM, pMM, Matrix.mul_apply, Fin.sum_univ_four]
  h_sum := by
    calc
      (pPP + pMP : Matrix (Fin 4) (Fin 4) A) + (pPM + pMM) =
          pPP + pMP + pPM + pMM := by abel
      _ = 1 := peirce4_complete
  h_PL_PR := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPP, pMP, pPM, pMM, Matrix.mul_apply, Fin.sum_univ_four]

@[simp]
lemma nambuTauZ4_chiralPeirce_PL {A : Type*} [Ring A] :
    (nambuTauZ4_chiralPeirce (A := A)).PL = pPP + pMP := rfl

@[simp]
lemma nambuTauZ4_chiralPeirce_PR {A : Type*} [Ring A] :
    (nambuTauZ4_chiralPeirce (A := A)).PR = pPM + pMM := rfl

/-- Two-sheet Dirac `beta2` DeWitt–Peirce system on `Matrix (Fin 2) (Fin 2) A` with
`PL = diag(1, 0)`, `PR = diag(0, 1)`, and chiral grading `G = beta2`. -/
@[instance_reducible]
def diracBeta2_chiralPeirce {A : Type*} [Ring A] :
    ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) A) where
  PL := !![1, 0; 0, 0]
  PR := !![0, 0; 0, 1]
  h_PL_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_PR_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_sum := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  h_PL_PR := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma diracBeta2_chiralPeirce_PL {A : Type*} [Ring A] :
    (diracBeta2_chiralPeirce (A := A)).PL = !![1, 0; 0, 0] := rfl

@[simp]
lemma diracBeta2_chiralPeirce_PR {A : Type*} [Ring A] :
    (diracBeta2_chiralPeirce (A := A)).PR = !![0, 0; 0, 1] := rfl

theorem diracBeta4_chiralPeirce_grading {A : Type*} [Ring A] :
    G (S := diracBeta4_chiralPeirce (A := A)) = beta4 := by
  dsimp only [G]
  rw [diracBeta4_chiralPeirce_PL, diracBeta4_chiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pPP, pPM, pMP, pMM, beta4]

theorem nambuTauZ4_chiralPeirce_grading {A : Type*} [Ring A] :
    G (S := nambuTauZ4_chiralPeirce (A := A)) = tauZ4 := by
  dsimp only [G]
  rw [nambuTauZ4_chiralPeirce_PL, nambuTauZ4_chiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pPP, pPM, pMP, pMM, tauZ4]

/-- **RHB Even/Odd Pairing Selection in DeWitt–Peirce `body` and `soul`**:
for `Δ = pairingBlock dpp dpm dmp dmm` under `diracBeta2_chiralPeirce` (where `G = beta2` and
`body = evenPart`, `soul = oddPart` via `DeWittPeirceChiralBridge`),
- `0⁺` even-parity pairing (`beta2 * Δ * beta2 = Δ`) lies purely in `body` (`soul Δ = 0`);
- `0⁻` odd-parity pairing (`beta2 * Δ * beta2 = -Δ`) lies purely in `soul` (`body Δ = 0`). -/
theorem rhb_even_odd_pairing_in_body_soul {A : Type*} [Ring A] [Algebra ℝ A]
    (dpp dpm dmp dmm : A) :
    let S := diracBeta2_chiralPeirce (A := A)
    let Δ := pairingBlock dpp dpm dmp dmm
    G (S := S) = beta2 ∧
    (beta2 * Δ * beta2 = Δ →
      body (S := S) Δ = Δ ∧ soul (S := S) Δ = 0 ∧
      evenPart S.PL Δ = Δ ∧ oddPart S.PL Δ = 0) ∧
    (beta2 * Δ * beta2 = -Δ →
      soul (S := S) Δ = Δ ∧ body (S := S) Δ = 0 ∧
      oddPart S.PL Δ = Δ ∧ evenPart S.PL Δ = 0) := by
  intro S Δ
  have hG : G (S := S) = beta2 := by
    dsimp only [G, S]
    rw [diracBeta2_chiralPeirce_PL, diracBeta2_chiralPeirce_PR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [beta2]
  refine ⟨hG, ?_, ?_⟩
  · intro heven
    obtain ⟨hdpm, hdmp⟩ := pairing_even_parity_offdiag_zero heven
    have hbody : body (S := S) Δ = Δ := by
      dsimp only [body, S, Δ]
      rw [diracBeta2_chiralPeirce_PL, diracBeta2_chiralPeirce_PR]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pairingBlock, hdpm, hdmp]
    have hsoul : soul (S := S) Δ = 0 := by
      rw [← hbody]
      exact (@body_soul_orthogonal _ _ S Δ).2
    refine ⟨hbody, hsoul, ?_, ?_⟩
    · rwa [← @body_eq_evenPart _ _ S Δ]
    · rwa [← @soul_eq_oddPart _ _ S Δ]
  · intro hodd
    obtain ⟨hdpp, hdmm⟩ := pairing_odd_parity_diag_zero hodd
    have hsoul : soul (S := S) Δ = Δ := by
      dsimp only [soul, soul_LR, soul_RL, S, Δ]
      rw [diracBeta2_chiralPeirce_PL, diracBeta2_chiralPeirce_PR]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pairingBlock, hdpp, hdmm]
    have hbody : body (S := S) Δ = 0 := by
      rw [← hsoul]
      exact (@body_soul_orthogonal _ _ S Δ).1
    refine ⟨hsoul, hbody, ?_, ?_⟩
    · rwa [← @soul_eq_oddPart _ _ S Δ]
    · rwa [← @body_eq_evenPart _ _ S Δ]

private lemma nambuTauZ4_body_eq {A : Type*} [Ring A] (X : Matrix (Fin 4) (Fin 4) A) :
    body (S := nambuTauZ4_chiralPeirce (A := A)) X =
      !![X 0 0, X 0 1, 0, 0;
         X 1 0, X 1 1, 0, 0;
         0, 0, X 2 2, X 2 3;
         0, 0, X 3 2, X 3 3] := by
  have hPL : (nambuTauZ4_chiralPeirce (A := A)).PL =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [nambuTauZ4_chiralPeirce_PL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pPP, pMP]
  have hPR : (nambuTauZ4_chiralPeirce (A := A)).PR =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    rw [nambuTauZ4_chiralPeirce_PR]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pPM, pMM]
  dsimp only [body]
  rw [hPL, hPR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma nambuTauZ4_soul_eq {A : Type*} [Ring A] (X : Matrix (Fin 4) (Fin 4) A) :
    soul (S := nambuTauZ4_chiralPeirce (A := A)) X =
      !![0, 0, X 0 2, X 0 3;
         0, 0, X 1 2, X 1 3;
         X 2 0, X 2 1, 0, 0;
         X 3 0, X 3 1, 0, 0] := by
  have hPL : (nambuTauZ4_chiralPeirce (A := A)).PL =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [nambuTauZ4_chiralPeirce_PL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pPP, pMP]
  have hPR : (nambuTauZ4_chiralPeirce (A := A)).PR =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    rw [nambuTauZ4_chiralPeirce_PR]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pPM, pMM]
  dsimp only [soul, soul_LR, soul_RL]
  rw [hPL, hPR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma diracBeta4_body_eq {A : Type*} [Ring A] (X : Matrix (Fin 4) (Fin 4) A) :
    body (S := diracBeta4_chiralPeirce (A := A)) X =
      !![X 0 0, 0, X 0 2, 0;
         0, X 1 1, 0, X 1 3;
         X 2 0, 0, X 2 2, 0;
         0, X 3 1, 0, X 3 3] := by
  have hPL : (diracBeta4_chiralPeirce (A := A)).PL =
      !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
    rw [diracBeta4_chiralPeirce_PL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pPP, pPM]
  have hPR : (diracBeta4_chiralPeirce (A := A)).PR =
      !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] := by
    rw [diracBeta4_chiralPeirce_PR]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pMP, pMM]
  dsimp only [body]
  rw [hPL, hPR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- **4-Block Nambu–Dirac `rhbBlock4` Decomposition**:
under `nambuTauZ4_chiralPeirce`, `body` isolates the diagonal particle/hole normal blocks and
`soul` isolates the off-diagonal pairing blocks; under `diracBeta4_chiralPeirce` (when `sp = 0`),
`0⁺` even-parity pairing (`dpm = dmp = 0`) lies in `body`. -/
theorem rhbBlock4_nambu_body_soul {A : Type*} [Ring A] [StarRing A]
    (M S V lam sp dpp dpm dmp dmm : A) :
    let H := rhbBlock4 M S V lam sp dpp dpm dmp dmm
    (body (S := nambuTauZ4_chiralPeirce (A := A)) H =
        rhbBlock4 M S V lam sp 0 0 0 0) ∧
      (soul (S := nambuTauZ4_chiralPeirce (A := A)) H =
        !![0, 0, dpp, dpm; 0, 0, dmp, dmm;
           star dpp, star dmp, 0, 0; star dpm, star dmm, 0, 0]) ∧
      (dpm = 0 → dmp = 0 → sp = 0 →
        body (S := diracBeta4_chiralPeirce (A := A)) H = H) := by
  intro H
  refine ⟨?_, ?_, ?_⟩
  · rw [nambuTauZ4_body_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, rhbBlock4]
  · rw [nambuTauZ4_soul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, rhbBlock4]
  · intro hdpm hdmp hsp
    rw [diracBeta4_body_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, rhbBlock4, hdpm, hdmp, hsp]

/-- Two-sheet Krein DeWitt–Peirce system generated by `eta_conj = !![1, 0; 0, -1]` on
`Matrix (Fin 2) (Fin 2) A`: `P_+ = !![1, 0; 0, 0]` and `P_- = !![0, 0; 0, 1]`. -/
@[instance_reducible]
def kreinEtaConj_twoSheet_chiralPeirce {A : Type*} [Ring A] :
    ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) A) where
  PL := !![1, 0; 0, 0]
  PR := !![0, 0; 0, 1]
  h_PL_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_PR_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h_sum := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  h_PL_PR := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma kreinEtaConj_twoSheet_chiralPeirce_PL {A : Type*} [Ring A] :
    (kreinEtaConj_twoSheet_chiralPeirce (A := A)).PL = !![1, 0; 0, 0] := rfl

@[simp]
lemma kreinEtaConj_twoSheet_chiralPeirce_PR {A : Type*} [Ring A] :
    (kreinEtaConj_twoSheet_chiralPeirce (A := A)).PR = !![0, 0; 0, 1] := rfl

theorem kreinEtaConj_grading_eq {A : Type*} [Ring A] :
    G (S := kreinEtaConj_twoSheet_chiralPeirce (A := A)) = eta_conj := by
  dsimp only [G]
  rw [kreinEtaConj_twoSheet_chiralPeirce_PL, kreinEtaConj_twoSheet_chiralPeirce_PR]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta_conj]

/-- **Para-Kähler Sheet-Exchange Involution**:
whenever `η * η = 1`, `K = K_parakahler η` satisfies `K² = 1`, swaps the two Krein sheets
`K * P_+ * K = P_-` and `K * P_- * K = P_+`, anticommutes with `eta_conj`, preserves `body`
and `soul` under `sheetSwapAd K K`, and exchanges `soul_LR ↔ soul_RL`. -/
theorem parakahler_swaps_krein_sheets {A : Type*} [Ring A] (η : A) (hη : η * η = 1)
    (X : Matrix (Fin 2) (Fin 2) A) :
    let S := kreinEtaConj_twoSheet_chiralPeirce (A := A)
    let K := K_parakahler η
    K * K = 1 ∧
    K * S.PL * K = S.PR ∧
    K * S.PR * K = S.PL ∧
    K * eta_conj + eta_conj * K = 0 ∧
    sheetSwapAd K K (body (S := S) X) = body (S := S) (sheetSwapAd K K X) ∧
    sheetSwapAd K K (soul (S := S) X) = soul (S := S) (sheetSwapAd K K X) ∧
    sheetSwapAd K K (soul_LR (S := S) X) = soul_RL (S := S) (sheetSwapAd K K X) ∧
    sheetSwapAd K K (soul_RL (S := S) X) = soul_LR (S := S) (sheetSwapAd K K X) := by
  intro S K
  have hKsq : K * K = 1 := K_parakahler_sq hη
  have hK_mat : K = !![0, η; η, 0] := by
    dsimp only [K]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_parakahler, J_doubled, eta_doubled, eta_conj, Matrix.mul_apply, Fin.sum_univ_two]
  have hSwapL : K * S.PL * K = S.PR := by
    rw [hK_mat, kreinEtaConj_twoSheet_chiralPeirce_PL, kreinEtaConj_twoSheet_chiralPeirce_PR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hη]
  have hSwapR : K * S.PR * K = S.PL := @sheetSwap_PR _ _ S K K hKsq hSwapL
  have hAnti : K * eta_conj + eta_conj * K = 0 := by
    rw [hK_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eta_conj]
  have hBody := @sheetSwap_body _ _ S K K hKsq hKsq hSwapL X
  have hSoul := @sheetSwap_soul _ _ S K K hKsq hKsq hSwapL X
  have hCorners := @sheetSwap_soul_corners _ _ S K K hKsq hKsq hSwapL X
  exact ⟨hKsq, hSwapL, hSwapR, hAnti, hBody, hSoul, hCorners.1, hCorners.2⟩

end RelativisticNambuDiracAndKreinPeirce

section MonodromyAndHolographySynthesis

private lemma circleBasepoint_mem_puncturedPlane {r : ℕ} (stars : Fin r → ℂ) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R) :
    c + R ∈ puncturedPlane (starFinset stars) := by
  rw [mem_puncturedPlane_starFinset_iff]
  intro m hm
  have h0 : circleMap c R 0 ∈ Metric.sphere c R := circleMap_mem_sphere c hR 0
  simp only [circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
  exact havoid m (hm ▸ h0)

private lemma sphere_abs_avoid {r : ℕ} (stars : Fin r → ℂ) (c : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R) :
    ∀ m : Fin r, stars m ∉ Metric.sphere c |R| := by
  rwa [abs_of_nonneg hR]

/-- Continuous map `puncturedPlane (starFinset stars) → NonzeroComplex` induced by
`majoranaStarPoly a stars`. -/
def majoranaStarPolyNonzeroMap {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ) :
    C(puncturedPlane (starFinset stars), NonzeroComplex) where
  toFun z := ⟨majoranaStarPoly a stars z.1, majoranaStarPoly_ne_zero_on ha stars z.2⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((differentiable_majoranaStarPoly a stars).continuous.comp continuous_subtype_val) _

/-- Fundamental-group monodromy representation
`π₁(ℂ \ Stars(P), z₀) →* Perm (ExpFiber (P(z₀)))` obtained by composing
`FundamentalGroup.map` with `BipolarFundamentalMonodromy.expMonodromyRepresentation`. -/
def majoranaExpMonodromyRep {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    (z₀ : puncturedPlane (starFinset stars)) :
    FundamentalGroup (puncturedPlane (starFinset stars)) z₀ →*
      Equiv.Perm (ExpFiber (majoranaStarPolyNonzeroMap a ha stars z₀)) :=
  (expMonodromyRepresentation (majoranaStarPolyNonzeroMap a ha stars z₀)).comp
    (FundamentalGroup.map (majoranaStarPolyNonzeroMap a ha stars) z₀)

/-- Image loop in `NonzeroComplex` of `circleLoop stars c R`. -/
def majoranaCircleImageLoop {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R) :=
  majoranaImageLoop a ha stars (circleLoop stars c R (sphere_abs_avoid stars c hR havoid))

open Classical in
/-- **Exponential Monodromy Majorana Loop Bridge**:
connects M1's `exp_monodromy_majorana_period` and `twoSheetMonodromySign` directly with
`BipolarFundamentalMonodromy.expMonodromyEquiv` and `expMonodromyRepresentation`:
around any circle `circleLoop stars c R` avoiding `stars`, the fundamental-group monodromy
shifts every fiber point `W` by `∮_{C(c, R)} d log P = 2πi ν` (`ν` = enclosed stars),
reversing under `γ⁻¹`, and lifting to the double cover `w² = P(z)` with `ℤ₂` sheet sign
`(-1)^ν`. -/
theorem expMonodromy_majorana_loop_bridge {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R)
    (W : ExpFiber
      (⟨majoranaStarPoly a stars (c + R),
        majoranaStarPoly_ne_zero_on ha stars
          (circleBasepoint_mem_puncturedPlane stars c hR havoid)⟩ : NonzeroComplex))
    {w₀ : ℂ} (hw₀ : w₀ ^ 2 = majoranaStarPoly a stars (c + R)) :
    let γ := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (majoranaCircleImageLoop a ha stars c hR havoid))
    let ν : ℕ := (Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card
    (expMonodromyEquiv γ W : ℂ) =
      (W : ℂ) + ∮ z in C(c, R), logDeriv (majoranaStarPoly a stars) z ∧
    (expMonodromyRepresentation _ γ W : ℂ) =
      (W : ℂ) + 2 * Real.pi * Complex.I * (ν : ℂ) ∧
    (expMonodromyRepresentation _ (γ⁻¹) (expMonodromyRepresentation _ γ W) : ℂ) = (W : ℂ) ∧
    (w₀ * twoSheetMonodromySign ν) ^ 2 =
      Complex.exp ((expMonodromyEquiv γ W : ℂ)) := by
  intro γ ν
  have hper := exp_monodromy_majorana_period a ha stars c hR havoid W
  have heq_mono : (expMonodromyEquiv γ W : ℂ) =
      (W : ℂ) + 2 * Real.pi * Complex.I * (ν : ℂ) := by
    change (Complex.isCoveringMap_exp.monodromy
      (Path.Homotopic.Quotient.mk (majoranaCircleImageLoop a ha stars c hR havoid)) W : ℂ) = _
    exact hper
  have hint :
      (∮ z in C(c, R), logDeriv (majoranaStarPoly a stars) z) =
        2 * Real.pi * Complex.I * (ν : ℂ) :=
    circleIntegral_logDeriv_majoranaStarPoly a ha stars c hR havoid
  have hinv_cancel :
      (expMonodromyRepresentation _ (γ⁻¹) (expMonodromyRepresentation _ γ W) : ℂ) = (W : ℂ) := by
    rw [expMonodromyRepresentation_inv]
    simp
  have hW_exp : Complex.exp (W : ℂ) = majoranaStarPoly a stars (c + R) :=
    congrArg Subtype.val W.2
  have hsq_exp : w₀ ^ 2 = Complex.exp (W : ℂ) := hw₀.trans hW_exp.symm
  refine ⟨?_, heq_mono, hinv_cancel, ?_⟩
  · rw [heq_mono, hint]
  · rw [heq_mono]
    exact twoSheet_monodromy_sqrt_sheet hsq_exp ν

open Classical in
/-- **Holographic Projective Nucleus Summary**:
synthesizes the three mathematical archetypes on `H = EuclideanSpace ℂ (Fin (n + 1))`
(`ProjectiveSpace H`), `DeRhamH1 (puncturedPlane (starFinset stars))`, `ExpFiber`, and
the two-sheet Bloch–Peirce / Pauli split:
1. Projective-ray invariance of `logDeriv (majoranaPoly n ψ)` and exact partial-fraction
   star decomposition on `puncturedPlane (starFinset stars)`.
2. Non-triviality of `[ω_P]` in native de Rham cohomology `DeRhamH1` together with the
   `2πi ν` circle-integral period readout (valid for any projective representative `ψ₂`).
3. Exponential covering monodromy shift `2πi ν` and `ℤ₂` two-sheet phase `(-1)^ν`.
4. Exact two-sheet DeWitt–Peirce boundary realization `(P₊(stars m), P₋(stars m))` on
   `Matrix (Fin 2) (Fin 2) ℂ` whose grading `G = P₊ - P₋` matches `stereoS2 (stars m) · σ`
   and preserves `body` while reversing `soul`. -/
theorem holographic_projective_nucleus_summary (n : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin (n + 1))} (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0)
    (hray : toProjective (rayNormalizedState ψ₁ h₁) =
      toProjective (rayNormalizedState ψ₂ h₂))
    (c_lead : ℂ) (hc_lead : c_lead ≠ 0) (stars : Fin n → ℂ)
    (hpoly : ∀ z : ℂ, majoranaPoly n (fun k => ψ₁ k) z = majoranaStarPoly c_lead stars z)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (havoid : ∀ m : Fin n, stars m ∉ Metric.sphere c R)
    (henclosed : 0 < (Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R)).card) :
    let ν : ℕ := (Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R)).card
    let γ := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (majoranaCircleImageLoop c_lead hc_lead stars c hR.le havoid))
    (∀ z : ℂ,
      logDeriv (majoranaPoly n (fun k => ψ₁ k)) z =
        logDeriv (majoranaPoly n (fun k => ψ₂ k)) z) ∧
    (∀ z ∈ puncturedPlane (starFinset stars),
      logDeriv (majoranaPoly n (fun k => ψ₂ k)) z = ∑ m : Fin n, (z - stars m)⁻¹) ∧
    omegaMajoranaClass c_lead hc_lead stars ≠ 0 ∧
    (∮ z in C(c, R), logDeriv (majoranaPoly n (fun k => ψ₂ k)) z) =
      2 * Real.pi * Complex.I * (ν : ℂ) ∧
    (∀ W : ExpFiber
      (⟨majoranaStarPoly c_lead stars (c + R),
        majoranaStarPoly_ne_zero_on hc_lead stars
          (circleBasepoint_mem_puncturedPlane stars c hR.le havoid)⟩ : NonzeroComplex),
      (expMonodromyEquiv γ W : ℂ) = (W : ℂ) + 2 * Real.pi * Complex.I * (ν : ℂ)) ∧
    twoSheetMonodromySign ν = (-1 : ℂ) ^ ν ∧
    (∀ m : Fin n, ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      let S := blochPeirceChiralSystem (stars m)
      let s := stereoS2 (stars m)
      G (S := S) =
        (s.1 : ℂ) • blochPauliX + (s.2.1 : ℂ) • blochPauliY + (s.2.2 : ℂ) • blochPauliZ ∧
      G (S := S) * body (S := S) X * G (S := S) = body (S := S) X ∧
      G (S := S) * soul (S := S) X * G (S := S) = -soul (S := S) X) := by
  intro ν γ
  have hinv : ∀ z : ℂ,
      logDeriv (majoranaPoly n (fun k => ψ₁ k)) z =
        logDeriv (majoranaPoly n (fun k => ψ₂ k)) z :=
    fun z => majoranaPoly_projectiveSpace_ray_logDeriv_invariant n h₁ h₂ hray z
  have hfun₁ : majoranaPoly n (fun k => ψ₁ k) = majoranaStarPoly c_lead stars :=
    funext hpoly
  have hpartial : ∀ z ∈ puncturedPlane (starFinset stars),
      logDeriv (majoranaPoly n (fun k => ψ₂ k)) z = ∑ m : Fin n, (z - stars m)⁻¹ := by
    intro z hz
    rw [← hinv z, hfun₁]
    exact logDeriv_majoranaStarPoly c_lead hc_lead stars z
      ((mem_puncturedPlane_starFinset_iff stars z).mp hz)
  have hcohom : omegaMajoranaClass c_lead hc_lead stars ≠ 0 :=
    omegaMajorana_cohomology_ne_zero_of_circle c_lead hc_lead stars c hR havoid henclosed
  have hint :
      (∮ z in C(c, R), logDeriv (majoranaPoly n (fun k => ψ₂ k)) z) =
        2 * Real.pi * Complex.I * (ν : ℂ) := by
    have hcongr :
        (∮ z in C(c, R), logDeriv (majoranaPoly n (fun k => ψ₂ k)) z) =
          ∮ z in C(c, R), logDeriv (majoranaStarPoly c_lead stars) z := by
      refine circleIntegral.integral_congr hR.le fun z _ => ?_
      rw [← hinv z, hfun₁]
    rw [hcongr]
    exact circleIntegral_logDeriv_majoranaStarPoly c_lead hc_lead stars c hR.le havoid
  have hmono : ∀ W : ExpFiber
      (⟨majoranaStarPoly c_lead stars (c + R),
        majoranaStarPoly_ne_zero_on hc_lead stars
          (circleBasepoint_mem_puncturedPlane stars c hR.le havoid)⟩ : NonzeroComplex),
      (expMonodromyEquiv γ W : ℂ) = (W : ℂ) + 2 * Real.pi * Complex.I * (ν : ℂ) := by
    intro W
    change (Complex.isCoveringMap_exp.monodromy
      (Path.Homotopic.Quotient.mk (majoranaCircleImageLoop c_lead hc_lead stars c hR.le havoid)) W : ℂ) = _
    exact exp_monodromy_majorana_period c_lead hc_lead stars c hR.le havoid W
  have hsign : twoSheetMonodromySign ν = (-1 : ℂ) ^ ν :=
    twoSheetMonodromySign_eq_neg_one_pow ν
  have hbloch : ∀ m : Fin n, ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      let S := blochPeirceChiralSystem (stars m)
      let s := stereoS2 (stars m)
      G (S := S) =
        (s.1 : ℂ) • blochPauliX + (s.2.1 : ℂ) • blochPauliY + (s.2.2 : ℂ) • blochPauliZ ∧
      G (S := S) * body (S := S) X * G (S := S) = body (S := S) X ∧
      G (S := S) * soul (S := S) X * G (S := S) = -soul (S := S) X := by
    intro m X S s
    refine ⟨?_, @G_body_parity_even _ _ S X, @G_soul_parity_odd _ _ S X⟩
    change blochPeircePlus (stars m) - blochPeirceMinus (stars m) = _
    exact (blochPeirce_grading_matches_stereoS2_and_blochVec (stars m)).1
  exact ⟨hinv, hpartial, hcohom, hint, hmono, hsign, hbloch⟩

end MonodromyAndHolographySynthesis

end InfoGeometry.Nuclear.MajoranaCelestialHolographyBridge
end noncomputable section
