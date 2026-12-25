/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confocal Seam Stitching on the Plücker–Klein Quadric

Formalizes Nilsson volume whitening, confocal resolvent signature trichotomy,
Gaussian curvature sign flip, three-surface C¹ seam stitching, and
simultaneous Plücker–Klein vanishing with an explicit integer witness.
-/

set_option autoImplicit false

noncomputable section

namespace ConfocalSeamStitchingPluckerKlein

open Matrix

section NilssonVolumeWhiteningAndConfocalPencil

def nilssonWhitening (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹]

def nilssonQuadric (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2, c⁻¹ ^ 2]

theorem nilssonWhitening_det (a b c : ℝ) :
    (nilssonWhitening a b c).det = (a * b * c)⁻¹ := by
  simp [nilssonWhitening, Matrix.det_diagonal, Fin.prod_univ_three, mul_comm, mul_left_comm,
    mul_assoc]

theorem nilssonWhitening_volume_conserving {a b c R₀ : ℝ} (hvol : a * b * c = R₀ ^ 3) :
    (nilssonWhitening a b c).det = (R₀ ^ 3)⁻¹ := by
  rw [nilssonWhitening_det, hvol]

def confocalAxesSq (a b c : ℝ) : Fin 3 → ℝ :=
  ![a ^ 2, b ^ 2, c ^ 2]

def confocalResolvent (a b c lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i => (confocalAxesSq a b c i - lam)⁻¹

theorem confocalResolvent_at_zero (a b c : ℝ) :
    confocalResolvent a b c 0 = nilssonQuadric a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [confocalResolvent, confocalAxesSq, nilssonQuadric, inv_pow]

theorem confocalResolvent_det (a b c lam : ℝ) :
    (confocalResolvent a b c lam).det =
      ((a ^ 2 - lam) * (b ^ 2 - lam) * (c ^ 2 - lam))⁻¹ := by
  simp [confocalResolvent, confocalAxesSq, Matrix.det_diagonal, Fin.prod_univ_three]

def confocalVolumeFactor (a b c lam R₀ : ℝ) : ℝ :=
  (|(a ^ 2 - lam) * (b ^ 2 - lam) * (c ^ 2 - lam)| ^ ((1 : ℝ) / 3)) / R₀ ^ 2

def volumeConservingConfocal (a b c lam R₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  confocalVolumeFactor a b c lam R₀ • confocalResolvent a b c lam

theorem volumeConservingConfocal_det {a b c lam R₀ : ℝ}
    (ha : a ^ 2 - lam ≠ 0) (hb : b ^ 2 - lam ≠ 0) (hc : c ^ 2 - lam ≠ 0) (hR : R₀ ≠ 0) :
    |(volumeConservingConfocal a b c lam R₀).det| = (R₀ ^ 6)⁻¹ := by
  let d : ℝ := (a ^ 2 - lam) * (b ^ 2 - lam) * (c ^ 2 - lam)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hpow3 : (|d| ^ ((1 : ℝ) / 3)) ^ 3 = |d| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg d)]
    norm_num
  have hα3 : (confocalVolumeFactor a b c lam R₀) ^ 3 = |d| / R₀ ^ 6 := by
    unfold confocalVolumeFactor
    rw [div_pow, hpow3]
    congr 1
    ring
  have hα_nn : 0 ≤ confocalVolumeFactor a b c lam R₀ := by
    unfold confocalVolumeFactor
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg R₀)
  unfold volumeConservingConfocal
  rw [Matrix.det_smul, Fintype.card_fin, confocalResolvent_det, abs_mul,
    abs_of_nonneg (pow_nonneg hα_nn 3), hα3, abs_inv]
  change (|d| / R₀ ^ 6) * |d|⁻¹ = (R₀ ^ 6)⁻¹
  have hda : |d| ≠ 0 := abs_ne_zero.mpr hd
  field_simp [hda, pow_ne_zero 6 hR]

theorem volumeConservingConfocal_quadric_equiv {a b c lam R₀ : ℝ}
    (ha : a ^ 2 - lam ≠ 0) (hb : b ^ 2 - lam ≠ 0) (hc : c ^ 2 - lam ≠ 0) (hR : R₀ ≠ 0)
    (x : Fin 3 → ℝ) :
    let α := confocalVolumeFactor a b c lam R₀
    x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x) = 1 ↔
      x ⬝ᵥ (volumeConservingConfocal a b c lam R₀ *ᵥ x) = α := by
  intro α
  have hα : α ≠ 0 := by
    have hrpow : |(a ^ 2 - lam) * (b ^ 2 - lam) * (c ^ 2 - lam)| ^ ((1 : ℝ) / 3) ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)) _).ne'
    dsimp [α, confocalVolumeFactor]
    exact div_ne_zero hrpow (pow_ne_zero 2 hR)
  have hdot : x ⬝ᵥ (volumeConservingConfocal a b c lam R₀ *ᵥ x) =
      α * (x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x)) := by
    unfold volumeConservingConfocal
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdot]
  constructor
  · intro h; rw [h, mul_one]
  · intro h
    have hmul : α * (x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x) - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα)

private lemma confocal_comp_identity {d lam₁ lam₂ : ℝ}
    (h1 : d - lam₁ ≠ 0) (h2 : d - lam₂ ≠ 0) (hne : lam₁ - lam₂ ≠ 0) :
    (d - lam₁)⁻¹ * (d - lam₂)⁻¹ = ((d - lam₁)⁻¹ - (d - lam₂)⁻¹) / (lam₁ - lam₂) := by
  field_simp [h1, h2, hne]
  ring

private lemma confocal_term_identity (u v xi lam₁ lam₂ : ℝ)
    (hcomp : u * v = (u - v) / (lam₁ - lam₂)) :
    (u * xi) * (v * xi) = (xi * (u * xi) - xi * (v * xi)) / (lam₁ - lam₂) := by
  calc (u * xi) * (v * xi) = (u * v) * (xi * xi) := by ring
    _ = ((u - v) / (lam₁ - lam₂)) * (xi * xi) := by rw [hcomp]
    _ = (xi * (u * xi) - xi * (v * xi)) / (lam₁ - lam₂) := by ring

theorem confocal_normals_orthogonal (a b c lam₁ lam₂ : ℝ)
    (hne : lam₁ ≠ lam₂)
    (h₁a : a ^ 2 - lam₁ ≠ 0) (h₁b : b ^ 2 - lam₁ ≠ 0) (h₁c : c ^ 2 - lam₁ ≠ 0)
    (h₂a : a ^ 2 - lam₂ ≠ 0) (h₂b : b ^ 2 - lam₂ ≠ 0) (h₂c : c ^ 2 - lam₂ ≠ 0)
    (x : Fin 3 → ℝ)
    (hx₁ : x ⬝ᵥ (confocalResolvent a b c lam₁ *ᵥ x) = 1)
    (hx₂ : x ⬝ᵥ (confocalResolvent a b c lam₂ *ᵥ x) = 1) :
    (confocalResolvent a b c lam₁ *ᵥ x) ⬝ᵥ (confocalResolvent a b c lam₂ *ᵥ x) = 0 := by
  have hcomp : ∀ i : Fin 3,
      (confocalAxesSq a b c i - lam₁)⁻¹ * (confocalAxesSq a b c i - lam₂)⁻¹ =
        ((confocalAxesSq a b c i - lam₁)⁻¹ - (confocalAxesSq a b c i - lam₂)⁻¹) /
          (lam₁ - lam₂) := by
    intro i
    have hi1 : confocalAxesSq a b c i - lam₁ ≠ 0 := by
      fin_cases i <;> simp [confocalAxesSq, h₁a, h₁b, h₁c]
    have hi2 : confocalAxesSq a b c i - lam₂ ≠ 0 := by
      fin_cases i <;> simp [confocalAxesSq, h₂a, h₂b, h₂c]
    exact confocal_comp_identity hi1 hi2 (sub_ne_zero.mpr hne)
  have hdot : (confocalResolvent a b c lam₁ *ᵥ x) ⬝ᵥ (confocalResolvent a b c lam₂ *ᵥ x) =
      (x ⬝ᵥ (confocalResolvent a b c lam₁ *ᵥ x) -
        x ⬝ᵥ (confocalResolvent a b c lam₂ *ᵥ x)) / (lam₁ - lam₂) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, confocalResolvent]
    have hterm : ∀ i : Fin 3,
        ((confocalAxesSq a b c i - lam₁)⁻¹ * x i) *
            ((confocalAxesSq a b c i - lam₂)⁻¹ * x i) =
          (x i * ((confocalAxesSq a b c i - lam₁)⁻¹ * x i) -
            x i * ((confocalAxesSq a b c i - lam₂)⁻¹ * x i)) / (lam₁ - lam₂) :=
      fun i => confocal_term_identity _ _ (x i) lam₁ lam₂ (hcomp i)
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [hdot, hx₁, hx₂, sub_self, zero_div]

theorem confocal_signature_trichotomy {a b c lam : ℝ}
    (hc0 : 0 < c) (hcb : c < b) (hba : b < a)
    (ha : lam ≠ a ^ 2) (hb : lam ≠ b ^ 2) (hc : lam ≠ c ^ 2) :
    let Q := confocalResolvent a b c lam
    (lam < c ^ 2 ∧ 0 < Q 0 0 ∧ 0 < Q 1 1 ∧ 0 < Q 2 2 ∧ 0 < Q.det) ∨
      (c ^ 2 < lam ∧ lam < b ^ 2 ∧ 0 < Q 0 0 ∧ 0 < Q 1 1 ∧ Q 2 2 < 0 ∧ Q.det < 0) ∨
      (b ^ 2 < lam ∧ lam < a ^ 2 ∧ 0 < Q 0 0 ∧ Q 1 1 < 0 ∧ Q 2 2 < 0 ∧ 0 < Q.det) ∨
      (a ^ 2 < lam ∧ Q 0 0 < 0 ∧ Q 1 1 < 0 ∧ Q 2 2 < 0 ∧ Q.det < 0) := by
  intro Q
  have hc2 : c ^ 2 < b ^ 2 := by nlinarith [hc0, hcb]
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith [hc0, hcb, hba]
  rcases lt_or_gt_of_ne hc with hlc | hcl
  · left
    have h0 : 0 < a ^ 2 - lam := by linarith
    have h1 : 0 < b ^ 2 - lam := by linarith
    have h2 : 0 < c ^ 2 - lam := by linarith
    refine ⟨hlc, ?_, ?_, ?_, ?_⟩
    · simp [Q, confocalResolvent, confocalAxesSq, h0]
    · simp [Q, confocalResolvent, confocalAxesSq, h1]
    · simp [Q, confocalResolvent, confocalAxesSq, h2]
    · dsimp [Q]; rw [confocalResolvent_det]; positivity
  · rcases lt_or_gt_of_ne hb with hlb | hbl
    · right; left
      have h0 : 0 < a ^ 2 - lam := by linarith
      have h1 : 0 < b ^ 2 - lam := by linarith
      have h2 : c ^ 2 - lam < 0 := by linarith
      refine ⟨hcl, hlb, ?_, ?_, ?_, ?_⟩
      · simp [Q, confocalResolvent, confocalAxesSq, h0]
      · simp [Q, confocalResolvent, confocalAxesSq, h1]
      · simp [Q, confocalResolvent, confocalAxesSq, h2]
      · dsimp [Q]; rw [confocalResolvent_det, inv_lt_zero]
        exact mul_neg_of_pos_of_neg (mul_pos h0 h1) h2
    · rcases lt_or_gt_of_ne ha with hla | hal
      · right; right; left
        have h0 : 0 < a ^ 2 - lam := by linarith
        have h1 : b ^ 2 - lam < 0 := by linarith
        have h2 : c ^ 2 - lam < 0 := by linarith
        refine ⟨hbl, hla, ?_, ?_, ?_, ?_⟩
        · simp [Q, confocalResolvent, confocalAxesSq, h0]
        · simp [Q, confocalResolvent, confocalAxesSq, h1]
        · simp [Q, confocalResolvent, confocalAxesSq, h2]
        · dsimp [Q]; rw [confocalResolvent_det, inv_pos]
          nlinarith [mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2)]
      · right; right; right
        have h0 : a ^ 2 - lam < 0 := by linarith
        have h1 : b ^ 2 - lam < 0 := by linarith
        have h2 : c ^ 2 - lam < 0 := by linarith
        refine ⟨hal, ?_, ?_, ?_, ?_⟩
        · simp [Q, confocalResolvent, confocalAxesSq, h0]
        · simp [Q, confocalResolvent, confocalAxesSq, h1]
        · simp [Q, confocalResolvent, confocalAxesSq, h2]
        · dsimp [Q]; rw [confocalResolvent_det, inv_lt_zero]
          exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 h1) h2

end NilssonVolumeWhiteningAndConfocalPencil

section GaussianCurvatureSignFlip

def quadricSectionX (α β y : ℝ) : ℝ :=
  Real.sqrt ((1 - β * y ^ 2) / α)

theorem quadricSectionX_secondDeriv {α : ℝ} (hα : 0 < α) (β : ℝ) :
    let x₀ := 1 / Real.sqrt α
    HasDerivAt (fun y => -(β * y) / (α * quadricSectionX α β y)) (-(β / (α * x₀))) 0 := by
  intro x₀
  have hx₀ : 0 < x₀ := one_div_pos.mpr (Real.sqrt_pos.mpr hα)
  have hval0 : quadricSectionX α β 0 = x₀ := by
    unfold quadricSectionX
    simp [x₀]
  have hnum : HasDerivAt (fun y : ℝ => -(β * y)) (-β) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul β).neg using 1
    · rfl
    · ring
  have hden_inner : HasDerivAt (fun y : ℝ => (1 - β * y ^ 2) / α) 0 0 := by
    have hpow : HasDerivAt (fun y : ℝ => 1 - β * y ^ 2) 0 0 := by
      have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul β)
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2 using 1
      norm_num
    simpa using hpow.div_const α
  have hden : HasDerivAt (fun y => α * quadricSectionX α β y) 0 0 := by
    have hpos : (1 - β * (0 : ℝ) ^ 2) / α ≠ 0 := by simp [hα.ne']
    have hsqrt := hden_inner.sqrt hpos
    convert hsqrt.const_mul α using 1
    · rfl
    · ring
  have hdiv := hnum.div hden (by rw [hval0]; exact (mul_pos hα hx₀).ne')
  convert hdiv using 1
  rw [hval0]
  field_simp [hα.ne', hx₀.ne']
  ring

theorem quadricVertex_gaussianCurvature {α β γ : ℝ} (hα : 0 < α) :
    let x₀ := 1 / Real.sqrt α
    (-(β / (α * x₀))) * (-(γ / (α * x₀))) = β * γ / α := by
  intro x₀
  have hsq : x₀ ^ 2 = 1 / α := by
    dsimp [x₀]
    rw [div_pow, one_pow, Real.sq_sqrt hα.le]
  calc (-(β / (α * x₀))) * (-(γ / (α * x₀)))
      = (β * γ) / (α ^ 2 * x₀ ^ 2) := by ring
    _ = (β * γ) / (α ^ 2 * (1 / α)) := by rw [hsq]
    _ = β * γ / α := by field_simp [hα.ne']

theorem gaussianCurvature_sign_classification {α β γ : ℝ} (hα : 0 < α) :
    (0 < β → 0 < γ → 0 < β * γ / α) ∧
      (0 < β → γ < 0 → β * γ / α < 0) ∧
      (β < 0 → γ < 0 → 0 < β * γ / α) := by
  refine ⟨fun hβ hγ => div_pos (mul_pos hβ hγ) hα,
    fun hβ hγ => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hγ) hα,
    fun hβ hγ => div_pos (mul_pos_of_neg_of_neg hβ hγ) hα⟩

end GaussianCurvatureSignFlip

section ThreeSurfaceC1SeamStitching

def capSurf (αc γc zc : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  αc * (p 0 ^ 2 + p 1 ^ 2) + γc * (p 2 - zc) ^ 2 - 1

def neckSurf (αn γn : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  αn * (p 0 ^ 2 + p 1 ^ 2) - γn * p 2 ^ 2 - 1

def capGrad (αc γc zc : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * αc * p 0, 2 * αc * p 1, 2 * γc * (p 2 - zc)]

def neckGrad (αn γn : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * αn * p 0, 2 * αn * p 1, -(2 * γn * p 2)]

theorem capSurf_directional_hasDerivAt (αc γc zc : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => capSurf αc γc zc (p + t • v))
      (capGrad αc γc zc p ⬝ᵥ v) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (p 0 + t * v 0) ^ 2) (2 * p 0 * v 0) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0) using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have h1 : HasDerivAt (fun t : ℝ => (p 1 + t * v 1) ^ 2) (2 * p 1 * v 1) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1) using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have h2 : HasDerivAt (fun t : ℝ => (p 2 + t * v 2 - zc) ^ 2) (2 * (p 2 - zc) * v 2) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 2 + t * v 2 - zc) (v 2) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).sub_const zc using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have htot := (((h0.add h1).const_mul αc).add (h2.const_mul γc)).sub_const 1
  convert htot using 1
  · funext t; simp [capSurf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [capGrad, dotProduct, Fin.sum_univ_three]; ring

theorem neckSurf_directional_hasDerivAt (αn γn : ℝ) (p v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => neckSurf αn γn (p + t • v))
      (neckGrad αn γn p ⬝ᵥ v) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (p 0 + t * v 0) ^ 2) (2 * p 0 * v 0) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0) using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have h1 : HasDerivAt (fun t : ℝ => (p 1 + t * v 1) ^ 2) (2 * p 1 * v 1) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1) using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have h2 : HasDerivAt (fun t : ℝ => (p 2 + t * v 2) ^ 2) (2 * p 2 * v 2) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2) using 1
      · funext t; simp [mul_comm]
      · simp
    convert hl.pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have htot := (((h0.add h1).const_mul αn).sub (h2.const_mul γn)).sub_const 1
  convert htot using 1
  · funext t; simp [neckSurf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [neckGrad, dotProduct, Fin.sum_univ_three]; ring

theorem c1_stitching_master_identity {αc γc αn γn zc zs rs : ℝ} (hrs : rs ≠ 0)
    (hcap0 : αc * rs ^ 2 + γc * (zs - zc) ^ 2 = 1)
    (hneck0 : αn * rs ^ 2 - γn * zs ^ 2 = 1) :
    let d := zc - zs
    (αn * γc * (zs - zc) + αc * γn * zs = 0) ↔
      (γn * zs - γc * d = γc * γn * zs * d * zc) := by
  intro d
  have h1 : αn * γc * (zs - zc) + αc * γn * zs = 0 ↔
      rs ^ 2 * (αn * γc * (zs - zc) + αc * γn * zs) = 0 := by
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hrs)
  have hαc : αc * rs ^ 2 = 1 - γc * d ^ 2 := by
    dsimp [d]; linear_combination hcap0
  have hαn : αn * rs ^ 2 = 1 + γn * zs ^ 2 := by linear_combination hneck0
  have hid : rs ^ 2 * (αn * γc * (zs - zc) + αc * γn * zs) =
      (γn * zs - γc * d) - γc * γn * zs * d * zc := by
    calc rs ^ 2 * (αn * γc * (zs - zc) + αc * γn * zs)
        = (αn * rs ^ 2) * γc * (-d) + (αc * rs ^ 2) * γn * zs := by
            dsimp [d]; ring
      _ = (1 + γn * zs ^ 2) * γc * (-d) + (1 - γc * d ^ 2) * γn * zs := by
            rw [hαn, hαc]
      _ = (γn * zs - γc * d) - γc * γn * zs * d * zc := by
            dsimp [d]; ring
  rw [h1, hid, sub_eq_zero]

theorem cap_neck_c1_stitching {αc γc αn γn zc zs rs : ℝ}
    (hcap0 : αc * rs ^ 2 + γc * (zs - zc) ^ 2 = 1)
    (hneck0 : αn * rs ^ 2 - γn * zs ^ 2 = 1)
    (hc1 : αn * γc * (zs - zc) + αc * γn * zs = 0)
    (p : Fin 3 → ℝ) (hp_rad : p 0 ^ 2 + p 1 ^ 2 = rs ^ 2) (hp_z : p 2 = zs) :
    capSurf αc γc zc p = 0 ∧ neckSurf αn γn p = 0 ∧
      αn • capGrad αc γc zc p = αc • neckGrad αn γn p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold capSurf
    rw [hp_rad, hp_z]
    linarith [hcap0]
  · unfold neckSurf
    rw [hp_rad, hp_z]
    linarith [hneck0]
  · ext i
    fin_cases i <;> simp [capGrad, neckGrad, hp_z] <;> [ring; ring; linear_combination 2 * hc1]

theorem cap_neck_tangent_planes_coincide {αc γc αn γn zc zs : ℝ}
    (hαc : αc ≠ 0) (hαn : αn ≠ 0)
    (hc1 : αn * γc * (zs - zc) + αc * γn * zs = 0)
    (p : Fin 3 → ℝ) (hp_z : p 2 = zs) (v : Fin 3 → ℝ) :
    capGrad αc γc zc p ⬝ᵥ v = 0 ↔ neckGrad αn γn p ⬝ᵥ v = 0 := by
  have hcol : αn • capGrad αc γc zc p = αc • neckGrad αn γn p := by
    ext i
    fin_cases i <;> simp [capGrad, neckGrad, hp_z] <;> [ring; ring; linear_combination 2 * hc1]
  have hdot : αn * (capGrad αc γc zc p ⬝ᵥ v) = αc * (neckGrad αn γn p ⬝ᵥ v) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, ← smul_dotProduct, hcol]
  constructor
  · intro h
    rw [h, mul_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left hαc
  · intro h
    rw [h, mul_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hαn

theorem symmetric_doubleCap_neck_stitching {αc γc αn γn zc zs rs : ℝ}
    (hcap0 : αc * rs ^ 2 + γc * (zs - zc) ^ 2 = 1)
    (hneck0 : αn * rs ^ 2 - γn * zs ^ 2 = 1)
    (hc1 : αn * γc * (zs - zc) + αc * γn * zs = 0)
    (p : Fin 3 → ℝ) (hp_rad : p 0 ^ 2 + p 1 ^ 2 = rs ^ 2) (hp_z : p 2 = -zs) :
    capSurf αc γc (-zc) p = 0 ∧ neckSurf αn γn p = 0 ∧
      αn • capGrad αc γc (-zc) p = αc • neckGrad αn γn p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold capSurf
    rw [hp_rad, hp_z]
    have hsq : (-zs - -zc) ^ 2 = (zs - zc) ^ 2 := by ring
    rw [hsq]
    linarith [hcap0]
  · unfold neckSurf
    rw [hp_rad, hp_z, neg_sq]
    linarith [hneck0]
  · ext i
    fin_cases i <;> simp [capGrad, neckGrad, hp_z] <;> [ring; ring; linear_combination -2 * hc1]

end ThreeSurfaceC1SeamStitching

section PluckerKleinSimultaneousVanishingAndWitness

def pluckerCoord (Z : Matrix (Fin 4) (Fin 2) ℂ) (i j : Fin 4) : ℂ :=
  Z i 0 * Z j 1 - Z j 0 * Z i 1

theorem plucker_satisfies_kleinQuadric (Z : Matrix (Fin 4) (Fin 2) ℂ) :
    pluckerCoord Z 0 1 * pluckerCoord Z 2 3 -
      pluckerCoord Z 0 2 * pluckerCoord Z 1 3 +
      pluckerCoord Z 0 3 * pluckerCoord Z 1 2 = 0 := by
  unfold pluckerCoord
  ring

def pluckerFromHermitian (H : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i with
    | 0 => if j = 0 then 1 else 0
    | 1 => if j = 1 then 1 else 0
    | 2 => Complex.I * H 0 j
    | 3 => Complex.I * H 1 j

def J4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

def matE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def matE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem J4_noncomm_witness :
    matE01 * matE10 ≠ matE10 * matE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matE01, matE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem pluckerFromHermitian_isotropic {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) :
    (pluckerFromHermitian H)ᴴ * J4 * pluckerFromHermitian H = 0 := by
  ext a b
  have h00 : starRingEnd ℂ (H 0 0) = H 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hH.eq
  have h11 : starRingEnd ℂ (H 1 1) = H 1 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hH.eq
  have h01 : starRingEnd ℂ (H 1 0) = H 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hH.eq
  have h10 : starRingEnd ℂ (H 0 1) = H 1 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hH.eq
  fin_cases a <;> fin_cases b <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      J4, pluckerFromHermitian]; simp only [h00, h11, h01, h10]; ring)

theorem pluckerFromHermitian_p23 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pluckerCoord (pluckerFromHermitian H) 2 3 = -H.det := by
  rw [Matrix.det_fin_two]
  simp [pluckerCoord, pluckerFromHermitian]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination H 0 0 * H 1 1 * hI - H 1 0 * H 0 1 * hI

def capHermitian (αc γc zc : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((-capSurf αc γc zc p : ℝ) : ℂ)]

def neckHermitian (αn γn : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((-neckSurf αn γn p : ℝ) : ℂ)]

theorem capHermitian_isHermitian (αc γc zc : ℝ) (p : Fin 3 → ℝ) :
    (capHermitian αc γc zc p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capHermitian, Matrix.conjTranspose_apply]

theorem neckHermitian_isHermitian (αn γn : ℝ) (p : Fin 3 → ℝ) :
    (neckHermitian αn γn p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neckHermitian, Matrix.conjTranspose_apply]

theorem cap_neck_klein_simultaneous_vanishing {αc γc αn γn zc zs rs : ℝ}
    (hcap0 : αc * rs ^ 2 + γc * (zs - zc) ^ 2 = 1)
    (hneck0 : αn * rs ^ 2 - γn * zs ^ 2 = 1)
    (hc1 : αn * γc * (zs - zc) + αc * γn * zs = 0)
    (p : Fin 3 → ℝ) (hp_rad : p 0 ^ 2 + p 1 ^ 2 = rs ^ 2) (hp_z : p 2 = zs) :
    let Zc := pluckerFromHermitian (capHermitian αc γc zc p)
    let Zn := pluckerFromHermitian (neckHermitian αn γn p)
    Zcᴴ * J4 * Zc = 0 ∧ Znᴴ * J4 * Zn = 0 ∧
      pluckerCoord Zc 2 3 = 0 ∧ pluckerCoord Zn 2 3 = 0 ∧
      αn • capGrad αc γc zc p = αc • neckGrad αn γn p := by
  intro Zc Zn
  have hst := cap_neck_c1_stitching hcap0 hneck0 hc1 p hp_rad hp_z
  have hp23c : pluckerCoord Zc 2 3 = (capSurf αc γc zc p : ℂ) := by
    dsimp [Zc]
    rw [pluckerFromHermitian_p23, Matrix.det_fin_two]
    simp [capHermitian]
  have hp23n : pluckerCoord Zn 2 3 = (neckSurf αn γn p : ℂ) := by
    dsimp [Zn]
    rw [pluckerFromHermitian_p23, Matrix.det_fin_two]
    simp [neckHermitian]
  refine ⟨pluckerFromHermitian_isotropic (capHermitian_isHermitian αc γc zc p),
    pluckerFromHermitian_isotropic (neckHermitian_isHermitian αn γn p),
    ?_, ?_, hst.2.2⟩
  · rw [hp23c, hst.1, Complex.ofReal_zero]
  · rw [hp23n, hst.2.1, Complex.ofReal_zero]

theorem seam_integer_witness :
    let αc : ℝ := 3 / 16
    let γc : ℝ := 1 / 16
    let zc : ℝ := 4
    let αn : ℝ := 3 / 8
    let γn : ℝ := 1 / 8
    let zs : ℝ := 2
    let rs : ℝ := 2
    let p : Fin 3 → ℝ := ![2, 0, 2]
    0 < αc ∧ 0 < γc ∧ 0 < αn ∧ 0 < γn ∧
      capSurf αc γc zc p = 0 ∧ neckSurf αn γn p = 0 ∧
      αn • capGrad αc γc zc p = αc • neckGrad αn γn p ∧
      pluckerCoord (pluckerFromHermitian (capHermitian αc γc zc p)) 2 3 = 0 ∧
      pluckerCoord (pluckerFromHermitian (neckHermitian αn γn p)) 2 3 = 0 ∧
      ((16 : ℝ) • capSurf αc γc zc p = 0 ∧ (8 : ℝ) • neckSurf αn γn p = 0) ∧
      ((16 : ℝ) • capGrad αc γc zc p = ![12, 0, -4] ∧
        (8 : ℝ) • neckGrad αn γn p = ![12, 0, -4]) := by
  intro αc γc zc αn γn zs rs p
  have hcap0 : αc * rs ^ 2 + γc * (zs - zc) ^ 2 = 1 := by
    dsimp [αc, γc, zc, zs, rs]; norm_num
  have hneck0 : αn * rs ^ 2 - γn * zs ^ 2 = 1 := by
    dsimp [αn, γn, zs, rs]; norm_num
  have hc1 : αn * γc * (zs - zc) + αc * γn * zs = 0 := by
    dsimp [αc, γc, αn, γn, zc, zs]; norm_num
  have hrad : p 0 ^ 2 + p 1 ^ 2 = rs ^ 2 := by
    dsimp [p, rs]; norm_num
  have hz : p 2 = zs := by
    dsimp [p, zs]
  have hk := cap_neck_klein_simultaneous_vanishing hcap0 hneck0 hc1 p hrad hz
  have hst := cap_neck_c1_stitching hcap0 hneck0 hc1 p hrad hz
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hst.1, hst.2.1, hst.2.2, hk.2.2.1, hk.2.2.2.1,
    ⟨by rw [hst.1, smul_zero], by rw [hst.2.1, smul_zero]⟩,
    ⟨?_, ?_⟩⟩
  · ext i; fin_cases i <;> (simp [capGrad, αc, γc, zc, p]; try norm_num)
  · ext i; fin_cases i <;> (simp [neckGrad, αn, γn, p]; try norm_num)

end PluckerKleinSimultaneousVanishingAndWitness

end ConfocalSeamStitchingPluckerKlein
