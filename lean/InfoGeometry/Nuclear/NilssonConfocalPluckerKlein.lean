/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nilsson Confocal Plücker–Klein Quadrics

Formalizes the Nilsson anisotropic harmonic oscillator whitening matrix,
volume-conserving confocal resolvent, Jacobi confocal orthogonality,
four-regime topology-change classification, Plücker–Klein Hermitian
soldering, and Möbius cross-ratio invariance.
-/

set_option autoImplicit false

noncomputable section

namespace NilssonConfocalPluckerKlein

open Matrix

section NilssonOscillatorAndWhitening

def nilssonPotential (m ωx ωy ωz : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * (ωx ^ 2 * x 0 ^ 2 + ωy ^ 2 * x 1 ^ 2 + ωz ^ 2 * x 2 ^ 2)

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

theorem nilssonWhitening_reduces_ellipsoid {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let L := nilssonWhitening a b c
    let Q := nilssonQuadric a b c
    let Linv := Matrix.diagonal ![a, b, c]
    Lᵀ * Linv * Linv * L = 1 ∧ Linv * Q * Linv = 1 := by
  intro L Q Linv
  have hLT : Lᵀ = L := Matrix.diagonal_transpose _
  refine ⟨?_, ?_⟩
  · rw [hLT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Linv, nilssonWhitening, Matrix.mul_apply, Matrix.diagonal_apply, ha, hb, hc]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Linv, nilssonQuadric, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      field_simp [ha, hb, hc]

theorem nilssonPotential_eq_quadric (m ω₀ a b c : ℝ) (x : Fin 3 → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    nilssonPotential m (ω₀ / a) (ω₀ / b) (ω₀ / c) x =
      (1 / 2 : ℝ) * m * ω₀ ^ 2 * (x ⬝ᵥ (nilssonQuadric a b c *ᵥ x)) := by
  unfold nilssonPotential nilssonQuadric
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inv_pow]
  field_simp [ha, hb, hc]

end NilssonOscillatorAndWhitening

section ConfocalResolventAndTopologyChange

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

theorem ellipsoid_regime {a b c lam : ℝ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a)
    (hlam : lam < c ^ 2) :
    let Q := confocalResolvent a b c lam
    0 < Q 0 0 ∧ 0 < Q 1 1 ∧ 0 < Q 2 2 ∧ 0 < Q.det ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ (Q *ᵥ x) = 1 → x ⬝ᵥ x ≤ a ^ 2 - lam := by
  intro Q
  have hc2 : c ^ 2 < b ^ 2 := by nlinarith [hc0, hcb]
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith [hc0, hcb, hba]
  have hc_pos : 0 < c ^ 2 - lam := by linarith [hlam]
  have hb_pos : 0 < b ^ 2 - lam := by linarith [hc2, hc_pos]
  have ha_pos : 0 < a ^ 2 - lam := by linarith [hb2, hb_pos]
  have h0 : 0 < Q 0 0 := by simp [Q, confocalResolvent, confocalAxesSq, ha_pos]
  have h1 : 0 < Q 1 1 := by simp [Q, confocalResolvent, confocalAxesSq, hb_pos]
  have h2 : 0 < Q 2 2 := by simp [Q, confocalResolvent, confocalAxesSq, hc_pos]
  have hdet : 0 < Q.det := by
    dsimp [Q]; rw [confocalResolvent_det]; positivity
  refine ⟨h0, h1, h2, hdet, fun x hx => ?_⟩
  have hmin : (a ^ 2 - lam)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Q, confocalResolvent, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (a ^ 2 - lam)⁻¹ ≤ (confocalAxesSq a b c i - lam)⁻¹ := by
      fin_cases i
      · simp [confocalAxesSq]
      · simp [confocalAxesSq]
        rw [← one_div, ← one_div, div_le_div_iff₀ ha_pos hb_pos, one_mul, one_mul]
        linarith
      · simp [confocalAxesSq]
        rw [← one_div, ← one_div, div_le_div_iff₀ ha_pos hc_pos, one_mul, one_mul]
        linarith
    have hmul := mul_le_mul_of_nonneg_right hi (mul_self_nonneg (x i))
    simpa [mul_assoc, mul_left_comm] using hmul
  rw [hx] at hmin
  have hle := mul_le_mul_of_nonneg_left hmin ha_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_one] at hle
  exact hle

theorem oneSheetHyperboloid_neck_regime {a b c lam : ℝ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a)
    (hlam1 : c ^ 2 < lam) (hlam2 : lam < b ^ 2) :
    let Q := confocalResolvent a b c lam
    0 < Q 0 0 ∧ 0 < Q 1 1 ∧ Q 2 2 < 0 ∧ Q.det < 0 := by
  intro Q
  have hc2 : c ^ 2 < b ^ 2 := by nlinarith [hc0, hcb]
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith [hc0, hcb, hba]
  have hb_pos : 0 < b ^ 2 - lam := by linarith [hlam2]
  have ha_pos : 0 < a ^ 2 - lam := by linarith [hb2, hb_pos]
  have hc_neg : c ^ 2 - lam < 0 := by linarith [hlam1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Q, confocalResolvent, confocalAxesSq, ha_pos]
  · simp [Q, confocalResolvent, confocalAxesSq, hb_pos]
  · simp [Q, confocalResolvent, confocalAxesSq, hc_neg]
  · dsimp [Q]
    rw [confocalResolvent_det, inv_lt_zero]
    exact mul_neg_of_pos_of_neg (mul_pos ha_pos hb_pos) hc_neg

theorem twoSheetHyperboloid_scission_regime {a b c lam : ℝ} (hc0 : 0 < c) (hcb : c < b)
    (hba : b < a) (hlam1 : b ^ 2 < lam) (hlam2 : lam < a ^ 2) :
    let Q := confocalResolvent a b c lam
    0 < Q 0 0 ∧ Q 1 1 < 0 ∧ Q 2 2 < 0 ∧ 0 < Q.det ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ (Q *ᵥ x) = 1 →
        Real.sqrt (a ^ 2 - lam) ≤ x 0 ∨ x 0 ≤ -Real.sqrt (a ^ 2 - lam) := by
  intro Q
  have hc2 : c ^ 2 < b ^ 2 := by nlinarith [hc0, hcb]
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith [hc0, hcb, hba]
  have ha_pos : 0 < a ^ 2 - lam := by linarith [hlam2, hb2, hba]
  have hb_neg : b ^ 2 - lam < 0 := by linarith [hlam1]
  have hc_neg : c ^ 2 - lam < 0 := by linarith [hc2, hb_neg]
  have h0 : 0 < Q 0 0 := by simp [Q, confocalResolvent, confocalAxesSq, ha_pos]
  have h1 : Q 1 1 < 0 := by simp [Q, confocalResolvent, confocalAxesSq, hb_neg]
  have h2 : Q 2 2 < 0 := by simp [Q, confocalResolvent, confocalAxesSq, hc_neg]
  have hdet : 0 < Q.det := by
    dsimp [Q]
    rw [confocalResolvent_det, inv_pos]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_neg
  refine ⟨h0, h1, h2, hdet, fun x hx => ?_⟩
  have hx_exp : (a ^ 2 - lam)⁻¹ * x 0 ^ 2 + (b ^ 2 - lam)⁻¹ * x 1 ^ 2 +
      (c ^ 2 - lam)⁻¹ * x 2 ^ 2 = 1 := by
    have hdot : x ⬝ᵥ (Q *ᵥ x) = (a ^ 2 - lam)⁻¹ * x 0 ^ 2 + (b ^ 2 - lam)⁻¹ * x 1 ^ 2 +
        (c ^ 2 - lam)⁻¹ * x 2 ^ 2 := by
      simp [Q, confocalResolvent, confocalAxesSq, dotProduct, Matrix.mulVec_diagonal,
        Fin.sum_univ_three]
      ring
    linarith
  have hb_term : (b ^ 2 - lam)⁻¹ * x 1 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hb_neg.le) (sq_nonneg _)
  have hc_term : (c ^ 2 - lam)⁻¹ * x 2 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hc_neg.le) (sq_nonneg _)
  have hx0_ge : 1 ≤ (a ^ 2 - lam)⁻¹ * x 0 ^ 2 := by linarith
  have hsq_ge : a ^ 2 - lam ≤ x 0 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hx0_ge ha_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_one] at h
    exact h
  have habs : Real.sqrt (a ^ 2 - lam) ≤ |x 0| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_ge
  rcases le_or_gt 0 (x 0) with hx0 | hx0
  · left; rwa [abs_of_nonneg hx0] at habs
  · right; rw [abs_of_neg hx0] at habs; linarith

theorem empty_locus_regime {a b c lam : ℝ} (hc0 : 0 < c) (hcb : c < b) (hba : b < a)
    (hlam : a ^ 2 < lam) :
    let Q := confocalResolvent a b c lam
    Q 0 0 < 0 ∧ Q 1 1 < 0 ∧ Q 2 2 < 0 ∧ Q.det < 0 ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ (Q *ᵥ x) ≠ 1 := by
  intro Q
  have hc2 : c ^ 2 < b ^ 2 := by nlinarith [hc0, hcb]
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith [hc0, hcb, hba]
  have ha_neg : a ^ 2 - lam < 0 := by linarith [hlam]
  have hb_neg : b ^ 2 - lam < 0 := by linarith [hb2, ha_neg]
  have hc_neg : c ^ 2 - lam < 0 := by linarith [hc2, hb_neg]
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp [Q, confocalResolvent, confocalAxesSq, ha_neg]
  · simp [Q, confocalResolvent, confocalAxesSq, hb_neg]
  · simp [Q, confocalResolvent, confocalAxesSq, hc_neg]
  · dsimp [Q]
    rw [confocalResolvent_det, inv_lt_zero]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_neg
  · have hle : x ⬝ᵥ (Q *ᵥ x) ≤ 0 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Q, confocalResolvent]
      refine Finset.sum_nonpos fun i _ => ?_
      have hi : (confocalAxesSq a b c i - lam)⁻¹ < 0 := by
        fin_cases i <;> simp [confocalAxesSq, ha_neg, hb_neg, hc_neg]
      have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
      calc x i * ((confocalAxesSq a b c i - lam)⁻¹ * x i)
          = (confocalAxesSq a b c i - lam)⁻¹ * (x i * x i) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi.le hsq
    linarith

end ConfocalResolventAndTopologyChange

section PluckerKleinQuadricAndHermitianSoldering

def pluckerCoord (Z : Matrix (Fin 4) (Fin 2) ℂ) (i j : Fin 4) : ℂ :=
  Z i 0 * Z j 1 - Z j 0 * Z i 1

theorem pluckerCoord_antisymm (Z : Matrix (Fin 4) (Fin 2) ℂ) (i j : Fin 4) :
    pluckerCoord Z j i = -pluckerCoord Z i j := by
  unfold pluckerCoord
  ring

theorem plucker_satisfies_kleinQuadric (Z : Matrix (Fin 4) (Fin 2) ℂ) :
    pluckerCoord Z 0 1 * pluckerCoord Z 2 3 -
      pluckerCoord Z 0 2 * pluckerCoord Z 1 3 +
      pluckerCoord Z 0 3 * pluckerCoord Z 1 2 = 0 := by
  unfold pluckerCoord
  ring

theorem plucker_gl2_equivariant (Z : Matrix (Fin 4) (Fin 2) ℂ)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    pluckerCoord (Z * G) i j = G.det * pluckerCoord Z i j := by
  unfold pluckerCoord
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

def pluckerFromHermitian (H : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i with
    | 0 => if j = 0 then 1 else 0
    | 1 => if j = 1 then 1 else 0
    | 2 => Complex.I * H 0 j
    | 3 => Complex.I * H 1 j

theorem pluckerFromHermitian_coords (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pluckerCoord (pluckerFromHermitian H) 0 1 = 1 ∧
      pluckerCoord (pluckerFromHermitian H) 2 3 = -H.det ∧
      pluckerCoord (pluckerFromHermitian H) 0 2 = Complex.I * H 0 1 ∧
      pluckerCoord (pluckerFromHermitian H) 0 3 = Complex.I * H 1 1 ∧
      pluckerCoord (pluckerFromHermitian H) 1 2 = -(Complex.I * H 0 0) ∧
      pluckerCoord (pluckerFromHermitian H) 1 3 = -(Complex.I * H 1 0) := by
  rw [Matrix.det_fin_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pluckerCoord, pluckerFromHermitian]
  · simp [pluckerCoord, pluckerFromHermitian]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination H 0 0 * H 1 1 * hI - H 1 0 * H 0 1 * hI
  · simp [pluckerCoord, pluckerFromHermitian]
  · simp [pluckerCoord, pluckerFromHermitian]
  · simp [pluckerCoord, pluckerFromHermitian]
  · simp [pluckerCoord, pluckerFromHermitian]

def J4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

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

def confocalHermitian (a b c lam : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((1 - x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x) : ℝ) : ℂ)]

theorem confocalHermitian_isHermitian (a b c lam : ℝ) (x : Fin 3 → ℝ) :
    (confocalHermitian a b c lam x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [confocalHermitian, Matrix.conjTranspose_apply]

theorem confocalHermitian_p23_eq (a b c lam : ℝ) (x : Fin 3 → ℝ) :
    pluckerCoord (pluckerFromHermitian (confocalHermitian a b c lam x)) 2 3 =
      ((x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x) - 1 : ℝ) : ℂ) := by
  rw [(pluckerFromHermitian_coords (confocalHermitian a b c lam x)).2.1, Matrix.det_fin_two]
  simp [confocalHermitian]

theorem confocal_quadric_iff_klein_p23_zero (a b c lam : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (confocalResolvent a b c lam *ᵥ x) = 1 ↔
      pluckerCoord (pluckerFromHermitian (confocalHermitian a b c lam x)) 2 3 = 0 := by
  rw [confocalHermitian_p23_eq, Complex.ofReal_eq_zero, sub_eq_zero]

def pauli (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := pauli 1
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := pauli 2

theorem pauli_noncomm_witness :
    pauli1 * pauli2 ≠ pauli2 * pauli1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [pauli1, pauli2, pauli, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h2i : (2 : ℂ) * Complex.I = 0 := by linear_combination h00
  simp [Complex.I_ne_zero] at h2i

def nilssonPauliHermitian (a b c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauli 0 + (a⁻¹ * x 0) • pauli 1 + (b⁻¹ * x 1) • pauli 2 + (c⁻¹ * x 2) • pauli 3

theorem nilssonPauliHermitian_isHermitian (a b c : ℝ) (x : Fin 3 → ℝ) :
    (nilssonPauliHermitian a b c x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilssonPauliHermitian, pauli, Matrix.conjTranspose_apply, Complex.real_smul]

theorem nilssonPauliHermitian_det_eq_ellipsoid (a b c : ℝ) (x : Fin 3 → ℝ) :
    (nilssonPauliHermitian a b c x).det =
      ((1 - x ⬝ᵥ (confocalResolvent a b c 0 *ᵥ x) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, confocalResolvent_at_zero]
  simp [nilssonPauliHermitian, pauli, nilssonQuadric, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_three, Complex.real_smul]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem nilsson_ellipsoid_iff_null_spinor (a b c : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (confocalResolvent a b c 0 *ᵥ x) = 1 ↔
      ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ nilssonPauliHermitian a b c x *ᵥ u = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff (M := nilssonPauliHermitian a b c x),
    nilssonPauliHermitian_det_eq_ellipsoid, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

theorem nilsson_ellipsoid_iff_klein_p23_zero (a b c : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (confocalResolvent a b c 0 *ᵥ x) = 1 ↔
      pluckerCoord (pluckerFromHermitian (nilssonPauliHermitian a b c x)) 2 3 = 0 := by
  rw [(pluckerFromHermitian_coords (nilssonPauliHermitian a b c x)).2.1,
    nilssonPauliHermitian_det_eq_ellipsoid, neg_eq_zero, Complex.ofReal_eq_zero,
    sub_eq_zero, eq_comm]

end PluckerKleinQuadricAndHermitianSoldering

section TwistorMonodromyAndCrossRatio

def mobiusAction (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1)

def crossRatio (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))

private lemma mobius_diff_scalar (m00 m01 m10 m11 z w : ℂ)
    (hz : m10 * z + m11 ≠ 0) (hw : m10 * w + m11 ≠ 0) :
    (m00 * z + m01) / (m10 * z + m11) - (m00 * w + m01) / (m10 * w + m11) =
      (m00 * m11 - m01 * m10) * (z - w) / ((m10 * z + m11) * (m10 * w + m11)) := by
  have hz' : z * m10 + m11 ≠ 0 := by rwa [mul_comm]
  have hw' : w * m10 + m11 ≠ 0 := by rwa [mul_comm]
  field_simp [hz, hw, hz', hw']
  ring

private lemma crossRatio_cancel (det d1 d2 d3 d4 z₁ z₂ z₃ z₄ : ℂ)
    (hdet : det ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0)
    (hz14 : z₁ - z₄ ≠ 0) (hz23 : z₂ - z₃ ≠ 0) :
    ((det * (z₁ - z₃) / (d1 * d3)) * (det * (z₂ - z₄) / (d2 * d4))) /
      ((det * (z₁ - z₄) / (d1 * d4)) * (det * (z₂ - z₃) / (d2 * d3))) =
      ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) := by
  field_simp [hdet, hd1, hd2, hd3, hd4, hz14, hz23]

theorem mobius_diff_formula (M : Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ)
    (hz : M 1 0 * z + M 1 1 ≠ 0) (hw : M 1 0 * w + M 1 1 ≠ 0) :
    mobiusAction M z - mobiusAction M w =
      M.det * (z - w) / ((M 1 0 * z + M 1 1) * (M 1 0 * w + M 1 1)) := by
  unfold mobiusAction
  rw [Matrix.det_fin_two]
  exact mobius_diff_scalar (M 0 0) (M 0 1) (M 1 0) (M 1 1) z w hz hw

theorem mobius_preserves_crossRatio (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (z₁ z₂ z₃ z₄ : ℂ)
    (h1 : M 1 0 * z₁ + M 1 1 ≠ 0) (h2 : M 1 0 * z₂ + M 1 1 ≠ 0)
    (h3 : M 1 0 * z₃ + M 1 1 ≠ 0) (h4 : M 1 0 * z₄ + M 1 1 ≠ 0)
    (hz14 : z₁ - z₄ ≠ 0) (hz23 : z₂ - z₃ ≠ 0) :
    crossRatio (mobiusAction M z₁) (mobiusAction M z₂)
      (mobiusAction M z₃) (mobiusAction M z₄) = crossRatio z₁ z₂ z₃ z₄ := by
  unfold crossRatio
  rw [mobius_diff_formula M z₁ z₃ h1 h3, mobius_diff_formula M z₂ z₄ h2 h4,
    mobius_diff_formula M z₁ z₄ h1 h4, mobius_diff_formula M z₂ z₃ h2 h3]
  exact crossRatio_cancel M.det _ _ _ _ z₁ z₂ z₃ z₄ hM h1 h2 h3 h4 hz14 hz23

end TwistorMonodromyAndCrossRatio

end NilssonConfocalPluckerKlein
