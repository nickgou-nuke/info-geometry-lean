/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nuclear Fission Confocal Plücker–Klein

Formalizes Drazin/Krein/self-concordant compatibility, volume-conserving
liquid-drop confocal rescaling, Jacobi confocal orthogonality, four-branch
confocal sign classification, C¹ fission surface seam stitching, and
Bruhat-Pauli Plücker–Klein lifting with an explicit prolate integer witness.
-/

set_option autoImplicit false

noncomputable section

namespace NuclearFissionConfocalPlucker

open Matrix
open scoped ComplexOrder

section DrazinKreinAndSelfConcordantCompatibility

structure IsDrazinInverse {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Prop where
  comm : M * D = D * M
  outer : D * M * D = D
  core_abs : M ^ (k + 1) * D = M ^ k

instance : Inhabited (IsDrazinInverse (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
  ⟨⟨by simp, by simp, by simp⟩⟩

def drazinCoreProj {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * D

theorem drazinCoreProj_comm {n : ℕ} {M D : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hD : IsDrazinInverse M D k) : Commute M (drazinCoreProj M D) := by
  unfold Commute SemiconjBy drazinCoreProj
  calc M * (M * D) = M * (D * M) := by rw [hD.comm]
    _ = (M * D) * M := (Matrix.mul_assoc _ _ _).symm

def kreinAdj {n : ℕ} (K A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  K * Aᴴ * K

theorem kreinAdj_involutive {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ}
    (hKh : Kᴴ = K) (hK2 : K * K = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (kreinAdj K A) = A := by
  unfold kreinAdj
  have hconj : (K * Aᴴ * K)ᴴ = K * A * K := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hKh, Matrix.mul_assoc]
  rw [hconj]
  calc K * (K * A * K) * K = (K * K) * A * (K * K) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hK2, Matrix.one_mul, Matrix.mul_one]

theorem kreinAdj_mul {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (hK2 : K * K = 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    kreinAdj K (A * B) = kreinAdj K B * kreinAdj K A := by
  unfold kreinAdj
  rw [Matrix.conjTranspose_mul]
  calc K * (Bᴴ * Aᴴ) * K = K * Bᴴ * 1 * Aᴴ * K := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = K * Bᴴ * (K * K) * Aᴴ * K := by rw [hK2]
    _ = (K * Bᴴ * K) * (K * Aᴴ * K) := by simp only [Matrix.mul_assoc]

def matE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def matE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem mat2c_noncomm_witness :
    matE01 * matE10 ≠ matE10 * matE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matE01, matE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

def InPauliInterior {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  R.PosDef ∧ (1 - R).PosDef

def pauliHessianMetric {n : ℕ} (R V W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (R⁻¹ * V * R⁻¹ * W + (1 - R)⁻¹ * V * (1 - R)⁻¹ * W).trace.re

def pauliBarrierThirdDeriv {n : ℕ} (R V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (-2 : ℝ) * (R⁻¹ * V * R⁻¹ * V * R⁻¹ * V).trace.re +
    (2 : ℝ) * ((1 - R)⁻¹ * V * (1 - R)⁻¹ * V * (1 - R)⁻¹ * V).trace.re

theorem pauliScalar_selfConcordant {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (v : ℝ) :
    |(-2 * x⁻¹ ^ 3 + 2 * (1 - x)⁻¹ ^ 3) * v ^ 3| ≤
      2 * ((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * v ^ 2) ^ (3 / 2 : ℝ) := by
  have hdiff : 4 * ((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * v ^ 2) ^ 3 -
      ((-2 * x⁻¹ ^ 3 + 2 * (1 - x)⁻¹ ^ 3) * v ^ 3) ^ 2 =
      4 * v ^ 6 * (x⁻¹ ^ 2 * (1 - x)⁻¹ ^ 2 *
        (2 * x⁻¹ ^ 2 + 2 * (1 - x)⁻¹ ^ 2 + (x⁻¹ + (1 - x)⁻¹) ^ 2)) := by
    ring
  have hnonneg : 0 ≤ 4 * v ^ 6 * (x⁻¹ ^ 2 * (1 - x)⁻¹ ^ 2 *
      (2 * x⁻¹ ^ 2 + 2 * (1 - x)⁻¹ ^ 2 + (x⁻¹ + (1 - x)⁻¹) ^ 2)) := by
    have hx0' : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hx1' : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hx1).le
    positivity
  let H : ℝ := (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * v ^ 2
  have hH : 0 ≤ H := by positivity
  have hpoly : ((-2 * x⁻¹ ^ 3 + 2 * (1 - x)⁻¹ ^ 3) * v ^ 3) ^ 2 ≤ 4 * H ^ 3 := by
    dsimp [H]; linarith
  have hsqrt := Real.sqrt_le_sqrt hpoly
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have hrhs : Real.sqrt (4 * H ^ 3) = 2 * H ^ (3 / 2 : ℝ) := by
    have h4 : (4 : ℝ) * H ^ 3 = 2 ^ 2 * (H * Real.sqrt H) ^ 2 := by
      have hsq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH
      calc (4 : ℝ) * H ^ 3 = 2 ^ 2 * (H ^ 2 * H) := by ring
        _ = 2 ^ 2 * (H ^ 2 * Real.sqrt H ^ 2) := by rw [hsq]
        _ = 2 ^ 2 * (H * Real.sqrt H) ^ 2 := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by positivity)]
    have hrpow : H ^ (3 / 2 : ℝ) = H * Real.sqrt H := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hH (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow]
  exact hsqrt.trans_eq hrhs

end DrazinKreinAndSelfConcordantCompatibility

section VolumeConservingWhiteningAndConfocalPencil

def whiteningMatrix (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i => (a i)⁻¹)

def quadricFromWhitening (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (whiteningMatrix a)ᵀ * whiteningMatrix a

def VolumeConservingSemiAxes (R₀ : ℝ) (a : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 < a i) ∧ a 0 * a 1 * a 2 = R₀ ^ 3

theorem whiteningMatrix_det {R₀ : ℝ} {a : Fin 3 → ℝ} (hvol : VolumeConservingSemiAxes R₀ a) :
    (whiteningMatrix a).det = (R₀ ^ 3)⁻¹ ∧ (whiteningMatrix a).det = R₀ ^ (-3 : ℤ) := by
  unfold whiteningMatrix
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  have ha0 : a 0 ≠ 0 := (hvol.1 0).ne'
  have ha1 : a 1 ≠ 0 := (hvol.1 1).ne'
  have ha2 : a 2 ≠ 0 := (hvol.1 2).ne'
  have h1 : (a 0)⁻¹ * (a 1)⁻¹ * (a 2)⁻¹ = (R₀ ^ 3)⁻¹ := by
    calc (a 0)⁻¹ * (a 1)⁻¹ * (a 2)⁻¹ = (a 0 * a 1 * a 2)⁻¹ := by field_simp [ha0, ha1, ha2]
      _ = (R₀ ^ 3)⁻¹ := by rw [hvol.2]
  refine ⟨h1, ?_⟩
  rw [h1, _root_.zpow_neg, zpow_ofNat]

theorem quadricFromWhitening_eq (a : Fin 3 → ℝ) :
    quadricFromWhitening a = Matrix.diagonal (fun i => (a i)⁻¹ ^ 2) := by
  unfold quadricFromWhitening whiteningMatrix
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact (sq _).symm

theorem quadricFromWhitening_det {R₀ : ℝ} {a : Fin 3 → ℝ}
    (hvol : VolumeConservingSemiAxes R₀ a) :
    (quadricFromWhitening a).det = (R₀ ^ 6)⁻¹ := by
  unfold quadricFromWhitening
  rw [Matrix.det_mul, Matrix.det_transpose, (whiteningMatrix_det hvol).1]
  rw [← mul_inv, ← pow_add]

def confocalResolvent (d : Fin 3 → ℝ) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i => (d i - lam)⁻¹)

def confocalQuadricForm (d : Fin 3 → ℝ) (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (confocalResolvent d lam *ᵥ x)

theorem confocalResolvent_det (d : Fin 3 → ℝ) (lam : ℝ) :
    (confocalResolvent d lam).det =
      ((d 0 - lam) * (d 1 - lam) * (d 2 - lam))⁻¹ := by
  unfold confocalResolvent
  rw [Matrix.det_diagonal, Fin.prod_univ_three, ← mul_inv, ← mul_inv]

theorem confocalResolvent_eq (d : Fin 3 → ℝ) (lam₁ lam₂ : ℝ)
    (h₁ : ∀ i : Fin 3, d i - lam₁ ≠ 0) (h₂ : ∀ i : Fin 3, d i - lam₂ ≠ 0) :
    confocalResolvent d lam₁ - confocalResolvent d lam₂ =
      (lam₁ - lam₂) • (confocalResolvent d lam₁ * confocalResolvent d lam₂) := by
  unfold confocalResolvent
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    have h1i := h₁ i
    have h2i := h₂ i
    field_simp [h1i, h2i]
    ring
  · simp [hij]

theorem jacobi_confocal_orthogonality {d : Fin 3 → ℝ} {lam₁ lam₂ : ℝ}
    (hne : lam₁ ≠ lam₂)
    (h₁ : ∀ i : Fin 3, d i - lam₁ ≠ 0) (h₂ : ∀ i : Fin 3, d i - lam₂ ≠ 0)
    {x : Fin 3 → ℝ}
    (hx₁ : confocalQuadricForm d lam₁ x = 1)
    (hx₂ : confocalQuadricForm d lam₂ x = 1) :
    (confocalResolvent d lam₁ *ᵥ x) ⬝ᵥ (confocalResolvent d lam₂ *ᵥ x) = 0 := by
  have hsym : (confocalResolvent d lam₁)ᵀ = confocalResolvent d lam₁ :=
    Matrix.diagonal_transpose _
  have hmul : (lam₁ - lam₂) *
      ((confocalResolvent d lam₁ *ᵥ x) ⬝ᵥ (confocalResolvent d lam₂ *ᵥ x)) = 0 := by
    calc (lam₁ - lam₂) * ((confocalResolvent d lam₁ *ᵥ x) ⬝ᵥ (confocalResolvent d lam₂ *ᵥ x))
        = (lam₁ - lam₂) * (x ⬝ᵥ ((confocalResolvent d lam₁ * confocalResolvent d lam₂) *ᵥ x)) := by
            congr 1
            simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diagonal_mul_diagonal,
              confocalResolvent]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [mul_assoc, mul_left_comm]
      _ = x ⬝ᵥ (((lam₁ - lam₂) • (confocalResolvent d lam₁ * confocalResolvent d lam₂)) *ᵥ x) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = x ⬝ᵥ ((confocalResolvent d lam₁ - confocalResolvent d lam₂) *ᵥ x) := by
            rw [← confocalResolvent_eq d lam₁ lam₂ h₁ h₂]
      _ = confocalQuadricForm d lam₁ x - confocalQuadricForm d lam₂ x := by
            rw [Matrix.sub_mulVec, dotProduct_sub]; rfl
      _ = 0 := by rw [hx₁, hx₂, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

def confocalLiquidDropAxes (d : Fin 3 → ℝ) (lam R₀ : ℝ) : Fin 3 → ℝ :=
  fun i => R₀ * |(confocalResolvent d lam).det| ^ (1 / 6 : ℝ) * Real.sqrt |d i - lam|

def confocalLiquidDropRescaled (d : Fin 3 → ℝ) (lam R₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (R₀ ^ (-2 : ℝ) * |(confocalResolvent d lam).det| ^ (-(1 / 3 : ℝ))) •
    confocalResolvent d lam

private lemma liquidDrop_prod_factor (r a b c d : ℝ) :
    (r * a * b) * (r * a * c) * (r * a * d) = r ^ 3 * a ^ 3 * (b * c * d) := by
  ring

theorem confocalLiquidDropAxes_volumeConserving {d : Fin 3 → ℝ} {lam R₀ : ℝ}
    (hR₀ : 0 < R₀) (hreg : ∀ i : Fin 3, d i - lam ≠ 0) :
    VolumeConservingSemiAxes R₀ (confocalLiquidDropAxes d lam R₀) := by
  have hdet_ne : (confocalResolvent d lam).det ≠ 0 := by
    rw [confocalResolvent_det]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero (hreg 0) (hreg 1)) (hreg 2))
  have hdet_pos : 0 < |(confocalResolvent d lam).det| := abs_pos.mpr hdet_ne
  refine ⟨fun i => ?_, ?_⟩
  · unfold confocalLiquidDropAxes
    exact mul_pos (mul_pos hR₀ (Real.rpow_pos_of_pos hdet_pos _))
      (Real.sqrt_pos.mpr (abs_pos.mpr (hreg i)))
  · unfold confocalLiquidDropAxes
    have hprod_abs : |d 0 - lam| * |d 1 - lam| * |d 2 - lam| =
        |(confocalResolvent d lam).det|⁻¹ := by
      rw [confocalResolvent_det, abs_inv, inv_inv, abs_mul, abs_mul]
    have hsqrt_prod :
        Real.sqrt |d 0 - lam| * Real.sqrt |d 1 - lam| * Real.sqrt |d 2 - lam| =
          |(confocalResolvent d lam).det| ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_mul (abs_nonneg _), ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        hprod_abs, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le]
    calc (R₀ * |(confocalResolvent d lam).det| ^ (1 / 6 : ℝ) * Real.sqrt |d 0 - lam|) *
          (R₀ * |(confocalResolvent d lam).det| ^ (1 / 6 : ℝ) * Real.sqrt |d 1 - lam|) *
          (R₀ * |(confocalResolvent d lam).det| ^ (1 / 6 : ℝ) * Real.sqrt |d 2 - lam|)
        = R₀ ^ 3 * (|(confocalResolvent d lam).det| ^ (1 / 6 : ℝ)) ^ 3 *
            (Real.sqrt |d 0 - lam| * Real.sqrt |d 1 - lam| * Real.sqrt |d 2 - lam|) :=
              liquidDrop_prod_factor _ _ _ _ _
      _ = R₀ ^ 3 * |(confocalResolvent d lam).det| ^ (1 / 2 : ℝ) *
            |(confocalResolvent d lam).det| ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (|(confocalResolvent d lam).det| ^ (1 / 6 : ℝ)) 3,
              ← Real.rpow_mul hdet_pos.le, hsqrt_prod]
            norm_num
      _ = R₀ ^ 3 * (|(confocalResolvent d lam).det| ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ))) := by
            rw [mul_assoc, ← Real.rpow_add hdet_pos]
      _ = R₀ ^ 3 := by simp

theorem confocalLiquidDrop_equivalence {d : Fin 3 → ℝ} {lam R₀ : ℝ}
    (hR₀ : 0 < R₀) (hreg : ∀ i : Fin 3, 0 < d i - lam) :
    (whiteningMatrix (confocalLiquidDropAxes d lam R₀)).det = (R₀ ^ 3)⁻¹ ∧
      quadricFromWhitening (confocalLiquidDropAxes d lam R₀) =
        confocalLiquidDropRescaled d lam R₀ ∧
      (confocalLiquidDropRescaled d lam R₀).det = (R₀ ^ 6)⁻¹ := by
  have hreg' : ∀ i : Fin 3, d i - lam ≠ 0 := fun i => (hreg i).ne'
  have hvol := confocalLiquidDropAxes_volumeConserving hR₀ hreg'
  have hquad : quadricFromWhitening (confocalLiquidDropAxes d lam R₀) =
      confocalLiquidDropRescaled d lam R₀ := by
    rw [quadricFromWhitening_eq]
    unfold confocalLiquidDropRescaled confocalLiquidDropAxes confocalResolvent
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hsq_sqrt : (Real.sqrt |d i - lam|) ^ 2 = d i - lam := by
        rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos (hreg i)]
      have hpow_rpow : ((|(confocalResolvent d lam).det| ^ (1 / 6 : ℝ)) ^ 2)⁻¹ =
          |(confocalResolvent d lam).det| ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
        rw [← Real.rpow_neg (abs_nonneg _)]
      have hR0_inv : (R₀ ^ 2)⁻¹ = R₀ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hR₀.le, ← Real.rpow_natCast R₀ 2]
        norm_num
      calc (R₀ * |(confocalResolvent d lam).det| ^ (1 / 6 : ℝ) * Real.sqrt |d i - lam|)⁻¹ ^ 2
          = (R₀ ^ 2)⁻¹ * ((|(confocalResolvent d lam).det| ^ (1 / 6 : ℝ)) ^ 2)⁻¹ *
              ((Real.sqrt |d i - lam|) ^ 2)⁻¹ := by
              rw [inv_pow, mul_pow, mul_pow, mul_inv, mul_inv]
        _ = R₀ ^ (-2 : ℝ) * |(confocalResolvent d lam).det| ^ (-(1 / 3 : ℝ)) *
              (d i - lam)⁻¹ := by
              rw [hR0_inv, hpow_rpow, hsq_sqrt]
    · simp [hij]
  refine ⟨(whiteningMatrix_det hvol).1, hquad, ?_⟩
  rw [← hquad]
  exact quadricFromWhitening_det hvol

inductive ConfocalGeometryBranch where
  | ellipsoid
  | oneSheetHyperboloid
  | twoSheetHyperboloid
  | imaginary
  deriving DecidableEq

def classifyConfocalBranch (d : Fin 3 → ℝ) (lam : ℝ) : ConfocalGeometryBranch :=
  if lam < d 2 then ConfocalGeometryBranch.ellipsoid
  else if lam < d 1 then ConfocalGeometryBranch.oneSheetHyperboloid
  else if lam < d 0 then ConfocalGeometryBranch.twoSheetHyperboloid
  else ConfocalGeometryBranch.imaginary

theorem confocal_sign_trichotomy_classification {d : Fin 3 → ℝ}
    (hord : d 2 < d 1 ∧ d 1 < d 0) {lam : ℝ}
    (hpole0 : lam ≠ d 0) (hpole1 : lam ≠ d 1) (hpole2 : lam ≠ d 2) :
    match classifyConfocalBranch d lam with
    | ConfocalGeometryBranch.ellipsoid =>
        0 < (d 0 - lam)⁻¹ ∧ 0 < (d 1 - lam)⁻¹ ∧ 0 < (d 2 - lam)⁻¹ ∧
          0 < (confocalResolvent d lam).det
    | ConfocalGeometryBranch.oneSheetHyperboloid =>
        0 < (d 0 - lam)⁻¹ ∧ 0 < (d 1 - lam)⁻¹ ∧ (d 2 - lam)⁻¹ < 0 ∧
          (confocalResolvent d lam).det < 0
    | ConfocalGeometryBranch.twoSheetHyperboloid =>
        0 < (d 0 - lam)⁻¹ ∧ (d 1 - lam)⁻¹ < 0 ∧ (d 2 - lam)⁻¹ < 0 ∧
          0 < (confocalResolvent d lam).det
    | ConfocalGeometryBranch.imaginary =>
        (d 0 - lam)⁻¹ < 0 ∧ (d 1 - lam)⁻¹ < 0 ∧ (d 2 - lam)⁻¹ < 0 ∧
          (confocalResolvent d lam).det < 0 := by
  unfold classifyConfocalBranch
  rcases lt_trichotomy lam (d 2) with h2 | h2 | h2
  · simp only [h2, ↓reduceIte]
    have hd2 : 0 < d 2 - lam := sub_pos.mpr h2
    have hd1 : 0 < d 1 - lam := sub_pos.mpr (lt_trans h2 hord.1)
    have hd0 : 0 < d 0 - lam := sub_pos.mpr (lt_trans h2 (lt_trans hord.1 hord.2))
    rw [confocalResolvent_det]
    exact ⟨inv_pos.mpr hd0, inv_pos.mpr hd1, inv_pos.mpr hd2,
      inv_pos.mpr (mul_pos (mul_pos hd0 hd1) hd2)⟩
  · exact absurd h2 hpole2
  · have hnot2 : ¬ lam < d 2 := not_lt.mpr h2.le
    rcases lt_trichotomy lam (d 1) with h1 | h1 | h1
    · simp only [hnot2, h1, ↓reduceIte]
      have hd2 : d 2 - lam < 0 := sub_neg.mpr h2
      have hd1 : 0 < d 1 - lam := sub_pos.mpr h1
      have hd0 : 0 < d 0 - lam := sub_pos.mpr (lt_trans h1 hord.2)
      rw [confocalResolvent_det]
      exact ⟨inv_pos.mpr hd0, inv_pos.mpr hd1, inv_lt_zero.mpr hd2,
        inv_lt_zero.mpr (mul_neg_of_pos_of_neg (mul_pos hd0 hd1) hd2)⟩
    · exact absurd h1 hpole1
    · have hnot1 : ¬ lam < d 1 := not_lt.mpr h1.le
      rcases lt_trichotomy lam (d 0) with h0 | h0 | h0
      · simp only [hnot2, hnot1, h0, ↓reduceIte]
        have hd2 : d 2 - lam < 0 := sub_neg.mpr (lt_trans hord.1 h1)
        have hd1 : d 1 - lam < 0 := sub_neg.mpr h1
        have hd0 : 0 < d 0 - lam := sub_pos.mpr h0
        rw [confocalResolvent_det]
        exact ⟨inv_pos.mpr hd0, inv_lt_zero.mpr hd1, inv_lt_zero.mpr hd2,
          inv_pos.mpr (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hd0 hd1) hd2)⟩
      · exact absurd h0 hpole0
      · have hnot0 : ¬ lam < d 0 := not_lt.mpr h0.le
        simp only [hnot2, hnot1, hnot0, ↓reduceIte]
        have hd0 : d 0 - lam < 0 := sub_neg.mpr h0
        have hd1 : d 1 - lam < 0 := sub_neg.mpr (lt_trans hord.2 h0)
        have hd2 : d 2 - lam < 0 := sub_neg.mpr (lt_trans (lt_trans hord.1 hord.2) h0)
        rw [confocalResolvent_det]
        exact ⟨inv_lt_zero.mpr hd0, inv_lt_zero.mpr hd1, inv_lt_zero.mpr hd2,
          inv_lt_zero.mpr (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hd0 hd1) hd2)⟩

end VolumeConservingWhiteningAndConfocalPencil

section C1FissionSurfaceStitching

def capRadiusSq (Acap Ccap zc z : ℝ) : ℝ :=
  Acap - (Acap / Ccap) * (z - zc) ^ 2

def neckRadiusSq (Aneck Cneck z : ℝ) : ℝ :=
  Aneck + (Aneck / Cneck) * z ^ 2

theorem capRadiusSq_hasDerivAt (Acap Ccap zc z : ℝ) :
    HasDerivAt (capRadiusSq Acap Ccap zc) (2 * (Acap / Ccap) * (zc - z)) z := by
  have hsub : HasDerivAt (fun t => t - zc) 1 z := (hasDerivAt_id z).sub_const zc
  have hpow : HasDerivAt (fun t => (t - zc) ^ 2) (2 * (z - zc) * 1) z := by
    convert hsub.pow 2 using 1
    simp [mul_comm, mul_assoc]
  have hmul := hpow.const_mul (Acap / Ccap)
  have htot := hmul.const_sub Acap
  convert htot using 1
  · funext t; unfold capRadiusSq; ring
  · ring

theorem neckRadiusSq_hasDerivAt (Aneck Cneck z : ℝ) :
    HasDerivAt (neckRadiusSq Aneck Cneck) (2 * (Aneck / Cneck) * z) z := by
  have hpow : HasDerivAt (fun t => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have htot := (hpow.const_mul (Aneck / Cneck)).const_add Aneck
  convert htot using 1
  · funext t; unfold neckRadiusSq; ring
  · ring

def capImplicit (Acap Ccap zc x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / Acap + (z - zc) ^ 2 / Ccap - 1

def neckImplicit (Aneck Cneck x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / Aneck - z ^ 2 / Cneck - 1

def capGrad (Acap Ccap zc x y z : ℝ) : Fin 3 → ℝ :=
  ![2 * x / Acap, 2 * y / Acap, 2 * (z - zc) / Ccap]

def neckGrad (Aneck Cneck x y z : ℝ) : Fin 3 → ℝ :=
  ![2 * x / Aneck, 2 * y / Aneck, -(2 * z / Cneck)]

theorem capImplicit_partial_derivs (Acap Ccap zc x y z : ℝ) :
    HasDerivAt (fun t => capImplicit Acap Ccap zc t y z) (capGrad Acap Ccap zc x y z 0) x ∧
      HasDerivAt (fun t => capImplicit Acap Ccap zc x t z) (capGrad Acap Ccap zc x y z 1) y ∧
      HasDerivAt (fun t => capImplicit Acap Ccap zc x y t) (capGrad Acap Ccap zc x y z 2) z := by
  refine ⟨?_, ?_, ?_⟩
  · have hx := ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const Acap).add_const
      ((z - zc) ^ 2 / Ccap)).sub_const 1
    convert hx using 1
    · funext t; unfold capImplicit; ring
    · simp [capGrad]
  · have hy := ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).div_const Acap).add_const
      ((z - zc) ^ 2 / Ccap)).sub_const 1
    convert hy using 1
    · funext t; unfold capImplicit; ring
    · simp [capGrad]
  · have hsub : HasDerivAt (fun t => t - zc) 1 z := (hasDerivAt_id z).sub_const zc
    have hpow : HasDerivAt (fun t => (t - zc) ^ 2) (2 * (z - zc) * 1) z := by
      convert hsub.pow 2 using 1
      simp [mul_comm, mul_assoc]
    have hz := ((hpow.div_const Ccap).const_add ((x ^ 2 + y ^ 2) / Acap)).sub_const 1
    convert hz using 1
    · funext t; unfold capImplicit; ring
    · simp [capGrad]

theorem neckImplicit_partial_derivs (Aneck Cneck x y z : ℝ) :
    HasDerivAt (fun t => neckImplicit Aneck Cneck t y z) (neckGrad Aneck Cneck x y z 0) x ∧
      HasDerivAt (fun t => neckImplicit Aneck Cneck x t z) (neckGrad Aneck Cneck x y z 1) y ∧
      HasDerivAt (fun t => neckImplicit Aneck Cneck x y t) (neckGrad Aneck Cneck x y z 2) z := by
  refine ⟨?_, ?_, ?_⟩
  · have hx := ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const Aneck).sub_const
      (z ^ 2 / Cneck)).sub_const 1
    convert hx using 1
    · funext t; unfold neckImplicit; ring
    · simp [neckGrad]
  · have hy := ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).div_const Aneck).sub_const
      (z ^ 2 / Cneck)).sub_const 1
    convert hy using 1
    · funext t; unfold neckImplicit; ring
    · simp [neckGrad]
  · have hpow : HasDerivAt (fun t => t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have hz := ((hpow.div_const Cneck).const_sub ((x ^ 2 + y ^ 2) / Aneck)).sub_const 1
    convert hz using 1
    · funext t; unfold neckImplicit; ring
    · simp [neckGrad]

theorem cap_neck_C1_seam_matching {Acap Ccap Aneck Cneck zs zc : ℝ}
    (hAcap : Acap ≠ 0) (hCcap : Ccap ≠ 0) (hAneck : Aneck ≠ 0) (hCneck : Cneck ≠ 0)
    (hC0 : capRadiusSq Acap Ccap zc zs = neckRadiusSq Aneck Cneck zs)
    (hC1 : (Acap / Ccap) * (zc - zs) = (Aneck / Cneck) * zs) :
    HasDerivAt (capRadiusSq Acap Ccap zc) (2 * (Aneck / Cneck) * zs) zs ∧
      HasDerivAt (neckRadiusSq Aneck Cneck) (2 * (Aneck / Cneck) * zs) zs ∧
      (∀ x y : ℝ, x ^ 2 + y ^ 2 = neckRadiusSq Aneck Cneck zs →
        capImplicit Acap Ccap zc x y zs = 0 ∧
          neckImplicit Aneck Cneck x y zs = 0 ∧
          Acap • capGrad Acap Ccap zc x y zs = Aneck • neckGrad Aneck Cneck x y zs) := by
  refine ⟨?_, neckRadiusSq_hasDerivAt Aneck Cneck zs, fun x y hseam => ?_⟩
  · have h := capRadiusSq_hasDerivAt Acap Ccap zc zs
    rwa [show 2 * (Acap / Ccap) * (zc - zs) = 2 * (Aneck / Cneck) * zs by linarith] at h
  · have hcap0 : capImplicit Acap Ccap zc x y zs = 0 := by
      unfold capImplicit
      rw [hseam, ← hC0]
      unfold capRadiusSq
      field_simp [hAcap, hCcap]
      ring
    have hneck0 : neckImplicit Aneck Cneck x y zs = 0 := by
      unfold neckImplicit
      rw [hseam]
      unfold neckRadiusSq
      field_simp [hAneck, hCneck]
      ring
    have hcol : Acap • capGrad Acap Ccap zc x y zs = Aneck • neckGrad Aneck Cneck x y zs := by
      ext i
      fin_cases i
      · simp [capGrad, neckGrad]; rw [mul_div_cancel₀ _ hAcap, mul_div_cancel₀ _ hAneck]
      · simp [capGrad, neckGrad]; rw [mul_div_cancel₀ _ hAcap, mul_div_cancel₀ _ hAneck]
      · simp [capGrad, neckGrad]
        have hmul : Acap * (2 * (zs - zc) / Ccap) = -(2 * ((Acap / Ccap) * (zc - zs))) := by
          field_simp [hCcap]; ring
        have hmul2 : -(Aneck * (2 * zs / Cneck)) = -(2 * ((Aneck / Cneck) * zs)) := by
          field_simp [hCneck]
        rw [hmul, hmul2, hC1]
    exact ⟨hcap0, hneck0, hcol⟩

theorem fission_seam_difference_equation {Acap Ccap Aneck Cneck zs zc m : ℝ}
    (hC0 : capRadiusSq Acap Ccap zc zs = neckRadiusSq Aneck Cneck zs)
    (hmcap : (Acap / Ccap) * (zc - zs) = m)
    (hmneck : (Aneck / Cneck) * zs = m) :
    Acap - Aneck = m * zc := by
  unfold capRadiusSq neckRadiusSq at hC0
  have h1 : (Acap / Ccap) * (zs - zc) ^ 2 = m * (zc - zs) := by
    calc (Acap / Ccap) * (zs - zc) ^ 2
        = ((Acap / Ccap) * (zc - zs)) * (zc - zs) := by ring
      _ = m * (zc - zs) := by rw [hmcap]
  have h2 : (Aneck / Cneck) * zs ^ 2 = m * zs := by
    calc (Aneck / Cneck) * zs ^ 2 = ((Aneck / Cneck) * zs) * zs := by ring
      _ = m * zs := by rw [hmneck]
  rw [h1, h2] at hC0
  linarith

end C1FissionSurfaceStitching

section PluckerKleinStitchedFissionAndIntegerWitness

def kleinQuadric (p01 p02 p03 p12 p13 p23 : ℂ) : ℂ :=
  p01 * p23 - p02 * p13 + p03 * p12

def minor2 (W : Matrix (Fin 2) (Fin 4) ℂ) (i j : Fin 4) : ℂ :=
  W 0 i * W 1 j - W 0 j * W 1 i

def bruhatPauliLift (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, 0, Z 0 0, Z 0 1; 0, 1, Z 1 0, Z 1 1]

def pauliMatrix (w : Fin 3 → ℂ) (r₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![r₀ + w 2, w 0 - Complex.I * w 1; w 0 + Complex.I * w 1, r₀ - w 2]

def signedInvSqrt (u : ℝ) : ℂ :=
  if 0 ≤ u then ((Real.sqrt u)⁻¹ : ℂ) else Complex.I * ((Real.sqrt (-u))⁻¹ : ℂ)

theorem signedInvSqrt_sq {u : ℝ} (hu : u ≠ 0) :
    signedInvSqrt u ^ 2 = ((u⁻¹ : ℝ) : ℂ) := by
  unfold signedInvSqrt
  split_ifs with hpos
  · have hgt : 0 < u := lt_of_le_of_ne hpos (Ne.symm hu)
    push_cast
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hgt.le]
  · have hlt : u < 0 := lt_of_not_ge hpos
    have hgt : 0 < -u := neg_pos.mpr hlt
    rw [mul_pow, Complex.I_sq]
    push_cast
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hgt.le, Complex.ofReal_neg, inv_neg]
    ring

theorem bruhatPauliLift_on_kleinQuadric (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    minor2 (bruhatPauliLift Z) 0 1 = 1 ∧
      minor2 (bruhatPauliLift Z) 2 3 = Z.det ∧
      kleinQuadric (minor2 (bruhatPauliLift Z) 0 1) (minor2 (bruhatPauliLift Z) 0 2)
        (minor2 (bruhatPauliLift Z) 0 3) (minor2 (bruhatPauliLift Z) 1 2)
        (minor2 (bruhatPauliLift Z) 1 3) (minor2 (bruhatPauliLift Z) 2 3) = 0 := by
  refine ⟨by simp [minor2, bruhatPauliLift], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [minor2, bruhatPauliLift]
  · unfold kleinQuadric minor2 bruhatPauliLift
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
    ring

theorem pauliMatrix_det (w : Fin 3 → ℂ) (r₀ : ℂ) :
    (pauliMatrix w r₀).det = r₀ ^ 2 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [pauliMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  simp [Complex.I_sq]
  ring

def capPluckerLift (Acap Ccap zc x y z : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  bruhatPauliLift (pauliMatrix
    ![signedInvSqrt Acap * (x : ℂ), signedInvSqrt Acap * (y : ℂ),
      signedInvSqrt Ccap * ((z - zc : ℝ) : ℂ)] 1)

def neckPluckerLift (Aneck Cneck x y z : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  bruhatPauliLift (pauliMatrix
    ![signedInvSqrt Aneck * (x : ℂ), signedInvSqrt Aneck * (y : ℂ),
      signedInvSqrt (-Cneck) * (z : ℂ)] 1)

theorem capPluckerLift_p23 {Acap Ccap : ℝ} (hA : Acap ≠ 0) (hC : Ccap ≠ 0)
    (zc x y z : ℝ) :
    minor2 (capPluckerLift Acap Ccap zc x y z) 0 1 = 1 ∧
      minor2 (capPluckerLift Acap Ccap zc x y z) 2 3 =
        ((-capImplicit Acap Ccap zc x y z : ℝ) : ℂ) ∧
      kleinQuadric (minor2 (capPluckerLift Acap Ccap zc x y z) 0 1)
        (minor2 (capPluckerLift Acap Ccap zc x y z) 0 2)
        (minor2 (capPluckerLift Acap Ccap zc x y z) 0 3)
        (minor2 (capPluckerLift Acap Ccap zc x y z) 1 2)
        (minor2 (capPluckerLift Acap Ccap zc x y z) 1 3)
        (minor2 (capPluckerLift Acap Ccap zc x y z) 2 3) = 0 := by
  let w : Fin 3 → ℂ := ![signedInvSqrt Acap * (x : ℂ), signedInvSqrt Acap * (y : ℂ),
    signedInvSqrt Ccap * ((z - zc : ℝ) : ℂ)]
  have hbru := bruhatPauliLift_on_kleinQuadric (pauliMatrix w 1)
  have hdet : (pauliMatrix w 1).det = ((-capImplicit Acap Ccap zc x y z : ℝ) : ℂ) := by
    rw [pauliMatrix_det]
    dsimp [w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, mul_pow, signedInvSqrt_sq hA, signedInvSqrt_sq hC]
    unfold capImplicit
    push_cast
    ring
  exact ⟨hbru.1, hbru.2.1.trans hdet, hbru.2.2⟩

theorem neckPluckerLift_p23 {Aneck Cneck : ℝ} (hA : Aneck ≠ 0) (hC : Cneck ≠ 0)
    (x y z : ℝ) :
    minor2 (neckPluckerLift Aneck Cneck x y z) 0 1 = 1 ∧
      minor2 (neckPluckerLift Aneck Cneck x y z) 2 3 =
        ((-neckImplicit Aneck Cneck x y z : ℝ) : ℂ) ∧
      kleinQuadric (minor2 (neckPluckerLift Aneck Cneck x y z) 0 1)
        (minor2 (neckPluckerLift Aneck Cneck x y z) 0 2)
        (minor2 (neckPluckerLift Aneck Cneck x y z) 0 3)
        (minor2 (neckPluckerLift Aneck Cneck x y z) 1 2)
        (minor2 (neckPluckerLift Aneck Cneck x y z) 1 3)
        (minor2 (neckPluckerLift Aneck Cneck x y z) 2 3) = 0 := by
  let w : Fin 3 → ℂ := ![signedInvSqrt Aneck * (x : ℂ), signedInvSqrt Aneck * (y : ℂ),
    signedInvSqrt (-Cneck) * (z : ℂ)]
  have hbru := bruhatPauliLift_on_kleinQuadric (pauliMatrix w 1)
  have hdet : (pauliMatrix w 1).det = ((-neckImplicit Aneck Cneck x y z : ℝ) : ℂ) := by
    rw [pauliMatrix_det]
    dsimp [w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, mul_pow, signedInvSqrt_sq hA, signedInvSqrt_sq (neg_ne_zero.mpr hC)]
    unfold neckImplicit
    push_cast
    ring
  exact ⟨hbru.1, hbru.2.1.trans hdet, hbru.2.2⟩

theorem fission_seam_plucker_simultaneous_vanishing {Acap Ccap Aneck Cneck zs zc : ℝ}
    (hAcap : Acap ≠ 0) (hCcap : Ccap ≠ 0) (hAneck : Aneck ≠ 0) (hCneck : Cneck ≠ 0)
    (hC0 : capRadiusSq Acap Ccap zc zs = neckRadiusSq Aneck Cneck zs)
    (hC1 : (Acap / Ccap) * (zc - zs) = (Aneck / Cneck) * zs)
    (x y : ℝ) (hseam : x ^ 2 + y ^ 2 = neckRadiusSq Aneck Cneck zs) :
    minor2 (capPluckerLift Acap Ccap zc x y zs) 2 3 = 0 ∧
      minor2 (neckPluckerLift Aneck Cneck x y zs) 2 3 = 0 ∧
      kleinQuadric (minor2 (capPluckerLift Acap Ccap zc x y zs) 0 1)
        (minor2 (capPluckerLift Acap Ccap zc x y zs) 0 2)
        (minor2 (capPluckerLift Acap Ccap zc x y zs) 0 3)
        (minor2 (capPluckerLift Acap Ccap zc x y zs) 1 2)
        (minor2 (capPluckerLift Acap Ccap zc x y zs) 1 3)
        (minor2 (capPluckerLift Acap Ccap zc x y zs) 2 3) = 0 ∧
      kleinQuadric (minor2 (neckPluckerLift Aneck Cneck x y zs) 0 1)
        (minor2 (neckPluckerLift Aneck Cneck x y zs) 0 2)
        (minor2 (neckPluckerLift Aneck Cneck x y zs) 0 3)
        (minor2 (neckPluckerLift Aneck Cneck x y zs) 1 2)
        (minor2 (neckPluckerLift Aneck Cneck x y zs) 1 3)
        (minor2 (neckPluckerLift Aneck Cneck x y zs) 2 3) = 0 := by
  have hmatch := (cap_neck_C1_seam_matching hAcap hCcap hAneck hCneck hC0 hC1).2.2 x y hseam
  have hcap := capPluckerLift_p23 hAcap hCcap zc x y zs
  have hneck := neckPluckerLift_p23 hAneck hCneck x y zs
  refine ⟨?_, ?_, hcap.2.2, hneck.2.2⟩
  · rw [hcap.2.1, hmatch.1, neg_zero, Complex.ofReal_zero]
  · rw [hneck.2.1, hmatch.2.1, neg_zero, Complex.ofReal_zero]

theorem prolate_integer_fission_witness :
    let Acap : ℝ := 6
    let Ccap : ℝ := 12
    let Aneck : ℝ := 3
    let Cneck : ℝ := 3
    let zs : ℝ := 1
    let zc : ℝ := 3
    Acap < Ccap ∧ zs < zc ∧
      capRadiusSq Acap Ccap zc zs = 4 ∧
      neckRadiusSq Aneck Cneck zs = 4 ∧
      (Acap / Ccap) * (zc - zs) = 1 ∧
      (Aneck / Cneck) * zs = 1 ∧
      Acap - Aneck = 1 * zc ∧
      (6 : ℝ) • capGrad Acap Ccap zc 2 0 1 = (3 : ℝ) • neckGrad Aneck Cneck 2 0 1 ∧
      minor2 (capPluckerLift Acap Ccap zc 2 0 1) 2 3 = 0 ∧
      minor2 (neckPluckerLift Aneck Cneck 2 0 1) 2 3 = 0 := by
  intro Acap Ccap Aneck Cneck zs zc
  have hC0 : capRadiusSq Acap Ccap zc zs = neckRadiusSq Aneck Cneck zs := by
    unfold capRadiusSq neckRadiusSq; norm_num
  have hC1 : (Acap / Ccap) * (zc - zs) = (Aneck / Cneck) * zs := by norm_num
  have hseam : (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = neckRadiusSq Aneck Cneck zs := by
    unfold neckRadiusSq; norm_num
  have hmatch := cap_neck_C1_seam_matching (by norm_num : Acap ≠ 0) (by norm_num : Ccap ≠ 0)
    (by norm_num : Aneck ≠ 0) (by norm_num : Cneck ≠ 0) hC0 hC1
  have hpl := fission_seam_plucker_simultaneous_vanishing (by norm_num : Acap ≠ 0)
    (by norm_num : Ccap ≠ 0) (by norm_num : Aneck ≠ 0) (by norm_num : Cneck ≠ 0)
    hC0 hC1 2 0 hseam
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num,
    (hmatch.2.2 2 0 hseam).2.2, hpl.1, hpl.2.1⟩
  · unfold capRadiusSq; norm_num
  · unfold neckRadiusSq; norm_num

end PluckerKleinStitchedFissionAndIntegerWitness

end NuclearFissionConfocalPlucker
