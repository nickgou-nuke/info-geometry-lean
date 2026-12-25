/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle
public import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
public import InfoGeometry.Modular.ProjectionModularLogitHessian
public import InfoGeometry.Analysis.FiniteModularZetaSpectral
public import InfoGeometry.Analysis.RelativeFredholmDeterminant
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Cross-Module Synthesis Bridge: Peirce Curvature, Longo Cutting, Logit Hessian, Modular Zeta, and Relative Fredholm Determinants

This module connects all five archetype modules into one unified mathematical spine:

1. **`PeirceLongoRingBridge`**:
   Relates homogeneous Peirce reflections `zRefl (1 : ℤ) P` and complements
   `qComp (1 : ℤ) P` from `PeirceCornerCurvatureCocycle` to the Rieffel–van Daele / Longo
   operators `antiBalance P Q` and `diffOp P Q`, dual cutting projections
   `P * U * (1 - Q)` / `Q * U * (1 - P)`, involutivity `zRefl_cutProj_sq`, and the
   cyclic 2-cocycle of corner curvature on Longo's cutting projection.
2. **`BarrierLegendreHessianBridge`**:
   Connects the dual determinant barriers `phiMod`, `phiJoint` and logit pullback Hessian
   cancellation from `ProjectionModularLogitHessian` directly to `modularBarrier`,
   `logitEta`, `logitPhi`, and the Legendre duality defect from
   `FiniteModularZetaSpectral`.
3. **`CuttingFredholmDeterminantBridge`**:
   Connects `antiBalance`, `diffOp`, and `modularRatio` to Sylvester's finite-rank
   determinant reduction, Feshbach perturbation determinants, and the relative determinant
   cocycle from `RelativeFredholmDeterminant`.
-/

namespace InfoGeometry.Synthesis.PeirceLongoModularFredholmBridge

open InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
open InfoGeometry.Modular.ProjectionModularLogitHessian
open InfoGeometry.Analysis.FiniteModularZetaSpectral
open InfoGeometry.Analysis.RelativeFredholmDeterminant

section PeirceLongoRingBridge

variable {A : Type*} [Ring A]

theorem zRefl_add_zRefl_eq_two_mul_antiBalance (P Q : A) :
    zRefl (1 : ℤ) P + zRefl (1 : ℤ) Q = 2 * antiBalance P Q := by
  simp only [zRefl, antiBalance, one_zsmul, two_zsmul]
  noncomm_ring

theorem zRefl_sub_zRefl_eq_two_mul_diffOp (P Q : A) :
    zRefl (1 : ℤ) P - zRefl (1 : ℤ) Q = 2 * diffOp P Q := by
  simp only [zRefl, diffOp, one_zsmul, two_zsmul]
  noncomm_ring

theorem zRefl_mul_zRefl_add_reverse {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    zRefl (1 : ℤ) P * zRefl (1 : ℤ) Q + zRefl (1 : ℤ) Q * zRefl (1 : ℤ) P =
      2 * (antiBalance P Q ^ 2 - diffOp P Q ^ 2) := by
  simp only [zRefl, antiBalance, diffOp, one_zsmul, two_zsmul, sq]
  noncomm_ring

theorem qComp_cutProj_eq_dual_cutProj {P Q U : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hUL : U * diffOp P Q ^ 2 = 1) (hUR : diffOp P Q ^ 2 * U = 1) :
    qComp (1 : ℤ) (P * U * (1 - Q)) = Q * U * (1 - P) := by
  rw [qComp, one_zsmul, sub_eq_iff_eq_add, add_comm]
  exact (two_cut_reconstruction hP hQ hUL hUR).symm

theorem zRefl_cutProj_sq {P Q U : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hUL : U * diffOp P Q ^ 2 = 1) (hUR : diffOp P Q ^ 2 * U = 1) :
    zRefl (1 : ℤ) (P * U * (1 - Q)) * zRefl (1 : ℤ) (P * U * (1 - Q)) = 1 := by
  have hPi : (P * U * (1 - Q)) * (P * U * (1 - Q)) = (1 : ℤ) • (P * U * (1 - Q)) := by
    rw [one_zsmul]
    exact cutProj_idempotent hP hQ hUL hUR
  simpa only [one_zsmul] using zRefl_sq hPi

theorem cornerCurv_cutProj_cyclic_two_cocycle
    {M : Type*} [AddCommGroup M] (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (P Q U X Y W : A) :
    τ (cornerCurv (1 : ℤ) (P * U * (1 - Q)) (comm X Y) W +
        cornerCurv (1 : ℤ) (P * U * (1 - Q)) (comm Y W) X +
        cornerCurv (1 : ℤ) (P * U * (1 - Q)) (comm W X) Y) = 0 := by
  simpa only [one_zsmul] using
    cornerCurv_cyclic_two_cocycle τ hcyc (1 : ℤ) (P * U * (1 - Q)) X Y W

end PeirceLongoRingBridge

section BarrierLegendreHessianBridge

theorem phiMod_eq_two_mul_modularBarrier_sub {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    phiMod b = 2 * (modularBarrier (logitEta b) - Real.log 2) := by
  have h1 : phiMod b = phiMod (Real.tanh (logitEta b)) := by rw [tanh_logitEta hb1 hb2]
  rw [h1, phiMod_tanh]
  dsimp only [modularBarrier]
  ring

theorem phiMod_eq_two_mul_legendre_defect {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    phiMod b = 2 * (b * logitEta b - logitPhi b - Real.log 2) := by
  rw [phiMod_eq_two_mul_modularBarrier_sub hb1 hb2, legendre_duality_logit_modular hb1 hb2]

theorem hasDerivAt_logitEta_eq_pullback_hessian {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    HasDerivAt logitEta ((1 / (((1 + b) / 2) * (1 - (1 + b) / 2))) * (1 / 2) ^ 2) b := by
  rw [pullback_hessian_factor_cancel hb1 hb2]
  exact hasDerivAt_logitEta hb1 hb2

theorem hasDerivAt_phiMod_eq_two_mul_b_mul_hessian {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    HasDerivAt phiMod (2 * b * ((1 / (((1 + b) / 2) * (1 - (1 + b) / 2))) * (1 / 2) ^ 2)) b := by
  have h1b2 : 1 - b ^ 2 ≠ 0 := by nlinarith
  rw [pullback_hessian_factor_cancel hb1 hb2]
  convert hasDerivAt_phiMod h1b2 using 1
  ring

theorem phiJoint_eq_phiCut_add_two_legendre {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    phiJoint b = phiCut b + 2 * (b * logitEta b - logitPhi b - Real.log 2) := by
  dsimp only [phiJoint]
  rw [phiMod_eq_two_mul_legendre_defect hb1 hb2]

end BarrierLegendreHessianBridge

section CuttingFredholmDeterminantBridge

variable {m r R : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [CommRing R]

theorem det_diffOp_sq_eq_sylvester_rank_reduction
    {P Q : Matrix m m R} (hP : P * P = P) (hQ : Q * Q = Q)
    {U : Matrix m r R} {V₀ : Matrix r m R} (hB : antiBalance P Q = U * V₀) :
    (diffOp P Q ^ 2).det = (1 - (V₀ * U) ^ 2).det := by
  have hsum : antiBalance P Q ^ 2 + diffOp P Q ^ 2 = 1 :=
    antiBalance_sq_add_diffOp_sq hP hQ
  have hdiff : diffOp P Q ^ 2 = 1 + (-U) * (V₀ * U * V₀) := by
    calc
      diffOp P Q ^ 2 = 1 - antiBalance P Q ^ 2 := eq_sub_of_add_eq' hsum
      _ = 1 - (U * V₀) * (U * V₀) := by rw [hB, sq]
      _ = 1 + (-U) * (V₀ * U * V₀) := by
        simp only [sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hsyl : (1 + (-U) * (V₀ * U * V₀)).det = (1 + (V₀ * U * V₀) * (-U)).det :=
    sylvester_det_eq (-U) (V₀ * U * V₀)
  have hrhs : 1 + (V₀ * U * V₀) * (-U) = 1 - (V₀ * U) ^ 2 := by
    rw [sq]
    simp only [sub_eq_add_neg, Matrix.mul_neg, Matrix.mul_assoc]
  rw [hdiff, hsyl, hrhs]

theorem modularRatio_perturbation_relative_det
    {B Ri : Matrix m m R} (hR : (1 + B) * Ri = 1)
    (U : Matrix m r R) (V₀ : Matrix r m R) :
    ((1 + B + U * V₀) * Ri).det = (1 + V₀ * Ri * U).det := by
  rw [Matrix.det_mul, feshbach_det_reduction hR U V₀]
  have hself : (1 + B).det * Ri.det = 1 := by
    rw [← Matrix.det_mul]
    exact relative_det_self hR
  calc
    (1 + B).det * (1 + V₀ * Ri * U).det * Ri.det
        = ((1 + B).det * Ri.det) * (1 + V₀ * Ri * U).det := by ring
    _ = 1 * (1 + V₀ * Ri * U).det := by rw [hself]
    _ = (1 + V₀ * Ri * U).det := one_mul _

theorem cut_operator_perturbation_relative_det
    {P Q U : Matrix m m R} (hUR : diffOp P Q ^ 2 * U = 1)
    (W₁ : Matrix m r R) (W₂ : Matrix r m R) :
    ((diffOp P Q ^ 2 + W₁ * W₂) * U).det = (1 + W₂ * U * W₁).det := by
  rw [Matrix.det_mul, feshbach_det_reduction hUR W₁ W₂]
  have hself : (diffOp P Q ^ 2).det * U.det = 1 := by
    rw [← Matrix.det_mul]
    exact relative_det_self hUR
  calc
    (diffOp P Q ^ 2).det * (1 + W₂ * U * W₁).det * U.det
        = ((diffOp P Q ^ 2).det * U.det) * (1 + W₂ * U * W₁).det := by ring
    _ = 1 * (1 + W₂ * U * W₁).det := by rw [hself]
    _ = (1 + W₂ * U * W₁).det := one_mul _

end CuttingFredholmDeterminantBridge

end InfoGeometry.Synthesis.PeirceLongoModularFredholmBridge
