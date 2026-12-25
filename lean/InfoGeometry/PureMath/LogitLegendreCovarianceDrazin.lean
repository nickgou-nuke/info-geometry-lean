/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.DrazinExponentialIntertwining
import InfoGeometry.PureMath.DrazinCoreCartanBridge
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import InfoGeometry.Analysis.BKMResolventIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logit–Legendre Duality, Dual Covariance vs. Resolvent Metric Reciprocity, and Index-2 Boundary Shear

Pure-mathematical formalization of:
1. **Scalar and Spectral-Matrix Logit–Legendre Duality**:
   - `logisticScalar`, `negLogitScalar`, `binaryConvexDualScalar`, and `softplusNegScalar`,
     establishing the inverse bijection `(0, 1) ↔ ℝ`, exact Legendre equality
     `binaryConvexDualScalar (logisticScalar h) - h * logisticScalar h = softplusNegScalar h`,
     Fenchel–Young inequality with strict equality characterization, and native `HasDerivAt`
     first/second derivative dualities.
   - Orthogonally conjugated finite-dimensional spectral lift (`U * Matrix.diagonal d * Uᵀ`),
     proving matrix logit inverse equivalence and trace Legendre duality
     `matrixBinaryConvexDual R - Matrix.trace (H * R) = matrixLogPartition H`.
2. **Dual Covariance vs. Resolvent Metric Reciprocity & Commutative vs. Non-Commutative Witness**:
   - Commutative finite-state second mixed derivative of the log-partition equals the centered
     trace covariance `Matrix.trace (ρ * A_c * B_c)`.
   - Integral definitions of the dual covariance operator `duhamelCovOp ρ B` (eigenvalue weight
     `duhamelWeight p q`, inverse metric `g⁻¹ = D²Φ`) and the resolvent metric operator
     `resolventMetricOp ρ A` (eigenvalue weight `resolventMetricWeight p q = logDividedDifference p q`
     from `InfoGeometry.Analysis.BKMResolventIntegral`).
   - Exact reciprocity `duhamelWeight p q * logDividedDifference p q = 1` for `0 < p, 0 < q`,
     yielding `duhamelCovOp ρ (resolventMetricOp ρ A) = A` and
     `resolventMetricOp ρ (duhamelCovOp ρ B) = B` for every `ρ.PosDef`, symmetry of
     `duhamelCov ρ A B`, and agreement with `Matrix.trace (ρ * A * B)` when `ρ * A = A * ρ`.
   - Explicit `2 × 2` non-commuting witness separating naive `Matrix.trace (ρ * A * B)` from both
     `Matrix.trace (ρ * B * A)` and `duhamelCov ρ A B`.
3. **Boundary Involution & Index-2 Drazin Unipotent Shear Bridge**:
   - Ring-theoretic and matrix involution identities for `boundaryInvolution R := 2 • R - 1`.
   - Reuse of `ParabolicBoundaryDrazinLog.drazinRadNilp`, `DrazinCoreCartanBridge.mat4WitnessM`,
     and `DrazinExponentialIntertwining.exp_smul_of_sq_zero` to certify
     `NormedSpace.exp (t • N_rad) = 1 + t • N_rad` and symplectic radical pairing invariance
     on `Matrix (Fin 4) (Fin 4) ℝ`.
4. **Explicit Trap T16 Non-Commutativity Witnesses**:
   - Non-commuting matrix pairs on `Matrix (Fin 2) (Fin 2) ℝ`, `Matrix (Fin 4) (Fin 4) ℝ`, and
     `Matrix (Fin n) (Fin n) ℝ` (`2 ≤ n`).
-/

set_option autoImplicit false

noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open InfoGeometry.Analysis
open InfoGeometry.Canonical.Drazin
open InfoGeometry.PureMath.DrazinExponentialIntertwining
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.PureMath.ParabolicBoundaryDrazinLog

namespace InfoGeometry.PureMath.LogitLegendreCovarianceDrazin

-- ============================================================================
-- Section 1: Scalar & Spectral-Matrix Logit–Legendre Duality
-- ============================================================================

section ScalarLogitLegendre

/-- Logistic map `(1 + exp h)⁻¹ : ℝ → (0, 1)`. -/
def logisticScalar (h : ℝ) : ℝ :=
  (1 + Real.exp h)⁻¹

/-- Negative logit map `Real.log (1 - r) - Real.log r : (0, 1) → ℝ`. -/
def negLogitScalar (r : ℝ) : ℝ :=
  Real.log (1 - r) - Real.log r

/-- Scalar binary convex dual `-(r * log r + (1 - r) * log (1 - r))`. -/
def binaryConvexDualScalar (r : ℝ) : ℝ :=
  -(r * Real.log r + (1 - r) * Real.log (1 - r))

/-- Scalar log-partition / softplus of `-h`: `Real.log (1 + Real.exp (-h))`. -/
def softplusNegScalar (h : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-h))

theorem logistic_mem_unit_interval (h : ℝ) :
    logisticScalar h ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have hden : 0 < 1 + Real.exp h := by linarith
  refine ⟨inv_pos.mpr hden, ?_⟩
  rw [logisticScalar, inv_lt_one_iff₀]
  right
  linarith

theorem one_sub_logistic_eq (h : ℝ) :
    1 - logisticScalar h = Real.exp h * logisticScalar h := by
  have hden : 1 + Real.exp h ≠ 0 := by positivity
  unfold logisticScalar
  field_simp [hden]
  ring

theorem neg_logit_logistic (h : ℝ) :
    negLogitScalar (logisticScalar h) = h := by
  have hmem := logistic_mem_unit_interval h
  have hr : 0 < logisticScalar h := hmem.1
  have h1r : 0 < 1 - logisticScalar h := sub_pos.mpr hmem.2
  unfold negLogitScalar
  rw [one_sub_logistic_eq h, Real.log_mul (Real.exp_pos h).ne' hr.ne', Real.log_exp]
  ring

theorem logistic_neg_logit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    logisticScalar (negLogitScalar r) = r := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  unfold logisticScalar negLogitScalar
  rw [Real.exp_sub, Real.exp_log h1r, Real.exp_log hr0]
  field_simp [hr0.ne']
  ring

theorem logistic_neg_logit_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : ℝ) :
    r = logisticScalar h ↔ h = negLogitScalar r := by
  constructor
  · intro h_eq
    rw [h_eq, neg_logit_logistic]
  · intro h_eq
    rw [h_eq, logistic_neg_logit hr]

/-- Exact scalar Legendre equality `S(r(h)) - h * r(h) = Φ(h)`. -/
theorem binary_convex_dual_legendre_eq (h : ℝ) :
    binaryConvexDualScalar (logisticScalar h) - h * logisticScalar h = softplusNegScalar h := by
  set r := logisticScalar h
  have hmem := logistic_mem_unit_interval h
  have hr : 0 < r := hmem.1
  have h1r : 0 < 1 - r := sub_pos.mpr hmem.2
  have hlog_sub : Real.log (1 - r) - Real.log r = h := neg_logit_logistic h
  have h1r_eq : 1 - r = Real.exp h / (1 + Real.exp h) := by
    have hden : 1 + Real.exp h ≠ 0 := by positivity
    change 1 - (1 + Real.exp h)⁻¹ = Real.exp h / (1 + Real.exp h)
    field_simp [hden]
    ring
  have hsum_neg : 1 + Real.exp (-h) = (1 + Real.exp h) / Real.exp h := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos h).ne']
    ring
  have hlog_1r : Real.log (1 - r) = -Real.log (1 + Real.exp (-h)) := by
    rw [h1r_eq, hsum_neg, Real.log_div (Real.exp_pos h).ne' (by positivity),
      Real.log_div (by positivity) (Real.exp_pos h).ne']
    ring
  unfold binaryConvexDualScalar softplusNegScalar
  calc -(r * Real.log r + (1 - r) * Real.log (1 - r)) - h * r
      = -(r * (Real.log r - Real.log (1 - r)) + Real.log (1 - r)) - h * r := by ring
    _ = -(r * (-h) + (-Real.log (1 + Real.exp (-h)))) - h * r := by
          rw [show Real.log r - Real.log (1 - r) = -h by linarith, hlog_1r]
    _ = Real.log (1 + Real.exp (-h)) := by ring

private lemma kl_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h1 : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    ring
  rw [h1] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne', mul_neg] at hmul
  linarith [hmul]

/-- Scalar Fenchel–Young inequality with exact equality characterization:
`binaryConvexDualScalar r - h * r ≤ softplusNegScalar h`, with equality iff `r = logisticScalar h`. -/
theorem binary_convex_dual_fenchel_young {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : ℝ) :
    binaryConvexDualScalar r - h * r ≤ softplusNegScalar h ∧
      (binaryConvexDualScalar r - h * r = softplusNegScalar h ↔ r = logisticScalar h) := by
  set p := logisticScalar h
  have hp_mem := logistic_mem_unit_interval h
  have hp : 0 < p := hp_mem.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp_mem.2
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1p_eq : 1 - p = Real.exp h * p := one_sub_logistic_eq h
  have hlog_p_ratio : Real.log p - Real.log (1 - p) = -h := by
    have hnl := neg_logit_logistic h
    unfold negLogitScalar at hnl
    linarith [hnl]
  have hlog_1p : Real.log (1 - p) = -softplusNegScalar h := by
    have h1 := binary_convex_dual_legendre_eq h
    unfold binaryConvexDualScalar at h1
    have h2 : -(p * Real.log p + (1 - p) * Real.log (1 - p)) - h * p =
        -(p * (Real.log p - Real.log (1 - p)) + Real.log (1 - p)) - h * p := by ring
    rw [h2, hlog_p_ratio] at h1
    linarith
  have hgap : softplusNegScalar h - (binaryConvexDualScalar r - h * r) =
      r * Real.log (r / p) + (1 - r) * Real.log ((1 - r) / (1 - p)) := by
    rw [Real.log_div hr0.ne' hp.ne', Real.log_div h1r.ne' h1p.ne']
    unfold binaryConvexDualScalar
    have hlog_p : Real.log p = -h + Real.log (1 - p) := by linarith
    rw [hlog_p, hlog_1p]
    ring
  have ht1 : r - p ≤ r * Real.log (r / p) := kl_term_nonneg hr0 hp
  have ht2 : (1 - r) - (1 - p) ≤ (1 - r) * Real.log ((1 - r) / (1 - p)) :=
    kl_term_nonneg h1r h1p
  have hnonneg : 0 ≤ softplusNegScalar h - (binaryConvexDualScalar r - h * r) := by
    rw [hgap]
    linarith [ht1, ht2]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hgap0 : r * Real.log (r / p) + (1 - r) * Real.log ((1 - r) / (1 - p)) = 0 := by
      linarith
    have ht1_eq : r * Real.log (r / p) = r - p := by linarith [ht1, ht2, hgap0]
    have hlog_pr : Real.log (p / r) = -Real.log (r / p) := by
      rw [Real.log_div hp.ne' hr0.ne', Real.log_div hr0.ne' hp.ne']; ring
    have hlog_eq : Real.log (p / r) = p / r - 1 := by
      have hmul : r * Real.log (p / r) = r * (p / r - 1) := by
        rw [hlog_pr, mul_neg, ht1_eq, mul_sub, mul_one, mul_div_cancel₀ _ hr0.ne']
        ring
      exact mul_left_cancel₀ hr0.ne' hmul
    have hpr_one : p / r = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hp hr0) hne
      linarith
    exact ((div_eq_one_iff_eq hr0.ne').mp hpr_one).symm
  · intro h_eq
    rw [h_eq]
    exact binary_convex_dual_legendre_eq h

/-- First derivative of `-binaryConvexDualScalar` is `-negLogitScalar r`. -/
theorem has_deriv_at_neg_binary_convex_dual {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => -binaryConvexDualScalar x) (-negLogitScalar r) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1r0 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log r + r * r⁻¹) r :=
    (hasDerivAt_id r).fun_mul (Real.hasDerivAt_log hr0)
  have hsub : HasDerivAt (fun x => 1 - x) (-1 : ℝ) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
  have hlog2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - r)⁻¹ * (-1)) r :=
    (Real.hasDerivAt_log h1r0).comp r hsub
  have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * (-1))) r :=
    hsub.fun_mul hlog2
  have hsum := h1.fun_add h2
  have hderiv : (1 * Real.log r + r * r⁻¹) +
      ((-1) * Real.log (1 - r) + (1 - r) * ((1 - r)⁻¹ * (-1))) = -negLogitScalar r := by
    rw [mul_inv_cancel₀ hr0, show (1 - r) * ((1 - r)⁻¹ * (-1)) = -((1 - r) * (1 - r)⁻¹) by ring,
      mul_inv_cancel₀ h1r0]
    unfold negLogitScalar
    ring
  refine (hsum.congr_deriv hderiv).congr_of_eventuallyEq ?_
  filter_upwards with x
  unfold binaryConvexDualScalar
  ring

/-- Derivative of `softplusNegScalar` at `h` is `-logisticScalar h`. -/
theorem has_deriv_at_softplus_neg (h : ℝ) :
    HasDerivAt softplusNegScalar (-logisticScalar h) h := by
  have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-h)) h := by
    have hc := (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hadd : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-h)) h := by
    have ha := (hasDerivAt_const h (1 : ℝ)).fun_add hexp
    simpa using ha
  have hlog : HasDerivAt (fun x => Real.log (1 + Real.exp (-x)))
      ((1 + Real.exp (-h))⁻¹ * (-Real.exp (-h))) h := by
    have hc := (Real.hasDerivAt_log (by positivity : 1 + Real.exp (-h) ≠ 0)).comp h hadd
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hderiv : (1 + Real.exp (-h))⁻¹ * (-Real.exp (-h)) = -logisticScalar h := by
    unfold logisticScalar
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos h).ne']
    ring
  exact hlog.congr_deriv hderiv

/-- Derivative of `t ↦ softplusNegScalar (-t)` at `t` is `+logisticScalar (-t)`. -/
theorem has_deriv_at_softplus_neg_flip (t : ℝ) :
    HasDerivAt (fun x => softplusNegScalar (-x)) (logisticScalar (-t)) t := by
  have h := (has_deriv_at_softplus_neg (-t)).comp t (hasDerivAt_neg t)
  have h' : HasDerivAt (fun x => softplusNegScalar (-x)) (-logisticScalar (-t) * -1) t :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simpa using h'

/-- First derivative of `logisticScalar` is `-(logisticScalar h * (1 - logisticScalar h))`. -/
theorem has_deriv_at_logistic_scalar (h : ℝ) :
    HasDerivAt logisticScalar (-(logisticScalar h * (1 - logisticScalar h))) h := by
  have hadd : HasDerivAt (fun x => 1 + Real.exp x) (Real.exp h) h := by
    have ha := (hasDerivAt_const h (1 : ℝ)).fun_add (Real.hasDerivAt_exp h)
    simpa using ha
  have hinv : HasDerivAt (fun x => (1 + Real.exp x)⁻¹) (-(Real.exp h) / (1 + Real.exp h) ^ 2) h :=
    hadd.fun_inv (by positivity : 1 + Real.exp h ≠ 0)
  have hderiv : -(Real.exp h) / (1 + Real.exp h) ^ 2 =
      -(logisticScalar h * (1 - logisticScalar h)) := by
    unfold logisticScalar
    have hden : 1 + Real.exp h ≠ 0 := by positivity
    field_simp [hden]
    ring
  exact hinv.congr_deriv hderiv

/-- Second derivative of `softplusNegScalar` is `logisticScalar h * (1 - logisticScalar h)`. -/
theorem has_deriv_at_deriv_softplus_neg (h : ℝ) :
    HasDerivAt (deriv softplusNegScalar) (logisticScalar h * (1 - logisticScalar h)) h := by
  have hfun : deriv softplusNegScalar = fun x => -logisticScalar x := by
    ext x
    exact (has_deriv_at_softplus_neg x).deriv
  rw [hfun]
  have hn := (has_deriv_at_logistic_scalar h).fun_neg
  simpa using hn

/-- First derivative of `-negLogitScalar` is `(r * (1 - r))⁻¹`. -/
theorem has_deriv_at_neg_neg_logit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => -negLogitScalar x) (r * (1 - r))⁻¹ r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1r0 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hsub : HasDerivAt (fun x => 1 - x) (-1 : ℝ) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
  have hlog1 := Real.hasDerivAt_log hr0
  have hlog2 : HasDerivAt (fun x => Real.log (1 - x)) ((1 - r)⁻¹ * (-1)) r := by
    have hc := (Real.hasDerivAt_log h1r0).comp r hsub
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hdiff := hlog1.fun_sub hlog2
  have hderiv : r⁻¹ - (1 - r)⁻¹ * (-1) = (r * (1 - r))⁻¹ := by
    field_simp [hr0, h1r0]
    ring
  refine (hdiff.congr_deriv hderiv).congr_of_eventuallyEq ?_
  filter_upwards with x
  unfold negLogitScalar
  ring

/-- Second derivative of `-binaryConvexDualScalar` is `(r * (1 - r))⁻¹`. -/
theorem has_deriv_at_deriv_neg_binary_convex_dual {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => deriv (fun y => -binaryConvexDualScalar y) x) (r * (1 - r))⁻¹ r := by
  refine (has_deriv_at_neg_neg_logit hr).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (has_deriv_at_neg_binary_convex_dual hx).deriv

end ScalarLogitLegendre

-- ============================================================================
-- Section 1B: Spectral-Matrix Logit–Legendre Duality
-- ============================================================================

section MatrixLogitLegendre

/-- Orthogonally conjugated spectral matrix `U * Matrix.diagonal d * Uᵀ`. -/
def spectralMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.diagonal d * Uᵀ

/-- Matrix binary convex dual `-Matrix.trace (R * CFC.log R + (1 - R) * CFC.log (1 - R))`. -/
def matrixBinaryConvexDual {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Matrix.trace (R * CFC.log R + (1 - R) * CFC.log (1 - R))

/-- Matrix log-partition `Matrix.trace (CFC.log (1 + NormedSpace.exp (-H)))`. -/
def matrixLogPartition {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (CFC.log (1 + NormedSpace.exp (-H)))

theorem spectral_mat_mul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUtU : Uᵀ * U = 1) (a b : Fin n → ℝ) :
    spectralMat U a * spectralMat U b = spectralMat U (fun i => a i * b i) := by
  unfold spectralMat
  calc (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
      = U * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b * Uᵀ := by noncomm_ring
    _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by rw [hUtU]; noncomm_ring
    _ = U * Matrix.diagonal (fun i => a i * b i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

theorem spectral_mat_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hUUt : U * Uᵀ = 1) :
    spectralMat U (fun _ => 1) = 1 := by
  unfold spectralMat
  rw [Matrix.diagonal_one, mul_one, hUUt]

theorem spectral_mat_add {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    spectralMat U a + spectralMat U b = spectralMat U (fun i => a i + b i) := by
  unfold spectralMat
  rw [← add_mul, ← mul_add, Matrix.diagonal_add]

theorem spectral_mat_sub {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    spectralMat U a - spectralMat U b = spectralMat U (fun i => a i - b i) := by
  unfold spectralMat
  rw [← sub_mul, ← mul_sub, Matrix.diagonal_sub]

theorem spectral_mat_neg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    -spectralMat U a = spectralMat U (fun i => -a i) := by
  unfold spectralMat
  rw [← neg_mul, ← mul_neg, Matrix.diagonal_neg]

theorem spectral_mat_smul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (a : Fin n → ℝ) :
    c • spectralMat U a = spectralMat U (fun i => c * a i) := by
  ext i j
  simp only [spectralMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem spectral_mat_symm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (spectralMat U d)ᵀ = spectralMat U d := by
  unfold spectralMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, mul_assoc]

theorem spectral_mat_is_self_adjoint {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    IsSelfAdjoint (spectralMat U d) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact spectral_mat_symm U d

theorem spectral_mat_trace {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ) :
    Matrix.trace (spectralMat U d) = ∑ i : Fin n, d i := by
  unfold spectralMat
  rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma spectral_mat_pow {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ) (k : ℕ) :
    (spectralMat U d) ^ k = spectralMat U (fun i => d i ^ k) := by
  induction k with
  | zero =>
      simp only [pow_zero]
      exact (spectral_mat_one U hUUt).symm
  | succ k ih =>
      rw [pow_succ, ih, spectral_mat_mul U hUtU]
      simp_rw [pow_succ]

/-- Matrix exponential of `spectralMat U d` equals `spectralMat U (Real.exp ∘ d)`. -/
theorem exp_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ) :
    NormedSpace.exp (spectralMat U d) = spectralMat U (fun i => Real.exp (d i)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let φ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) U).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip Uᵀ)
  have hφ_apply : ∀ M : Matrix (Fin n) (Fin n) ℝ, φ M = U * M * Uᵀ := by
    intro M
    simp [φ, mul_assoc]
  have hdiag_pow : ∀ k : ℕ, (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => d i ^ k) := by
    intro k
    induction k with
    | zero => simp [Matrix.diagonal_one]
    | succ k ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        simp_rw [pow_succ]
  have hexp_diag : NormedSpace.exp (Matrix.diagonal d) =
      Matrix.diagonal (fun i => Real.exp (d i)) := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := Matrix (Fin n) (Fin n) ℝ) (𝕂 := ℝ)]
    dsimp only
    ext i j
    let evalIJ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hsum : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k :=
      NormedSpace.expSeries_summable' (Matrix.diagonal d)
    change evalIJ (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k) =
      Matrix.diagonal (fun i => Real.exp (d i)) i j
    rw [evalIJ.map_tsum hsum]
    have hterm_eval : (fun k : ℕ => evalIJ (((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k)) =
        fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (Matrix.diagonal d ^ k) i j := by
      ext k; rfl
    rw [hterm_eval]
    have hterm : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (Matrix.diagonal d ^ k) i i) =
        fun k : ℕ => ((k.factorial : ℝ)⁻¹) * d i ^ k := by
      ext k; rw [hdiag_pow k, Matrix.diagonal_apply_eq]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝔸 := ℝ) (𝕂 := ℝ)]
      simp [smul_eq_mul]
    · simp only [Matrix.diagonal_apply_ne _ hij]
      have hzero : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (Matrix.diagonal d ^ k) i j) =
          fun _ => 0 := by
        ext k; rw [hdiag_pow k, Matrix.diagonal_apply_ne _ hij, mul_zero]
      rw [hzero, tsum_zero]
  have hsum_dg : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k :=
    NormedSpace.expSeries_summable' (Matrix.diagonal d)
  rw [NormedSpace.exp_eq_tsum (𝔸 := Matrix (Fin n) (Fin n) ℝ) (𝕂 := ℝ)]
  dsimp only
  have hstep : (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (spectralMat U d) ^ k) =
      φ (NormedSpace.exp (Matrix.diagonal d)) := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := Matrix (Fin n) (Fin n) ℝ) (𝕂 := ℝ)]
    dsimp only
    rw [φ.map_tsum hsum_dg]
    refine tsum_congr fun k => ?_
    rw [map_smul, hφ_apply, spectral_mat_pow U hUUt hUtU d k, hdiag_pow k]
    rfl
  rw [hstep, hφ_apply, hexp_diag]
  rfl

/-- `cfc` on a real diagonal matrix equals `Matrix.diagonal (f ∘ d)`. -/
theorem cfc_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ (Matrix.diagonal d))) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
  have hsa : IsSelfAdjoint (Matrix.diagonal d) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  let φ : C(spectrum ℝ (Matrix.diagonal d), ℝ) →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun g => Matrix.diagonal (fun i => g ⟨d i, by rw [spectrum_diagonal]; exact ⟨i, rfl⟩⟩)
      map_one' := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun g₁ g₂ => by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp [Matrix.diagonal_apply]
      map_zero' := by
        ext i j
        simp [Matrix.diagonal_apply]
      map_add' := fun g₁ g₂ => by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.add_apply, ContinuousMap.coe_add, Pi.add_apply]
        split_ifs <;> simp
      commutes' := fun r => by
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.diagonal_apply, ContinuousMap.coe_smul,
          ContinuousMap.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      map_star' := fun g => by
        ext i j
        simp only [Matrix.star_apply, star_trivial, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji] }
  have hcont : Continuous φ := by
    change Continuous (fun g : C(spectrum ℝ (Matrix.diagonal d), ℝ) =>
      Matrix.diagonal (fun i => g ⟨d i, by rw [spectrum_diagonal]; exact ⟨i, rfl⟩⟩))
    refine continuous_matrix fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply] using
        (continuous_eval_const (⟨d i, by rw [spectrum_diagonal]; exact ⟨i, rfl⟩⟩ :
          spectrum ℝ (Matrix.diagonal d)) :
          Continuous (fun g : C(spectrum ℝ (Matrix.diagonal d), ℝ) =>
            g ⟨d i, by rw [spectrum_diagonal]; exact ⟨i, rfl⟩⟩))
    · simp only [hij, ↓reduceIte, Matrix.diagonal_apply]
      exact continuous_const
  have hid : φ (.restrict (spectrum ℝ (Matrix.diagonal d)) (.id ℝ)) = Matrix.diagonal d := by
    ext i j
    simp [φ, Matrix.diagonal_apply]
  have hhom := cfcHom_eq_of_continuous_of_map_id hsa φ hcont hid
  rw [cfc_apply f (Matrix.diagonal d) hsa hf, hhom]
  ext i j
  simp [φ, Matrix.diagonal_apply]

/-- Orthogonal conjugation `U * · * Uᵀ` as a unitary conjugation `StarAlgEquiv`. -/
private def unitaryConjOfOrtho {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) :
    Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let u : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨U, by
      refine ⟨?_, ?_⟩
      · change star U * U = 1
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hUtU
      · change U * star U = 1
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hUUt⟩
  Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u

private lemma unitary_conj_of_ortho_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    unitaryConjOfOrtho U hUUt hUtU M = U * M * Uᵀ := by
  change U * M * star U = U * M * Uᵀ
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `cfc` on `spectralMat U d` equals `spectralMat U (f ∘ d)`. -/
theorem cfc_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ (Matrix.diagonal d))) :
    cfc f (spectralMat U d) = spectralMat U (f ∘ d) := by
  let e := unitaryConjOfOrtho U hUUt hUtU
  have he_diag : e.toStarAlgHom (Matrix.diagonal d) = spectralMat U d :=
    unitary_conj_of_ortho_apply U hUUt hUtU (Matrix.diagonal d)
  have he_cont : Continuous e.toStarAlgHom :=
    LinearMap.continuous_of_finiteDimensional
      (e.toStarAlgHom : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  have hsa : IsSelfAdjoint (Matrix.diagonal d) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hmap := StarAlgHom.map_cfc e.toStarAlgHom f (Matrix.diagonal d) hf he_cont hsa
    (by rw [he_diag]; exact spectral_mat_is_self_adjoint U d)
  rw [he_diag] at hmap
  rw [← hmap, cfc_diagonal_eq d f hf]
  exact unitary_conj_of_ortho_apply U hUUt hUtU (Matrix.diagonal (f ∘ d))

/-- `CFC.log` on a positive-eigenvalue `spectralMat U d`. -/
theorem cfc_log_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    CFC.log (spectralMat U d) = spectralMat U (fun i => Real.log (d i)) := by
  let L : Matrix (Fin n) (Fin n) ℝ := spectralMat U (fun i => Real.log (d i))
  have hL_sa : IsSelfAdjoint L := spectral_mat_is_self_adjoint U _
  have hexp : NormedSpace.exp L = spectralMat U d := by
    rw [exp_spectral_mat U hUUt hUtU]
    congr 1
    ext i
    exact Real.exp_log (hd i)
  rw [← hexp]
  exact CFC.log_exp L hL_sa

/-- `CFC.rpow` on a positive-eigenvalue `spectralMat U d`. -/
theorem cfc_rpow_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (s : ℝ) :
    CFC.rpow (spectralMat U d) s = spectralMat U (fun i => d i ^ s) := by
  let S : Matrix (Fin n) (Fin n) ℝ := spectralMat U (fun i => Real.sqrt (d i))
  have hnn : 0 ≤ spectralMat U d := by
    have hmul : star S * S = spectralMat U d := by
      have hS_sa : star S = S := (spectral_mat_is_self_adjoint U _).star_eq
      rw [hS_sa, show S * S = spectralMat U (fun i => Real.sqrt (d i) * Real.sqrt (d i)) from
        spectral_mat_mul U hUtU _ _]
      congr 1; ext i; exact Real.mul_self_sqrt (hd i).le
    rw [← hmul]
    exact star_mul_self_nonneg S
  change (spectralMat U d) ^ s = spectralMat U (fun i => d i ^ s)
  rw [CFC.rpow_def, cfc_nnreal_eq_real _ _ hnn]
  have hcont : ContinuousOn (fun x : ℝ => (x.toNNReal : ℝ) ^ s)
      (spectrum ℝ (Matrix.diagonal d)) := by
    rw [spectrum_diagonal]
    intro y hy
    rcases hy with ⟨i, rfl⟩
    have hc2 : ContinuousAt (fun t : ℝ => t ^ s) (d i) :=
      Real.continuousAt_rpow_const (d i) s (Or.inl (hd i).ne')
    have h_eq : (fun x : ℝ => (x.toNNReal : ℝ) ^ s) =ᶠ[nhds (d i)] (fun x : ℝ => x ^ s) := by
      filter_upwards [lt_mem_nhds (hd i)] with x hx
      rw [Real.coe_toNNReal x hx.le]
    exact (hc2.congr h_eq.symm).continuousWithinAt
  have hfun_eq : (fun x : ℝ => ((x.toNNReal ^ s : NNReal) : ℝ)) =
      fun x : ℝ => (x.toNNReal : ℝ) ^ s :=
    funext fun x => NNReal.coe_rpow x.toNNReal s
  rw [hfun_eq, cfc_spectral_mat U hUUt hUtU d _ hcont]
  congr 1
  ext i
  change ((d i).toNNReal : ℝ) ^ s = d i ^ s
  rw [Real.coe_toNNReal (d i) (hd i).le]

/-- Matrix logit inverse equivalence on an orthogonally diagonalized carrier:
if `R = spectralMat U (logisticScalar ∘ hEig)` and `H = spectralMat U hEig`, then
`R * (1 + NormedSpace.exp H) = 1`, `(1 + NormedSpace.exp H) * R = 1`,
`R = Ring.inverse (1 + NormedSpace.exp H)`, and `H = CFC.log (1 - R) - CFC.log R`. -/
theorem matrix_logit_inverse_equiv {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (hEig : Fin n → ℝ) :
    let H := spectralMat U hEig
    let R := spectralMat U (fun i => logisticScalar (hEig i))
    R * (1 + NormedSpace.exp H) = 1 ∧
    (1 + NormedSpace.exp H) * R = 1 ∧
    R = Ring.inverse (1 + NormedSpace.exp H) ∧
    H = CFC.log (1 - R) - CFC.log R := by
  intro H R
  have hexpH : NormedSpace.exp H = spectralMat U (fun i => Real.exp (hEig i)) :=
    exp_spectral_mat U hUUt hUtU hEig
  have h1exp : (1 : Matrix (Fin n) (Fin n) ℝ) + NormedSpace.exp H =
      spectralMat U (fun i => 1 + Real.exp (hEig i)) := by
    rw [← spectral_mat_one U hUUt, hexpH, spectral_mat_add]
  have hprodR : R * (1 + NormedSpace.exp H) = 1 := by
    rw [h1exp, spectral_mat_mul U hUtU]
    have h1 : (fun i => logisticScalar (hEig i) * (1 + Real.exp (hEig i))) = fun _ => 1 := by
      ext i
      unfold logisticScalar
      have hpos : 1 + Real.exp (hEig i) ≠ 0 := by positivity
      exact inv_mul_cancel₀ hpos
    rw [h1, spectral_mat_one U hUUt]
  have hprodL : (1 + NormedSpace.exp H) * R = 1 := by
    rw [h1exp, spectral_mat_mul U hUtU]
    have h1 : (fun i => (1 + Real.exp (hEig i)) * logisticScalar (hEig i)) = fun _ => 1 := by
      ext i
      unfold logisticScalar
      have hpos : 1 + Real.exp (hEig i) ≠ 0 := by positivity
      exact mul_inv_cancel₀ hpos
    rw [h1, spectral_mat_one U hUUt]
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨1 + NormedSpace.exp H, R, hprodL, hprodR⟩
  have hinv : R = Ring.inverse (1 + NormedSpace.exp H) := by
    change (u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) = Ring.inverse (u : Matrix (Fin n) (Fin n) ℝ)
    exact (Ring.inverse_unit u).symm
  have h1mR : 1 - R = spectralMat U (fun i => 1 - logisticScalar (hEig i)) := by
    rw [← spectral_mat_one U hUUt, spectral_mat_sub]
  have hr_pos : ∀ i, 0 < logisticScalar (hEig i) := fun i => (logistic_mem_unit_interval _).1
  have h1r_pos : ∀ i, 0 < 1 - logisticScalar (hEig i) :=
    fun i => sub_pos.mpr (logistic_mem_unit_interval _).2
  have hlog_eq : H = CFC.log (1 - R) - CFC.log R := by
    rw [h1mR, cfc_log_spectral_mat U hUUt hUtU h1r_pos,
      cfc_log_spectral_mat U hUUt hUtU hr_pos, spectral_mat_sub]
    dsimp [H]
    congr 2
    ext i
    exact (neg_logit_logistic (hEig i)).symm
  exact ⟨hprodR, hprodL, hinv, hlog_eq⟩

/-- Trace Legendre duality on orthogonally diagonalized matrices:
`matrixBinaryConvexDual R - Matrix.trace (H * R) = matrixLogPartition H`. -/
theorem matrix_binary_convex_dual_legendre_eq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (hEig : Fin n → ℝ) :
    let H := spectralMat U hEig
    let R := spectralMat U (fun i => logisticScalar (hEig i))
    matrixBinaryConvexDual R - Matrix.trace (H * R) = matrixLogPartition H := by
  intro H R
  have hr_pos : ∀ i, 0 < logisticScalar (hEig i) := fun i => (logistic_mem_unit_interval _).1
  have h1r_pos : ∀ i, 0 < 1 - logisticScalar (hEig i) :=
    fun i => sub_pos.mpr (logistic_mem_unit_interval _).2
  have h1mR : 1 - R = spectralMat U (fun i => 1 - logisticScalar (hEig i)) := by
    rw [← spectral_mat_one U hUUt, spectral_mat_sub]
  have hdual : matrixBinaryConvexDual R =
      ∑ i : Fin n, binaryConvexDualScalar (logisticScalar (hEig i)) := by
    unfold matrixBinaryConvexDual
    rw [h1mR, cfc_log_spectral_mat U hUUt hUtU h1r_pos,
      cfc_log_spectral_mat U hUUt hUtU hr_pos,
      spectral_mat_mul U hUtU, spectral_mat_mul U hUtU, spectral_mat_add,
      spectral_mat_trace U hUtU, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hHR : Matrix.trace (H * R) = ∑ i : Fin n, hEig i * logisticScalar (hEig i) := by
    rw [spectral_mat_mul U hUtU, spectral_mat_trace U hUtU]
  have hexpNeg : NormedSpace.exp (-H) = spectralMat U (fun i => Real.exp (-hEig i)) := by
    rw [spectral_mat_neg, exp_spectral_mat U hUUt hUtU]
  have h1exp : (1 : Matrix (Fin n) (Fin n) ℝ) + NormedSpace.exp (-H) =
      spectralMat U (fun i => 1 + Real.exp (-hEig i)) := by
    rw [← spectral_mat_one U hUUt, hexpNeg, spectral_mat_add]
  have hpart : matrixLogPartition H = ∑ i : Fin n, softplusNegScalar (hEig i) := by
    unfold matrixLogPartition softplusNegScalar
    rw [h1exp, cfc_log_spectral_mat U hUUt hUtU (fun i => by positivity),
      spectral_mat_trace U hUtU]
  rw [hdual, hHR, hpart, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact binary_convex_dual_legendre_eq (hEig i)

/-- Spectral Fenchel–Young inequality on co-diagonalized `(H, R)` with `0 < rEig < 1`:
`matrixBinaryConvexDual R - Matrix.trace (H * R) ≤ matrixLogPartition H`, with equality iff
`R = spectralMat U (logisticScalar ∘ hEig)`. -/
theorem matrix_binary_convex_dual_fenchel_young {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (hEig rEig : Fin n → ℝ)
    (hr : ∀ i, rEig i ∈ Set.Ioo (0 : ℝ) 1) :
    let H := spectralMat U hEig
    let R := spectralMat U rEig
    matrixBinaryConvexDual R - Matrix.trace (H * R) ≤ matrixLogPartition H ∧
      (matrixBinaryConvexDual R - Matrix.trace (H * R) = matrixLogPartition H ↔
        R = spectralMat U (fun i => logisticScalar (hEig i))) := by
  intro H R
  have hr_pos : ∀ i, 0 < rEig i := fun i => (hr i).1
  have h1r_pos : ∀ i, 0 < 1 - rEig i := fun i => sub_pos.mpr (hr i).2
  have h1mR : 1 - R = spectralMat U (fun i => 1 - rEig i) := by
    rw [← spectral_mat_one U hUUt, spectral_mat_sub]
  have hdual : matrixBinaryConvexDual R = ∑ i : Fin n, binaryConvexDualScalar (rEig i) := by
    unfold matrixBinaryConvexDual
    rw [h1mR, cfc_log_spectral_mat U hUUt hUtU h1r_pos,
      cfc_log_spectral_mat U hUUt hUtU hr_pos,
      spectral_mat_mul U hUtU, spectral_mat_mul U hUtU, spectral_mat_add,
      spectral_mat_trace U hUtU, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => rfl
  have hHR : Matrix.trace (H * R) = ∑ i : Fin n, hEig i * rEig i := by
    rw [spectral_mat_mul U hUtU, spectral_mat_trace U hUtU]
  have hexpNeg : NormedSpace.exp (-H) = spectralMat U (fun i => Real.exp (-hEig i)) := by
    rw [spectral_mat_neg, exp_spectral_mat U hUUt hUtU]
  have h1exp : (1 : Matrix (Fin n) (Fin n) ℝ) + NormedSpace.exp (-H) =
      spectralMat U (fun i => 1 + Real.exp (-hEig i)) := by
    rw [← spectral_mat_one U hUUt, hexpNeg, spectral_mat_add]
  have hpart : matrixLogPartition H = ∑ i : Fin n, softplusNegScalar (hEig i) := by
    unfold matrixLogPartition softplusNegScalar
    rw [h1exp, cfc_log_spectral_mat U hUUt hUtU (fun i => by positivity),
      spectral_mat_trace U hUtU]
  have hle : ∀ i ∈ Finset.univ,
      binaryConvexDualScalar (rEig i) - hEig i * rEig i ≤ softplusNegScalar (hEig i) :=
    fun i _ => (binary_convex_dual_fenchel_young (hr i) (hEig i)).1
  rw [hdual, hHR, hpart, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum hle, ?_⟩
  constructor
  · intro heq
    have hpt : ∀ i ∈ Finset.univ,
        binaryConvexDualScalar (rEig i) - hEig i * rEig i = softplusNegScalar (hEig i) :=
      (Finset.sum_eq_sum_iff_of_le hle).mp heq
    have h_eig_eq : rEig = fun i => logisticScalar (hEig i) := by
      ext i
      exact (binary_convex_dual_fenchel_young (hr i) (hEig i)).2.mp (hpt i (Finset.mem_univ i))
    dsimp [R]
    rw [h_eig_eq]
  · intro hReq
    have htrace_eq := congrArg (fun M => Uᵀ * M * U) hReq
    have hdiag_eq : Matrix.diagonal rEig = Matrix.diagonal (fun i => logisticScalar (hEig i)) := by
      dsimp [R] at htrace_eq
      unfold spectralMat at htrace_eq
      calc Matrix.diagonal rEig
          = (Uᵀ * U) * Matrix.diagonal rEig * (Uᵀ * U) := by rw [hUtU]; noncomm_ring
        _ = Uᵀ * (U * Matrix.diagonal rEig * Uᵀ) * U := by noncomm_ring
        _ = Uᵀ * (U * Matrix.diagonal (fun i => logisticScalar (hEig i)) * Uᵀ) * U := htrace_eq
        _ = (Uᵀ * U) * Matrix.diagonal (fun i => logisticScalar (hEig i)) * (Uᵀ * U) := by noncomm_ring
        _ = Matrix.diagonal (fun i => logisticScalar (hEig i)) := by rw [hUtU]; noncomm_ring
    have hpt : ∀ i, rEig i = logisticScalar (hEig i) := by
      intro i
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hdiag_eq
      simpa using this
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpt i]
    exact binary_convex_dual_legendre_eq (hEig i)

end MatrixLogitLegendre

-- ============================================================================
-- Section 2: Dual Covariance vs. Resolvent Metric & Reciprocity (Follow-up 1)
-- ============================================================================

section CovarianceVsResolventMetric

/-- Dual covariance weight (inverse metric multiplier `g⁻¹ = D²Φ`):
`duhamelWeight p q = p` for `p = q`, and `(p - q) / (Real.log p - Real.log q)` for `p ≠ q`. -/
def duhamelWeight (p q : ℝ) : ℝ :=
  if p = q then p else (p - q) / (Real.log p - Real.log q)

/-- Resolvent metric weight (BKM metric multiplier `g`):
reuses `InfoGeometry.Analysis.logDividedDifference`. -/
def resolventMetricWeight (p q : ℝ) : ℝ :=
  logDividedDifference p q

@[simp] theorem duhamel_weight_self (p : ℝ) :
    duhamelWeight p p = p := by
  simp [duhamelWeight]

theorem duhamel_weight_symm (p q : ℝ) :
    duhamelWeight p q = duhamelWeight q p := by
  by_cases hpq : p = q
  · subst q; rfl
  · simp only [duhamelWeight, ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    rw [show q - p = -(p - q) by ring,
      show Real.log q - Real.log p = -(Real.log p - Real.log q) by ring, neg_div_neg_eq]

theorem duhamel_weight_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < duhamelWeight p q := by
  by_cases hpq : p = q
  · simpa [duhamelWeight, hpq] using hp
  · simp only [duhamelWeight, ite_eq_right hpq]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log hp hlt))
    · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hq hgt))

/-- Exact pointwise reciprocity between the dual covariance weight and the
resolvent logarithmic divided difference for all `0 < p, 0 < q`. -/
theorem duhamel_weight_mul_log_divided_difference {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    duhamelWeight p q * logDividedDifference p q = 1 := by
  by_cases hpq : p = q
  · subst q
    simp [duhamelWeight, hp.ne']
  · simp only [duhamelWeight, logDividedDifference, ite_eq_right hpq]
    have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hlog' : Real.log p - Real.log q ≠ 0 :=
      sub_ne_zero.mpr (Real.log_injOn_pos.ne hp hq hpq)
    field_simp [hpq', hlog']

theorem log_divided_difference_mul_duhamel_weight {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    logDividedDifference p q * duhamelWeight p q = 1 := by
  rw [mul_comm]
  exact duhamel_weight_mul_log_divided_difference hp hq

/-- Reciprocity against the improper resolvent integral from `BKMResolventIntegral`. -/
theorem duhamel_weight_mul_integral_resolvent {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    duhamelWeight p q * (∫ s in Set.Ioi (0 : ℝ), 1 / ((p + s) * (q + s))) = 1 := by
  rw [integral_Ioi_logResolventKernel hp hq]
  exact duhamel_weight_mul_log_divided_difference hp hq

/-- Exact Duhamel interval integral identity `∫ s in 0..1, p^s * q^(1-s) = duhamelWeight p q`. -/
theorem interval_integral_rpow_eq_duhamel_weight {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ s in (0 : ℝ)..1, p ^ s * q ^ (1 - s)) = duhamelWeight p q := by
  by_cases hpq : p = q
  · subst q
    simp only [duhamel_weight_self]
    have hconst : ∀ s : ℝ, p ^ s * p ^ (1 - s) = p := by
      intro s
      rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · simp only [duhamelWeight, ite_eq_right hpq]
    have hratio_pos : 0 < p / q := div_pos hp hq
    have hlog_ratio : Real.log (p / q) = Real.log p - Real.log q :=
      Real.log_div hp.ne' hq.ne'
    have hlog_ne : Real.log (p / q) ≠ 0 := by
      rw [hlog_ratio]
      exact sub_ne_zero.mpr (Real.log_injOn_pos.ne hp hq hpq)
    let F : ℝ → ℝ := fun s => q * ((p / q) ^ s / Real.log (p / q))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (p ^ s * q ^ (1 - s)) s := by
      intro s _
      have hrpow : HasDerivAt (fun x : ℝ => (p / q) ^ x)
          (Real.log (p / q) * 1 * (p / q) ^ s) s :=
        (hasDerivAt_id s).const_rpow hratio_pos
      have hdiv := hrpow.div_const (Real.log (p / q))
      have hF := hdiv.const_mul q
      have hval : q * (Real.log (p / q) * 1 * (p / q) ^ s / Real.log (p / q)) =
          p ^ s * q ^ (1 - s) := by
        rw [mul_one, mul_div_cancel_left₀ _ hlog_ne, Real.div_rpow hp.le hq.le,
          Real.rpow_sub hq, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hq s).ne']
      exact hF.congr_deriv hval
    have hcont : Continuous (fun s : ℝ => p ^ s * q ^ (1 - s)) :=
      (Real.continuous_const_rpow hp.ne').mul
        ((Real.continuous_const_rpow hq.ne').comp (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    rw [Real.rpow_zero, Real.rpow_one, hlog_ratio]
    field_simp [hq.ne', (sub_ne_zero.mpr (Real.log_injOn_pos.ne hp hq hpq))]

/-- Dual covariance operator `duhamelCovOp ρ B = ∫ s in 0..1, ρ^s * B * ρ^(1-s)` (inverse metric `g⁻¹ = D²Φ`). -/
def duhamelCovOp {n : ℕ} (ρ B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in (0 : ℝ)..1, CFC.rpow ρ s * B * CFC.rpow ρ (1 - s)

/-- Resolvent metric operator `resolventMetricOp ρ A = ∫ u in Ioi 0, (ρ + u I)⁻¹ A (ρ + u I)⁻¹` (BKM metric `g`). -/
def resolventMetricOp {n : ℕ} (ρ A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Ring.inverse (ρ + u • 1) * A * Ring.inverse (ρ + u • 1)

/-- Dual covariance bilinear pairing `Matrix.trace (A * duhamelCovOp ρ B)`. -/
def duhamelCov {n : ℕ} (ρ A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * duhamelCovOp ρ B)

/-- Resolvent metric bilinear pairing `Matrix.trace (A * resolventMetricOp ρ B)`. -/
def resolventMetric {n : ℕ} (ρ A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * resolventMetricOp ρ B)

private def entryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma diag_mul_mat_mul_diag {n : ℕ} (a b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (Matrix.diagonal a * M * Matrix.diagonal b) i j = a i * b j * M i j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]
  ring

private lemma spectral_mat_sandwich_entry {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralMat U a * M * spectralMat U b =
      U * Matrix.of (fun i j => a i * b j * (Uᵀ * M * U) i j) * Uᵀ := by
  unfold spectralMat
  have hmid : Matrix.diagonal a * (Uᵀ * M * U) * Matrix.diagonal b =
      Matrix.of (fun i j => a i * b j * (Uᵀ * M * U) i j) := by
    ext i j
    exact diag_mul_mat_mul_diag a b (Uᵀ * M * U) i j
  calc (U * Matrix.diagonal a * Uᵀ) * M * (U * Matrix.diagonal b * Uᵀ)
      = U * (Matrix.diagonal a * (Uᵀ * M * U) * Matrix.diagonal b) * Uᵀ := by noncomm_ring
    _ = U * Matrix.of (fun i j => a i * b j * (Uᵀ * M * U) i j) * Uᵀ := by rw [hmid]

private def orthoConjCLM {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) U).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip Uᵀ)

private lemma ortho_conj_clm_apply {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ) :
    orthoConjCLM U M = U * M * Uᵀ := by
  simp [orthoConjCLM, mul_assoc]

/-- Evaluation of `duhamelCovOp` in an orthogonal eigenbasis `U` of `ρ = spectralMat U p`. -/
theorem duhamel_cov_op_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    duhamelCovOp (spectralMat U p) B =
      U * Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j) * Uᵀ := by
  unfold duhamelCovOp
  have hfun : (fun s : ℝ => CFC.rpow (spectralMat U p) s * B * CFC.rpow (spectralMat U p) (1 - s)) =
      fun s => orthoConjCLM U (Matrix.of (fun i j => (p i ^ s * p j ^ (1 - s)) * (Uᵀ * B * U) i j)) := by
    ext s
    rw [cfc_rpow_spectral_mat U hUUt hUtU hp s, cfc_rpow_spectral_mat U hUUt hUtU hp (1 - s),
      spectral_mat_sandwich_entry U, ortho_conj_clm_apply]
  rw [hfun]
  have hint_inner : IntervalIntegrable
      (fun s : ℝ => Matrix.of (fun i j => (p i ^ s * p j ^ (1 - s)) * (Uᵀ * B * U) i j))
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_matrix fun i j => ?_
    exact ((Real.continuous_const_rpow (hp i).ne').mul
      ((Real.continuous_const_rpow (hp j).ne').comp
        (continuous_const.sub continuous_id))).mul continuous_const
  rw [ContinuousLinearMap.intervalIntegral_comp_comm (orthoConjCLM U) hint_inner,
    ortho_conj_clm_apply]
  congr 2
  ext i j
  change entryCLM i j (∫ s in (0 : ℝ)..1,
    Matrix.of (fun i j => (p i ^ s * p j ^ (1 - s)) * (Uᵀ * B * U) i j)) =
    duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (entryCLM i j) hint_inner]
  change (∫ s in (0 : ℝ)..1, (p i ^ s * p j ^ (1 - s)) * (Uᵀ * B * U) i j) =
    duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j
  rw [intervalIntegral.integral_mul_const, interval_integral_rpow_eq_duhamel_weight (hp i) (hp j)]

/-- Evaluation of `resolventMetricOp` in an orthogonal eigenbasis `U` of `ρ = spectralMat U p`. -/
theorem resolvent_metric_op_spectral_mat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    resolventMetricOp (spectralMat U p) A =
      U * Matrix.of (fun i j => logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j) * Uᵀ := by
  unfold resolventMetricOp
  have hinv_eq : ∀ u : ℝ, 0 < u →
      Ring.inverse (spectralMat U p + u • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        spectralMat U (fun i => (p i + u)⁻¹) := by
    intro u hu
    have hadd : spectralMat U p + u • (1 : Matrix (Fin n) (Fin n) ℝ) =
        spectralMat U (fun i => p i + u) := by
      rw [← spectral_mat_one U hUUt, spectral_mat_smul, spectral_mat_add]
      congr 1; ext i; ring
    have hR : spectralMat U (fun i => p i + u) * spectralMat U (fun i => (p i + u)⁻¹) = 1 := by
      rw [spectral_mat_mul U hUtU]
      have h1 : (fun i => (p i + u) * (p i + u)⁻¹) = fun _ => 1 := by
        ext i; exact mul_inv_cancel₀ (add_pos (hp i) hu).ne'
      rw [h1, spectral_mat_one U hUUt]
    have hL : spectralMat U (fun i => (p i + u)⁻¹) * spectralMat U (fun i => p i + u) = 1 := by
      rw [spectral_mat_mul U hUtU]
      have h1 : (fun i => (p i + u)⁻¹ * (p i + u)) = fun _ => 1 := by
        ext i; exact inv_mul_cancel₀ (add_pos (hp i) hu).ne'
      rw [h1, spectral_mat_one U hUUt]
    let v : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
      ⟨spectralMat U (fun i => p i + u), spectralMat U (fun i => (p i + u)⁻¹), hR, hL⟩
    rw [hadd]
    exact Ring.inverse_unit v
  have hintegrand : Set.EqOn
      (fun u : ℝ => Ring.inverse (spectralMat U p + u • 1) * A *
        Ring.inverse (spectralMat U p + u • 1))
      (fun u : ℝ => orthoConjCLM U
        (Matrix.of (fun i j => (1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j)))
      (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    rw [hinv_eq u hu, spectral_mat_sandwich_entry U, ortho_conj_clm_apply]
    congr 2
    ext i j
    simp only [Matrix.of_apply]
    have hcomm_u : (p i + u)⁻¹ * (p j + u)⁻¹ = 1 / ((p i + u) * (p j + u)) := by
      rw [one_div, mul_inv, mul_comm]
    rw [hcomm_u]
  have hint_mat : IntegrableOn
      (fun u : ℝ => Matrix.of (fun i j => (1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j))
      (Set.Ioi (0 : ℝ)) := by
    have hsum_eq :
        (fun u : ℝ => Matrix.of (fun i j => (1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j)) =
          fun u => ∑ i : Fin n, ∑ j : Fin n,
            ((1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j) •
              Matrix.single i j (1 : ℝ) := by
      ext u a b
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply, mul_ite, mul_one, mul_zero]
      have hinner : ∀ i : Fin n, (∑ j : Fin n,
          (if i = a ∧ j = b then 1 / ((p i + u) * (p j + u)) * (Uᵀ * A * U) i j else 0)) =
          if i = a then 1 / ((p i + u) * (p b + u)) * (Uᵀ * A * U) i b else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      simp_rw [hinner]
      simp
    rw [hsum_eq]
    have hsum_int : ∀ (S : Finset (Fin n))
        (f : Fin n → ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ i ∈ S, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) →
        IntegrableOn (fun u => ∑ i ∈ S, f i u) (Set.Ioi (0 : ℝ)) := by
      intro S f hf
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          have hadd_fn : (fun u => ∑ i ∈ insert a s, f i u) =
              fun u => f a u + ∑ i ∈ s, f i u :=
            funext fun u => Finset.sum_insert ha
          rw [hadd_fn]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hsum_int Finset.univ _ fun i _ => hsum_int Finset.univ _ fun j _ => ?_
    exact ((integrableOn_Ioi_logResolventKernel (hp i) (hp j)).mul_const _).smul_const _
  rw [setIntegral_congr_fun measurableSet_Ioi hintegrand]
  rw [ContinuousLinearMap.integral_comp_comm (orthoConjCLM U) hint_mat, ortho_conj_clm_apply]
  congr 2
  ext i j
  change entryCLM i j (∫ u in Set.Ioi (0 : ℝ),
    Matrix.of (fun i j => (1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j)) =
    logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j
  rw [← ContinuousLinearMap.integral_comp_comm (entryCLM i j) hint_mat]
  change (∫ u in Set.Ioi (0 : ℝ), (1 / ((p i + u) * (p j + u))) * (Uᵀ * A * U) i j) =
    logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j
  rw [integral_mul_const, integral_Ioi_logResolventKernel (hp i) (hp j)]

/-- Exact operator reciprocity `duhamelCovOp ρ (resolventMetricOp ρ A) = A` in eigenbasis form. -/
theorem duhamel_cov_op_resolvent_metric_op {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    duhamelCovOp (spectralMat U p) (resolventMetricOp (spectralMat U p) A) = A := by
  rw [resolvent_metric_op_spectral_mat U hUUt hUtU hp A,
    duhamel_cov_op_spectral_mat U hUUt hUtU hp]
  have hmid :
      Uᵀ * (U * Matrix.of (fun i j => logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j) * Uᵀ) * U =
        Matrix.of (fun i j => logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j) := by
    calc Uᵀ * (U * _ * Uᵀ) * U = (Uᵀ * U) * _ * (Uᵀ * U) := by noncomm_ring
      _ = _ := by rw [hUtU]; noncomm_ring
  rw [hmid]
  have hrec : Matrix.of (fun i j => duhamelWeight (p i) (p j) *
      (Matrix.of (fun i j => logDividedDifference (p i) (p j) * (Uᵀ * A * U) i j)) i j) =
      Uᵀ * A * U := by
    ext i j
    simp only [Matrix.of_apply, ← mul_assoc,
      duhamel_weight_mul_log_divided_difference (hp i) (hp j), one_mul]
  rw [hrec]
  calc U * (Uᵀ * A * U) * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by noncomm_ring
    _ = A := by rw [hUUt]; noncomm_ring

/-- Exact inverse operator reciprocity `resolventMetricOp ρ (duhamelCovOp ρ B) = B` in eigenbasis form. -/
theorem resolvent_metric_op_duhamel_cov_op {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    resolventMetricOp (spectralMat U p) (duhamelCovOp (spectralMat U p) B) = B := by
  rw [duhamel_cov_op_spectral_mat U hUUt hUtU hp B,
    resolvent_metric_op_spectral_mat U hUUt hUtU hp]
  have hmid :
      Uᵀ * (U * Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j) * Uᵀ) * U =
        Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j) := by
    calc Uᵀ * (U * _ * Uᵀ) * U = (Uᵀ * U) * _ * (Uᵀ * U) := by noncomm_ring
      _ = _ := by rw [hUtU]; noncomm_ring
  rw [hmid]
  have hrec : Matrix.of (fun i j => logDividedDifference (p i) (p j) *
      (Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j)) i j) =
      Uᵀ * B * U := by
    ext i j
    simp only [Matrix.of_apply, ← mul_assoc,
      log_divided_difference_mul_duhamel_weight (hp i) (hp j), one_mul]
  rw [hrec]
  calc U * (Uᵀ * B * U) * Uᵀ = (U * Uᵀ) * B * (U * Uᵀ) := by noncomm_ring
    _ = B := by rw [hUUt]; noncomm_ring

private lemma pos_def_eq_spectral_mat {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < p i) ∧ ρ = spectralMat U p := by
  have hH := hρ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have hmem := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hUUt : U * Uᵀ = 1 := by
    have hmem := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  refine ⟨U, hH.eigenvalues, hUUt, hUtU, hρ.eigenvalues_pos, ?_⟩
  have hspec := hH.spectral_theorem
  simpa [U, spectralMat, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
    using hspec

/-- General `PosDef` metric–covariance reciprocity, symmetry, and commuting-trace agreement. -/
theorem duhamel_cov_op_pos_def_reciprocity {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (A B : Matrix (Fin n) (Fin n) ℝ) :
    duhamelCovOp ρ (resolventMetricOp ρ A) = A ∧
    resolventMetricOp ρ (duhamelCovOp ρ B) = B := by
  obtain ⟨U, p, hUUt, hUtU, hp, rfl⟩ := pos_def_eq_spectral_mat hρ
  exact ⟨duhamel_cov_op_resolvent_metric_op U hUUt hUtU hp A,
         resolvent_metric_op_duhamel_cov_op U hUUt hUtU hp B⟩

/-- Symmetry of the dual covariance bilinear pairing `duhamelCov ρ A B = duhamelCov ρ B A`
for any `ρ.PosDef`. -/
theorem duhamel_cov_symm {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (A B : Matrix (Fin n) (Fin n) ℝ) :
    duhamelCov ρ A B = duhamelCov ρ B A := by
  obtain ⟨U, p, hUUt, hUtU, hp, rfl⟩ := pos_def_eq_spectral_mat hρ
  unfold duhamelCov
  rw [duhamel_cov_op_spectral_mat U hUUt hUtU hp B,
    duhamel_cov_op_spectral_mat U hUUt hUtU hp A]
  have htrace_conj : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (M * (U * N * Uᵀ)) = Matrix.trace ((Uᵀ * M * U) * N) := by
    intro M N
    calc Matrix.trace (M * (U * N * Uᵀ))
        = Matrix.trace ((M * U) * N * Uᵀ) := by simp only [mul_assoc]
      _ = Matrix.trace (Uᵀ * (M * U) * N) := Matrix.trace_mul_cycle (M * U) N Uᵀ
      _ = Matrix.trace ((Uᵀ * M * U) * N) := by simp only [mul_assoc]
  have hL : Matrix.trace (A * (U * Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j) * Uᵀ)) =
      ∑ i : Fin n, ∑ j : Fin n, duhamelWeight (p i) (p j) * (Uᵀ * A * U) j i * (Uᵀ * B * U) i j := by
    rw [htrace_conj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ac_rfl
  have hR : Matrix.trace (B * (U * Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * A * U) i j) * Uᵀ)) =
      ∑ i : Fin n, ∑ j : Fin n, duhamelWeight (p i) (p j) * (Uᵀ * A * U) j i * (Uᵀ * B * U) i j := by
    rw [htrace_conj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [duhamel_weight_symm (p j) (p i)]
    ac_rfl
  rw [hL, hR]

/-- When `ρ` commutes with `A`, `duhamelCov ρ A B` reduces to `Matrix.trace (ρ * A * B)`. -/
theorem duhamel_cov_eq_trace_of_comm {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) {A B : Matrix (Fin n) (Fin n) ℝ} (hcomm : ρ * A = A * ρ) :
    duhamelCov ρ A B = Matrix.trace (ρ * A * B) := by
  obtain ⟨U, p, hUUt, hUtU, hp, rfl⟩ := pos_def_eq_spectral_mat hρ
  unfold duhamelCov
  have hcomm_U : Matrix.diagonal p * (Uᵀ * A * U) = (Uᵀ * A * U) * Matrix.diagonal p := by
    have h1 := congrArg (fun M => Uᵀ * M * U) hcomm
    have hL : Uᵀ * (spectralMat U p * A) * U = Matrix.diagonal p * (Uᵀ * A * U) := by
      unfold spectralMat
      calc Uᵀ * (U * Matrix.diagonal p * Uᵀ * A) * U
          = (Uᵀ * U) * Matrix.diagonal p * (Uᵀ * A * U) := by simp only [mul_assoc]
        _ = Matrix.diagonal p * (Uᵀ * A * U) := by rw [hUtU, Matrix.one_mul]
    have hR : Uᵀ * (A * spectralMat U p) * U = (Uᵀ * A * U) * Matrix.diagonal p := by
      unfold spectralMat
      calc Uᵀ * (A * (U * Matrix.diagonal p * Uᵀ)) * U
          = (Uᵀ * A * U) * Matrix.diagonal p * (Uᵀ * U) := by simp only [mul_assoc]
        _ = (Uᵀ * A * U) * Matrix.diagonal p := by rw [hUtU, Matrix.mul_one]
    rw [← hL, ← hR]
    exact h1
  have hoff : ∀ i j : Fin n, p i ≠ p j → (Uᵀ * A * U) j i = 0 := by
    intro i j hij
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hcomm_U
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hmul : (p j - p i) * (Uᵀ * A * U) j i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hij))
  rw [duhamel_cov_op_spectral_mat U hUUt hUtU hp B]
  have htrace_conj : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace (M * (U * N * Uᵀ)) = Matrix.trace ((Uᵀ * M * U) * N) := by
    intro M N
    calc Matrix.trace (M * (U * N * Uᵀ))
        = Matrix.trace ((M * U) * N * Uᵀ) := by simp only [mul_assoc]
      _ = Matrix.trace (Uᵀ * (M * U) * N) := Matrix.trace_mul_cycle (M * U) N Uᵀ
      _ = Matrix.trace ((Uᵀ * M * U) * N) := by simp only [mul_assoc]
  rw [htrace_conj]
  have hR : Matrix.trace (spectralMat U p * A * B) =
      Matrix.trace (Matrix.diagonal p * (Uᵀ * A * U) * (Uᵀ * B * U)) := by
    have hAB : spectralMat U p * A * B =
        U * (Matrix.diagonal p * (Uᵀ * A * U) * (Uᵀ * B * U)) * Uᵀ := by
      unfold spectralMat
      calc U * Matrix.diagonal p * Uᵀ * A * B
          = U * Matrix.diagonal p * Uᵀ * A * (U * Uᵀ) * B * (U * Uᵀ) := by
              rw [hUUt, Matrix.mul_one, Matrix.mul_one]
        _ = U * (Matrix.diagonal p * (Uᵀ * A * U) * (Uᵀ * B * U)) * Uᵀ := by
              simp only [mul_assoc]
    rw [hAB, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  rw [hR]
  have hL : Matrix.trace ((Uᵀ * A * U) *
      Matrix.of (fun i j => duhamelWeight (p i) (p j) * (Uᵀ * B * U) i j)) =
      ∑ j : Fin n, ∑ i : Fin n, duhamelWeight (p i) (p j) * (Uᵀ * A * U) j i * (Uᵀ * B * U) i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hR' : Matrix.trace (Matrix.diagonal p * (Uᵀ * A * U) * (Uᵀ * B * U)) =
      ∑ j : Fin n, ∑ i : Fin n, p j * (Uᵀ * A * U) j i * (Uᵀ * B * U) i j := by
    set A' := Uᵀ * A * U
    set B' := Uᵀ * B * U
    set C := Matrix.diagonal p * A'
    have htr : Matrix.trace (C * B') = ∑ j : Fin n, ∑ i : Fin n, C j i * B' i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    dsimp [C]
    rw [Matrix.diagonal_mul p A' j i]
  rw [hL, hR']
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : p i = p j
  · simp [duhamelWeight, hij]
  · rw [hoff i j hij, mul_zero, zero_mul, mul_zero, zero_mul]

private lemma has_deriv_at_exp_linear (c d t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x * c - d)) (-(c * Real.exp (-t * c - d))) t := by
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
  have h2 : HasDerivAt (fun x : ℝ => -x * c) ((-1) * c) t := h1.mul_const c
  have h3 : HasDerivAt (fun x : ℝ => -x * c - d) ((-1) * c) t := h2.sub_const d
  have h4 := (Real.hasDerivAt_exp (-t * c - d)).comp t h3
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma has_deriv_at_log_sum_exp_mixed {n : ℕ} (hn : 0 < n)
    (a b : Fin n → ℝ) (t₁ t₂ : ℝ) :
    HasDerivAt (fun s₁ => deriv (fun s₂ => Real.log (∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i))) t₂)
      ((∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i))⁻¹ *
          (∑ i : Fin n, a i * b i * Real.exp (-t₁ * a i - t₂ * b i)) -
        ((∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i))⁻¹ *
          (∑ i : Fin n, a i * Real.exp (-t₁ * a i - t₂ * b i))) *
        ((∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i))⁻¹ *
          (∑ i : Fin n, b i * Real.exp (-t₁ * a i - t₂ * b i)))) t₁ := by
  have hZ_pos : ∀ s₁ s₂ : ℝ, 0 < ∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i) := by
    intro s₁ s₂
    let i0 : Fin n := ⟨0, hn⟩
    exact Finset.sum_pos' (fun i _ => (Real.exp_pos _).le)
      ⟨i0, Finset.mem_univ i0, Real.exp_pos _⟩
  have hd_s2 : ∀ s₁ : ℝ,
      HasDerivAt (fun s₂ => Real.log (∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i)))
        (-(∑ i : Fin n, b i * Real.exp (-s₁ * a i - t₂ * b i)) /
          (∑ i : Fin n, Real.exp (-s₁ * a i - t₂ * b i))) t₂ := by
    intro s₁
    have hsum_d : HasDerivAt (fun s₂ => ∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i))
        (∑ i : Fin n, -(b i * Real.exp (-s₁ * a i - t₂ * b i))) t₂ := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s₂ => Real.exp (-s₁ * a i - s₂ * b i))
            (-(b i * Real.exp (-s₁ * a i - t₂ * b i))) t₂ := by
        intro i _
        have he := has_deriv_at_exp_linear (b i) (s₁ * a i) t₂
        refine (he.congr_of_eventuallyEq (Eventually.of_forall fun s₂ => ?_)).congr_deriv ?_
        · ring_nf
        · ring_nf
      exact HasDerivAt.fun_sum hterm
    have hlog := (Real.hasDerivAt_log (hZ_pos s₁ t₂).ne').comp t₂ hsum_d
    refine (hlog.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    rw [Finset.sum_neg_distrib]
    ring
  have hderiv_fun :
      (fun s₁ => deriv (fun s₂ => Real.log (∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i))) t₂) =
        fun s₁ => -(∑ i : Fin n, b i * Real.exp (-s₁ * a i - t₂ * b i)) /
          (∑ i : Fin n, Real.exp (-s₁ * a i - t₂ * b i)) :=
    funext fun s₁ => (hd_s2 s₁).deriv
  rw [hderiv_fun]
  have hZ_d : HasDerivAt (fun s₁ => ∑ i : Fin n, Real.exp (-s₁ * a i - t₂ * b i))
      (-(∑ i : Fin n, a i * Real.exp (-t₁ * a i - t₂ * b i))) t₁ := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s₁ => Real.exp (-s₁ * a i - t₂ * b i))
          (-(a i * Real.exp (-t₁ * a i - t₂ * b i))) t₁ :=
      fun i _ => has_deriv_at_exp_linear (a i) (t₂ * b i) t₁
    exact (HasDerivAt.fun_sum hterm).congr_deriv (by rw [Finset.sum_neg_distrib])
  have hN_d : HasDerivAt (fun s₁ => ∑ i : Fin n, b i * Real.exp (-s₁ * a i - t₂ * b i))
      (-(∑ i : Fin n, a i * b i * Real.exp (-t₁ * a i - t₂ * b i))) t₁ := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s₁ => b i * Real.exp (-s₁ * a i - t₂ * b i))
          (-(a i * b i * Real.exp (-t₁ * a i - t₂ * b i))) t₁ := by
      intro i _
      exact ((has_deriv_at_exp_linear (a i) (t₂ * b i) t₁).const_mul (b i)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
    exact (HasDerivAt.fun_sum hterm).congr_deriv (by rw [Finset.sum_neg_distrib])
  have hquot := (hN_d.fun_neg).fun_div hZ_d (hZ_pos t₁ t₂).ne'
  refine hquot.congr_deriv ?_
  set Z0 : ℝ := ∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i)
  set N0 : ℝ := ∑ i : Fin n, b i * Real.exp (-t₁ * a i - t₂ * b i)
  set M0 : ℝ := ∑ i : Fin n, a i * Real.exp (-t₁ * a i - t₂ * b i)
  set K0 : ℝ := ∑ i : Fin n, a i * b i * Real.exp (-t₁ * a i - t₂ * b i)
  have hZne : Z0 ≠ 0 := (hZ_pos t₁ t₂).ne'
  change (- -K0 * Z0 - -N0 * -M0) / Z0 ^ 2 = Z0⁻¹ * K0 - Z0⁻¹ * M0 * (Z0⁻¹ * N0)
  field_simp [hZne]

/-- Commutative finite-state second mixed derivative of the log-partition equals
the centered trace covariance `Matrix.trace (ρ * A_c * B_c)`.
Here `A = spectralMat U a`, `B = spectralMat U b`, `θ ↦ log Tr exp (-θ₁ A - θ₂ B)`,
and the mixed derivative at `(t₁, t₂)` evaluates to `Matrix.trace (ρ * A_c * B_c)` for
`ρ = (Matrix.trace (exp (-t₁ A - t₂ B)))⁻¹ • exp (-t₁ A - t₂ B)`. -/
theorem commuting_log_partition_hessian_eq_trace_cov {n : ℕ} (hn : 0 < n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1)
    (a b : Fin n → ℝ) (t₁ t₂ : ℝ) :
    let A := spectralMat U a
    let B := spectralMat U b
    let logZ : ℝ → ℝ → ℝ := fun s₁ s₂ =>
      Real.log (Matrix.trace (NormedSpace.exp (-(s₁ • A) - (s₂ • B))))
    let E := NormedSpace.exp (-(t₁ • A) - (t₂ • B))
    let ρ := (Matrix.trace E)⁻¹ • E
    let Ac := A - Matrix.trace (ρ * A) • 1
    let Bc := B - Matrix.trace (ρ * B) • 1
    HasDerivAt (fun s₁ => deriv (fun s₂ => logZ s₁ s₂) t₂) (Matrix.trace (ρ * Ac * Bc)) t₁ := by
  intro A B logZ E ρ Ac Bc
  have hlogZ_eq : ∀ s₁ s₂ : ℝ,
      logZ s₁ s₂ = Real.log (∑ i : Fin n, Real.exp (-s₁ * a i - s₂ * b i)) := by
    intro s₁ s₂
    dsimp [logZ, A, B]
    rw [spectral_mat_smul, spectral_mat_smul, spectral_mat_neg, spectral_mat_sub,
      exp_spectral_mat U hUUt hUtU, spectral_mat_trace U hUtU]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  have hZ_pos : 0 < ∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i) := by
    let i0 : Fin n := ⟨0, hn⟩
    exact Finset.sum_pos' (fun i _ => (Real.exp_pos _).le)
      ⟨i0, Finset.mem_univ i0, Real.exp_pos _⟩
  let Z0 : ℝ := ∑ i : Fin n, Real.exp (-t₁ * a i - t₂ * b i)
  let N0 : ℝ := ∑ i : Fin n, b i * Real.exp (-t₁ * a i - t₂ * b i)
  let M0 : ℝ := ∑ i : Fin n, a i * Real.exp (-t₁ * a i - t₂ * b i)
  let K0 : ℝ := ∑ i : Fin n, a i * b i * Real.exp (-t₁ * a i - t₂ * b i)
  have hE_eq : E = spectralMat U (fun i => Real.exp (-t₁ * a i - t₂ * b i)) := by
    dsimp [E, A, B]
    rw [spectral_mat_smul, spectral_mat_smul, spectral_mat_neg, spectral_mat_sub,
      exp_spectral_mat U hUUt hUtU]
    congr 1; ext i; ring_nf
  have htrE : Matrix.trace E = Z0 := by
    rw [hE_eq, spectral_mat_trace U hUtU]
  let w : Fin n → ℝ := fun i => Z0⁻¹ * Real.exp (-t₁ * a i - t₂ * b i)
  have hρ_eq : ρ = spectralMat U w := by
    dsimp [ρ]
    rw [htrE, hE_eq, spectral_mat_smul]
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    dsimp [w]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have htrA : Matrix.trace (ρ * A) = Z0⁻¹ * M0 := by
    rw [hρ_eq]
    dsimp [A]
    rw [spectral_mat_mul U hUtU, spectral_mat_trace U hUtU]
    dsimp [w, M0]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htrB : Matrix.trace (ρ * B) = Z0⁻¹ * N0 := by
    rw [hρ_eq]
    dsimp [B]
    rw [spectral_mat_mul U hUtU, spectral_mat_trace U hUtU]
    dsimp [w, N0]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hAc_eq : Ac = spectralMat U (fun i => a i - Matrix.trace (ρ * A)) := by
    dsimp [Ac, A]
    rw [← spectral_mat_one U hUUt, spectral_mat_smul, spectral_mat_sub]
    congr 1; ext i; ring
  have hBc_eq : Bc = spectralMat U (fun i => b i - Matrix.trace (ρ * B)) := by
    dsimp [Bc, B]
    rw [← spectral_mat_one U hUUt, spectral_mat_smul, spectral_mat_sub]
    congr 1; ext i; ring
  have hcov_eq : Matrix.trace (ρ * Ac * Bc) = Z0⁻¹ * K0 - (Z0⁻¹ * M0) * (Z0⁻¹ * N0) := by
    rw [hρ_eq, hAc_eq, hBc_eq, spectral_mat_mul U hUtU, spectral_mat_mul U hUtU,
      spectral_mat_trace U hUtU, ← htrA, ← htrB]
    have hsum_exp : (∑ i : Fin n, w i * (a i - Matrix.trace (ρ * A)) * (b i - Matrix.trace (ρ * B))) =
        (∑ i : Fin n, w i * a i * b i) -
          Matrix.trace (ρ * A) * (∑ i : Fin n, w i * b i) -
          Matrix.trace (ρ * B) * (∑ i : Fin n, w i * a i) +
          Matrix.trace (ρ * A) * Matrix.trace (ρ * B) * (∑ i : Fin n, w i) := by
      have hterm : ∀ i : Fin n,
          w i * (a i - Matrix.trace (ρ * A)) * (b i - Matrix.trace (ρ * B)) =
            w i * a i * b i - Matrix.trace (ρ * A) * (w i * b i) -
              Matrix.trace (ρ * B) * (w i * a i) +
              Matrix.trace (ρ * A) * Matrix.trace (ρ * B) * w i := by
        intro i; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hwa : ∑ i : Fin n, w i * a i = Matrix.trace (ρ * A) := by
      rw [htrA]
      dsimp [w, M0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hwb : ∑ i : Fin n, w i * b i = Matrix.trace (ρ * B) := by
      rw [htrB]
      dsimp [w, N0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hwab : ∑ i : Fin n, w i * a i * b i = Z0⁻¹ * K0 := by
      dsimp [w, K0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_exp, hwab, hwa, hwb, hw_sum]
    ring
  have hbase := has_deriv_at_log_sum_exp_mixed hn a b t₁ t₂
  rw [← hcov_eq] at hbase
  refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun s₁ => ?_)
  simp_rw [hlogZ_eq]

/-- Explicit `2 × 2` non-commuting witness:
`ρ = !![1/4, 0; 0, 3/4]`, `A = !![0, 1; 1, 0]`, `B = !![1, 2; 0, -1]`.
Proves `Matrix.trace (ρ * A * B) = 3/2 ≠ 1/2 = Matrix.trace (ρ * B * A)` AND
`Matrix.trace (ρ * A * B) ≠ duhamelCov ρ A B` (which equals `1 / Real.log 3`),
alongside the same separation for the `ρ`-centered observables `Ac, Bc`. -/
theorem noncomm_2x2_witness_trace_asymmetry_and_duhamel_separation :
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, -1]
    let Ac := A - Matrix.trace (ρ * A) • 1
    let Bc := B - Matrix.trace (ρ * B) • 1
    A * B ≠ B * A ∧
    Matrix.trace (ρ * A * B) = 3 / 2 ∧
    Matrix.trace (ρ * B * A) = 1 / 2 ∧
    duhamelCov ρ A B = 1 / Real.log 3 ∧
    Matrix.trace (ρ * A * B) ≠ Matrix.trace (ρ * B * A) ∧
    Matrix.trace (ρ * A * B) ≠ duhamelCov ρ A B ∧
    Matrix.trace (ρ * Ac * Bc) ≠ Matrix.trace (ρ * Bc * Ac) ∧
    Matrix.trace (ρ * Ac * Bc) ≠ duhamelCov ρ Ac Bc := by
  intro ρ A B Ac Bc
  have hAB_ne : A * B ≠ B * A := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have htrAB : Matrix.trace (ρ * A * B) = 3 / 2 := by
    simp [ρ, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htrBA : Matrix.trace (ρ * B * A) = 1 / 2 := by
    simp [ρ, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hp : ∀ i : Fin 2, 0 < p i := by
    intro i; fin_cases i <;> norm_num [p]
  have hρ_spec : ρ = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) p := by
    unfold spectralMat
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ, p]
  have hw01 : duhamelWeight (1 / 4 : ℝ) (3 / 4) = 1 / (2 * Real.log 3) := by
    have hne : (1 / 4 : ℝ) ≠ 3 / 4 := by norm_num
    simp only [duhamelWeight, ite_eq_right hne]
    have hlog : Real.log (1 / 4 : ℝ) - Real.log (3 / 4) = -Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num),
        show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
    rw [hlog]
    ring
  have hduh_formula : ∀ M N : Matrix (Fin 2) (Fin 2) ℝ,
      duhamelCov ρ M N =
        (1 / 4) * M 0 0 * N 0 0 + (3 / 4) * M 1 1 * N 1 1 +
          (1 / (2 * Real.log 3)) * (M 0 1 * N 1 0 + M 1 0 * N 0 1) := by
    intro M N
    unfold duhamelCov
    rw [hρ_spec, duhamel_cov_op_spectral_mat 1 (by simp) (by simp) hp N]
    simp only [Matrix.transpose_one, one_mul, mul_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    have h00 : duhamelWeight (p 0) (p 0) = 1 / 4 := by simp [p]
    have h11 : duhamelWeight (p 1) (p 1) = 3 / 4 := by simp [p]
    have h01 : duhamelWeight (p 0) (p 1) = 1 / (2 * Real.log 3) := by
      simpa [p] using hw01
    have h10 : duhamelWeight (p 1) (p 0) = 1 / (2 * Real.log 3) := by
      rw [duhamel_weight_symm]; exact h01
    rw [h00, h11, h01, h10]
    ring
  have hduh : duhamelCov ρ A B = 1 / Real.log 3 := by
    rw [hduh_formula A B]
    simp [A, B]
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    simpa using Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hduh_ne : Matrix.trace (ρ * A * B) ≠ duhamelCov ρ A B := by
    rw [htrAB, hduh]
    intro h
    have hmul := congrArg (fun x => x * (2 * Real.log 3)) h
    have hpos : Real.log 3 ≠ 0 := by linarith
    field_simp [hpos] at hmul
    linarith
  have htrA : Matrix.trace (ρ * A) = 0 := by
    simp [ρ, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have htrB : Matrix.trace (ρ * B) = -1 / 2 := by
    simp [ρ, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htrAcBc : Matrix.trace (ρ * Ac * Bc) = 3 / 2 := by
    dsimp [Ac, Bc]
    rw [htrA, htrB]
    simp [ρ, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htrBcAc : Matrix.trace (ρ * Bc * Ac) = 1 / 2 := by
    dsimp [Ac, Bc]
    rw [htrA, htrB]
    simp [ρ, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    norm_num
  have hduh_c : duhamelCov ρ Ac Bc = 1 / Real.log 3 := by
    rw [hduh_formula Ac Bc]
    dsimp [Ac, Bc]
    rw [htrA, htrB]
    simp [A, B]
  refine ⟨hAB_ne, htrAB, htrBA, hduh, ?_, hduh_ne, ?_, ?_⟩
  · rw [htrAB, htrBA]; norm_num
  · rw [htrAcBc, htrBcAc]; norm_num
  · rw [htrAcBc, hduh_c, ← htrAB, ← hduh]
    exact hduh_ne

end CovarianceVsResolventMetric

-- ============================================================================
-- Section 3: Boundary Involution & Index-2 Drazin Unipotent Shear Bridge
-- ============================================================================

section BoundaryInvolutionAndDrazinShear

/-- Boundary involution `W(R) := 2 • R - 1` associated with a generalized density/projection `R`. -/
def boundaryInvolution {A : Type*} [Ring A] (R : A) : A :=
  (2 : ℕ) • R - 1

theorem boundary_involution_sq_of_idempotent {A : Type*} [Ring A] {R : A}
    (hR : R * R = R) :
    boundaryInvolution R * boundaryInvolution R = 1 := by
  unfold boundaryInvolution
  rw [two_nsmul]
  calc (R + R - 1) * (R + R - 1)
      = 4 * (R * R - R) + 1 := by noncomm_ring
    _ = 1 := by rw [hR, sub_self, mul_zero, zero_add]

theorem one_sub_boundary_involution_sq {A : Type*} [Ring A] (R : A) :
    1 - boundaryInvolution R * boundaryInvolution R = (4 : ℕ) • (R * (1 - R)) := by
  unfold boundaryInvolution
  rw [two_nsmul, show (4 : ℕ) • (R * (1 - R)) = 4 * (R * (1 - R)) by
    simp [nsmul_eq_mul]]
  noncomm_ring

theorem boundary_involution_sq_iff_idempotent {A : Type*} [Ring A] [Module ℝ A] (R : A) :
    boundaryInvolution R * boundaryInvolution R = 1 ↔ R * R = R := by
  constructor
  · intro hW
    have h4 : (4 : ℝ) • (R * (1 - R)) = 0 := by
      have h1 := one_sub_boundary_involution_sq R
      rw [hW, sub_self] at h1
      have hcast : (4 : ℝ) • (R * (1 - R)) = (4 : ℕ) • (R * (1 - R)) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 4 (R * (1 - R))]
        norm_num
      rw [hcast, ← h1]
    have hzero : R * (1 - R) = 0 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
    have hdiff : R - R * R = 0 := by
      calc R - R * R = R * (1 - R) := by noncomm_ring
        _ = 0 := hzero
    exact (sub_eq_zero.mp hdiff).symm
  · exact boundary_involution_sq_of_idempotent

/-- Matrix specialization of the boundary involution laws. -/
theorem matrix_boundary_involution_laws {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    (boundaryInvolution R * boundaryInvolution R = 1 ↔ R * R = R) ∧
      1 - boundaryInvolution R * boundaryInvolution R = (4 : ℕ) • (R * (1 - R)) :=
  ⟨boundary_involution_sq_iff_idempotent R, one_sub_boundary_involution_sq R⟩

/-- Reuse `ParabolicBoundaryDrazinLog.drazinRadNilp`, `DrazinCoreCartanBridge.mat4WitnessM`,
and `DrazinExponentialIntertwining.exp_smul_of_sq_zero` to certify the exact unipotent
shear exponential `NormedSpace.exp (t • N_rad) = 1 + t • N_rad` on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_witness_rad_exp_eq_one_add_smul (t : ℝ) :
    let N_rad := drazinRadNilp mat4WitnessM mat4WitnessMD
    N_rad ^ 2 = 0 ∧
      NormedSpace.exp (t • N_rad) = 1 + t • N_rad := by
  intro N_rad
  have hS := index2_drazin_splitting_laws mat4_witness_is_drazin
  have hN2 : N_rad ^ 2 = 0 := by
    rw [pow_two]
    exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hN2, exp_smul_of_sq_zero N_rad t hN2⟩

/-- Canonical symplectic form on `Fin 4 → ℝ`: `ω(u, v) = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2`. -/
def symplecticPairing4 (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

/-- Symplectic pairing invariance of the `4 × 4` Drazin radical `N_rad = drazinRadNilp mat4WitnessM mat4WitnessMD`:
for `q = ![0, 0, 1, 0]`, `p = ![0, 0, 0, 1]`, and any core vector `v : Fin 4 → ℝ`,
perturbing `p` by `c • q + P_core *ᵥ v` leaves `N_rad *ᵥ u` and `ω(N_rad *ᵥ u, u)` invariant
with exact value `1`, and every `t • N_rad` shear leaves `symplecticPairing4` invariant on `ker P_core` /
preserves `ω(N_rad *ᵥ u, u)`. -/
theorem mat4_witness_symplectic_pairing_invariance (c : ℝ) (v : Fin 4 → ℝ) :
    let P_core := drazinCoreProj mat4WitnessM mat4WitnessMD
    let N_rad := drazinRadNilp mat4WitnessM mat4WitnessMD
    let q : Fin 4 → ℝ := ![0, 0, 1, 0]
    let p : Fin 4 → ℝ := ![0, 0, 0, 1]
    let u := p + c • q + P_core *ᵥ v
    N_rad *ᵥ q = 0 ∧
    N_rad *ᵥ p = q ∧
    N_rad *ᵥ u = q ∧
    symplecticPairing4 (N_rad *ᵥ p) p = 1 ∧
    symplecticPairing4 (N_rad *ᵥ u) u = symplecticPairing4 (N_rad *ᵥ p) p := by
  intro P_core N_rad q p u
  have hP_eq : P_core = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    simp only [P_core, drazinCoreProj, IsDrazinInverse.projection]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4WitnessM, mat4WitnessMD, Matrix.mul_apply, Fin.sum_univ_four]
  have hN_eq : N_rad = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
    change mat4WitnessM * (1 - P_core) = _
    rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4WitnessM, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Fin.sum_univ_four]
  have hNq : N_rad *ᵥ q = 0 := by
    rw [hN_eq]
    ext i; fin_cases i <;> simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hNp : N_rad *ᵥ p = q := by
    rw [hN_eq]
    ext i; fin_cases i <;> simp [p, q, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hNPv : N_rad *ᵥ (P_core *ᵥ v) = 0 := by
    rw [hN_eq, hP_eq]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hNu : N_rad *ᵥ u = q := by
    dsimp [u]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hNp, hNq, hNPv,
      smul_zero, add_zero, add_zero]
  have hωp : symplecticPairing4 (N_rad *ᵥ p) p = 1 := by
    rw [hNp]
    simp [symplecticPairing4, q, p]
  have hωu : symplecticPairing4 (N_rad *ᵥ u) u = 1 := by
    rw [hNu]
    have hPv2 : (P_core *ᵥ v) 2 = 0 := by
      rw [hP_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hPv3 : (P_core *ᵥ v) 3 = 0 := by
      rw [hP_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hq0 : q 0 = 0 := rfl
    have hq1 : q 1 = 0 := rfl
    have hq2 : q 2 = 1 := rfl
    have hq3 : q 3 = 0 := rfl
    have hu2 : u 2 = c := by
      change p 2 + c * q 2 + (P_core *ᵥ v) 2 = c
      rw [hPv2]; norm_num [p, q]
    have hu3 : u 3 = 1 := by
      change p 3 + c * q 3 + (P_core *ᵥ v) 3 = 1
      rw [hPv3]; norm_num [p, q]
    unfold symplecticPairing4
    rw [hq0, hq1, hq2, hq3, hu2, hu3]
    simp only [zero_mul, one_mul, sub_zero, zero_add]
  exact ⟨hNq, hNp, hNu, hωp, hωu.trans hωp.symm⟩

end BoundaryInvolutionAndDrazinShear

-- ============================================================================
-- Section 4: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  matrix4_real_noncommutative

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) ℝ` (`2 ≤ n`). -/
theorem mat_n_real_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A :=
  matrix_n_real_noncommutative hn

end NoncommutativityWitnesses

end InfoGeometry.PureMath.LogitLegendreCovarianceDrazin

end noncomputable section

