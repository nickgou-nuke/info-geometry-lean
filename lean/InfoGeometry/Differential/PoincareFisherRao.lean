/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao

namespace InfoGeometry.Differential.PoincareFisherRao

open Real Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

/-!
# Fisher-Rao Information Metric on the Poincaré Upper Half-Plane

We formalize the curvature −1 Poincaré metric ds² = (dx² + dy²) / y².
The univariate normal family in mean and standard deviation coordinates
has twice this metric in coordinates x = μ / √2 and y = σ.
The determinant-one covariance chart for centered bivariate normal
distributions realizes the displayed normalization.

Formalized Core Properties:
1. Fisher metric tensor components: g₁₁ = 1/y², g₂₂ = 1/y², g₁₂ = g₂₁ = 0.
2. Metric positive-definiteness: vᵀ g v > 0 for all nonzero tangent vectors v.
3. Determinant and Log-Determinant potential: det(g) = 1/y⁴, Φ(y) = ln det(g) = -4 ln y.
4. Scale invariance under horizontal translations and hyperbolic dilations.
-/

/-- The Poincaré upper half-plane / Gaussian parameter domain ℍ² = {(x, y) ∈ ℝ² | y > 0}. -/
structure UpperHalfPlanePoint where
  x : ℝ
  y : ℝ
  y_pos : 0 < y

/-- The standard base point of the upper half-plane, corresponding to the
identity covariance in the determinant-one chart. -/
instance : Inhabited UpperHalfPlanePoint := ⟨⟨0, 1, zero_lt_one⟩⟩

/-- The 2×2 Fisher-Rao metric matrix tensor at a point (x, y) ∈ ℍ²:
    g(x, y) = [[1/y², 0], [0, 1/y²]]. -/
def fisherMetricMatrix (p : UpperHalfPlanePoint) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / p.y ^ 2, 0],
    ![0, 1 / p.y ^ 2]]

/-- Quadratic form: ds² = g(v, v) = (v_x² + v_y²) / y². -/
def fisherLineElement (p : UpperHalfPlanePoint) (vx vy : ℝ) : ℝ :=
  (vx ^ 2 + vy ^ 2) / p.y ^ 2

/-!
### 1. Matrix Representation and Strict Positive Definiteness
-/

/-- 🏆 THEOREM 1: The Fisher metric tensor evaluates to the diagonal components. -/
theorem fisher_metric_components (p : UpperHalfPlanePoint) :
    fisherMetricMatrix p 0 0 = 1 / p.y ^ 2 ∧
    fisherMetricMatrix p 1 1 = 1 / p.y ^ 2 ∧
    fisherMetricMatrix p 0 1 = 0 ∧
    fisherMetricMatrix p 1 0 = 0 := by
  unfold fisherMetricMatrix
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- 🏆 THEOREM 2: The quadratic form vᵀ · g · v equals the line element (vx² + vy²) / y². -/
theorem fisher_quadratic_form_eval (p : UpperHalfPlanePoint) (v : Fin 2 → ℝ) :
    dotProduct (mulVec (fisherMetricMatrix p) v) v = fisherLineElement p (v 0) (v 1) := by
  dsimp [dotProduct, mulVec, fisherMetricMatrix, fisherLineElement]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- 🏆 THEOREM 3: Strict positive-definiteness of the Fisher-Rao metric tensor for non-zero vectors. -/
theorem fisher_metric_pos_def (p : UpperHalfPlanePoint) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < dotProduct (mulVec (fisherMetricMatrix p) v) v := by
  rw [fisher_quadratic_form_eval]
  unfold fisherLineElement
  have h_y_sq_pos : 0 < p.y ^ 2 := sq_pos_of_ne_zero (ne_of_gt p.y_pos)
  have h_vec_sq_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    have h_not_both_zero : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h_all_zero
      push Not at h_all_zero
      apply hv
      ext i
      fin_cases i
      · exact h_all_zero.1
      · exact h_all_zero.2
    cases h_not_both_zero with
    | inl h0 =>
      have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
      linarith
    | inr h1 =>
      have : 0 ≤ (v 0) ^ 2 := sq_nonneg (v 0)
      have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
      linarith
  exact div_pos h_vec_sq_pos h_y_sq_pos

/-!
### 2. Volume Form, Determinant, and Log-Determinant Potential
-/

/-- Determinant of the Fisher-Rao metric: det(g) = 1 / y⁴. -/
theorem fisher_metric_det (p : UpperHalfPlanePoint) :
    (fisherMetricMatrix p).det = 1 / p.y ^ 4 := by
  rw [Matrix.det_fin_two]
  obtain ⟨h00, h11, h01, h10⟩ := fisher_metric_components p
  rw [h00, h11, h01, h10]
  have : (p.y ^ 2) * (p.y ^ 2) = p.y ^ 4 := by ring
  rw [mul_zero, sub_zero, one_div_mul_one_div, this]

/-- Log-determinant metric potential: Φ(y) = ln det g(y) = -4 ln y. -/
theorem fisher_metric_log_det (p : UpperHalfPlanePoint) :
    Real.log (fisherMetricMatrix p).det = -4 * Real.log p.y := by
  rw [fisher_metric_det]
  have hp_pos : 0 < p.y := p.y_pos
  have hp4_pos : 0 < p.y ^ 4 := by positivity
  rw [one_div, Real.log_inv]
  have h_pow : Real.log (p.y ^ 4) = 4 * Real.log p.y := by
    rw [Real.log_pow p.y 4]
    push_cast
    ring
  rw [h_pow]
  ring

/-!
### 3. Hyperbolic Isometries: Horizontal Translation & Scaling
-/

/-- Horizontal translation isometry: (x, y) ↦ (x + c, y) leaves the metric invariant. -/
theorem fisher_metric_horizontal_translation_invariant
    (p : UpperHalfPlanePoint) (c : ℝ) :
    fisherMetricMatrix ⟨p.x + c, p.y, p.y_pos⟩ = fisherMetricMatrix p := by
  unfold fisherMetricMatrix
  rfl

/-- Hyperbolic dilation preserves the line element when its differential
scales the two tangent coordinates by the same factor. -/
theorem fisher_line_element_scaling
    (p : UpperHalfPlanePoint) (vx vy : ℝ) (lam_scale : ℝ) (h_lam : 0 < lam_scale) :
    fisherLineElement ⟨lam_scale * p.x, lam_scale * p.y, mul_pos h_lam p.y_pos⟩ (lam_scale * vx) (lam_scale * vy) =
    fisherLineElement p vx vy := by
  unfold fisherLineElement
  have h_num : (lam_scale * vx) ^ 2 + (lam_scale * vy) ^ 2 = lam_scale ^ 2 * (vx ^ 2 + vy ^ 2) := by ring
  have h_den : (lam_scale * p.y) ^ 2 = lam_scale ^ 2 * p.y ^ 2 := by ring
  rw [h_num, h_den]
  have h_scale_sq_pos : lam_scale ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt h_lam))
  rw [mul_div_mul_left _ _ h_scale_sq_pos]

/-! ### 4. The determinant-one covariance chart -/

open InfoGeometry.Architecture.MatrixSymmetricCone

/-- The upper half-plane chart for real symmetric determinant-one covariances.
Putting x = z₂ and y = exp(−z₁) gives Chandrasekaran's null cut matrix (4.21a). -/
def covarianceMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / y, x / y; x / y, y + x ^ 2 / y]

theorem covarianceMatrix_det (x y : ℝ) (hy : y ≠ 0) :
    (covarianceMatrix x y).det = 1 := by
  simp [Matrix.det_fin_two, covarianceMatrix]
  field_simp [hy]
  ring

theorem covarianceMatrix_posDef (p : UpperHalfPlanePoint) :
    (covarianceMatrix p.x p.y).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [covarianceMatrix, Matrix.conjTranspose_apply]
  · intro v hv
    rw [star_trivial v]
    have hquadratic :
        v ⬝ᵥ (covarianceMatrix p.x p.y *ᵥ v) =
          (v 0 + p.x * v 1) ^ 2 / p.y + p.y * (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, covarianceMatrix]
      ring
    rw [hquadratic]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext i
        fin_cases i
        · exact h0
        · exact h1
      simpa [h1] using div_pos (sq_pos_of_ne_zero h0) p.y_pos
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) p.y_pos.le)
        (mul_pos p.y_pos (sq_pos_of_ne_zero h1))

private theorem covarianceMatrix_inv (x y : ℝ) (hy : y ≠ 0) :
    (covarianceMatrix x y)⁻¹ = !![y + x ^ 2 / y, -(x / y); -(x / y), 1 / y] := by
  rw [Matrix.inv_def, covarianceMatrix_det x y hy]
  simp [Matrix.adjugate_fin_two_of, covarianceMatrix]

/-- Matrix of the directional derivative in the two upper half-plane coordinates. -/
def covarianceVelocity (x y a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b / y ^ 2, a / y - x * b / y ^ 2;
     a / y - x * b / y ^ 2, b + 2 * x * a / y - x ^ 2 * b / y ^ 2]

/-- The chart velocity is the actual derivative along differentiable real curves. -/
theorem hasDerivAt_covarianceMatrix {x y : ℝ → ℝ} {t a b : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hyt : y t ≠ 0) :
    HasDerivAt (fun s => covarianceMatrix (x s) (y s))
      (covarianceVelocity (x t) (y t) a b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h00 : HasDerivAt (fun s => 1 / y s) (-b / y t ^ 2) t := by
    simp only [one_div]
    exact hy.fun_inv hyt
  have h01 : HasDerivAt (fun s => x s / y s) (a / y t - x t * b / y t ^ 2) t := by
    have hcoeff : (a * y t - x t * b) / y t ^ 2 = a / y t - x t * b / y t ^ 2 := by
      field_simp
    rw [← hcoeff]
    exact hx.div hy hyt
  have h11 : HasDerivAt (fun s => y s + x s ^ 2 / y s)
      (b + 2 * x t * a / y t - x t ^ 2 * b / y t ^ 2) t := by
    have hcoeff : b + (2 * x t * a * y t - x t ^ 2 * b) / y t ^ 2 =
        b + 2 * x t * a / y t - x t ^ 2 * b / y t ^ 2 := by
      field_simp
      ring
    rw [← hcoeff]
    simpa using HasDerivAt.fun_add hy (HasDerivAt.fun_div (hx.pow 2) hy hyt)
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h01
  · exact h11

/-- Pullback of the ambient trace Fisher form through the determinant-one
chart, evaluated on two independent tangent directions. -/
theorem covarianceMatrix_fisherRao (p : UpperHalfPlanePoint) (a b c d : ℝ) :
    fisherRaoMetric (covarianceMatrix p.x p.y)⁻¹
      (covarianceVelocity p.x p.y a b) (covarianceVelocity p.x p.y c d) =
      (a * c + b * d) / p.y ^ 2 := by
  have hy := p.y_pos.ne'
  rw [covarianceMatrix_inv p.x p.y hy]
  simp [fisherRaoMetric, Matrix.trace, Fin.sum_univ_two,
    covarianceVelocity]
  field_simp
  ring

/-! ### 5. Focusing along a classical conformal profile -/

open MeasureTheory

/-- The focusing exponent in (3.26c), expressed in upper half-plane
coordinates. The positive area coordinate supplies the weight s. -/
def focusingExponent (x y : ℝ → ℝ) (ε v : ℝ) : ℝ :=
  (1 / 4) * ∫ s in ε..v, s * ((deriv x s ^ 2 + deriv y s ^ 2) / y s ^ 2)

/-- The factor of one eighth in the matrix shear expression becomes one
quarter against the Fisher line element, using the derivative of the chart. -/
theorem focusingExponent_eq_covariance_trace (x y : ℝ → ℝ) {ε v : ℝ}
    (hxd : ∀ s ∈ Set.uIcc ε v, DifferentiableAt ℝ x s)
    (hyd : ∀ s ∈ Set.uIcc ε v, DifferentiableAt ℝ y s)
    (hpos : ∀ s ∈ Set.uIcc ε v, 0 < y s) :
    let Q := fun s => covarianceMatrix (x s) (y s)
    focusingExponent x y ε v =
      (1 / 8) * ∫ s in ε..v, s * Matrix.trace
        ((Q s)⁻¹ * deriv Q s * (Q s)⁻¹ * deriv Q s) := by
  dsimp only
  unfold focusingExponent
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  have hQ := hasDerivAt_covarianceMatrix (hxd s hs).hasDerivAt (hyd s hs).hasDerivAt
    (hpos s hs).ne'
  have hd : deriv (fun w => covarianceMatrix (x w) (y w)) s =
      covarianceVelocity (x s) (y s) (deriv x s) (deriv y s) := hQ.deriv
  rw [hd]
  have h := covarianceMatrix_fisherRao ⟨x s, y s, hpos s hs⟩
    (deriv x s) (deriv y s) (deriv x s) (deriv y s)
  dsimp [fisherRaoMetric] at h
  rw [pow_two (deriv x s), pow_two (deriv y s), ← h]
  ring

theorem focusingExponent_nonneg (x y : ℝ → ℝ) {ε v : ℝ} (hε : 0 ≤ ε) (hv : ε ≤ v) :
    0 ≤ focusingExponent x y ε v := by
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg hv
  intro s hs
  exact mul_nonneg (hε.trans hs.1)
    (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

private theorem continuousOn_weightedSpeed (x y : ℝ → ℝ) {S : Set ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hpos : ∀ s ∈ S, 0 < y s) :
    ContinuousOn (fun s => s * ((deriv x s ^ 2 + deriv y s ^ 2) / y s ^ 2)) S :=
  continuous_id.continuousOn.mul <|
    ((hx.continuous_deriv_one.pow 2).add (hy.continuous_deriv_one.pow 2)).continuousOn.div
      (hy.continuous.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hpos s hs).ne')

/-- On an expanding segment, accumulated focusing is monotone in the normalized
area coordinate. All subinterval integrals are justified by continuity. -/
theorem focusingExponent_monoOn (x y : ℝ → ℝ) {ε b : ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hε : 0 ≤ ε)
    (hpos : ∀ s ∈ Set.Icc ε b, 0 < y s) :
    MonotoneOn (focusingExponent x y ε) (Set.Icc ε b) := by
  intro u hu v hv huv
  let e : ℝ → ℝ := fun s => s * ((deriv x s ^ 2 + deriv y s ^ 2) / y s ^ 2)
  have he : ContinuousOn e (Set.Icc ε b) := continuousOn_weightedSpeed x y hx hy hpos
  have huInt : IntervalIntegrable e volume ε u :=
    (he.mono (Set.Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have hvInt : IntervalIntegrable e volume ε v :=
    (he.mono (Set.Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_nonneg.mp
  rw [intervalIntegral.integral_interval_sub_left hvInt huInt]
  apply intervalIntegral.integral_nonneg huv
  intro s hs
  exact mul_nonneg (hε.trans (hu.1.trans hs.1))
    (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- Equation (3.27) on one classical generator, with fixed corner scale ρ. -/
def normalizedAffineClock (x y : ℝ → ℝ) (ε ρ : ℝ) : ℝ :=
  ρ * ∫ v in ε..1, Real.exp (focusingExponent x y ε v)

/-- The normalized affine clock is bounded below by the shear-free value.
The profile needs positive height only on the interval of integration. -/
theorem normalizedAffineClock_ge_shearFree (x y : ℝ → ℝ) {ε ρ : ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpos : ∀ s ∈ Set.Icc ε 1, 0 < y s) (hρ : 0 ≤ ρ) :
    ρ * (1 - ε) ≤ normalizedAffineClock x y ε ρ := by
  let e : ℝ → ℝ := fun s => s * ((deriv x s ^ 2 + deriv y s ^ 2) / y s ^ 2)
  have he : ContinuousOn e (Set.Icc ε 1) := continuousOn_weightedSpeed x y hx hy hpos
  have hint : IntervalIntegrable e volume ε 1 := he.intervalIntegrable_of_Icc hε1
  have hcont : ContinuousOn (focusingExponent x y ε) (Set.uIcc ε 1) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval' hint
      Set.left_mem_uIcc)
  have hexp : IntervalIntegrable (fun v => Real.exp (focusingExponent x y ε v)) volume ε 1 :=
    (Real.continuous_exp.comp_continuousOn hcont).intervalIntegrable
  have hcmp := intervalIntegral.integral_mono_on hε1
    (intervalIntegrable_const (c := (1 : ℝ))) hexp
    (fun v hv => Real.one_le_exp (focusingExponent_nonneg x y hε hv.1))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcmp
  exact mul_le_mul_of_nonneg_left hcmp hρ

/-- A profile with zero shape velocity on the segment attains the shear-free
clock value, even if the profile varies outside the segment. -/
theorem normalizedAffineClock_eq_shearFree_of_deriv_eq_zero (x y : ℝ → ℝ) {ε ρ : ℝ}
    (hε1 : ε ≤ 1) (hx : ∀ s ∈ Set.Icc ε 1, deriv x s = 0)
    (hy : ∀ s ∈ Set.Icc ε 1, deriv y s = 0) :
    normalizedAffineClock x y ε ρ = ρ * (1 - ε) := by
  unfold normalizedAffineClock
  congr 1
  calc
    (∫ v in ε..1, Real.exp (focusingExponent x y ε v)) = ∫ _ in ε..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hε1] at hv
      have hz : (∫ s in ε..v, s * ((deriv x s ^ 2 + deriv y s ^ 2) / y s ^ 2)) =
          ∫ _ in ε..v, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hv.1] at hs
        have hs' : s ∈ Set.Icc ε 1 := ⟨hs.1, hs.2.trans hv.2⟩
        simp [hx s hs', hy s hs']
      simp [focusingExponent, hz]
    _ = 1 - ε := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

end

end InfoGeometry.Differential.PoincareFisherRao
