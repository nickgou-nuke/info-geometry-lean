/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Probability.GaussianTraceLogdet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

/-!
# Gaussian KL and the log-determinant Dikin quadratic form

The KL divergence of centered Gaussian measures is computed on Mathlib's
actual probability measures. The theorem below compares that value at two
one-dimensional covariances with the quadratic form given by the Hessian of
the log-determinant barrier.
-/

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace InfoGeometry.Probability

/-- The unit log-determinant Dikin boundary reaches a singular covariance:
at the one-dimensional identity, displacement `-1` has Hessian norm one
and sends the covariance to zero. -/
theorem unit_dikin_boundary_reaches_singular_matrix :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := -1
    Matrix.trace (A⁻¹ * H * A⁻¹ * H) = 1 ∧ ¬ (A + H).PosDef := by
  dsimp
  constructor
  · norm_num
  · intro h
    have hdet := h.det_pos
    norm_num at hdet

/-- For the radius `1/5`, covariance `121/100` lies outside the log-det Dikin
ball about covariance `1`, while its actual centered Gaussian KL divergence
lies inside the ball of threshold `(1/5)^2 / 4`. -/
theorem gaussian_kl_ball_not_dikin_ball_at_radius_one_fifth :
    let kl := (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.diagonal fun _ : Fin 1 => (121 / 100 : ℝ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.diagonal fun _ : Fin 1 => (1 : ℝ)))).toReal
    let displacement := ((121 / 100 : ℝ) - 1) / 1
    kl < (1 / 5 : ℝ) ^ 2 / 4 ∧ (1 / 5 : ℝ) < displacement := by
  dsimp only
  have hA : (Matrix.diagonal (fun _ : Fin 1 => (121 / 100 : ℝ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hI : (Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  rw [toReal_klDiv_multivariateGaussian_zero
    (Matrix.diagonal (fun _ : Fin 1 => (121 / 100 : ℝ)))
    (Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ))) hA hI]
  have hdetA : (Matrix.diagonal (fun _ : Fin 1 => (121 / 100 : ℝ))).det = 121 / 100 := by
    simp
  have hdetI : (Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ))).det = 1 := by
    simp
  have htrace :
      ((Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)))⁻¹ *
        Matrix.diagonal (fun _ : Fin 1 => (121 / 100 : ℝ))).trace = 121 / 100 := by
    simp [Matrix.trace_diagonal]
  rw [hdetA, hdetI]
  rw [htrace]
  constructor
  · have hbound := Real.lt_log_one_add_of_pos (x := (21 / 100 : ℝ)) (by norm_num)
    have hlower : (42 / 221 : ℝ) ≤
        2 * (21 / 100) / ((21 / 100 : ℝ) + 2) := by norm_num
    have hlog_gt : (42 / 221 : ℝ) < Real.log (121 / 100 : ℝ) := by
      have hbound' : 2 * (21 / 100 : ℝ) / ((21 / 100 : ℝ) + 2) <
          Real.log (1 + (21 / 100 : ℝ)) := by simpa using hbound
      rw [show (1 : ℝ) + (21 / 100 : ℝ) = 121 / 100 by norm_num] at hbound'
      exact lt_of_le_of_lt hlower hbound'
    rw [Real.log_one]
    have h1 : 0 - Real.log (121 / 100 : ℝ) + 121 / 100 - (1 : ℕ) <
        -(42 / 221 : ℝ) + 121 / 100 - 1 := by
      simp only [Nat.cast_one, zero_sub]
      exact sub_lt_sub_right (add_lt_add_of_lt_of_le (neg_lt_neg hlog_gt) le_rfl) 1
    have h2 : (2⁻¹ : ℝ) * (0 - Real.log (121 / 100 : ℝ) + 121 / 100 - (1 : ℕ)) <
        (2⁻¹ : ℝ) * (-(42 / 221 : ℝ) + 121 / 100 - 1) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    exact h2.trans (by norm_num)
  · norm_num

/-- At covariance `81/100` relative to covariance `1`, the scalar
log-determinant Dikin displacement is below `1/5`, while the logarithmic
Fisher--Rao coordinate is above `1/5`. -/
theorem scalar_dikin_and_fisher_rao_coordinates_separate :
    |(81 / 100 : ℝ) - 1| < 1 / 5 ∧
      1 / 5 < |Real.log (81 / 100 : ℝ)| := by
  constructor
  · norm_num
  · have hlog : (1 / 5 : ℝ) < Real.log (100 / 81 : ℝ) := by
      have hbound := Real.lt_log_one_add_of_pos (x := (19 / 81 : ℝ)) (by norm_num)
      have hlower : (1 / 5 : ℝ) <
          2 * (19 / 81) / ((19 / 81 : ℝ) + 2) := by norm_num
      have hbound' : 2 * (19 / 81 : ℝ) / ((19 / 81 : ℝ) + 2) <
          Real.log (1 + (19 / 81 : ℝ)) := by simpa using hbound
      rw [show (1 : ℝ) + (19 / 81 : ℝ) = 100 / 81 by norm_num] at hbound'
      exact hlower.trans hbound'
    rw [show (81 / 100 : ℝ) = (100 / 81 : ℝ)⁻¹ by norm_num,
      Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    exact hlog

end InfoGeometry.Probability
