/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NormNum

/-!
# Independent full-matrix consumers of the logarithmic Riccati theorem

The curve `Y(t) = I + t E₀₁ + t² E₁₀` has an invertible value at zero.
Its optical logarithmic derivative and forcing at zero do not commute.
The derivative assertion therefore exercises the full matrix algebra,
without a diagonal or scalar-coefficient restriction.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.OperatorRiccatiMatrixConsumer

open OperatorRiccatiLogarithmicDerivative
open scoped Matrix.Norms.Operator

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private def upper : Mat := Matrix.single 0 1 1
private def lower : Mat := Matrix.single 1 0 1
private def frame (t : ℝ) : Mat := 1 + t • upper + (t * t) • lower

private theorem frame_zero : frame 0 = 1 := by
  simp [frame]

private theorem frame_hasDerivAt (t : ℝ) :
    HasDerivAt frame (upper + (t + t) • lower) t := by
  have hlinear := (hasDerivAt_id t).smul_const upper
  have hquadratic := ((hasDerivAt_id t).mul (hasDerivAt_id t)).smul_const lower
  have h := ((hasDerivAt_const t (1 : Mat)).add hlinear).add hquadratic
  change HasDerivAt frame
    (0 + (1 : ℝ) • upper + ((1 : ℝ) * t + t * 1) • lower) t at h
  simpa only [one_smul, zero_add, one_mul, mul_one] using h

private theorem frame_deriv :
    deriv frame = fun t : ℝ => upper + (t + t) • lower := by
  funext t
  exact (frame_hasDerivAt t).deriv

private theorem frame_hasSecondDerivAt :
    HasDerivAt (deriv frame) ((2 : ℝ) • lower) 0 := by
  rw [frame_deriv]
  have h := (hasDerivAt_const (0 : ℝ) upper).add
    (((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const lower)
  change HasDerivAt (fun t : ℝ => upper + (t + t) • lower)
    (0 + ((1 : ℝ) + 1) • lower) 0 at h
  simpa only [zero_add, one_add_one_eq_two] using h

/-- The proved change of variables applies to the actual matrix curve. -/
theorem matrix_riccati_at_zero :
    HasDerivAt (negativeRightLogarithmicDerivative frame)
      (negativeRightLogarithmicDerivative frame 0 ^ 2 + -((2 : ℝ) • lower)) 0 := by
  apply hasDerivAt_riccati_of_secondOrder (frame_hasDerivAt 0).differentiableAt
  · rw [frame_zero, mul_one, neg_neg]
    exact frame_hasSecondDerivAt
  · rw [frame_zero]
    exact isUnit_one

/-- The optical value and forcing of this consumer do not commute. -/
theorem optical_value_forcing_noncommute :
    negativeRightLogarithmicDerivative frame 0 * -((2 : ℝ) • lower) ≠
      -((2 : ℝ) • lower) * negativeRightLogarithmicDerivative frame 0 := by
  have hd : deriv frame 0 = upper := by
    have h := (frame_hasDerivAt 0).deriv
    rw [add_zero, zero_smul, add_zero] at h
    exact h
  have hP : negativeRightLogarithmicDerivative frame 0 = -upper := by
    unfold negativeRightLogarithmicDerivative
    rw [frame_zero, Ring.inverse_one, mul_one]
    exact congrArg (fun M : Mat => -M) hd
  intro h
  rw [hP] at h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [upper, lower, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.OperatorAlgebra.OperatorRiccatiMatrixConsumer
