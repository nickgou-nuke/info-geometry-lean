/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import InfoGeometry.Analysis.PositiveMatrixDikin
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

/-!
# Congruence and simultaneous scaling of the native Dikin quadratic form

## Theorem contract

The first two lemmas are matrix algebra over an arbitrary commutative star ring.
They need only `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, which imports
the trace API. An invertible matrix `C` acts by `P ↦ C * P * Cᴴ` and by the same
congruence on tangent directions. No matrices are assumed to commute, and the
algebraic trace identity does not require the base point to be invertible.

The complex-matrix results reuse `PositiveMatrixDikin.traceQuadratic` and
`normalizedVariation`. Strict positivity is used to identify the normalized
trace square with the existing Dikin quadratic. Simultaneous real scaling is
proved for a nonzero scalar and an invertible base point; positive scaling on
the positive cone is a corollary. These are finite-matrix coordinate identities.

-/

noncomputable section

open Matrix

namespace Matrix

variable {α n : Type*} [Fintype n] [DecidableEq n] [CommRing α] [StarRing α]

/-- Under invertible congruence, an inverse variation transforms by similarity. -/
theorem inv_mul_conjTranspose_congr
    (P H C : Matrix n n α) (hC : IsUnit C) :
    (C * P * Cᴴ)⁻¹ * (C * H * Cᴴ) =
      (Cᴴ)⁻¹ * (P⁻¹ * H) * Cᴴ := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  calc
    (C * P * Cᴴ)⁻¹ * (C * H * Cᴴ) =
        (Cᴴ)⁻¹ * P⁻¹ * (C⁻¹ * C) * H * Cᴴ := by
      simp only [Matrix.mul_inv_rev, mul_assoc]
    _ = (Cᴴ)⁻¹ * (P⁻¹ * H) * Cᴴ := by
      rw [Matrix.nonsing_inv_mul C hCdet]
      simp only [mul_one, mul_assoc]

/-- The ordered mixed inverse trace form is invariant under invertible congruence. -/
theorem trace_inv_mul_inv_mul_conjTranspose_congr
    (P K H C : Matrix n n α) (hC : IsUnit C) :
    Matrix.trace
        ((C * P * Cᴴ)⁻¹ * (C * K * Cᴴ) *
          (C * P * Cᴴ)⁻¹ * (C * H * Cᴴ)) =
      Matrix.trace (P⁻¹ * K * P⁻¹ * H) := by
  have hCstar : IsUnit Cᴴ := (Matrix.isUnit_conjTranspose C).mpr hC
  have hCstar_det : IsUnit (Cᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det Cᴴ).mp hCstar
  have hcancel : Cᴴ * (Cᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Cᴴ hCstar_det
  calc
    Matrix.trace
        ((C * P * Cᴴ)⁻¹ * (C * K * Cᴴ) *
          (C * P * Cᴴ)⁻¹ * (C * H * Cᴴ)) =
        Matrix.trace
          (((C * P * Cᴴ)⁻¹ * (C * K * Cᴴ)) *
            ((C * P * Cᴴ)⁻¹ * (C * H * Cᴴ))) := by
      simp only [mul_assoc]
    _ = Matrix.trace
        (((Cᴴ)⁻¹ * (P⁻¹ * K) * Cᴴ) *
          ((Cᴴ)⁻¹ * (P⁻¹ * H) * Cᴴ)) := by
      rw [inv_mul_conjTranspose_congr P K C hC,
        inv_mul_conjTranspose_congr P H C hC]
    _ = Matrix.trace
        ((Cᴴ)⁻¹ * (P⁻¹ * K) * (Cᴴ * (Cᴴ)⁻¹) * (P⁻¹ * H) * Cᴴ) := by
      simp only [mul_assoc]
    _ = Matrix.trace ((Cᴴ)⁻¹ * (P⁻¹ * K * P⁻¹ * H) * Cᴴ) := by
      rw [hcancel]
      simp only [mul_one, mul_assoc]
    _ = Matrix.trace (Cᴴ * (Cᴴ)⁻¹ * (P⁻¹ * K * P⁻¹ * H)) :=
      Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (P⁻¹ * K * P⁻¹ * H) := by
      rw [hcancel, one_mul]

end Matrix

namespace InfoGeometry.Analysis.PositiveMatrixDikin

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- The actual first Fréchet differential of the negative log-determinant
pulls back under invertible congruence. This is the order-one invariance of
the potential; the transformed point and direction are both `C * · * Cᴴ`. -/
theorem fderiv_negLogDet_congr (P H C : Mat) (hP : IsUnit P) (hC : IsUnit C) :
    fderiv ℝ ComplexMatrixLogDetCalculus.negLogDet (C * P * Cᴴ)
        (C * H * Cᴴ) =
      fderiv ℝ ComplexMatrixLogDetCalculus.negLogDet P H := by
  have hCstar : IsUnit Cᴴ := (Matrix.isUnit_conjTranspose C).mpr hC
  have hCP : IsUnit (C * P * Cᴴ) := (hC.mul hP).mul hCstar
  rw [ComplexMatrixLogDetCalculus.fderiv_negLogDet_apply _ _ hCP,
    ComplexMatrixLogDetCalculus.fderiv_negLogDet_apply P H hP]
  have hCstar_det : IsUnit (Cᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det Cᴴ).mp hCstar
  have hcancel : Cᴴ * (Cᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Cᴴ hCstar_det
  have htrace : Matrix.trace ((C * P * Cᴴ)⁻¹ * (C * H * Cᴴ)) =
      Matrix.trace (P⁻¹ * H) := by
    rw [Matrix.inv_mul_conjTranspose_congr P H C hC]
    calc
      Matrix.trace ((Cᴴ)⁻¹ * (P⁻¹ * H) * Cᴴ) =
          Matrix.trace (Cᴴ * (Cᴴ)⁻¹ * (P⁻¹ * H)) :=
            Matrix.trace_mul_cycle _ _ _
      _ = Matrix.trace (P⁻¹ * H) := by rw [hcancel, one_mul]
  rw [htrace]

/-- The actual mixed Hessian of the negative log-determinant is invariant under
invertible congruence in both tangent arguments. This is the full bilinear
order-two statement; it does not assume the directions commute with the base. -/
theorem logDetHessian_negLogDet_congr (P K H C : Mat) (hC : IsUnit C) :
    ComplexMatrixLogDetCalculus.logDetHessian (C * P * Cᴴ)
        (C * K * Cᴴ) (C * H * Cᴴ) =
      ComplexMatrixLogDetCalculus.logDetHessian P K H := by
  rw [ComplexMatrixLogDetCalculus.logDetHessian_apply,
    ComplexMatrixLogDetCalculus.logDetHessian_apply]
  exact congrArg Complex.re
    (Matrix.trace_inv_mul_inv_mul_conjTranspose_congr P K H C hC)

/-- The trace of the cube of the logarithmic Hessian direction is invariant
under invertible congruence. The directions need not commute with the base. -/
theorem trace_cube_inv_mul_conjTranspose_congr (P H C : Mat) (hC : IsUnit C) :
    Matrix.trace (((C * P * Cᴴ)⁻¹ * (C * H * Cᴴ)) ^ 3) =
      Matrix.trace ((P⁻¹ * H) ^ 3) := by
  have hCstar : IsUnit Cᴴ := (Matrix.isUnit_conjTranspose C).mpr hC
  have hCstar_det : IsUnit (Cᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det Cᴴ).mp hCstar
  have hcancel : Cᴴ * (Cᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Cᴴ hCstar_det
  rw [Matrix.inv_mul_conjTranspose_congr P H C hC]
  let Y := (Cᴴ)⁻¹
  let B := P⁻¹ * H
  have hcancelY : Cᴴ * Y = 1 := by simpa [Y] using hcancel
  have hcancelYRight : Y * Cᴴ = 1 := by
    dsimp [Y]
    exact Matrix.nonsing_inv_mul Cᴴ hCstar_det
  change Matrix.trace ((Y * B * Cᴴ) ^ 3) = Matrix.trace (B ^ 3)
  have hpow : ∀ n : ℕ, (Y * B * Cᴴ) ^ n = Y * B ^ n * Cᴴ := by
    intro n
    induction n with
    | zero => simp [hcancelYRight]
    | succ n ih =>
        rw [pow_succ, ih]
        calc
          Y * B ^ n * Cᴴ * (Y * B * Cᴴ) = Y * B ^ n * (Cᴴ * Y) * B * Cᴴ := by
            simp only [mul_assoc]
          _ = Y * B ^ n * B * Cᴴ := by rw [hcancelY, mul_one]
          _ = Y * B ^ (n + 1) * Cᴴ := by rw [pow_succ]; simp only [mul_assoc]
  calc
    Matrix.trace ((Y * B * Cᴴ) ^ 3) = Matrix.trace (Y * B ^ 3 * Cᴴ) := by rw [hpow]
    _ = Matrix.trace (Cᴴ * Y * B ^ 3) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (B ^ 3) := by rw [hcancelY]; simp

/-- The third repeated-direction derivative of the negative log-determinant
is invariant under an invertible congruence, with the tangent direction
transformed by the same congruence. This is the order-three directional
consequence of the native derivative formula. -/
theorem third_deriv_negLogDet_congr (P H C : Mat) (hP : IsUnit P) (hC : IsUnit C) :
    deriv (deriv (deriv (fun t : ℝ =>
      ComplexMatrixLogDetCalculus.negLogDet (C * P * Cᴴ + t • (C * H * Cᴴ))))) 0 =
    deriv (deriv (deriv (fun t : ℝ =>
      ComplexMatrixLogDetCalculus.negLogDet (P + t • H)))) 0 := by
  have hCstar : IsUnit Cᴴ := (Matrix.isUnit_conjTranspose C).mpr hC
  have hCP : IsUnit (C * P * Cᴴ) := (hC.mul hP).mul hCstar
  rw [ComplexMatrixLogDetCalculus.third_deriv_negLogDet_add_smul_zero
      (C * P * Cᴴ) (C * H * Cᴴ) hCP,
    ComplexMatrixLogDetCalculus.third_deriv_negLogDet_add_smul_zero P H hP]
  rw [trace_cube_inv_mul_conjTranspose_congr P H C hC]

/-- The existing Dikin trace quadratic is invariant under any invertible change of frame. -/
theorem traceQuadratic_congr (P H C : Mat) (hC : IsUnit C) :
    traceQuadratic (C * P * Cᴴ) (C * H * Cᴴ) = traceQuadratic P H := by
  simpa only [traceQuadratic, reTrace, pow_two, mul_assoc] using
    congrArg Complex.re
      (Matrix.trace_inv_mul_inv_mul_conjTranspose_congr P H H C hC)

/-- Inverse-square-root normalization has the same trace square in every invertible frame. -/
theorem normalizedVariation_trace_sq_congr {P : Mat}
    (hP : IsStrictlyPositive P) (H C : Mat) (hC : IsUnit C) :
    reTrace (normalizedVariation (C * P * Cᴴ) (C * H * Cᴴ) ^ 2) =
      reTrace (normalizedVariation P H ^ 2) := by
  have hCP : IsStrictlyPositive (C * P * Cᴴ) := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (hC.isStrictlyPositive_star_right_conjugate_iff).mpr hP
  calc
    reTrace (normalizedVariation (C * P * Cᴴ) (C * H * Cᴴ) ^ 2) =
        traceQuadratic (C * P * Cᴴ) (C * H * Cᴴ) :=
      (traceQuadratic_eq_normalized hCP _).symm
    _ = traceQuadratic P H := traceQuadratic_congr P H C hC
    _ = reTrace (normalizedVariation P H ^ 2) := traceQuadratic_eq_normalized hP H

/-- Simultaneous nonzero real scaling leaves the existing Dikin quadratic unchanged. -/
theorem traceQuadratic_smul {P : Mat} (hP : IsUnit P) (H : Mat)
    (c : ℝ) (hc : c ≠ 0) :
    traceQuadratic (c • P) (c • H) = traceQuadratic P H := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hinv : (c • P)⁻¹ = c⁻¹ • P⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul P hPdet]
  have hvariation : (c • P)⁻¹ * (c • H) = P⁻¹ * H := by
    rw [hinv]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  unfold traceQuadratic
  rw [hvariation]

/-- Positive Weyl scaling preserves the native Dikin quadratic on the positive cone. -/
theorem traceQuadratic_smul_pos {P : Mat} (hP : IsStrictlyPositive P)
    (H : Mat) (c : ℝ) (hc : 0 < c) :
    traceQuadratic (c • P) (c • H) = traceQuadratic P H :=
  traceQuadratic_smul hP.isUnit H c (ne_of_gt hc)

end InfoGeometry.Analysis.PositiveMatrixDikin
