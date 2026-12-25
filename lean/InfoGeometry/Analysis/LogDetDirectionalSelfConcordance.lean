/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
import InfoGeometry.Analysis.PositiveMatrixDikin

set_option autoImplicit false

/-!
# Directional self-concordance of the positive-matrix log-determinant

For a finite complex matrix carrier, this file connects the actual directional
derivatives of `-log ‖det‖` to the noncommutative trace forms on the strict
positive cone. The base point is strictly positive and directions are
self-adjoint. The results are established directly on the full matrix
algebra, with no diagonalization supplied by callers and no commutation
assumption between the base point and direction.
-/

noncomputable section

namespace InfoGeometry.Analysis.LogDetDirectionalSelfConcordance

open Matrix
open scoped CStarAlgebra MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Analysis.PositiveMatrixDikin

/-- The actual second directional derivative of `-log ‖det‖` is nonnegative
at every strictly positive matrix along a self-adjoint direction. -/
theorem negLogDet_line_second_derivative_nonneg
    {P H : Mat} (hP : IsStrictlyPositive P) (hH : IsSelfAdjoint H) :
    0 ≤ deriv (deriv (fun t : ℝ => negLogDet (P + t • H))) 0 := by
  rw [ComplexMatrixLogDetCalculus.second_deriv_negLogDet_add_smul_zero
    P H hP.isUnit]
  exact traceQuadratic_nonneg hP hH

/-- The actual second directional derivative is strictly positive for every
nonzero self-adjoint direction. -/
theorem negLogDet_line_second_derivative_pos
    {P H : Mat} (hP : IsStrictlyPositive P) (hH : IsSelfAdjoint H)
    (hH0 : H ≠ 0) :
    0 < deriv (deriv (fun t : ℝ => negLogDet (P + t • H))) 0 := by
  rw [ComplexMatrixLogDetCalculus.second_deriv_negLogDet_add_smul_zero
    P H hP.isUnit]
  have hq := traceQuadratic_nonneg hP hH
  have hne : traceQuadratic P H ≠ 0 := by
    intro hz
    exact hH0 ((traceQuadratic_eq_zero_iff hP hH).mp hz)
  exact lt_of_le_of_ne hq (Ne.symm hne)

/-- The third directional derivative of the actual log-determinant potential
satisfies the Nesterov--Nemirovski cubic inequality, with the second
directional derivative as its Hessian term. This is the finite-dimensional
matrix self-concordance inequality on the strict positive cone. -/
theorem negLogDet_line_third_derivative_bound
    {P H : Mat} (hP : IsStrictlyPositive P) (hH : IsSelfAdjoint H) :
    |deriv (deriv (deriv (fun t : ℝ => negLogDet (P + t • H)))) 0| ≤
      2 * (deriv (deriv (fun t : ℝ => negLogDet (P + t • H))) 0) ^
        (3 / 2 : ℝ) := by
  rw [ComplexMatrixLogDetCalculus.third_deriv_negLogDet_add_smul_zero
        P H hP.isUnit,
      ComplexMatrixLogDetCalculus.second_deriv_negLogDet_add_smul_zero
        P H hP.isUnit]
  change |(-2 : ℝ) * traceCubic P H| ≤
    2 * traceQuadratic P H ^ (3 / 2 : ℝ)
  calc
    |(-2 : ℝ) * traceCubic P H| = 2 * |traceCubic P H| := by
      rw [abs_mul]
      norm_num
    _ ≤ 2 * traceQuadratic P H ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (abs_traceCubic_le hP hH) (by norm_num)

/-- The gradient of `-log ‖det‖` obeys the standard barrier parameter bound
with parameter `Fintype.card n`, using the same actual Hessian appearing in
the self-concordance inequality above. -/
theorem negLogDet_line_gradient_bound
    {P H : Mat} (hP : IsStrictlyPositive P) (hH : IsSelfAdjoint H) :
    |deriv (fun t : ℝ => negLogDet (P + t • H)) 0| ≤
      Real.sqrt (Fintype.card n : ℝ) *
        Real.sqrt (deriv (deriv (fun t : ℝ => negLogDet (P + t • H))) 0) := by
  have hderiv := ComplexMatrixLogDetCalculus.hasDerivAt_negLogDet_add_smul
    P H (t := 0) (by simpa using hP.isUnit)
  have hvalue : deriv (fun t : ℝ => negLogDet (P + t • H)) 0 =
      -reTrace (P⁻¹ * H) := by
    simpa [reTrace] using hderiv.deriv
  rw [hvalue, abs_neg,
    ComplexMatrixLogDetCalculus.second_deriv_negLogDet_add_smul_zero
      P H hP.isUnit]
  exact abs_reTrace_inv_mul_le_sqrt_card_mul_sqrt_traceQuadratic hP hH

end InfoGeometry.Analysis.LogDetDirectionalSelfConcordance

#print axioms InfoGeometry.Analysis.LogDetDirectionalSelfConcordance.negLogDet_line_second_derivative_nonneg
#print axioms InfoGeometry.Analysis.LogDetDirectionalSelfConcordance.negLogDet_line_second_derivative_pos
#print axioms InfoGeometry.Analysis.LogDetDirectionalSelfConcordance.negLogDet_line_third_derivative_bound
#print axioms InfoGeometry.Analysis.LogDetDirectionalSelfConcordance.negLogDet_line_gradient_bound
