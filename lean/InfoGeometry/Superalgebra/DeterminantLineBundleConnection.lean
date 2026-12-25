/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The finite determinant logarithmic connection form

For an invertible finite complex matrix A, Jacobi's formula identifies the
logarithmic derivative of its determinant in direction H with
trace (A⁻¹ * H). This file defines the weight-scaled one-form
γ * trace (A⁻¹ * H) and proves directly, using the derivative of the actual
matrix inverse, that this one-form is closed on the finite-dimensional open
set of invertible matrices.

This is the matrix-calculus consequence relevant to Günaydin--Volin (2017),
Eq. (4.18). It does not define their polynomial/Laurent quotient module or
prove that their oscillator operators descend to a determinant line bundle.
In particular, an arbitrary complex γ is not treated here as an ordinary
tensor power of a line bundle.
-/

noncomputable section

namespace InfoGeometry.Superalgebra.DeterminantLineBundleConnection

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- The weight-γ logarithmic determinant one-form on a matrix direction. -/
def determinantConnectionForm (γ : ℂ) (A H : Mat) : ℂ :=
  γ * Matrix.trace (A⁻¹ * H)

/--
The actual derivative of the logarithmic determinant one-form in a matrix
direction. The inverse is differentiated by the existing noncommutative
matrix-inverse theorem; the ordered product is retained.
-/
theorem hasDerivAt_determinantConnectionForm (γ : ℂ) (A U V : Mat)
    (hA : IsUnit A) :
    HasDerivAt
      (fun s : ℝ => determinantConnectionForm γ (A + s • U) V)
      (-γ * Matrix.trace (A⁻¹ * U * A⁻¹ * V)) 0 := by
  have hInv :=
    InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.hasDerivAt_inv_add_smul
      A U (t := 0) (by simpa using hA)
  have hInvV : HasDerivAt (fun s : ℝ => (A + s • U)⁻¹ * V)
      ((-A⁻¹ * U * A⁻¹) * V) 0 := by
    simpa using hInv.mul_const V
  let tr : Mat →L[ℝ] ℂ :=
    (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have hTrace := tr.hasFDerivAt.comp_hasDerivAt 0 hInvV
  have hScale := hTrace.const_mul γ
  simpa [determinantConnectionForm, tr, Matrix.mul_assoc,
    Matrix.trace_neg, mul_comm, mul_left_comm, mul_assoc] using hScale

/--
The exterior derivative of the weight-scaled logarithmic determinant form
vanishes on the open set of invertible matrices. The two directional
derivatives are computed from the actual inverse map and identified by cyclic
invariance of finite matrix trace.
-/
theorem det_connection_curvature_zero (γ : ℂ) (A U V : Mat)
    (hA : IsUnit A) :
    deriv (fun s : ℝ => determinantConnectionForm γ (A + s • U) V) 0 -
      deriv (fun s : ℝ => determinantConnectionForm γ (A + s • V) U) 0 = 0 := by
  have hTrace : Matrix.trace (A⁻¹ * U * A⁻¹ * V) =
      Matrix.trace (A⁻¹ * V * A⁻¹ * U) := by
    simpa only [Matrix.mul_assoc] using
      (Matrix.trace_mul_comm (A⁻¹ * U) (A⁻¹ * V))
  rw [(hasDerivAt_determinantConnectionForm γ A U V hA).deriv,
    (hasDerivAt_determinantConnectionForm γ A V U hA).deriv, hTrace]
  exact sub_self _

end InfoGeometry.Superalgebra.DeterminantLineBundleConnection
