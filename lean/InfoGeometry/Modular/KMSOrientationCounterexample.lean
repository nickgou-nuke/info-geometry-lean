/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.NCG.NoncommutativeKMSModularState
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Orientation matters for a modular boundary identity

The existing owner proves the finite, noncommutative identity
`stateOf ρ (X * (ρ * Y * ρ_inv)) = stateOf ρ (Y * X)`.
This file gives a positive definite trace-one real `2 × 2` witness showing that
replacing that conjugation by its inverse changes the boundary equation.
It concerns algebraic imaginary-time orientation, not holomorphic strip
continuation or the analytic KMS theorem.
-/

noncomputable section

namespace InfoGeometry.Modular.KMSOrientationCounterexample

open Matrix InfoGeometry.NCG.KMS

/-- A positive, noncentral, trace-one real density matrix. -/
def density : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 2 / 3]

/-- An explicitly certified inverse; no totalized inverse is used. -/
def densityInverse : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 3 / 2]

/-- Matrix units used as operator probes; they are not self-adjoint. -/
def raising : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def lowering : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem probes_do_not_commute : raising * lowering ≠ lowering * raising := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  norm_num [raising, lowering, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem density_posDef : density.PosDef := by
  rw [density, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

theorem density_trace : Matrix.trace density = 1 := by
  norm_num [density, Matrix.trace, Fin.sum_univ_two]

theorem density_mul_inverse : density * densityInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [density, densityInverse, Matrix.mul_apply, Fin.sum_univ_two]

theorem inverse_mul_density : densityInverse * density = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [density, densityInverse, Matrix.mul_apply, Fin.sum_univ_two]

/-- The convention already proved by the existing KMS owner remains valid. -/
theorem correct_boundary (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    stateOf density (X * innerModularShift density densityInverse Y) =
      stateOf density (Y * X) :=
  kms_condition density densityInverse X Y density_mul_inverse inverse_mul_density

theorem reversed_boundary_value :
    stateOf density (raising * innerModularShift densityInverse density lowering) =
      (1 / 6 : ℝ) := by
  norm_num [stateOf, innerModularShift, density, densityInverse, raising, lowering,
    Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem ordered_boundary_value : stateOf density (lowering * raising) = (2 / 3 : ℝ) := by
  norm_num [stateOf, density, raising, lowering, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- Invariance under both inverse conjugations does not license reversing the
twist in the KMS boundary equation. -/
theorem reversed_boundary_fails :
    stateOf density (raising * innerModularShift densityInverse density lowering) ≠
      stateOf density (lowering * raising) := by
  rw [reversed_boundary_value, ordered_boundary_value]
  norm_num

end InfoGeometry.Modular.KMSOrientationCounterexample
