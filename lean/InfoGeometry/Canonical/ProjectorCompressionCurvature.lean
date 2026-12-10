/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceCompressionCurvature
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
# Projector compression curvature and its exact sign

For `C_P(X) = PXP`, the failure to preserve brackets is
`K_P(X,Y) = [C_P(X),C_P(Y)] - C_P([X,Y])`.
For an idempotent `P` it equals `P[[P,X],[P,Y]]P`, or equivalently
`PY(1-P)XP - PX(1-P)YP`.  The opposite crossing order has the opposite sign.
The operator Bianchi identity is proved before taking any trace.
-/

namespace InfoGeometry.Canonical.ProjectorCompressionCurvature

variable {A : Type*} [Ring A]

/-- Compression by an operator; idempotence is a theorem hypothesis. -/
def compress (P X : A) : A := P * X * P

/-- The actual bracket-preservation defect of compression. -/
def curvature (P X Y : A) : A := ⁅compress P X, compress P Y⁆ - compress P ⁅X, Y⁆

theorem curvature_eq_double_commutator (P X Y : A) (hP : P * P = P) :
    curvature P X Y = P * ⁅⁅P, X⁆, ⁅P, Y⁆⁆ * P := by
  have hleft (a : A) : P * (P * a) = P * a := by rw [← mul_assoc, hP]
  simp only [curvature, compress, Ring.lie_def, sub_mul, mul_sub,
    mul_assoc, hleft, hP]
  noncomm_ring

theorem curvature_eq_crossing (P X Y : A) (hP : P * P = P) :
    curvature P X Y = P * Y * (1 - P) * X * P - P * X * (1 - P) * Y * P := by
  rw [curvature_eq_double_commutator P X Y hP]
  have hleft (a : A) : P * (P * a) = P * a := by rw [← mul_assoc, hP]
  have hright (a : A) : (a * P) * P = a * P := by
    calc
      (a * P) * P = a * (P * P) := by rw [mul_assoc]
      _ = a * P := by rw [hP]
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc, hleft, hright]
  noncomm_ring

/-- This is the existing Peirce curvature on the actual inner tangent pair. -/
theorem curvature_eq_existing_projectorCurvature (P X Y : A) (hP : P * P = P) :
    curvature P X Y =
      InfoGeometry.Clifford.ChiralProjectorBerryCurvature.projectorCurvature P
        (InfoGeometry.Clifford.ChiralProjectorBerryCurvature.commutator X P)
        (InfoGeometry.Clifford.ChiralProjectorBerryCurvature.commutator Y P) := by
  rw [curvature_eq_double_commutator P X Y hP]
  change P * ((P * X - X * P) * (P * Y - Y * P) -
    (P * Y - Y * P) * (P * X - X * P)) * P =
      P * ((X * P - P * X) * (Y * P - P * Y) -
        (Y * P - P * Y) * (X * P - P * X)) * P
  noncomm_ring

@[simp] theorem curvature_self (P X : A) : curvature P X X = 0 := by
  simp [curvature, compress, Ring.lie_def]

theorem curvature_skew (P X Y : A) : curvature P X Y = -curvature P Y X := by
  simp only [curvature, compress, Ring.lie_def]
  noncomm_ring

theorem curvature_zero_of_commute (P X Y : A) (hP : P * P = P)
    (hX : Commute P X) : curvature P X Y = 0 := by
  rw [curvature_eq_double_commutator P X Y hP]
  simp [Ring.lie_def, hX.eq]

/-- The cyclic operator identity needs no trace, rank or positivity assumption. -/
theorem bianchi (P X Y Z : A) :
    curvature P ⁅X, Y⁆ Z + curvature P ⁅Y, Z⁆ X + curvature P ⁅Z, X⁆ Y =
      -(⁅curvature P X Y, compress P Z⁆ + ⁅curvature P Y Z, compress P X⁆ +
        ⁅curvature P Z X, compress P Y⁆) := by
  simp only [curvature, compress, Ring.lie_def]
  noncomm_ring

/-- The upper off-diagonal matrix unit used in the sign check. -/
def matrixE01 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The lower off-diagonal matrix unit used in the sign check. -/
def matrixE10 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

theorem matrixE01_mul_matrixE10 :
    matrixE01 * matrixE10 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixE01, matrixE10,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem matrixE10_mul_matrixE01 :
    matrixE10 * matrixE01 = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixE01, matrixE10,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The two crossing generators in the sign check are actual noncommuting matrices. -/
theorem matrix_generators_do_not_commute :
    matrixE01 * matrixE10 ≠ matrixE10 * matrixE01 := by
  intro h
  rw [matrixE01_mul_matrixE10, matrixE10_mul_matrixE01] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  norm_num at h00

/-- A noncommuting two-by-two check fixes the crossing convention. -/
theorem matrix_sign_witness :
    curvature (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      !![0, 1; 0, 0] !![0, 0; 1, 0] = !![-1, 0; 0, 0] := by
  change curvature (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) matrixE01 matrixE10 =
    !![-1, 0; 0, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curvature, compress, matrixE01, matrixE10,
    Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]

end InfoGeometry.Canonical.ProjectorCompressionCurvature

#print axioms InfoGeometry.Canonical.ProjectorCompressionCurvature.curvature_eq_double_commutator
#print axioms InfoGeometry.Canonical.ProjectorCompressionCurvature.matrix_sign_witness
