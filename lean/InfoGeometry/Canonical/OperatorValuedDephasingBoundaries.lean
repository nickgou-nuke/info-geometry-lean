/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.OperatorValuedJonesDephasing
import Mathlib.Data.ZMod.Basic

/-!
# Boundaries of grading dephasing

The characteristic-four example separates the first and second kernels.
Characteristic two makes the grading action trivial on the full matrix ring.
The real two-bit example separates collective grading from complete diagonal
pinching. These are counterexamples to stronger claims, not restrictions on
the arbitrary-ring matrix identities in the mathematical owner.
-/

namespace InfoGeometry.Canonical.OperatorValuedDephasingBoundaries

open Matrix InfoGeometry.Clifford

/-- Over `ZMod 4`, `E01` lies in the second kernel but not the first. -/
theorem zmod_four_distinct_commutator_kernels :
    ⁅Gamma_mat (B := ZMod 4),
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)⁆ ≠ 0 ∧
    ⁅Gamma_mat (B := ZMod 4), ⁅Gamma_mat (B := ZMod 4),
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 4)⁆⁆ = 0 := by
  constructor
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod 4) => X 0 1) h
    norm_num [gamma_commutator_eq] at h01
    exact (by decide : (2 : ZMod 4) ≠ 0) h01
  · rw [gamma_double_commutator_single]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [nsmul_eq_mul]
    all_goals decide

/-- In characteristic two the existing grading is the identity matrix. -/
theorem gamma_zmod_two_eq_one : Gamma_mat (B := ZMod 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Gamma_mat]
  all_goals decide

/-- The characteristic-two first kernel is the whole matrix algebra. -/
theorem zmod_two_commutator_eq_zero (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ⁅Gamma_mat (B := ZMod 2), X⁆ = 0 := by
  rw [gamma_zmod_two_eq_one]
  simp [Ring.lie_def]

/-- A fixed off-diagonal matrix survives the characteristic-two grading action. -/
theorem zmod_two_fixed_off_diagonal :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 2),
      ⁅Gamma_mat (B := ZMod 2), ⁅Gamma_mat (B := ZMod 2), X⁆⁆ = 0 ∧
      X ≠ Matrix.diagonal (Matrix.diag X) := by
  refine ⟨Matrix.single 0 1 1, ?_, ?_⟩
  · exact zmod_two_commutator_eq_zero _
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod 2) => X 0 1) h
    norm_num at h01

/-- The sum of the two local gradings on ordered two-bit indices. -/
def twoBitCollectiveGrading : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal fun w => Gamma_mat (B := ℝ) w.1 w.1 + Gamma_mat (B := ℝ) w.2 w.2

/-- The real collective grading retains the off-diagonal transition between `01` and `10`. -/
theorem collective_two_bit_fixed_off_diagonal :
    ∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      ⁅twoBitCollectiveGrading, X⁆ = 0 ∧
      ⁅twoBitCollectiveGrading, ⁅twoBitCollectiveGrading, X⁆⁆ = 0 ∧
      X ≠ Matrix.diagonal (Matrix.diag X) := by
  let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.single (0, 1) (1, 0) 1
  have hcomm : ⁅twoBitCollectiveGrading, X⁆ = 0 := by
    ext i j
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    simp only [Ring.lie_def, Matrix.sub_apply, twoBitCollectiveGrading,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [X, Gamma_mat]
  refine ⟨X, hcomm, ?_, ?_⟩
  · rw [hcomm]
    simp [Ring.lie_def]
  · intro h
    have hentry := congrArg
      (fun Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => Y (0, 1) (1, 0)) h
    norm_num [X] at hentry

end InfoGeometry.Canonical.OperatorValuedDephasingBoundaries
