/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.OperatorValuedJones
import InfoGeometry.Modular.GKSLDissipationIdentity
set_option autoImplicit false

/-!
# Split grading Laplacian as a finite GKSL channel

For the two-state matrix algebra, the square of the commutator with the split
grading matrix is the negative of the division-free, twice-scaled GKSL
dissipator with that matrix as its self-adjoint jump. This is a finite
algebraic identification; it does not assert positivity, a semigroup, or a
limit theorem.
-/

namespace InfoGeometry.Modular.CliffordDephasingGKSLBridge

open InfoGeometry.Clifford
open InfoGeometry.Modular.GKSL

variable {B : Type*} [Ring B]

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) B

/-- The split grading matrix is an involution. -/
theorem operatorGradingMatrix_sq :
    operatorGradingMatrix (B := B) * operatorGradingMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [operatorGradingMatrix, Matrix.mul_apply, Fin.sum_univ_two]

section WithStar

variable [StarRing B]

/-- The split grading matrix is self-adjoint in the matrix star structure. -/
theorem operatorGradingMatrix_star :
    star (operatorGradingMatrix (B := B)) = operatorGradingMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [operatorGradingMatrix]

/-- The modular double commutator equals minus the doubled GKSL dissipator
for the self-adjoint grading jump. The normalization is division-free, so
the identity remains valid over arbitrary (possibly characteristic-two)
star rings. -/
theorem modularDoubleCommutator_eq_neg_dissipatorTerm2 (X : Mat₂) :
    modularDoubleCommutator X =
      - dissipatorTerm2 (operatorGradingMatrix (B := B)) X := by
  have hstar := operatorGradingMatrix_star (B := B)
  have hsq := operatorGradingMatrix_sq (B := B)
  have hdouble :
      modularDoubleCommutator X =
        2 * X - 2 * (operatorGradingMatrix * X * operatorGradingMatrix) := by
    dsimp [modularDoubleCommutator, operatorCommutator]
    calc
      _ = (operatorGradingMatrix * operatorGradingMatrix) * X -
          2 * (operatorGradingMatrix * X * operatorGradingMatrix) +
          X * (operatorGradingMatrix * operatorGradingMatrix) := by noncomm_ring
      _ = _ := by rw [hsq]; noncomm_ring
  have hdissipator :
      dissipatorTerm2 (operatorGradingMatrix (B := B)) X =
        2 * (operatorGradingMatrix * X * operatorGradingMatrix) - 2 * X := by
    dsimp [dissipatorTerm2]
    rw [hstar, hsq]
    noncomm_ring
  rw [hdouble, hdissipator]
  noncomm_ring

end WithStar

end InfoGeometry.Modular.CliffordDephasingGKSLBridge
