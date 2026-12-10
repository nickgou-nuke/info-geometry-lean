/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.LieJordanCliffordDouble
import InfoGeometry.Algebra.FiniteMatrixNoncommutativity
import Mathlib.Basic.Real.Basic
set_option autoImplicit false

/-!
# A faithful obstruction to a spin-independent square

The existing `swapOp`, `gradingOp` and `liftOp` act on the actual product
module. Their two-direction square is a componentwise lift of an operator
exactly when its coefficient operators commute. This rules out the entire
coefficient image when the commutator is nonzero.

The final witness uses left multiplication by the repository's noncommuting
matrix units in the full algebra `Matrix (Fin 2) (Fin 2) ℝ`. The spin phase is
internal to the real product module; no external imaginary scalar is used.
-/

namespace InfoGeometry.OperatorAlgebra.CliffordDirac.RealSpinObstruction

open InfoGeometry.OperatorAlgebra.LieJordanCliffordDouble

attribute [local instance 100] LieRing.ofAssociativeRing

section Endomorphisms

variable {R A : Type*} [Ring R] [Ring A] [Module R A]

/-- Readback from either product component proves that the coefficient action
is faithful. -/
theorem liftOp_injective :
    Function.Injective (liftOp : Module.End R A → Module.End R (A × A)) := by
  intro X Y h
  apply LinearMap.ext
  intro a
  exact congrArg (fun T : Module.End R (A × A) => (T (a, 0)).1) h

/-- The off-diagonal entries are exactly the ordered coefficient commutator. -/
theorem swap_grading_square_apply (X Y : Module.End R A) (v : A × A) :
    (((swapOp : Module.End R (A × A)) * liftOp X +
        (gradingOp : Module.End R (A × A)) * liftOp Y) *
        ((swapOp : Module.End R (A × A)) * liftOp X +
        (gradingOp : Module.End R (A × A)) * liftOp Y)) v =
      ((X * X + Y * Y) v.1 - ⁅X, Y⁆ v.2,
       (X * X + Y * Y) v.2 + ⁅X, Y⁆ v.1) := by
  change
    (X (X v.1 + -(Y v.2)) + Y (X v.2 + Y v.1),
     X (X v.2 + Y v.1) + -(Y (X v.1 + -(Y v.2)))) =
    (X (X v.1) + Y (Y v.1) - (X (Y v.2) - Y (X v.2)),
     X (X v.2) + Y (Y v.2) + (X (Y v.1) - Y (X v.1)))
  simp only [map_add, map_neg]
  apply Prod.ext <;> dsimp <;> abel

/-- Existence of any spin-independent coefficient square is equivalent to
commutation of the two coefficient operators. -/
theorem swap_grading_square_is_lift_iff (X Y : Module.End R A) :
    (∃ Z : Module.End R A,
      ((swapOp : Module.End R (A × A)) * liftOp X +
          (gradingOp : Module.End R (A × A)) * liftOp Y) *
        ((swapOp : Module.End R (A × A)) * liftOp X +
          (gradingOp : Module.End R (A × A)) * liftOp Y) = liftOp Z) ↔ Commute X Y := by
  constructor
  · rintro ⟨Z, h⟩
    change X * Y = Y * X
    apply LinearMap.ext
    intro a
    have ha := congrArg (fun T : Module.End R (A × A) => (T (a, 0)).2) h
    rw [swap_grading_square_apply] at ha
    change (X * X + Y * Y) 0 + ⁅X, Y⁆ a = Z 0 at ha
    have hzero : ⁅X, Y⁆ a = 0 := by simpa only [map_zero, zero_add] using ha
    change X (Y a) - Y (X a) = 0 at hzero
    exact sub_eq_zero.mp hzero
  · intro h
    refine ⟨X * X + Y * Y, ?_⟩
    apply LinearMap.ext
    intro v
    rw [swap_grading_square_apply]
    have hzero : ⁅X, Y⁆ = 0 := by
      simpa only [Ring.lie_def] using sub_eq_zero.mpr h.eq
    simp [hzero, LinearMap.zero_apply, sub_zero, add_zero, liftOp]

end Endomorphisms

section LeftRegular

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The native faithful left regular action transfers the exact obstruction
from endomorphisms back to the coefficient algebra. -/
theorem left_regular_square_is_lift_iff (a b : A) :
    (∃ Z : Module.End R A,
    ((swapOp : Module.End R (A × A)) * liftOp (LinearMap.mulLeft R a) +
          (gradingOp : Module.End R (A × A)) * liftOp (LinearMap.mulLeft R b)) *
        (swapOp * liftOp (LinearMap.mulLeft R a) +
          gradingOp * liftOp (LinearMap.mulLeft R b)) = liftOp Z) ↔ Commute a b := by
  rw [swap_grading_square_is_lift_iff]
  change (LinearMap.mulLeft R a * LinearMap.mulLeft R b =
    LinearMap.mulLeft R b * LinearMap.mulLeft R a) ↔ a * b = b * a
  simpa only [Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul] using
    (LinearMap.mulLeft_inj (R := R) (a := a * b) (b := b * a))

end LeftRegular

section RealMatrixWitness

open InfoGeometry.Algebra.FiniteMatrixNoncommutativity

/-- Evaluation at the coefficient unit detects noncommutation of the
faithful left regular operators attached to the real matrix units. -/
theorem real_matrix_left_regular_not_commute :
    ¬ Commute
      (LinearMap.mulLeft ℝ (forward2 : Matrix (Fin 2) (Fin 2) ℝ))
      (LinearMap.mulLeft ℝ (backward2 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have he := congrArg
    (fun T : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ) => T 1) h.eq
  change (forward2 : Matrix (Fin 2) (Fin 2) ℝ) * (backward2 * 1) =
    backward2 * (forward2 * 1) at he
  rw [mul_one, mul_one] at he
  exact forward2_backward2_ne he

/-- Noncommuting full real matrices produce a square outside every
componentwise coefficient lift, not merely a nonzero formal summand. -/
theorem real_matrix_square_not_lift :
    ¬ ∃ Z : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ),
      ((swapOp : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)) *
          liftOp (LinearMap.mulLeft ℝ (forward2 : Matrix (Fin 2) (Fin 2) ℝ)) +
          (gradingOp : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)) *
          liftOp (LinearMap.mulLeft ℝ (backward2 : Matrix (Fin 2) (Fin 2) ℝ))) *
        ((swapOp : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)) *
          liftOp (LinearMap.mulLeft ℝ (forward2 : Matrix (Fin 2) (Fin 2) ℝ)) +
          (gradingOp : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)) *
          liftOp (LinearMap.mulLeft ℝ (backward2 : Matrix (Fin 2) (Fin 2) ℝ))) =
        liftOp Z := by
  rw [swap_grading_square_is_lift_iff]
  exact real_matrix_left_regular_not_commute

end RealMatrixWitness

end InfoGeometry.OperatorAlgebra.CliffordDirac.RealSpinObstruction

#print axioms InfoGeometry.OperatorAlgebra.CliffordDirac.RealSpinObstruction.swap_grading_square_is_lift_iff
#print axioms InfoGeometry.OperatorAlgebra.CliffordDirac.RealSpinObstruction.real_matrix_square_not_lift
