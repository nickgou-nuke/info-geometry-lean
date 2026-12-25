/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.TwistedK.ProjectivePlane
import InfoGeometry.TwistedK.CarryCocycle
import InfoGeometry.TwistedK.SignHolonomy
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Cancellation of a projective sign
The ordinary tensor square of the projective parity action has trivial
multiplier. This is a finite-dimensional algebraic analogue of cancellation.
-/
namespace InfoGeometry.TwistedK

theorem koszulSign_eq_carry (p q : ZMod 2) :
    koszulSign p q = ((signUnit (carry p q) : ℤˣ) : ℤ) := by
  revert p q
  decide

def doubleLift (p : ZMod 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.kroneckerMap (· * ·) (projectivePlaneLift p) (projectivePlaneLift p)

theorem doubleLift_mul (p q : ZMod 2) :
    doubleLift p * doubleLift q = doubleLift (p + q) := by
  have hs : (koszulSign p q : ℝ) * (koszulSign p q : ℝ) = 1 := by
    exact_mod_cast koszulSign_sq p q
  unfold doubleLift
  rw [← Matrix.mul_kronecker_mul, projectivePlaneLift_mul]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hs, one_smul]

theorem doubleLift_zero : doubleLift 0 = 1 := by
  simp [doubleLift, projectivePlaneLift]

/-- The tensor-square action is an ordinary representation of the parity group. -/
def doubleRepresentation : Multiplicative (ZMod 2) →*
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ where
  toFun p := doubleLift p.toAdd
  map_one' := doubleLift_zero
  map_mul' p q := (doubleLift_mul p.toAdd q.toAdd).symm

end InfoGeometry.TwistedK
