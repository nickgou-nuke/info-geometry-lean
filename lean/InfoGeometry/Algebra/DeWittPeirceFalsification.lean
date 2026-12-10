/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import Mathlib.Algebra.Star.Basic
set_option autoImplicit false

/-!
# A concrete boundary of Peirce nilpotency

The off-diagonal Peirce corners are square-zero subspaces. This does not make
their sum a Grassmann algebra: opposite corners can have nonzero
anticommutator. The example below is the exact `2 × 2` integer-matrix model.
-/

namespace InfoGeometry.Algebra.DeWittPeirceFalsification

open InfoGeometry.Algebra.DeWittPeirceSuperalgebra

local notation "M2Z" => Matrix (Fin 2) (Fin 2) ℤ

def leftCut : M2Z := !![1, 0; 0, 0]
def rightCut : M2Z := !![0, 0; 0, 1]

@[instance_reducible]
def matrixPeirce : ChiralPeirceSystem M2Z where
  PL := leftCut
  PR := rightCut
  h_PL_sq := by decide
  h_PR_sq := by decide
  h_sum := by decide
  h_PL_PR := by decide

def leftToRight : M2Z := !![0, 1; 0, 0]
def rightToLeft : M2Z := !![0, 0; 1, 0]

/-- Two nonzero odd corner elements can have anticommutator equal to the unit.
Thus complementary idempotents alone do not produce Grassmann generators,
although they do produce the stated square-zero corner laws. -/
theorem opposite_odd_corners_not_grassmann :
    letI : ChiralPeirceSystem M2Z := matrixPeirce
    leftToRight ≠ 0 ∧ rightToLeft ≠ 0 ∧
    soul leftToRight = leftToRight ∧ soul rightToLeft = rightToLeft ∧
    leftCut * leftToRight * rightCut = leftToRight ∧
    rightCut * rightToLeft * leftCut = rightToLeft ∧
    leftToRight * leftToRight = 0 ∧
    rightToLeft * rightToLeft = 0 ∧
    leftToRight * rightToLeft + rightToLeft * leftToRight = 1 := by
  decide

/-- In a star ring where `star a * a = 0` detects `a = 0`, a self-adjoint
square-zero element must vanish.  This is the exact algebraic positivity
hypothesis needed for the nilpotent no-go; a bare `Ring`/`StarRing` does not
provide it. -/
theorem selfAdjoint_sqZero_eq_zero_of_star_mul_faithful
    {R : Type*} [Ring R] [StarRing R]
    (hfaithful : ∀ a : R, star a * a = 0 → a = 0)
    (x : R) (hselfAdjoint : star x = x) (hsq : x * x = 0) :
    x = 0 := by
  apply hfaithful x
  simpa [hselfAdjoint] using hsq

/-- The self-adjointness hypothesis cannot be dropped: the nonzero odd
corner in the `2 × 2` integer-matrix model is square-zero but not
self-adjoint for the matrix star operation. -/
theorem nonselfAdjoint_sqZero_nonzero_witness :
    leftToRight ≠ 0 ∧ leftToRight * leftToRight = 0 ∧
      star leftToRight ≠ leftToRight := by
  decide

/-- Explicit non-commutativity witness for `2 × 2` integer matrices. -/
theorem matrix2Z_corners_noncomm :
    leftToRight * rightToLeft ≠ rightToLeft * leftToRight := by
  decide

end InfoGeometry.Algebra.DeWittPeirceFalsification
