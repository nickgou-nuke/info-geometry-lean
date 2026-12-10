/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Hom.Defs

set_option autoImplicit false

/-!
# Associators vanish under additive, multiplicative maps to associative rings

A homomorphism from a nonassociative algebra into an associative algebra
annihilates every source associator. This is the precise algebraic obstruction
needed before any simplicity argument. It does not assert that a particular
source is simple, nor that its associators generate the whole source.
-/

namespace InfoGeometry.Algebra.NonassocAssociativeImageObstruction

/-- Ordered associator with the convention `(xy)z - x(yz)`. -/
def orderedAssociator {A : Type*} [Sub A] [Mul A] (x y z : A) : A :=
  (x * y) * z - x * (y * z)

/-- Any additive map preserving multiplication into an associative ring kills
the ordered associator. A source `RingHom` is intentionally not used: a
nonassociative source is not a Lean `Ring`. -/
theorem additive_mul_map_kills_associator
    {A B : Type*} [NonAssocRing A] [Ring B]
    (f : A →+ B) (hmul : ∀ x y, f (x * y) = f x * f y)
    (x y z : A) : f (orderedAssociator x y z) = 0 := by
  simp [orderedAssociator, map_sub, hmul, mul_assoc]

end InfoGeometry.Algebra.NonassocAssociativeImageObstruction

#print axioms InfoGeometry.Algebra.NonassocAssociativeImageObstruction.additive_mul_map_kills_associator
