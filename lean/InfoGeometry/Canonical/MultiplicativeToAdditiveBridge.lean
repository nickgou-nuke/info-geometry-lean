/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Abel

namespace InfoGeometry.Canonical

/-!
# Multiplicative-to-Additive Bridge

Canonical abstraction for the repeated descent pattern

`noncommutative multiplicative object -> commutative multiplicative invariant -> additive potential`.

The key separation is:

1. descent to a commutative multiplicative invariant;
2. additive linearization of that commutative invariant.

We use bundled structures rather than global typeclasses because the same source
type may support several distinct bridges (determinant, scalar cocycle,
Radon-Nikodym character, index character, cyclic pairing, ...).
-/

/--
Exact descent from a multiplicative source to a commutative multiplicative
character.
-/
structure ExactAbelianizingBridge (M S : Type*) [Monoid M] [CommMonoid S] where
  character : M →* S

namespace ExactAbelianizingBridge

variable {M S : Type*} [Monoid M] [CommMonoid S]

/-- The descended commutative character is multiplicative. -/
theorem map_mul (B : ExactAbelianizingBridge M S) (x y : M) :
    B.character (x * y) = B.character x * B.character y :=
  B.character.map_mul x y

end ExactAbelianizingBridge

/--
Defective descent from a multiplicative source to a commutative multiplicative
character. The `defect` records the failure of strict multiplicative descent.
-/
structure DefectiveAbelianizingBridge (M S : Type*) [Monoid M] [CommMonoid S] where
  character : M → S
  defect : M → M → S
  map_mul_defect :
    ∀ x y, character (x * y) = defect x y * (character x * character y)

namespace DefectiveAbelianizingBridge

variable {M S : Type*} [Monoid M] [CommMonoid S]

/-- Defective multiplicative descent law. -/
theorem map_mul (B : DefectiveAbelianizingBridge M S) (x y : M) :
    B.character (x * y) = B.defect x y * (B.character x * B.character y) :=
  B.map_mul_defect x y

end DefectiveAbelianizingBridge

namespace ExactAbelianizingBridge

variable {M S : Type*} [Monoid M] [CommMonoid S]

/-- Exact descent yields a defective descent with trivial defect. -/
def toDefective (B : ExactAbelianizingBridge M S) : DefectiveAbelianizingBridge M S where
  character := B.character
  defect := fun _ _ => 1
  map_mul_defect := by
    intro x y
    simp [ExactAbelianizingBridge.map_mul]

end ExactAbelianizingBridge

/--
Exact additive linearization of a commutative multiplicative invariant.

Typical examples are `log`, `-log`, `trace ∘ log`, or any additive character on
the commutative target.
-/
structure AdditiveLinearization (S A : Type*) [CommMonoid S] [AddCommMonoid A] where
  linearize : S → A
  map_mul : ∀ x y, linearize (x * y) = linearize x + linearize y

namespace AdditiveLinearization

variable {S A : Type*} [CommMonoid S] [AddCommMonoid A]

/-- Additive linearization of a commutative product. -/
theorem map_mul_apply (L : AdditiveLinearization S A) (x y : S) :
    L.linearize (x * y) = L.linearize x + L.linearize y :=
  L.map_mul x y

end AdditiveLinearization

/--
Linearization by functional calculus before full abelianization.

This covers patterns such as the operator logarithm on commuting positive
operators, where linearization happens before descent to a scalar or central
character.
-/
structure FunctionalCalculusLinearization (M A : Type*) [Monoid M] [AddCommMonoid A] where
  linearize : M → A
  map_mul_of_commute : ∀ {x y : M}, Commute x y → linearize (x * y) = linearize x + linearize y

namespace FunctionalCalculusLinearization

variable {M A : Type*} [Monoid M] [AddCommMonoid A]

/-- Functional-calculus linearization on commuting products. -/
theorem map_mul_of_commute_apply (L : FunctionalCalculusLinearization M A) {x y : M}
    (hxy : Commute x y) :
    L.linearize (x * y) = L.linearize x + L.linearize y :=
  L.map_mul_of_commute hxy

end FunctionalCalculusLinearization

/--
Exact multiplicative-to-additive bridge: exact commutative descent followed by
exact additive linearization.
-/
structure ExactMultiplicativeToAdditiveBridge (M S A : Type*)
    [Monoid M] [CommMonoid S] [AddCommMonoid A] where
  toExactAbelianizingBridge : ExactAbelianizingBridge M S
  toAdditiveLinearization : AdditiveLinearization S A

namespace ExactMultiplicativeToAdditiveBridge

variable {M S A : Type*} [Monoid M] [CommMonoid S] [AddCommMonoid A]

/-- The additive invariant attached to the exact bridge. -/
def additiveInvariant (B : ExactMultiplicativeToAdditiveBridge M S A) : M → A :=
  fun x => B.toAdditiveLinearization.linearize (B.toExactAbelianizingBridge.character x)

/-- Exact descent plus exact linearization yields an additive law upstairs. -/
theorem additiveInvariant_mul (B : ExactMultiplicativeToAdditiveBridge M S A) (x y : M) :
    B.additiveInvariant (x * y) = B.additiveInvariant x + B.additiveInvariant y := by
  unfold additiveInvariant
  rw [ExactAbelianizingBridge.map_mul B.toExactAbelianizingBridge,
    AdditiveLinearization.map_mul_apply B.toAdditiveLinearization]

end ExactMultiplicativeToAdditiveBridge

/--
Defective multiplicative-to-additive bridge: defective descent followed by exact
additive linearization. The additive defect is the linearized descent defect.
-/
structure DefectiveMultiplicativeToAdditiveBridge (M S A : Type*)
    [Monoid M] [CommMonoid S] [AddCommMonoid A] where
  toDefectiveAbelianizingBridge : DefectiveAbelianizingBridge M S
  toAdditiveLinearization : AdditiveLinearization S A

namespace DefectiveMultiplicativeToAdditiveBridge

variable {M S A : Type*} [Monoid M] [CommMonoid S] [AddCommMonoid A]

/-- The additive invariant attached to the defective bridge. -/
def additiveInvariant (B : DefectiveMultiplicativeToAdditiveBridge M S A) : M → A :=
  fun x => B.toAdditiveLinearization.linearize (B.toDefectiveAbelianizingBridge.character x)

/-- Linearized obstruction to exact multiplicative descent. -/
def additiveDefect (B : DefectiveMultiplicativeToAdditiveBridge M S A) : M → M → A :=
  fun x y => B.toAdditiveLinearization.linearize (B.toDefectiveAbelianizingBridge.defect x y)

/--
Defective descent becomes additive after linearization, with the anomaly
recorded as an additive defect term.
-/
theorem additiveInvariant_mul
    (B : DefectiveMultiplicativeToAdditiveBridge M S A) (x y : M) :
    B.additiveInvariant (x * y) =
      B.additiveDefect x y + (B.additiveInvariant x + B.additiveInvariant y) := by
  unfold additiveInvariant additiveDefect
  rw [DefectiveAbelianizingBridge.map_mul B.toDefectiveAbelianizingBridge,
    AdditiveLinearization.map_mul_apply B.toAdditiveLinearization,
    AdditiveLinearization.map_mul_apply B.toAdditiveLinearization]

section AddCancel

variable {M S A : Type*} [Monoid M] [CommMonoid S] [AddCancelCommMonoid A]

/-- Associativity of the source product forces the linearized multiplicative
descent defect to satisfy the normalized additive 2-cocycle identity. The
cancellation hypothesis is needed because the additive target of the bridge
is otherwise only an `AddCommMonoid`. -/
theorem additiveDefect_cocycle
    (B : DefectiveMultiplicativeToAdditiveBridge M S A) (x y z : M) :
    B.additiveDefect x y + B.additiveDefect (x * y) z =
      B.additiveDefect y z + B.additiveDefect x (y * z) := by
  have hAssoc := congrArg B.additiveInvariant (mul_assoc x y z)
  rw [B.additiveInvariant_mul (x * y) z, B.additiveInvariant_mul x y,
    B.additiveInvariant_mul x (y * z), B.additiveInvariant_mul y z] at hAssoc
  have hCommon :
      (B.additiveDefect x y + B.additiveDefect (x * y) z) +
          (B.additiveInvariant x + B.additiveInvariant y + B.additiveInvariant z) =
        (B.additiveDefect y z + B.additiveDefect x (y * z)) +
          (B.additiveInvariant x + B.additiveInvariant y + B.additiveInvariant z) := by
    simpa only [add_assoc, add_left_comm, add_comm] using hAssoc
  exact add_right_cancel hCommon

end AddCancel

end DefectiveMultiplicativeToAdditiveBridge

/-! ### Additive defect of an unbundled map

This elementary layer is separate from `DefectiveAbelianizingBridge`: the latter
records a multiplicative defect on a monoid, while the following defect records
failure of additivity for a function between additive groups. -/

namespace AdditiveMapDefect

variable {R S : Type*} [Ring R] [Ring S]

/-- The additive defect of a function, with the convention
`f (a + b) - f a - f b`. -/
def mapAddDefect (f : R → S) (a b : R) : S := f (a + b) - f a - f b

/-- The additive defect satisfies the normalized 2-cocycle identity.  This
uses only the additive group structure and holds for every function `f`. -/
theorem mapAddDefect_cocycle (f : R → S) (a b c : R) :
    mapAddDefect f a b + mapAddDefect f (a + b) c =
      mapAddDefect f b c + mapAddDefect f a (b + c) := by
  unfold mapAddDefect
  rw [add_assoc]
  abel

/-- Vanishing of the additive defect at `(a,b)` is equivalent to additivity
at that pair. -/
theorem mapAddDefect_eq_zero_iff (f : R → S) (a b : R) :
    mapAddDefect f a b = 0 ↔ f (a + b) = f a + f b := by
  unfold mapAddDefect
  constructor
  · intro h
    have h' : f (a + b) - (f a + f b) = 0 := by
      calc
        f (a + b) - (f a + f b) = (f (a + b) - f a) - f b := by abel
        _ = 0 := h
    exact sub_eq_zero.mp h'
  · intro h
    rw [h]
    abel

/-- A ring equivalence has zero additive defect because it preserves addition. -/
theorem ringEquiv_mapAddDefect_eq_zero (e : R ≃+* S) (a b : R) :
    mapAddDefect (e : R → S) a b = 0 := by
  exact (mapAddDefect_eq_zero_iff (e : R → S) a b).2 (map_add e a b)

/-- Multiplicativity transports additive defect by left scaling, without a
commutativity assumption on either ring. -/
theorem mapAddDefect_mul_left (f : R → S)
    (hmul : ∀ x y, f (x * y) = f x * f y) (c a b : R) :
    mapAddDefect f (c * a) (c * b) = f c * mapAddDefect f a b := by
  unfold mapAddDefect
  rw [← mul_add, hmul, hmul, hmul, mul_sub, mul_sub]

/-- Multiplicativity transports additive defect by right scaling, without a
commutativity assumption on either ring. -/
theorem mapAddDefect_mul_right (f : R → S)
    (hmul : ∀ x y, f (x * y) = f x * f y) (a b c : R) :
    mapAddDefect f (a * c) (b * c) = mapAddDefect f a b * f c := by
  unfold mapAddDefect
  rw [← add_mul, hmul, hmul, hmul, sub_mul, sub_mul]

end AdditiveMapDefect

end InfoGeometry.Canonical
