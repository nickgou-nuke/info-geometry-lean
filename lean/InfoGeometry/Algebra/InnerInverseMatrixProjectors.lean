/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false

/-!
# Matrix support projections from an inner inverse

For matrices over an arbitrary, possibly noncommutative ring, an inner-inverse
identity `L * G * L = L` makes `L * G` an idempotent. Its complement is also
idempotent and annihilates `L` on the right. No commutation hypothesis is
needed. The distinct left-annihilation orientation follows from the distinct
identity `L * L * G = L`.
-/

namespace InfoGeometry.Algebra.InnerInverseMatrixProjectors

universe u_V u_R

variable {V : Type u_V} [DecidableEq V] [Fintype V]
variable {R : Type u_R} [Ring R]

/-- The support projection candidate associated with `L` and its inner inverse `G`. -/
def supportProjection (L G : Matrix V V R) : Matrix V V R := L * G

/-- The complementary projection candidate `1 - L * G`. -/
def complementaryProjection (L G : Matrix V V R) : Matrix V V R := 1 - L * G

/-- An inner-inverse identity makes the support projection idempotent. -/
theorem supportProjection_idempotent (L G : Matrix V V R)
    (hinner : L * G * L = L) :
    supportProjection L G * supportProjection L G = supportProjection L G := by
  dsimp [supportProjection]
  rw [← Matrix.mul_assoc (L * G) L G, hinner]

/-- The support projection and its complement sum to the identity. -/
theorem supportProjection_add_complement (L G : Matrix V V R) :
    supportProjection L G + complementaryProjection L G = 1 := by
  dsimp [supportProjection, complementaryProjection]
  abel

/-- Under the inner-inverse identity, the complementary projection is idempotent. -/
theorem complementaryProjection_idempotent (L G : Matrix V V R)
    (hinner : L * G * L = L) :
    complementaryProjection L G * complementaryProjection L G =
      complementaryProjection L G := by
  dsimp [complementaryProjection]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [← Matrix.mul_assoc (L * G) L G, hinner]
  abel

/-- The complementary projection annihilates `L` on the right. -/
theorem complementaryProjection_mul_operator_eq_zero (L G : Matrix V V R)
    (hinner : L * G * L = L) :
    complementaryProjection L G * L = 0 := by
  dsimp [complementaryProjection]
  rw [Matrix.sub_mul, Matrix.one_mul, hinner, sub_self]

/-- The complementary projection annihilates `L` on the left when the left-oriented
inner-inverse identity `L * L * G = L` holds. -/
theorem operator_mul_complementaryProjection_eq_zero (L G : Matrix V V R)
    (hinner : L * L * G = L) :
    L * complementaryProjection L G = 0 := by
  dsimp [complementaryProjection]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc L L G, hinner, sub_self]

end InfoGeometry.Algebra.InnerInverseMatrixProjectors
