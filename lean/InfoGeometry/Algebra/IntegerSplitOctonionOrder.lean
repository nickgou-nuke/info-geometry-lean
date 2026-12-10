/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornVectorMatrix
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Zorn Integer Order (Split Octonions over ℤ)

The standard coordinates are integral without a half-integer enlargement.
Maximality among finitely generated orders and self-duality of the rational
image are proved in ZornDualLattice.
-/

namespace InfoGeometry.Algebra

/-- The integer points of the split Zorn composition algebra. -/
abbrev ZornIntegerMatrix := ZornVectorMatrix ℤ

namespace ZornIntegerMatrix

/-- Additive form of the existing coordinate map. The codomain is the tuple
used by the four-hyperbolic-plane chart in IntegralZornII44Bridge. -/
def coordAddEquiv :
    ZornIntegerMatrix ≃+ (ℤ × (Fin 3 → ℤ) × (Fin 3 → ℤ) × ℤ) :=
  { ZornVectorMatrix.coordEquiv with map_add' := fun _ _ => rfl }

/-- The tuple expression is the quadratic refinement in the integral chart. -/
theorem coordAddEquiv_norm (X : ZornIntegerMatrix) :
    (coordAddEquiv X).1 * (coordAddEquiv X).2.2.2 -
      ∑ i, (coordAddEquiv X).2.1 i * (coordAddEquiv X).2.2.1 i =
        ZornVectorMatrix.norm X := rfl

/-- The norm of a Zorn integer matrix is strictly an integer. -/
theorem norm_is_int (X : ZornIntegerMatrix) : 
  ZornVectorMatrix.norm X = X.a * X.b - ZornVec3.dot X.v X.w := rfl

/-- The trace of a Zorn integer matrix is strictly an integer. -/
theorem trace_is_int (X : ZornIntegerMatrix) : 
  ZornVectorMatrix.trace X = X.a + X.b := rfl

/-- Norm multiplicativity for the integer Zorn matrices. 
    This establishes it as a composition algebra over ℤ. -/
theorem norm_mul (X Y : ZornIntegerMatrix) : 
  ZornVectorMatrix.norm (ZornVectorMatrix.mul X Y) = 
  ZornVectorMatrix.norm X * ZornVectorMatrix.norm Y := 
ZornVectorMatrix.norm_mul X Y

/-- The identity element has norm 1. -/
theorem norm_one : 
  ZornVectorMatrix.norm (ZornVectorMatrix.one : ZornIntegerMatrix) = 1 := by
  simp [ZornVectorMatrix.norm, ZornVectorMatrix.one, ZornVec3.dot]

/-- The zero element has norm 0. -/
theorem norm_zero : 
  ZornVectorMatrix.norm (ZornVectorMatrix.zero : ZornIntegerMatrix) = 0 := by
  simp [ZornVectorMatrix.norm, ZornVectorMatrix.zero, ZornVec3.dot]

/-- The norm form is a quadratic form over ℤ. 
    Here we demonstrate the scaling property. -/
theorem norm_smul (z : ℤ) (X : ZornIntegerMatrix) :
  ZornVectorMatrix.norm (ZornVectorMatrix.smul z X) = z^2 * ZornVectorMatrix.norm X := by
  simp [ZornVectorMatrix.norm, ZornVectorMatrix.smul, ZornVec3.dot_eq_sum_coords]
  ring

/-- Coordinate extension of the existing integral carrier. No denominators
are used. In particular this defines the ordinary rational Zorn lattice. -/
def cast (R : Type*) [CommRing R] : ZornIntegerMatrix →+ ZornVectorMatrix R where
  toFun X := ⟨X.a, fun i => X.v i, fun i => X.w i, X.b⟩
  map_zero' := by ext i <;> simp
  map_add' X Y := by ext i <;> simp

theorem cast_injective (R : Type*) [CommRing R] [CharZero R] :
    Function.Injective (cast R) := by
  intro X Y h
  ext i
  · exact Int.cast_injective (α := R) (congrArg ZornVectorMatrix.a h)
  · exact Int.cast_injective (α := R) (congrArg (fun T => T.v i) h)
  · exact Int.cast_injective (α := R) (congrArg (fun T => T.w i) h)
  · exact Int.cast_injective (α := R) (congrArg ZornVectorMatrix.b h)

theorem cast_norm (R : Type*) [CommRing R] (X : ZornIntegerMatrix) :
    ZornVectorMatrix.norm (cast R X) = ((ZornVectorMatrix.norm X : ℤ) : R) := by
  simp [cast, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]

theorem cast_mul (R : Type*) [CommRing R] (X Y : ZornIntegerMatrix) :
    cast R (ZornVectorMatrix.mul X Y) = ZornVectorMatrix.mul (cast R X) (cast R Y) := by
  ext i <;> (try fin_cases i) <;>
    simp [cast, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]

end ZornIntegerMatrix

end InfoGeometry.Algebra
