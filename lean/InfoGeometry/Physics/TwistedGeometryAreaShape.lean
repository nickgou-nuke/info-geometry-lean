/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Area matching and shape matching in discrete twisted geometry

The link data used in twisted-geometry parametrizations include one area,
source and target face normals, and an angle. Equality of the two face areas
does not imply equality of the induced face shapes. For triangulations,
shape matching is an additional condition that selects the Regge sector.

This file formalizes the local algebraic distinction with planar triangles.
It does not formalize the global symplectomorphism with `T* SU(2)`, twistor
reduction, or the closure-reduced graph phase space.
-/

namespace InfoGeometry.Physics.TwistedGeometryAreaShape

/-- A triangle represented by three points `(a, b, c)` in an affine plane over `ℝ`. -/
local notation "PlaneTriangle" => (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- The oriented double area, computed as the determinant of two edge vectors. -/
def orientedDoubleArea (T : PlaneTriangle) : ℝ :=
  (T.2.1 0 - T.1 0) * (T.2.2 1 - T.1 1) -
    (T.2.1 1 - T.1 1) * (T.2.2 0 - T.1 0)

/-- Squared length of the edge from the first to the second point. -/
def firstEdgeLengthSq (T : PlaneTriangle) : ℝ :=
  (T.2.1 0 - T.1 0) ^ 2 + (T.2.1 1 - T.1 1) ^ 2

/-- A local planar shape-matching predicate: all three corresponding squared
side lengths agree. -/
def shapeMatched (T U : PlaneTriangle) : Prop :=
  firstEdgeLengthSq T = firstEdgeLengthSq U ∧
    ((T.2.2 0 - T.1 0) ^ 2 + (T.2.2 1 - T.1 1) ^ 2) =
      ((U.2.2 0 - U.1 0) ^ 2 + (U.2.2 1 - U.1 1) ^ 2) ∧
    ((T.2.2 0 - T.2.1 0) ^ 2 + (T.2.2 1 - T.2.1 1) ^ 2) =
      ((U.2.2 0 - U.2.1 0) ^ 2 + (U.2.2 1 - U.2.1 1) ^ 2)

/-- A right isosceles triangle with vertices `(0,0)`, `(2,0)`, `(0,2)`. -/
def triangleLeft : PlaneTriangle :=
  (![0, 0], ![2, 0], ![0, 2])

/-- A triangle with vertices `(0,0)`, `(4,0)`, `(1,1)`. -/
def triangleRight : PlaneTriangle :=
  (![0, 0], ![4, 0], ![1, 1])

/-- Equal (oriented) areas are strictly weaker than matching shapes. The two
triangles have oriented double area `4`, but their first side lengths squared
are `4` and `16`. Thus area matching alone does not impose Regge shape matching.
-/
theorem equal_area_does_not_force_shape_matching :
    orientedDoubleArea triangleLeft = orientedDoubleArea triangleRight ∧
      firstEdgeLengthSq triangleLeft ≠ firstEdgeLengthSq triangleRight := by
  constructor <;> norm_num [orientedDoubleArea, firstEdgeLengthSq,
    triangleLeft, triangleRight]

/-- The same distinction holds for ordinary unsigned area, since the example
has positive oriented area on both sides. -/
theorem equal_unsigned_area_does_not_force_shape_matching :
    |orientedDoubleArea triangleLeft| = |orientedDoubleArea triangleRight| ∧
      ¬ shapeMatched triangleLeft triangleRight := by
  constructor
  · norm_num [orientedDoubleArea, triangleLeft, triangleRight]
  · intro h
    exact (by norm_num [firstEdgeLengthSq, triangleLeft, triangleRight] :
      firstEdgeLengthSq triangleLeft ≠ firstEdgeLengthSq triangleRight) h.1

end InfoGeometry.Physics.TwistedGeometryAreaShape
