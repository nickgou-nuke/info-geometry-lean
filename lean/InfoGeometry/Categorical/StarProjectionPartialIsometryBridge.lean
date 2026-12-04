/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.Categorical.PartialIsometryGroupoid

/-!
# Unitary conjugacy implies Murray–von Neumann equivalence

The unitary action groupoid and the supported partial-isometry groupoid encode
different equivalence relations.  This bridge sends a unitary conjugacy arrow
from `p` to `q` to the actual partial isometry `u * p` with initial support
`p` and final support `q`.  The converse is not asserted.
-/

namespace InfoGeometry.Categorical.StarProjectionPartialIsometryBridge

open CategoryTheory

variable {B : Type*} [Ring B] [StarRing B]

/-- A unitary-action arrow determines a partial-isometry arrow between the
same star-projection objects. -/
def arrowOfUnitary
    {p q : InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid.ActionGroupoid B}
    (f : p ⟶ q) :
    InfoGeometry.Categorical.PartialIsometryGroupoid.Arrow p.back q.back := by
  let u : unitary B := f.hom
  refine {
    val := (u : B) * (p.back : B)
    partial_isometry := ?_
    source_eq := ?_
    range_eq := ?_ }
  · have hp := p.back.property
    have hu := Unitary.coe_star_mul_self u
    change ((u : B) * (p.back : B)) *
      star ((u : B) * (p.back : B)) *
      ((u : B) * (p.back : B)) = _
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    calc
      ((u : B) * (p.back : B)) * ((p.back : B) * star (u : B)) *
          ((u : B) * (p.back : B)) =
          (u : B) * ((p.back : B) * (p.back : B)) * star (u : B) *
            (u : B) * (p.back : B) := by noncomm_ring
      _ = (u : B) * (p.back : B) * star (u : B) *
            (u : B) * (p.back : B) := by rw [hp.isIdempotentElem.eq]
      _ = (u : B) * (p.back : B) *
            (star (u : B) * (u : B)) * (p.back : B) := by noncomm_ring
      _ = (u : B) * (p.back : B) * 1 * (p.back : B) := by rw [hu]
      _ = (u : B) * (p.back : B) := by
            simp [mul_assoc, hp.isIdempotentElem.eq]
  · have hp := p.back.property
    change star ((u : B) * (p.back : B)) *
      ((u : B) * (p.back : B)) = (p.back : B)
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    calc
      (p.back : B) * star (u : B) * ((u : B) * (p.back : B)) =
          (p.back : B) * (star (u : B) * (u : B)) * (p.back : B) := by
            noncomm_ring
      _ = (p.back : B) * (p.back : B) := by
            simp
      _ = (p.back : B) := hp.isIdempotentElem.eq
  · have hp := p.back.property
    change ((u : B) * (p.back : B)) *
      star ((u : B) * (p.back : B)) = (q.back : B)
    rw [star_mul, hp.isSelfAdjoint.star_eq]
    have hval := f.map_val
    change u • p.back = q.back at hval
    have hmap : (u : B) * (p.back : B) * star (u : B) = (q.back : B) :=
      congrArg Subtype.val hval
    simpa [mul_assoc, hp.isIdempotentElem.eq] using hmap

/-- The unitary action groupoid maps to the partial-isometry groupoid by
`u : p → u p u*` ↦ `u p`.  This is a functor: the supported partial
isometries compose to the product of the corresponding unitaries on the
initial support. -/
def unitaryActionToPartialIsometry :
    InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid.ActionGroupoid B ⥤
      InfoGeometry.Categorical.PartialIsometryGroupoid.Projection B where
  obj p := p.back
  map f := arrowOfUnitary f
  map_id p := by
    apply InfoGeometry.Categorical.PartialIsometryGroupoid.Arrow.ext
    change (1 : B) * (p.back : B) = (p.back : B)
    simp
  map_comp := by
    intro x y z f g
    apply InfoGeometry.Categorical.PartialIsometryGroupoid.Arrow.ext
    let u : unitary B := f.hom
    let v : unitary B := g.hom
    have hq : (y.back : B) = (u : B) * (x.back : B) * star (u : B) := by
      have hval := f.map_val
      change u • x.back = y.back at hval
      exact congrArg Subtype.val hval.symm
    change ((v * u : unitary B) : B) * (x.back : B) =
      ((v : B) * (y.back : B)) * ((u : B) * (x.back : B))
    rw [hq]
    have hunit : star (u : B) * (u : B) = 1 := Unitary.coe_star_mul_self u
    have hcore : (x.back : B) *
        (star (u : B) * ((u : B) * (x.back : B))) = (x.back : B) := by
      calc
        (x.back : B) * (star (u : B) * ((u : B) * (x.back : B))) =
            (x.back : B) * ((star (u : B) * (u : B)) * (x.back : B)) := by
              noncomm_ring
        _ = (x.back : B) * (1 * (x.back : B)) := by rw [hunit]
        _ = (x.back : B) := by
              simp [x.back.property.isIdempotentElem.eq]
    calc
      ((v * u : unitary B) : B) * (x.back : B) =
          (v : B) * (u : B) *
            ((x.back : B) * (star (u : B) * ((u : B) * (x.back : B)))) := by
              rw [hcore]
              rfl
      _ = ((v : B) * ((u : B) * (x.back : B) * star (u : B))) *
            ((u : B) * (x.back : B)) := by noncomm_ring

end InfoGeometry.Categorical.StarProjectionPartialIsometryBridge

#print axioms InfoGeometry.Categorical.StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
