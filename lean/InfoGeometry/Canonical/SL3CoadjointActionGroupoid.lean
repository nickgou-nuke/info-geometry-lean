/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.CartanSouriauActionGroupoid
import InfoGeometry.Canonical.ArnoldSDiffSouriauCoadjointAndSpectralBridge
set_option autoImplicit false

/-!
# The matrix conjugation action groupoid of `SL(3, ℝ)`

The trace-pairing owner identifies matrix representatives of `sl(3, ℝ)`
coadjoint data, while the Souriau owner supplies a native action groupoid for
affine actions.  This file instantiates that groupoid for the conjugation
action of `SL(3, ℝ)` on its matrix carrier.  Its arrows are actual group
elements and its objects are matrices.  It does not identify this carrier
with the four-vector Zorn incidence space or claim a smooth groupoid on
`SDiff`.
-/

namespace InfoGeometry.Canonical.SL3CoadjointActionGroupoid

open InfoGeometry.Algebraic.CartanSouriauAffineCocycle

@[reducible] def SL3 := Matrix.SpecialLinearGroup (Fin 3) ℝ
@[reducible] def Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Conjugation by an element of `SL(3, ℝ)` as an additive endomorphism of
the matrix carrier. -/
def conjugation (g : SL3) : Mat3 →+ Mat3 where
  toFun M := g.1 * M * g⁻¹.1
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

/-- The untwisted affine cocycle datum for the conjugation action. -/
def conjugationDatum : Datum (G := SL3) (M := Mat3) where
  dualAction := conjugation
  dualAction_one := by
    ext M
    simp [conjugation]
  dualAction_mul g h := by
    ext M
    simp [conjugation, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  theta _ := 0
  theta_one := rfl
  theta_mul _ _ := by simp [conjugation]

local instance : MulAction SL3 Mat3 := affineMulAction conjugationDatum

/-- Every group element gives an arrow from a matrix to its conjugate in the
native action groupoid. -/
def conjugationArrow (g : SL3) (M : Mat3) :
    affineActionObject conjugationDatum M ⟶
      affineActionObject conjugationDatum (g.1 * M * g⁻¹.1) := by
  letI := affineMulAction conjugationDatum
  exact ⟨g, by
    change affineAction conjugationDatum g M = g.1 * M * g⁻¹.1
    simp [affineAction, conjugationDatum, conjugation]⟩

/-- Two matrices are connected by an action-groupoid arrow exactly when one
is a conjugate of the other. -/
theorem nonempty_hom_iff_conjugate (M N : Mat3) :
    Nonempty (affineActionObject conjugationDatum M ⟶
      affineActionObject conjugationDatum N) ↔
      ∃ g : SL3, g.1 * M * g⁻¹.1 = N := by
  simpa [conjugationDatum, conjugation, affineAction] using
    (affineActionGroupoid_nonempty_hom_iff conjugationDatum M N)

end InfoGeometry.Canonical.SL3CoadjointActionGroupoid
