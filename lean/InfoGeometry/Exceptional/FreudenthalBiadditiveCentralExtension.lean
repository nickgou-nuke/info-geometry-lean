/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.BiadditiveCentralExtension
import InfoGeometry.Exceptional.FreudenthalHeisenbergGroup
import InfoGeometry.Exceptional.FreudenthalChargeLinear

set_option autoImplicit false

/-!
# Generic cocycles specialized to the Freudenthal charge carrier

The Freudenthal symplectic form is biadditive. Its half-form cocycle is used
to instantiate the generic central-extension construction and compare it with
the existing BCH carrier. This is a carrier identification inside the real
Freudenthal module; it does not identify its one-dimensional center with
spacetime momentum. The equivalence and exact commutator formula are checked
by the dedicated audit module.
-/

namespace InfoGeometry.Exceptional.Freudenthal

noncomputable section

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
variable (D : CubicJordanDatum J)

/-- The Freudenthal BCH cocycle `(Q,Q') ↦ (1/2) Ω(Q,Q')`, packaged as a
nested additive homomorphism for the generic extension owner. -/
def freudenthalHalfCocycle :
    FreudenthalCharge J →+ FreudenthalCharge J →+ ℝ where
  toFun Q :=
    { toFun := fun Q' =>
        (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D Q Q'
      map_zero' := by simp
      map_add' := by
        intro Q₁ Q₂
        rw [symplecticForm_add_right D Q Q₁ Q₂]
        ring }
  map_zero' := by
    ext Q
    simp
  map_add' := by
    intro Q₁ Q₂
    ext Q
    change (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D (Q₁ + Q₂) Q =
      (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D Q₁ Q +
        (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D Q₂ Q
    rw [symplecticForm_add_left D Q₁ Q₂ Q]
    ring

/-- The generic extension carrier with the Freudenthal half-form cocycle is
multiplicatively equivalent to the repository's existing BCH carrier. -/
def genericFreudenthalBCHEquiv :
    InfoGeometry.Algebra.BiadditiveCentralExtension.Element
        (freudenthalHalfCocycle D) ≃*
      BCHHeisenbergGroupElement D where
  toFun X := ⟨X.base, X.center⟩
  invFun X := ⟨X.charge, X.center⟩
  left_inv X := by cases X; rfl
  right_inv X := by cases X; rfl
  map_mul' X Y := by
    apply BCHHeisenbergGroupElement.ext
    · rfl
    · rfl

/-- The generic half-form extension's commutator is exactly the Freudenthal
symplectic form, rather than twice that form. -/
theorem genericFreudenthal_commutator_center
    (X Y : InfoGeometry.Algebra.BiadditiveCentralExtension.Element
      (freudenthalHalfCocycle D)) :
    (X * Y * X⁻¹ * Y⁻¹).center =
      FreudenthalCharge.symplecticForm D X.base Y.base := by
  rw [InfoGeometry.Algebra.BiadditiveCentralExtension.Element.commutator_center]
  dsimp [freudenthalHalfCocycle]
  rw [FreudenthalCharge.symplectic_form_skew D Y.base X.base]
  ring

end
end InfoGeometry.Exceptional.Freudenthal
