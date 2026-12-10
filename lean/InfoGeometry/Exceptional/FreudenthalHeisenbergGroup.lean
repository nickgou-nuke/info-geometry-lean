/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Exceptional.FreudenthalChargeLinear
import InfoGeometry.Exceptional.FreudenthalSymplecticContactGrading
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false

/-!
# Group law of the Freudenthal Heisenberg sector

The alternating Freudenthal form defines a genuine two-step nilpotent group
on charge and central coordinates. This is the group integrating the
Freudenthal Heisenberg Lie algebra. Its central coordinate is internal to
this carrier; no identification with spacetime translations is asserted.
-/

namespace InfoGeometry.Exceptional.Freudenthal

noncomputable section

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
variable (D : CubicJordanDatum J)

/-- Charge and central coordinates with the Heisenberg group law. -/
structure HeisenbergGroupElement (D : CubicJordanDatum J) where
  charge : FreudenthalCharge J
  center : ℝ

namespace HeisenbergGroupElement

/-- Inclusion of the group carrier into the positive contact nilradical
`g₊₁ ⊕ g₊₂`. -/
def toPositiveContact (X : HeisenbergGroupElement D) : FiveGradedCarrier D :=
  injChargePlus D X.charge + genEplus D X.center

@[simp] theorem toPositiveContact_charge (X : HeisenbergGroupElement D) :
    (toPositiveContact D X).plus1 = X.charge := by
  simp [toPositiveContact, injChargePlus, genEplus]

@[simp] theorem toPositiveContact_center (X : HeisenbergGroupElement D) :
    (toPositiveContact D X).plus2 = X.center := by
  simp [toPositiveContact, injChargePlus, genEplus]

instance : Mul (HeisenbergGroupElement D) where
  mul X Y :=
    ⟨X.charge + Y.charge,
      X.center + Y.center + FreudenthalCharge.symplecticForm D X.charge Y.charge⟩

instance : One (HeisenbergGroupElement D) := ⟨⟨0, 0⟩⟩

instance : Inhabited (HeisenbergGroupElement D) := ⟨⟨0, 0⟩⟩

instance : Inv (HeisenbergGroupElement D) where
  inv X := ⟨-X.charge, -X.center⟩

@[ext]
theorem ext (X Y : HeisenbergGroupElement D)
    (hcharge : X.charge = Y.charge) (hcenter : X.center = Y.center) : X = Y := by
  cases X
  cases Y
  dsimp only at hcharge hcenter
  subst hcharge
  subst hcenter
  rfl

@[simp] theorem charge_mul (X Y : HeisenbergGroupElement D) :
    (X * Y).charge = X.charge + Y.charge := rfl

@[simp] theorem center_mul (X Y : HeisenbergGroupElement D) :
    (X * Y).center = X.center + Y.center +
      FreudenthalCharge.symplecticForm D X.charge Y.charge := rfl

@[simp] theorem charge_one : (1 : HeisenbergGroupElement D).charge = 0 := rfl
@[simp] theorem center_one : (1 : HeisenbergGroupElement D).center = 0 := rfl
@[simp] theorem charge_inv (X : HeisenbergGroupElement D) :
    X⁻¹.charge = -X.charge := rfl
@[simp] theorem center_inv (X : HeisenbergGroupElement D) :
    X⁻¹.center = -X.center := rfl

theorem mul_assoc (X Y Z : HeisenbergGroupElement D) :
    (X * Y) * Z = X * (Y * Z) := by
  apply ext
  · simp [add_assoc]
  · simp only [center_mul, charge_mul,
      symplecticForm_add_left,
      symplecticForm_add_right]
    ring

theorem one_mul (X : HeisenbergGroupElement D) : 1 * X = X := by
  apply ext
  · simp
  · simp [symplecticForm_zero_left]

theorem mul_one (X : HeisenbergGroupElement D) : X * 1 = X := by
  apply ext
  · simp
  · simp [symplecticForm_zero_right]

theorem inv_mul (X : HeisenbergGroupElement D) : X⁻¹ * X = 1 := by
  apply ext
  · simp
  · simp [symplecticForm_neg_left]

theorem mul_inv (X : HeisenbergGroupElement D) : X * X⁻¹ = 1 := by
  apply ext
  · simp
  · simp [symplecticForm_neg_right]

noncomputable instance : Group (HeisenbergGroupElement D) :=
  Group.ofLeftAxioms (fun X Y Z => mul_assoc D X Y Z)
    (one_mul D) (inv_mul D)

/-- The commutator is central and its coordinate is twice the alternating
Freudenthal pairing, with the convention fixed by the displayed group law. -/
theorem commutator_center (X Y : HeisenbergGroupElement D) :
    (X * Y * X⁻¹ * Y⁻¹).center =
      2 * FreudenthalCharge.symplecticForm D X.charge Y.charge := by
  simp only [center_mul, charge_mul, charge_inv, center_inv,
    symplecticForm_add_left,
    symplecticForm_neg_left,
    symplecticForm_neg_right]
  rw [FreudenthalCharge.symplectic_form_skew D Y.charge X.charge]
  simp only [FreudenthalCharge.symplectic_form_alternating]
  ring

@[simp] theorem commutator_charge (X Y : HeisenbergGroupElement D) :
    (X * Y * X⁻¹ * Y⁻¹).charge = 0 := by
  simp

/-- Commutators land in the central one-dimensional subgroup. -/
theorem commutator_eq_center (X Y : HeisenbergGroupElement D) :
    X * Y * X⁻¹ * Y⁻¹ =
      ⟨0, 2 * FreudenthalCharge.symplecticForm D X.charge Y.charge⟩ := by
  apply ext
  · exact commutator_charge D X Y
  · exact commutator_center D X Y

/-- The group commutator maps to the Lie bracket in the positive contact
nilradical. This identifies the derived central direction with the already
defined contact bracket, without identifying it with spacetime momentum. -/
theorem commutator_to_positive_contact (X Y : HeisenbergGroupElement D) :
    toPositiveContact D (X * Y * X⁻¹ * Y⁻¹) =
      ⁅toPositiveContact D X, toPositiveContact D Y⁆ := by
  rw [commutator_eq_center]
  apply FiveGradedCarrier.ext <;>
    simp [toPositiveContact, symplecticContact_lieBracket_eq,
      symplecticContactBracket, injChargePlus, genEplus]

/-- Every element with zero charge is central in the Heisenberg group. -/
theorem zeroCharge_commutes (t : ℝ) (X : HeisenbergGroupElement D) :
    (⟨0, t⟩ : HeisenbergGroupElement D) * X =
      X * (⟨0, t⟩ : HeisenbergGroupElement D) := by
  apply ext
  · simp
  · simp
    ring

/-- The Heisenberg product is exactly the two-step BCH product of the
positive contact nilradical: `x ⋆ y = x + y + ½[x,y]`. -/
theorem mul_eq_positive_contact_BCH (X Y : HeisenbergGroupElement D) :
    toPositiveContact D (X * Y) =
      toPositiveContact D X + toPositiveContact D Y +
        (1 / 2 : ℝ) • ⁅toPositiveContact D X, toPositiveContact D Y⁆ := by
  apply FiveGradedCarrier.ext <;>
    simp [toPositiveContact, symplecticContact_lieBracket_eq,
      symplecticContactBracket, injChargePlus, genEplus]

end HeisenbergGroupElement

/-! ## Symmetric BCH normalization

`HeisenbergGroupElement` uses the full alternating form as its cocycle, so its
group commutator is twice the Freudenthal pairing. The BCH normalization uses
half the pairing. Distinct carriers keep this normalization explicit.
-/

/-- Charge and central coordinates with the symmetric BCH cocycle `(1 / 2) * Ω`. -/
structure BCHHeisenbergGroupElement (D : CubicJordanDatum J) where
  charge : FreudenthalCharge J
  center : ℝ

namespace BCHHeisenbergGroupElement

instance : Mul (BCHHeisenbergGroupElement D) where
  mul X Y :=
    ⟨X.charge + Y.charge,
      X.center + Y.center +
        (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D X.charge Y.charge⟩

instance : One (BCHHeisenbergGroupElement D) := ⟨⟨0, 0⟩⟩

instance : Inhabited (BCHHeisenbergGroupElement D) := ⟨⟨0, 0⟩⟩

instance : Inv (BCHHeisenbergGroupElement D) where
  inv X := ⟨-X.charge, -X.center⟩

@[ext] theorem ext (X Y : BCHHeisenbergGroupElement D)
    (hcharge : X.charge = Y.charge) (hcenter : X.center = Y.center) : X = Y := by
  cases X
  cases Y
  dsimp only at hcharge hcenter
  subst hcharge
  subst hcenter
  rfl

@[simp] theorem center_mul (X Y : BCHHeisenbergGroupElement D) :
    (X * Y).center = X.center + Y.center +
      (1 / 2 : ℝ) * FreudenthalCharge.symplecticForm D X.charge Y.charge := rfl

@[simp] theorem charge_mul (X Y : BCHHeisenbergGroupElement D) :
    (X * Y).charge = X.charge + Y.charge := rfl

@[simp] theorem charge_one : (1 : BCHHeisenbergGroupElement D).charge = 0 := rfl
@[simp] theorem center_one : (1 : BCHHeisenbergGroupElement D).center = 0 := rfl
@[simp] theorem charge_inv (X : BCHHeisenbergGroupElement D) :
    X⁻¹.charge = -X.charge := rfl
@[simp] theorem center_inv (X : BCHHeisenbergGroupElement D) :
    X⁻¹.center = -X.center := rfl

theorem mul_assoc (X Y Z : BCHHeisenbergGroupElement D) :
    (X * Y) * Z = X * (Y * Z) := by
  apply ext
  · change X.charge + Y.charge + Z.charge = X.charge + (Y.charge + Z.charge)
    exact add_assoc _ _ _
  · simp only [center_mul, charge_mul, symplecticForm_add_left, symplecticForm_add_right]
    ring

theorem one_mul (X : BCHHeisenbergGroupElement D) : 1 * X = X := by
  apply ext
  · simp
  · simp [symplecticForm_zero_left]

theorem mul_one (X : BCHHeisenbergGroupElement D) : X * 1 = X := by
  apply ext
  · simp
  · simp [symplecticForm_zero_right]

theorem inv_mul (X : BCHHeisenbergGroupElement D) : X⁻¹ * X = 1 := by
  apply ext
  · simp
  · simp [symplecticForm_neg_left]

theorem mul_inv (X : BCHHeisenbergGroupElement D) : X * X⁻¹ = 1 := by
  apply ext
  · simp
  · simp [symplecticForm_neg_right]

noncomputable instance : Group (BCHHeisenbergGroupElement D) :=
  Group.ofLeftAxioms (fun X Y Z => mul_assoc D X Y Z)
    (one_mul D) (inv_mul D)

/-- Under this half-form cocycle, the group commutator is exactly Ω. -/
theorem commutator_center (X Y : BCHHeisenbergGroupElement D) :
    (X * Y * X⁻¹ * Y⁻¹).center =
      FreudenthalCharge.symplecticForm D X.charge Y.charge := by
  simp only [center_mul, charge_mul, charge_inv, center_inv,
    symplecticForm_add_left, symplecticForm_neg_left, symplecticForm_neg_right]
  rw [FreudenthalCharge.symplectic_form_skew D Y.charge X.charge]
  simp only [FreudenthalCharge.symplectic_form_alternating]
  ring

@[simp] theorem commutator_charge (X Y : BCHHeisenbergGroupElement D) :
    (X * Y * X⁻¹ * Y⁻¹).charge = 0 := by
  change ((X.charge + Y.charge + -X.charge) + -Y.charge) = 0
  abel

theorem commutator_eq_center (X Y : BCHHeisenbergGroupElement D) :
    X * Y * X⁻¹ * Y⁻¹ =
      ⟨0, FreudenthalCharge.symplecticForm D X.charge Y.charge⟩ := by
  apply ext
  · exact commutator_charge D X Y
  · exact commutator_center D X Y

/-- The normalized BCH group and the full-cocycle group are isomorphic by
doubling the central coordinate. -/
def toUnscaled : BCHHeisenbergGroupElement D →* HeisenbergGroupElement D where
  toFun X := ⟨X.charge, 2 * X.center⟩
  map_one' := by
    apply HeisenbergGroupElement.ext
    · rfl
    · simp
  map_mul' X Y := by
    apply HeisenbergGroupElement.ext
    · rfl
    · simp only [center_mul, HeisenbergGroupElement.center_mul]
      ring

theorem toUnscaled_bijective : Function.Bijective (toUnscaled D) := by
  constructor
  · intro X Y h
    apply ext
    · exact congrArg HeisenbergGroupElement.charge h
    · have hc := congrArg HeisenbergGroupElement.center h
      dsimp [toUnscaled] at hc
      linarith
  · intro Y
    refine ⟨⟨Y.charge, Y.center / 2⟩, ?_⟩
    apply HeisenbergGroupElement.ext
    · rfl
    · dsimp [toUnscaled]
      ring

noncomputable def toUnscaledEquiv :
    BCHHeisenbergGroupElement D ≃* HeisenbergGroupElement D :=
  MulEquiv.ofBijective (toUnscaled D) (toUnscaled_bijective D)

end BCHHeisenbergGroupElement
end
end InfoGeometry.Exceptional.Freudenthal
