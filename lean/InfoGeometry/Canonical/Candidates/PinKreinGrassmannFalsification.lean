/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# F23–F24: fixed points and order defect in Krein inversion

These are ring-theoretic identities for units. They do not assert positivity,
projector complementarity, or a Pin action on a Grassmannian.
-/

namespace PinKreinGrassmannFalsification

variable {A : Type*} [Ring A] [StarRing A]

/-- The scalar Krein norm in the diagonal convention `diag(1, -Ω)`. -/
def kreinNorm (z Ω : A) : A := star z * z - Ω

/-- The chart inversion appearing in the Krein complement map. -/
def kreinInversion (z : Aˣ) (Ω : A) : A := star ((z⁻¹ : Aˣ) : A) * Ω

/-- Fixed points of `z ↦ (z⋆)⁻¹ Ω` are exactly the zero locus of
`z⋆ z - Ω`, with no commutativity assumption. -/
theorem complement_fixed_point_iff_norm_zero (z : Aˣ) (Ω : A) :
    kreinInversion z Ω = (z : A) ↔ kreinNorm (z : A) Ω = 0 := by
  have hcancel₁ : star (z : A) * star ((z⁻¹ : Aˣ) : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hcancel₂ : star ((z⁻¹ : Aˣ) : A) * star (z : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  constructor
  · intro hfix
    have hnorm : star (z : A) * (z : A) = Ω := by
      calc
        star (z : A) * (z : A) = star (z : A) * (star ((z⁻¹ : Aˣ) : A) * Ω) := by
          rw [← hfix, kreinInversion]
        _ = (star (z : A) * star ((z⁻¹ : Aˣ) : A)) * Ω := by rw [← mul_assoc]
        _ = Ω := by rw [hcancel₁, one_mul]
    exact sub_eq_zero.mpr hnorm
  · intro hzero
    have hnorm : star (z : A) * (z : A) = Ω := sub_eq_zero.mp hzero
    calc
      kreinInversion z Ω = star ((z⁻¹ : Aˣ) : A) * (star (z : A) * (z : A)) := by
        rw [hnorm]
        rfl
      _ = (star ((z⁻¹ : Aˣ) : A) * star (z : A)) * (z : A) := by
        rw [← mul_assoc]
      _ = (z : A) := by rw [hcancel₂, one_mul]

/-- An invertible Krein norm rules out fixed points, in every nontrivial ring. -/
theorem no_fixed_point_when_norm_is_unit [Nontrivial A] (z : Aˣ) (Ω : A)
    (hnorm : IsUnit (kreinNorm (z : A) Ω)) :
    kreinInversion z Ω ≠ (z : A) := by
  intro hfix
  have hzero : kreinNorm (z : A) Ω = 0 :=
    (complement_fixed_point_iff_norm_zero z Ω).mp hfix
  rcases hnorm with ⟨u, hu⟩
  have hu0 : (u : A) = 0 := hu.trans hzero
  have h01 : (0 : A) = 1 := by
    simpa [hu0] using u.val_inv
  exact zero_ne_one h01

/-- The reversed candidate `Ω (z⋆)⁻¹` has this exact Krein-norm defect.
It vanishes precisely when the displayed commutator contribution vanishes. -/
theorem reversed_krein_complement_orthog_defect (z : Aˣ) (Ω : A) :
    star (z : A) * (Ω * star ((z⁻¹ : Aˣ) : A)) - Ω =
      (star (z : A) * Ω - Ω * star (z : A)) * star ((z⁻¹ : Aˣ) : A) := by
  have hcancel : star (z : A) * star ((z⁻¹ : Aˣ) : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  calc
    star (z : A) * (Ω * star ((z⁻¹ : Aˣ) : A)) - Ω =
        star (z : A) * Ω * star ((z⁻¹ : Aˣ) : A) - Ω *
          (star (z : A) * star ((z⁻¹ : Aˣ) : A)) := by
            rw [hcancel]
            noncomm_ring
    _ = (star (z : A) * Ω - Ω * star (z : A)) * star ((z⁻¹ : Aˣ) : A) := by
          noncomm_ring

end PinKreinGrassmannFalsification
