/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.AssociativeGaugeConnection
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Commute.Defs

/-!
# Integer-weight scalar gauge connections

Scalar sections have a commutative coefficient algebra, while their
directional differential operators are actual linear endomorphisms. The
character `(u,v) ↦ u^p v^q` derives the inhomogeneous connection term for
both integer weights. No commutation of different derivative directions is
assumed. Specializing the two units to a gauge function and its conjugate
gives the algebraic spin-boost weighting rule, without claiming a global
GHP bundle or a spherical eth operator.
-/

noncomputable section

namespace InfoGeometry.Geometry.SpinBoostWeightedConnection

open InfoGeometry.Geometry.AssociativeGaugeConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The two integer weights define a native character of the unit torus. -/
def weightCharacter (p q : ℤ) : Aˣ × Aˣ →* Aˣ where
  toFun uv := uv.1 ^ p * uv.2 ^ q
  map_one' := by simp
  map_mul' u v := by
    change (u.1 * v.1) ^ p * (u.2 * v.2) ^ q =
      (u.1 ^ p * u.2 ^ q) * (v.1 ^ p * v.2 ^ q)
    simp only [mul_zpow]
    ac_rfl

@[simp] theorem weightCharacter_apply (p q : ℤ) (u v : Aˣ) :
    weightCharacter p q (u, v) = u ^ p * v ^ q := rfl

private theorem derivative_one (D : Module.End R A) (hD : IsLeibniz D) :
    D 1 = 0 := by
  have h : D 1 = D 1 + D 1 := by simpa using hD 1 1
  exact add_eq_left.mp h.symm

/-- In a commutative coefficient algebra, the logarithmic derivative is an
additive character of units. Its product law is proved from Leibniz. -/
def logarithmicUnitHom (D : Module.End R A) (hD : IsLeibniz D) :
    Aˣ →* Multiplicative A where
  toFun u := Multiplicative.ofAdd (D (u : A) * (↑u⁻¹ : A))
  map_one' := by
    change D (1 : A) * 1 = 0
    rw [derivative_one D hD, zero_mul]
  map_mul' u v := by
    change D (↑(u * v) : A) * (↑((u * v)⁻¹) : A) =
      D (u : A) * (↑u⁻¹ : A) + D (v : A) * (↑v⁻¹ : A)
    rw [Units.val_mul, mul_inv_rev, Units.val_mul, hD]
    calc
      _ = (D (u : A) * (↑u⁻¹ : A)) * ((v : A) * (↑v⁻¹ : A)) +
          (D (v : A) * (↑v⁻¹ : A)) * ((u : A) * (↑u⁻¹ : A)) := by
        rw [add_mul]
        congr 1 <;> ac_rfl
      _ = _ := by rw [Units.mul_inv, Units.mul_inv, mul_one, mul_one]

/-- Integer weights, including negative weights, multiply the logarithmic
derivative by the corresponding integer. -/
theorem logarithmicDerivative_zpow (D : Module.End R A) (hD : IsLeibniz D)
    (u : Aˣ) (p : ℤ) :
    D (↑(u ^ p) : A) * (↑((u ^ p)⁻¹) : A) =
      p • (D (u : A) * (↑u⁻¹ : A)) := by
  have h := congrArg Multiplicative.toAdd ((logarithmicUnitHom D hD).map_zpow u p)
  simpa [logarithmicUnitHom] using h

/-- The exact derivative correction for the two-weight character. -/
theorem weightCharacter_logarithmicDerivative
    (D : Module.End R A) (hD : IsLeibniz D)
    (p q : ℤ) (u v : Aˣ) :
    D (weightCharacter p q (u, v) : A) *
        (↑((weightCharacter p q (u, v))⁻¹) : A) =
      p • (D (u : A) * (↑u⁻¹ : A)) +
        q • (D (v : A) * (↑v⁻¹ : A)) := by
  have h := congrArg Multiplicative.toAdd
    ((logarithmicUnitHom D hD).map_mul (u ^ p) (v ^ q))
  change D (↑(u ^ p * v ^ q) : A) * (↑((u ^ p * v ^ q)⁻¹) : A) =
    D (↑(u ^ p) : A) * (↑((u ^ p)⁻¹) : A) +
      D (↑(v ^ q) : A) * (↑((v ^ q)⁻¹) : A) at h
  change D (↑(u ^ p * v ^ q) : A) * (↑((u ^ p * v ^ q)⁻¹) : A) = _
  rw [h, logarithmicDerivative_zpow D hD, logarithmicDerivative_zpow D hD]

/-- Multiplying back by the actual unit gives the character's derivative. -/
theorem weightCharacter_derivative
    (D : Module.End R A) (hD : IsLeibniz D)
    (p q : ℤ) (u v : Aˣ) :
    D (weightCharacter p q (u, v) : A) =
      (p • (D (u : A) * (↑u⁻¹ : A)) +
        q • (D (v : A) * (↑v⁻¹ : A))) *
          (weightCharacter p q (u, v) : A) := by
  have h := congrArg (fun z : A => z * (weightCharacter p q (u, v) : A))
    (weightCharacter_logarithmicDerivative D hD p q u v)
  simpa only [mul_assoc, Units.inv_mul, mul_one] using h

private theorem conjugate_commutative (u : Aˣ) (a : A) :
    conjugate u a = a := by
  unfold conjugate
  rw [mul_comm (u : A) a, mul_assoc, Units.mul_inv, mul_one]

/-- The weighted sum of transformed potentials is exactly the existing
gauge transform by the character. The inhomogeneous term is derived. -/
theorem gaugePotential_weighted
    (D : Module.End R A) (hD : IsLeibniz D)
    (p q : ℤ) (a b : A) (u v : Aˣ) :
    p • gaugePotential D a u + q • gaugePotential D b v =
      gaugePotential D (p • a + q • b) (weightCharacter p q (u, v)) := by
  simp only [gaugePotential, conjugate_commutative]
  rw [weightCharacter_logarithmicDerivative D hD]
  simp only [zsmul_sub]
  abel

/-- Native connection covariance for a section of the two integer weights. -/
theorem weighted_covariantDerivative_intertwine
    (D : Module.End R A) (hD : IsLeibniz D)
    (p q : ℤ) (a b : A) (u v : Aˣ) (s : A) :
    covariantDerivative D (p • gaugePotential D a u + q • gaugePotential D b v)
        ((weightCharacter p q (u, v) : A) * s) =
      (weightCharacter p q (u, v) : A) *
        covariantDerivative D (p • a + q • b) s := by
  rw [gaugePotential_weighted D hD]
  exact gauge_intertwine D hD (p • a + q • b) (weightCharacter p q (u, v)) s

/-- Rescaling the derivative direction contributes its own factor. This is
the factor needed when a transverse NP direction is itself spin-boosted. -/
theorem weighted_rescaled_covariantDerivative_intertwine
    (D : Module.End R A) (hD : IsLeibniz D)
    (p q : ℤ) (a b c : A) (u v : Aˣ) (s : A) :
    covariantDerivative ((LinearMap.mulLeft R c).comp D)
        (c * (p • gaugePotential D a u + q • gaugePotential D b v))
        ((weightCharacter p q (u, v) : A) * s) =
      (c * (weightCharacter p q (u, v) : A)) *
        covariantDerivative D (p • a + q • b) s := by
  calc
    _ = c * covariantDerivative D
        (p • gaugePotential D a u + q • gaugePotential D b v)
        ((weightCharacter p q (u, v) : A) * s) := by
      simp only [covariantDerivative_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, mul_add, mul_assoc]
    _ = _ := by
      rw [weighted_covariantDerivative_intertwine D hD]
      exact (mul_assoc _ _ _).symm

end InfoGeometry.Geometry.SpinBoostWeightedConnection
