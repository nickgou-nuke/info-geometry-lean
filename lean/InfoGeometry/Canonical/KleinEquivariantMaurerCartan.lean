/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinBerezinianCocycle

noncomputable section
namespace InfoGeometry.Canonical.KleinEquivariantMaurerCartan

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Native real linear derivation direction with noncommutative Leibniz law.
The formulation matches the operatorAction of the repository Lie lane. -/
def Leibniz (D : A →ₗ[ℝ] A) : Prop :=
  ∀ x y, D (x * y) = D x * y + x * D y

theorem derivation_one (D : A →ₗ[ℝ] A) (hD : Leibniz D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 from h.symm.trans (add_zero _).symm)

def theta (D : A →ₗ[ℝ] A) (u : Aˣ) : A := (↑u⁻¹ : A) * D ↑u

def transport (u : Aˣ) (x : A) : A := (↑u⁻¹ : A) * x * ↑u

theorem theta_product (D : A →ₗ[ℝ] A) (hD : Leibniz D) (u v : Aˣ) :
    theta D (u * v) = transport v (theta D u) + theta D v := by
  simp only [theta, transport, mul_inv_rev, Units.val_mul]
  rw [hD]
  simp [mul_add, mul_assoc]

theorem theta_constant_left (D : A →ₗ[ℝ] A) (hD : Leibniz D)
    (z u : Aˣ) (hz : D ↑z = 0) : theta D (z * u) = theta D u := by
  rw [theta_product D hD, theta, hz]
  simp [transport]

/-- For central constant signs the gauge form inherits projective equivariance.
There is no commutative approximation to the operator product. -/
theorem projective_theta (D : A →ₗ[ℝ] A) (hD : Leibniz D)
    (U : KleinGroup → Aˣ) (z : F₂ → Aˣ) (c : KleinGroup → KleinGroup → F₂)
    (hconst : ∀ t, D ↑(z t) = 0)
    (hmul : ∀ g h, U g * U h = z (c g h) * U (g * h)) (g h : KleinGroup) :
    theta D (U (g * h)) =
      transport (U h) (theta D (U g)) + theta D (U h) := by
  rw [← theta_product D hD, hmul, theta_constant_left D hD _ _ (hconst _)]

/-- Scalar binary signs are actually constant for every real-linear derivation. -/
def scalarSign (t : F₂) : Aˣ := if t = 0 then 1 else -1

theorem scalarSign_constant (D : A →ₗ[ℝ] A) (hD : Leibniz D) (t : F₂) :
    D ↑(scalarSign (A := A) t) = 0 := by
  by_cases ht : t = 0 <;> simp [scalarSign, ht, derivation_one D hD]

omit [Algebra ℝ A] in
theorem scalarSign_central (t : F₂) (x : A) :
    (↑(scalarSign (A := A) t) : A) * x = x * ↑(scalarSign (A := A) t) := by
  by_cases ht : t = 0 <;> simp [scalarSign, ht]

theorem derivative_inverse (D : A →ₗ[ℝ] A) (hD : Leibniz D) (u : Aˣ) :
    D (↑u⁻¹ : A) = -((↑u⁻¹ : A) * D ↑u * ↑u⁻¹) := by
  have h := hD (↑u : A) ↑u⁻¹
  rw [Units.mul_inv, derivation_one D hD] at h
  have h' := congrArg (fun x : A => (↑u⁻¹ : A) * x) h
  simp only [mul_add, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h'
  exact eq_neg_of_add_eq_zero_right h'.symm

def covariant (D : A →ₗ[ℝ] A) (u : Aˣ) (x : A) : A :=
  D x + theta D u * x - x * theta D u

theorem covariant_transport (D : A →ₗ[ℝ] A) (hD : Leibniz D) (u : Aˣ) (x : A) :
    covariant D u (transport u x) = transport u (D x) := by
  unfold covariant transport theta
  rw [hD, hD, derivative_inverse D hD]
  have hc : (↑u⁻¹ : A) * x * ↑u * ((↑u⁻¹ : A) * D ↑u) =
      (↑u⁻¹ : A) * x * D ↑u := by simp [mul_assoc]
  rw [hc]
  noncomm_ring

/-- Curvature evaluated on two directions, with their actual commutator. -/
def curvature (D E : A →ₗ[ℝ] A) (u : Aˣ) : A :=
  D (theta E u) - E (theta D u) -
    theta (D.comp E - E.comp D) u +
    theta D u * theta E u - theta E u * theta D u

theorem maurerCartan_flat (D E : A →ₗ[ℝ] A) (hD : Leibniz D) (hE : Leibniz E)
    (u : Aˣ) : curvature D E u = 0 := by
  unfold curvature theta
  rw [hD, hE, derivative_inverse D hD, derivative_inverse E hE]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mul_sub]
  noncomm_ring

end InfoGeometry.Canonical.KleinEquivariantMaurerCartan
