/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Real-compatible colligation scattering kernel

In an arbitrary associative star ring, the balance law
`D + star D = C * J * star C` and a self-adjoint involution `J` give
`F(z) = 1 - star C * (z + D)⁻¹ * C * J`.
Both resolvents are certified by native units. The exact two-point kernel is
`J - F(z) * J * star (F(w)) = star C * Rz * (z + star w) * star Rw * C`.

No complex scalar, analytic resolvent domain, minimality, or realization
classification is assumed or constructed. All elements share one star-ring
carrier; rectangular state/input spaces require a further linking-algebra or
operator-map construction. The square-carrier identity is fully noncommutative,
and even the spectral parameters need not be central for the algebraic law.
-/

namespace InfoGeometry.OperatorAlgebra.PassiveColligationKernel

variable {A : Type*} [Ring A] [StarRing A]

/-- Scattering expression using a certified resolvent denominator. -/
def colligationScattering (C J : A) (u : Aˣ) : A :=
  1 - star C * (↑u⁻¹ : A) * C * J

/-- The two-sided resolvent equations isolate the Hermitian spectral kernel. -/
theorem resolvent_balance_kernel (D C J z w : A) (u v : Aˣ)
    (hu : (u : A) = z + D) (hv : (v : A) = w + D)
    (hD : D + star D = C * J * star C) :
    (↑u⁻¹ : A) + star (↑v⁻¹ : A) -
        (↑u⁻¹ : A) * (C * J * star C) * star (↑v⁻¹ : A) =
      (↑u⁻¹ : A) * (z + star w) * star (↑v⁻¹ : A) := by
  have hl : (↑u⁻¹ : A) * (z + D) = 1 := by rw [← hu, Units.inv_mul]
  have hr : (star w + star D) * star (↑v⁻¹ : A) = 1 := by
    rw [← star_add, ← hv, ← star_mul, Units.inv_mul, star_one]
  symm
  calc
    (↑u⁻¹ : A) * (z + star w) * star (↑v⁻¹ : A) =
        ((↑u⁻¹ : A) * (z + D)) * star (↑v⁻¹ : A) +
          (↑u⁻¹ : A) * ((star w + star D) * star (↑v⁻¹ : A)) -
          (↑u⁻¹ : A) * (D + star D) * star (↑v⁻¹ : A) := by noncomm_ring
    _ = (↑u⁻¹ : A) + star (↑v⁻¹ : A) -
        (↑u⁻¹ : A) * (C * J * star C) * star (↑v⁻¹ : A) := by
      rw [hl, hr, hD, one_mul, mul_one, add_comm]

/-- Colligation balance gives the exact two-point scattering defect. -/
theorem colligation_kernel (D C J z w : A) (u v : Aˣ)
    (hJ : star J = J) (hJJ : J * J = 1)
    (hu : (u : A) = z + D) (hv : (v : A) = w + D)
    (hD : D + star D = C * J * star C) :
    J - colligationScattering C J u * J * star (colligationScattering C J v) =
      star C * (↑u⁻¹ : A) * (z + star w) * star (↑v⁻¹ : A) * C := by
  calc
    J - colligationScattering C J u * J * star (colligationScattering C J v) =
        star C * ((↑u⁻¹ : A) + star (↑v⁻¹ : A) -
          (↑u⁻¹ : A) * (C * J * star C) * star (↑v⁻¹ : A)) * C := by
      simp only [colligationScattering, star_sub, star_one, star_mul, star_star, hJ]
      have hJJ_assoc (a : A) : J * (J * a) = a := by
        rw [← mul_assoc, hJJ, one_mul]
      noncomm_ring [hJJ, hJJ_assoc]
    _ = star C * (↑u⁻¹ : A) * (z + star w) * star (↑v⁻¹ : A) * C := by
      rw [resolvent_balance_kernel D C J z w u v hu hv hD]
      noncomm_ring

/-- A zero Hermitian spectral part gives the stated lossless adjoint equality. -/
theorem colligation_lossless (D C J z : A) (u : Aˣ)
    (hJ : star J = J) (hJJ : J * J = 1)
    (hu : (u : A) = z + D) (hD : D + star D = C * J * star C)
    (hz : z + star z = 0) :
    colligationScattering C J u * J * star (colligationScattering C J u) = J := by
  have h := colligation_kernel D C J z z u u hJ hJJ hu hu hD
  rw [hz, mul_zero, zero_mul, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

section Order

variable [PartialOrder A] [StarOrderedRing A]

/-- Positive Hermitian spectral part implies the right-oriented passive inequality. -/
theorem colligation_contractive (D C J z : A) (u : Aˣ)
    (hJ : star J = J) (hJJ : J * J = 1)
    (hu : (u : A) = z + D) (hD : D + star D = C * J * star C)
    (hz : 0 ≤ z + star z) :
    colligationScattering C J u * J * star (colligationScattering C J u) ≤ J := by
  apply sub_nonneg.mp
  rw [colligation_kernel D C J z z u u hJ hJJ hu hu hD]
  simpa only [star_mul, star_star, mul_assoc] using
    star_left_conjugate_nonneg hz (star (↑u⁻¹ : A) * C)

/-- Negative Hermitian spectral part reverses the scattering inequality. -/
theorem colligation_expansive (D C J z : A) (u : Aˣ)
    (hJ : star J = J) (hJJ : J * J = 1)
    (hu : (u : A) = z + D) (hD : D + star D = C * J * star C)
    (hz : z + star z ≤ 0) :
    J ≤ colligationScattering C J u * J * star (colligationScattering C J u) := by
  apply sub_nonpos.mp
  rw [colligation_kernel D C J z z u u hJ hJJ hu hu hD]
  simpa only [star_mul, star_star, mul_assoc, mul_zero, zero_mul] using
    star_left_conjugate_le_conjugate hz (star (↑u⁻¹ : A) * C)

end Order

end InfoGeometry.OperatorAlgebra.PassiveColligationKernel
