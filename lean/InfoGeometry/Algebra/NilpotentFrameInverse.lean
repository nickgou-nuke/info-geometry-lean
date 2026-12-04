/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite inversion of a frame relative to a unit reference

The ordered relative defect is `E * E₀⁻¹ - 1`. When its `m`th power is zero,
Mathlib's finite geometric-sum identities construct an actual native
unit with value `E`. Its inverse is
`E₀⁻¹ * ∑ k < m, ((E₀ - E) * E₀⁻¹)^k`.

The coefficient ring may be noncommutative, including a matrix ring. No
determinant, quasideterminant, norm convergence, or inverse of `E` is assumed.
-/

namespace InfoGeometry.Algebra.NilpotentFrameInverse

open scoped BigOperators

variable {R : Type*} [Ring R]

/-- Finite relative nilpotence constructs invertibility of the deformed
frame directly from Mathlib's ordered geometric-sum identities. -/
def relativeFrameUnit (E₀ : Rˣ) (E : R) (m : ℕ)
    (hnil : (E * (↑E₀⁻¹ : R) - 1) ^ m = 0) : Rˣ := by
  let d : R := 1 - E * (↑E₀⁻¹ : R)
  have hd : d ^ m = 0 := by
    change (1 - E * (↑E₀⁻¹ : R)) ^ m = 0
    rw [← neg_sub (E * (↑E₀⁻¹ : R)) 1, neg_pow, hnil, mul_zero]
  let U : Rˣ := {
    val := 1 - d
    inv := ∑ k ∈ Finset.range m, d ^ k
    val_inv := by simpa only [hd, sub_zero] using mul_neg_geom_sum d m
    inv_val := by simpa only [hd, sub_zero] using geom_sum_mul_neg d m
  }
  have hvalue : E = ↑(U * E₀) := by
    change E = (1 - (1 - E * (↑E₀⁻¹ : R))) * ↑E₀
    rw [sub_sub_cancel, mul_assoc, E₀.inv_mul, mul_one]
  exact (U * E₀).copy E hvalue
    ((↑E₀⁻¹ : R) * ∑ k ∈ Finset.range m, d ^ k) rfl

@[simp] theorem relativeFrameUnit_val (E₀ : Rˣ) (E : R) (m : ℕ)
    (hnil : (E * (↑E₀⁻¹ : R) - 1) ^ m = 0) :
    (relativeFrameUnit E₀ E m hnil : R) = E := rfl

/-- The finite Neumann formula has the reference inverse on the left;
its ordered defect factors cannot be reversed. -/
theorem relativeFrameUnit_inverse (E₀ : Rˣ) (E : R) (m : ℕ)
    (hnil : (E * (↑E₀⁻¹ : R) - 1) ^ m = 0) :
    (↑(relativeFrameUnit E₀ E m hnil)⁻¹ : R) =
      (↑E₀⁻¹ : R) * ∑ k ∈ Finset.range m, ((↑E₀ - E) * (↑E₀⁻¹ : R)) ^ k := by
  change (↑E₀⁻¹ : R) * (∑ k ∈ Finset.range m, (1 - E * (↑E₀⁻¹ : R)) ^ k) = _
  simp only [sub_mul, E₀.mul_inv]

/-- Both ordered inverse equations follow from the constructed native unit. -/
theorem finite_relative_neumann_inverse (E₀ : Rˣ) (E : R) (m : ℕ)
    (hnil : (E * (↑E₀⁻¹ : R) - 1) ^ m = 0) :
    let F := (↑E₀⁻¹ : R) *
      ∑ k ∈ Finset.range m, ((↑E₀ - E) * (↑E₀⁻¹ : R)) ^ k
    E * F = 1 ∧ F * E = 1 := by
  dsimp only
  rw [← relativeFrameUnit_inverse E₀ E m hnil]
  constructor
  · exact (relativeFrameUnit E₀ E m hnil).mul_inv
  · exact (relativeFrameUnit E₀ E m hnil).inv_mul

end InfoGeometry.Algebra.NilpotentFrameInverse
