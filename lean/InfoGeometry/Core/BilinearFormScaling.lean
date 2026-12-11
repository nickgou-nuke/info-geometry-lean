/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Scalar multiplication and bilinear nondegeneracy

Multiplication by a nonzero scalar in an integral domain preserves both
separating conditions.  A nondegenerate base form on a nontrivial module
therefore remains nondegenerate exactly when its scalar coefficient is nonzero.
No finite-dimensionality or positivity assumption is used.
-/

namespace InfoGeometry.Core

variable {R V : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup V] [Module R V]

/-- Nonzero scaling preserves and reflects nondegeneracy of a bilinear form. -/
theorem bilinForm_smul_nondegenerate_iff_of_ne_zero
    (B : LinearMap.BilinForm R V) {c : R} (hc : c ≠ 0) :
    (c • B).Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro x hx
      apply hleft x
      intro y
      change c * B x y = 0
      rw [hx y, mul_zero]
    · intro y hy
      apply hright y
      intro x
      change c * B x y = 0
      rw [hy x, mul_zero]
  · rintro ⟨hleft, hright⟩
    constructor
    · intro x hx
      apply hleft x
      intro y
      have hxy := hx y
      change c * B x y = 0 at hxy
      exact (mul_eq_zero.mp hxy).resolve_left hc
    · intro y hy
      apply hright y
      intro x
      have hxy := hy x
      change c * B x y = 0 at hxy
      exact (mul_eq_zero.mp hxy).resolve_left hc

/-- For a nondegenerate base form on a nontrivial module, the scalar
coefficient is the only possible source of degeneracy. -/
theorem bilinForm_smul_nondegenerate_iff [Nontrivial V]
    (B : LinearMap.BilinForm R V) (hB : B.Nondegenerate) (c : R) :
    (c • B).Nondegenerate ↔ c ≠ 0 := by
  constructor
  · intro h hc
    subst c
    rw [zero_smul] at h
    exact LinearMap.BilinForm.not_nondegenerate_zero R V h
  · intro hc
    exact (bilinForm_smul_nondegenerate_iff_of_ne_zero B hc).mpr hB

end InfoGeometry.Core
