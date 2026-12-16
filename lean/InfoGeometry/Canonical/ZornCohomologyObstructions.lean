/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornCompactSkeleton
import InfoGeometry.Lie.CompactZornCohomology

/-!
# Detecting genuine scalar CE obstructions by one coefficient

Reconstructed on 2026-12-15. The existing reduced differentials are already
identified with the full native CE formulas by the imported owner. This file
uses that complex and its actual quotient; it does not define a new relation.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Lie.CompactZorn

theorem three_boundary_iff_zero (ω : ThreeCochain) :
    (∃ q : TwoCochain, differential2 q = ω) ↔ ω = 0 := by
  constructor
  · rintro ⟨q, h⟩
    simpa only [differential2, LinearMap.zero_apply] using h.symm
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The oriented coefficient detects exactness of an arbitrary three-form. -/
theorem three_boundary_iff_basis_zero (ω : ThreeCochain) :
    (∃ q : TwoCochain, differential2 q = ω) ↔ ω basis = 0 := by
  rw [three_boundary_iff_zero]
  constructor
  · rintro rfl
    rfl
  · intro h
    rw [threeCochain_eq_smul_volume ω, h, zero_smul]

theorem cohomology_coefficient_mkQ (ω : ThreeCochain) :
    thirdCohomologyEquiv ((LinearMap.range differential2).mkQ ω) = ω basis := by
  simp [thirdCohomologyEquiv, threeCochainCoefficient]

/-- Equality in the genuine quotient is exactly equality of these coefficients. -/
theorem third_classes_equal_iff (ω η : ThreeCochain) :
    (LinearMap.range differential2).mkQ ω =
        (LinearMap.range differential2).mkQ η ↔ ω basis = η basis := by
  constructor
  · intro h
    have h' := congrArg thirdCohomologyEquiv h
    simpa only [cohomology_coefficient_mkQ] using h'
  · intro h
    apply thirdCohomologyEquiv.injective
    simpa only [cohomology_coefficient_mkQ] using h

/-- Every nonzero real Cartan coefficient is obstructed, not just one example. -/
theorem scaled_cartan_boundary_iff (r : ℝ) :
    (∃ q : TwoCochain, differential2 q = r • cartanForm) ↔ r = 0 := by
  rw [three_boundary_iff_basis_zero]
  simp only [AlternatingMap.smul_apply, cartanForm_basis, smul_eq_mul]
  constructor <;> intro h <;> linarith

end InfoGeometry.Canonical.ZornCompact
