/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornCompactAdjointMetric
import InfoGeometry.Canonical.ZornCohomologyObstructions
import InfoGeometry.Lie.CompactZornObstruction

/-!
# Basis-normalized Cartan form and its nonzero cohomology class

Reconstructed on 2026-12-15. Normalization means value one on the existing
ordered coordinate basis. No integral period or winding number is assumed.
The operator formula uses the actual native adjoint representation.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Lie.CompactZorn

/-- Cartan's form normalized to the oriented coordinate volume. -/
def normalizedCartan : ThreeCochain := (-1 / 4 : ℝ) • cartanForm

theorem normalizedCartan_eq_volume : normalizedCartan = volumeForm := by
  rw [normalizedCartan, cartanForm, smul_smul]
  norm_num

@[simp] theorem normalizedCartan_basis : normalizedCartan basis = 1 := by
  rw [normalizedCartan_eq_volume, volumeForm_basis]

theorem normalizedCartan_apply (x y z : Compact) :
    normalizedCartan ![x, y, z] = (-1 / 4 : ℝ) * cartan x y z := by
  simp only [normalizedCartan, AlternatingMap.smul_apply, cartanForm_apply, smul_eq_mul]

theorem normalizedCartan_adjoint_metric (x y z : Compact) :
    normalizedCartan ![x, y, z] =
      -(1 / 2 : ℝ) * adjointTraceMetric x ⁅y, z⁆ := by
  rw [normalizedCartan_apply, adjointTraceMetric_eq_metric]
  simp only [cartan, metric_apply]
  ring

/-- A coefficient of a trace of noncommuting adjoint endomorphisms. -/
theorem normalizedCartan_adjoint_trace (x y z : Compact) :
    normalizedCartan ![x, y, z] =
      LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact x *
        ⁅LieAlgebra.ad ℝ Compact y, LieAlgebra.ad ℝ Compact z⁆) / 16 := by
  rw [normalizedCartan_apply, trace_ad_commutator]
  ring

/-- The normalized form determines its class in the existing scalar CE quotient. -/
def normalizedCartanClass : ThirdCohomology :=
  (LinearMap.range differential2).mkQ normalizedCartan

@[simp] theorem normalizedCartanClass_coefficient :
    thirdCohomologyEquiv normalizedCartanClass = 1 := by
  rw [normalizedCartanClass, cohomology_coefficient_mkQ, normalizedCartan_basis]

theorem normalizedCartanClass_ne_zero : normalizedCartanClass ≠ 0 := by
  intro h
  have h' := congrArg thirdCohomologyEquiv h
  rw [normalizedCartanClass_coefficient, map_zero] at h'
  norm_num at h'

theorem normalizedCartan_not_boundary (q : TwoCochain) :
    differential2 q ≠ normalizedCartan := by
  intro h
  have h' := (three_boundary_iff_basis_zero normalizedCartan).mp ⟨q, h⟩
  norm_num at h'

/-- Every cohomology class has an explicitly read coefficient in this basis. -/
theorem normalizedCartanClass_expansion (c : ThirdCohomology) :
    c = thirdCohomologyEquiv c • normalizedCartanClass := by
  apply thirdCohomologyEquiv.injective
  rw [map_smul, normalizedCartanClass_coefficient, smul_eq_mul, mul_one]

theorem normalizedCartanClass_coefficient_unique (c : ThirdCohomology) (r : ℝ) :
    c = r • normalizedCartanClass ↔ thirdCohomologyEquiv c = r := by
  constructor
  · intro h
    rw [h, map_smul, normalizedCartanClass_coefficient, smul_eq_mul, mul_one]
  · intro h
    rw [normalizedCartanClass_expansion c, h]

end InfoGeometry.Canonical.ZornCompact
