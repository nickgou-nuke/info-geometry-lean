/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornCompactSkeleton
import InfoGeometry.Lie.CompactZornGeometry

/-!
# A positive metric from actual adjoint endomorphism traces

Reconstructed on 2026-12-15. The bilinear form below uses Mathlib's native
Killing form. Its equality with the positive coordinate metric is proved
from the preserved adjoint-trace computation.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Lie.CompactZorn

/-- The Killing form with the positive compact normalization. -/
def adjointTraceMetric : LinearMap.BilinForm ℝ Compact :=
  (-(1 / 8 : ℝ)) • killingForm ℝ Compact

theorem adjointTraceMetric_apply (x y : Compact) :
    adjointTraceMetric x y =
      -(1 / 8 : ℝ) * LinearMap.trace ℝ Compact
        ((LieAlgebra.ad ℝ Compact x).comp (LieAlgebra.ad ℝ Compact y)) := by
  change -(1 / 8 : ℝ) * killingForm ℝ Compact x y = _
  rw [killingForm_apply_apply]

theorem adjointTraceMetric_eq_metric : adjointTraceMetric = metric := by
  ext x y
  change -(1 / 8 : ℝ) * killingForm ℝ Compact x y = metric x y
  rw [killingForm_eq_neg_eight_metric]
  ring

theorem adjointTraceMetric_symmetric (x y : Compact) :
    adjointTraceMetric x y = adjointTraceMetric y x := by
  rw [adjointTraceMetric_eq_metric]
  exact metric_symmetric x y

theorem adjointTraceMetric_positive {x : Compact} (hx : x ≠ 0) :
    0 < adjointTraceMetric x x := by
  rw [adjointTraceMetric_eq_metric]
  exact metric_self_pos hx

theorem adjointTraceMetric_self_eq_zero_iff (x : Compact) :
    adjointTraceMetric x x = 0 ↔ x = 0 := by
  rw [adjointTraceMetric_eq_metric]
  exact metric_self_eq_zero_iff x

theorem adjointTraceMetric_invariant (x y z : Compact) :
    adjointTraceMetric ⁅x, y⁆ z = adjointTraceMetric x ⁅y, z⁆ := by
  rw [adjointTraceMetric_eq_metric]
  exact dot_bracket_invariant x y z

/-- A zero native adjoint operator forces its generator to vanish. -/
theorem adjoint_eq_zero_iff (x : Compact) :
    LieAlgebra.ad ℝ Compact x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply (adjointTraceMetric_self_eq_zero_iff x).mp
    rw [adjointTraceMetric_apply, h]
    simp
  · rintro rfl
    exact map_zero (LieAlgebra.ad ℝ Compact)

/-- The adjoint representation is faithful, using the trace metric. -/
theorem adjoint_injective : Function.Injective (LieAlgebra.ad ℝ Compact) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (adjoint_eq_zero_iff (x - y)).mp
  rw [map_sub, h, sub_self]

theorem adjoint_square_trace_negative {x : Compact} (hx : x ≠ 0) :
    LinearMap.trace ℝ Compact
      ((LieAlgebra.ad ℝ Compact x).comp (LieAlgebra.ad ℝ Compact x)) < 0 := by
  rw [← killingForm_apply_apply]
  exact killingForm_self_neg hx

end InfoGeometry.Canonical.ZornCompact
