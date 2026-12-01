/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SolderingSpinConnectionBogoliubov
import InfoGeometry.Geometry.RindlerSpinTorsion

/-!
# Explicit limits of metric distortion claims

The established real four-dimensional Lorentz form admits an orientation-
reversing isometry. Separately, the existing real 1+1 Rindler coordinate
calculus has a nonclosed time coframe with flat curvature and zero computed
torsion. These concrete witnesses distinguish metric preservation from
special orthogonality and coframe nonclosure from connection curvature.
The coordinate example asserts no global manifold construction.
-/

noncomputable section

namespace InfoGeometry.Physics.SolderingSpinConnectionBogoliubov

open scoped Matrix

/-- Time reflection on the existing real `(1,3)` matrix carrier preserves the
metric and reverses orientation. No new Minkowski form is introduced. -/
theorem time_reflection_metric_and_determinant :
    (tetradDiag (-1) 1 1 1)ᵀ * eta4 * tetradDiag (-1) 1 1 1 = eta4 ∧
      (tetradDiag (-1) 1 1 1).det = -1 := by
  constructor
  · change inducedMetric (tetradDiag (-1) 1 1 1) = eta4
    rw [inducedMetric_diag]
    norm_num [eta4]
  · simp [tetradDiag, Matrix.det_diagonal, Fin.prod_univ_four]

/-- The actual Lorentz metric-preservation equation does not imply the
determinant-one condition defining the special orthogonal subgroup. -/
theorem metric_preservation_does_not_imply_det_one :
    ¬ ∀ e : M4R, eᵀ * eta4 * e = eta4 → e.det = 1 := by
  intro h
  have hdet := h (tetradDiag (-1) 1 1 1)
    time_reflection_metric_and_determinant.1
  rw [time_reflection_metric_and_determinant.2] at hdet
  norm_num at hdet

end InfoGeometry.Physics.SolderingSpinConnectionBogoliubov

namespace InfoGeometry.Geometry.RindlerCartanFrame

open InfoGeometry.Geometry.RindlerLapseCalculus
open InfoGeometry.Geometry.RindlerSpinTorsion

/-- In the established Rindler coframe the exterior derivative of the time
component vanishes exactly when the lapse slope vanishes. -/
theorem dCoframeTime_eq_zero_iff (a x : ℝ) :
    dCoframeTime a x = 0 ↔ a = 0 := by
  constructor
  · intro h
    have htx := congrArg
      (fun B : LinearMap.BilinForm ℝ Tangent => B (1, 0) (0, 1)) h
    simpa [dCoframeTime, (hasDerivAt_lapse a x).deriv, area] using htx
  · rintro rfl
    simp [dCoframeTime, (hasDerivAt_lapse 0 x).deriv]

/-- The literal choice `a = 1`, `x = 0` has nonzero lapse and nonclosed time
coframe, while the actual coordinate curvature and both torsion components
vanish. Nonclosure alone cannot imply either of those defects. -/
theorem rindler_nonclosed_flat_torsion_free :
    lapse 1 0 ≠ 0 ∧ dCoframeTime 1 0 ≠ 0 ∧
      (∀ p : Tangent, curvatureTX 1 p = 0) ∧
      (∀ v w : Tangent, vectorTorsion 1 0 0 0 v w = 0) := by
  refine ⟨by norm_num [lapse], ?_, rindler_connection_flat 1,
    rindler_vectorTorsion_zero 1 0⟩
  rw [ne_eq, dCoframeTime_eq_zero_iff]
  exact one_ne_zero

end InfoGeometry.Geometry.RindlerCartanFrame
