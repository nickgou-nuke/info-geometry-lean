/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import OAI.LinearAlgebra.SpectralBooks.Crossing
import InfoGeometry.Spectral.MatrixCutPrice
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Crossing Wires and Euclidean Flat Distance Bridge

Bridges the upstream `OAI.LinearAlgebra.SpectralBooks` crossing-wire network bounds (`Crossing`)
with native `InfoGeometry.Spectral` and the exact Euclidean flat segment squared-distance identity.
-/

noncomputable section

namespace InfoGeometry.Spectral.CrossingCAT0FlatBridge

open Set
open scoped RealInnerProductSpace
open OAI.LinearAlgebra.SpectralBooks.Crossing

/-- **Crossing Wire Network Cost Bound**: absorbing arbitrary local matrices along a word of
`j` wires with per-wire cost at most `bound` yields total wire cost at most `bound * j`. -/
theorem crossing_network_cost_le {I E : Type*} {j : ℕ} {bound : ℝ}
    (length : I → I → ℝ) (wires : E → Wire I)
    (h : ∀ l, wireCost length (wires l) ≤ bound) (w : Fin j → E) :
    ∑ t, wireCost length (wires (w t)) ≤ bound * j :=
  network_cost_le length wires h w

/-- **Euclidean Flat Segment Distance Identity**: along an affine segment in a real inner
product space, the squared distance satisfies the exact Euclidean nonpositive-curvature equality. -/
theorem flat_segment_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

end InfoGeometry.Spectral.CrossingCAT0FlatBridge
