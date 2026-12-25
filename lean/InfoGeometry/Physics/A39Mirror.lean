/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.IsospinMirrorDynamics

/-!
# General $A = 39$ Coulomb Energy Difference (CED) & Thomas–Ehrman Overlap Theory

Replaces hardcoded empirical constants with the general affine Thomas–Ehrman radial-overlap law
`cedMonopole V_coul c_te overlap = V_coul - c_te * overlap`:
- `ced_strictAnti_of_overlap`: strict downsloping CED for `c_te > 0` as `overlap` increases.
- `ced_diff_independent_of_base`: cancellation of baseline `V_coul` in mirror excitation CEDs.
- `ced_ratio_scale_invariant`: cancellation of both `V_coul` and sensitivity `c_te` in relative
  CED ratios across spin/excitation states.
-/

namespace InfoGeometry.Physics

/-- The $A = 39$ mirror pair (`Ca-39` and `K-39`). -/
def A39Pair : MirrorPair :=
  ⟨((20, 19), (19, 20)), rfl, rfl⟩

/-- Monopole Thomas–Ehrman Coulomb Energy Difference model `V_coul - c_te * overlap`. -/
def cedMonopole (V_coul c_te overlap : ℝ) : ℝ :=
  V_coul - c_te * overlap

/-- Increasing spatial wave-function overlap (`o₁ < o₂`) strictly decreases CED whenever the
Thomas–Ehrman coupling satisfies `0 < c_te`. -/
theorem ced_strictAnti_of_overlap (V_coul : ℝ) {c_te o₁ o₂ : ℝ}
    (hc : 0 < c_te) (ho : o₁ < o₂) :
    cedMonopole V_coul c_te o₂ < cedMonopole V_coul c_te o₁ := by
  unfold cedMonopole
  have hmul : c_te * o₁ < c_te * o₂ := mul_lt_mul_of_pos_left ho hc
  linarith [hmul]

/-- Relative Coulomb Energy Differences cancel the baseline offset `V_coul` identically. -/
theorem ced_diff_independent_of_base (V_coul c_te o₁ o₂ : ℝ) :
    cedMonopole V_coul c_te o₂ - cedMonopole V_coul c_te o₁ = -c_te * (o₂ - o₁) := by
  unfold cedMonopole
  ring

/-- Normalized CED difference ratios cancel both `V_coul` and coupling `c_te` (`c_te ≠ 0`). -/
theorem ced_ratio_scale_invariant (V_coul : ℝ) {c_te o₀ o₁ o₂ : ℝ}
    (hc : c_te ≠ 0) (ho : o₁ ≠ o₀) :
    (cedMonopole V_coul c_te o₂ - cedMonopole V_coul c_te o₀) /
        (cedMonopole V_coul c_te o₁ - cedMonopole V_coul c_te o₀) =
      (o₂ - o₀) / (o₁ - o₀) := by
  rw [ced_diff_independent_of_base V_coul c_te o₀ o₂,
    ced_diff_independent_of_base V_coul c_te o₀ o₁]
  have ho_sub : o₁ - o₀ ≠ 0 := sub_ne_zero.mpr ho
  have hc_neg : -c_te ≠ 0 := neg_ne_zero.mpr hc
  field_simp [hc_neg, ho_sub]

end InfoGeometry.Physics
