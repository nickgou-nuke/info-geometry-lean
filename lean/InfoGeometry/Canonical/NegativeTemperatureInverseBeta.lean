/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.NegativeTemperatureInverseBeta

/-- Inverse temperature (coldness) `beta = 1 / (k_B * T)`. -/
noncomputable def invTemp (kB T : ℝ) : ℝ :=
  (kB * T)⁻¹

/-- Inverse temperature is strictly decreasing in `T` on the negative axis:
if `T1 < T2 < 0` then `beta(T2) < beta(T1)`.  Thus a `-1 K` system
(`beta = -1/k_B`) cooling toward `-100 K` (`beta = -0.01/k_B`) moves to
strictly higher `beta`, matching the puzzle answer `-100 K`. -/
theorem invTemp_strictAnti_neg (kB T1 T2 : ℝ) (hk : 0 < kB)
    (h12 : T1 < T2) (h2 : T2 < 0) :
    invTemp kB T2 < invTemp kB T1 := by
  have h1 : kB * T1 < 0 := mul_neg_of_pos_of_neg hk (lt_trans h12 h2)
  have hneg : kB * T2 < 0 := mul_neg_of_pos_of_neg hk h2
  have hmul : kB * T1 < kB * T2 := mul_lt_mul_of_pos_left h12 hk
  simpa only [invTemp] using (inv_lt_inv_of_neg hneg h1).mpr hmul

/-- Carnot efficiency `1 - T_C / T_H` exceeds `1` when the hot reservoir has
negative temperature and the cold reservoir positive temperature. -/
theorem carnotEfficiency_gt_one (T_H T_C : ℝ) (hH : T_H < 0) (hC : 0 < T_C) :
    1 - T_C / T_H > 1 := by
  have hdiv : T_C / T_H < 0 := div_neg_of_pos_of_neg hC hH
  linarith

/-- Removing heat `Q > 0` from a negative-temperature reservoir changes its
entropy by `-Q / T > 0`: the reservoir's entropy increases, paying for the
entropy drop in the cold reservoir. -/
theorem entropyGain_negReservoir (Q T : ℝ) (hQ : 0 < Q) (hT : T < 0) :
    0 < -Q / T := by
  have hdiv : Q / T < 0 := div_neg_of_pos_of_neg hQ hT
  have heq : -Q / T = -(Q / T) := by ring
  rw [heq]
  linarith

end InfoGeometry.Canonical.NegativeTemperatureInverseBeta