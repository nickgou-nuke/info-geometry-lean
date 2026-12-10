/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Conditional Carnot algebra for a negative-temperature reservoir

This file formalizes the scalar consequence of the reversible entropy-balance
equation under explicit reservoir sign hypotheses. It does not construct an
engine, a heat-flow process, or a thermodynamic reservoir.
-/

namespace InfoGeometry.Thermodynamics.NegativeTemperatureCarnotAlgebra

/-- Inverse temperature associated to a finite nonzero Kelvin temperature,
with positive Boltzmann constant. The function itself is total over `ℝ`; its
physical use assumes both inputs are positive in the denominator. -/
noncomputable def betaOfKelvin (kB T : ℝ) : ℝ := 1 / (kB * T)

/-- The source's example temperatures are ordered by inverse temperature as
`-1 K <_β -100 K <_β β=0 <_β +300 K`, for every positive `kB`. Here the
middle value `β=0` is an inverse-temperature value, not a finite Kelvin
temperature. -/
theorem beta_order_of_temperature_examples (kB : ℝ) (hkB : 0 < kB) :
    betaOfKelvin kB (-1) < betaOfKelvin kB (-100) ∧
      betaOfKelvin kB (-100) < 0 ∧ 0 < betaOfKelvin kB 300 := by
  have hden1 : kB * (-1 : ℝ) < 0 := by nlinarith [hkB]
  have hden100 : kB * (-100 : ℝ) < 0 := by nlinarith [hkB]
  have hdenOrder : kB * (-100 : ℝ) < kB * (-1 : ℝ) := by nlinarith [hkB]
  have hneg : 1 / (kB * (-1 : ℝ)) < 1 / (kB * (-100 : ℝ)) :=
    (one_div_lt_one_div_of_neg hden1 hden100).2 hdenOrder
  have hbeta100 : 1 / (kB * (-100 : ℝ)) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) hden100
  have hbeta300 : 0 < 1 / (kB * (300 : ℝ)) :=
    one_div_pos.mpr (mul_pos hkB (by norm_num))
  simpa [betaOfKelvin] using And.intro hneg (And.intro hbeta100 hbeta300)

/-- If reversible entropy balance holds between a negative-temperature hot
reservoir and a positive-temperature cold reservoir, with positive heat
withdrawn from the hot reservoir, then the cold-reservoir heat is positive
and the algebraic efficiency `W / Q_H`, for `W = Q_H + Q_C`, exceeds one. -/
theorem reversible_negative_temperature_efficiency
    (T_H T_C Q_H Q_C : ℝ)
    (hTH : T_H < 0) (hTC : 0 < T_C) (hQH : 0 < Q_H)
    (hbalance : -Q_H / T_H - Q_C / T_C = 0) :
    0 < Q_C ∧ 1 < (Q_H + Q_C) / Q_H := by
  have hTH0 : T_H ≠ 0 := ne_of_lt hTH
  have hTC0 : T_C ≠ 0 := ne_of_gt hTC
  have hQc : Q_C = -Q_H * T_C / T_H := by
    have h := hbalance
    field_simp [hTH0, hTC0] at h
    field_simp [hTH0, hTC0]
    nlinarith
  have hratio : T_C / T_H < 0 := div_neg_of_pos_of_neg hTC hTH
  constructor
  · rw [hQc]
    have hnum : -Q_H * T_C < 0 := mul_neg_of_neg_of_pos (by linarith) hTC
    exact div_pos_of_neg_of_neg hnum hTH
  · rw [hQc]
    have hsum : (Q_H + (-Q_H * T_C / T_H)) / Q_H =
        1 - T_C / T_H := by
      field_simp [hQH.ne', hTH0]
      ring
    rw [hsum]
    linarith

end InfoGeometry.Thermodynamics.NegativeTemperatureCarnotAlgebra
