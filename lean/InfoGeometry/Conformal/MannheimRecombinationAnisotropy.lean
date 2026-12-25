/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Conformal.MannheimRecombinationAnisotropy

section HyperbolicLightconeMode

def recombLightconeEnvelope (A ρ : ℝ) : ℝ :=
  A / Real.sinh ρ ^ 2

theorem sinh_lower_bound_exp {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Real.exp ρ / 4 ≤ Real.sinh ρ := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.exp (-ρ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1
  have hmono : Real.exp 1 ≤ Real.exp ρ := Real.exp_le_exp.mpr hρ
  have h3 : Real.exp (-ρ) ≤ Real.exp ρ / 2 := by linarith
  rw [Real.sinh_eq]
  linarith

theorem recombLightcone_sinh_sq_bound (A : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    |recombLightconeEnvelope A ρ| ≤ 16 * |A| * Real.exp (-2 * ρ) := by
  have hsinh_lb : Real.exp ρ / 4 ≤ Real.sinh ρ := sinh_lower_bound_exp hρ
  have hsinh_pos : 0 < Real.sinh ρ := lt_of_lt_of_le (by positivity) hsinh_lb
  have hsq_lb : Real.exp ρ ^ 2 / 16 ≤ Real.sinh ρ ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hsinh_lb
    linarith
  have hsq_pos : 0 < Real.sinh ρ ^ 2 := sq_pos_of_pos hsinh_pos
  unfold recombLightconeEnvelope
  rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
  have hexp_mul : Real.exp (-2 * ρ) * Real.exp ρ ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -2 * ρ + (ρ + ρ) = 0 by ring, Real.exp_zero]
  calc |A| = 16 * |A| * (Real.exp (-2 * ρ) * Real.exp ρ ^ 2) / 16 := by
        rw [hexp_mul]; ring
    _ = 16 * |A| * Real.exp (-2 * ρ) * (Real.exp ρ ^ 2 / 16) := by ring
    _ ≤ 16 * |A| * Real.exp (-2 * ρ) * Real.sinh ρ ^ 2 := by
        gcongr

theorem recombLightcone_tendsto_zero (A : ℝ) :
    Filter.Tendsto (recombLightconeEnvelope A) Filter.atTop (nhds 0) := by
  have h_env : Filter.Tendsto (fun ρ : ℝ => 16 * |A| * Real.exp (-2 * ρ))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun ρ : ℝ => (2 : ℝ) * ρ) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
    have hneg : Filter.Tendsto (fun ρ : ℝ => -2 * ρ) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp h2).congr (fun ρ => by
        simp [Function.comp_apply, neg_mul])
    have hexp : Filter.Tendsto (fun ρ : ℝ => Real.exp (-2 * ρ)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul (16 * |A|)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_env ?_ ?_
  · filter_upwards with ρ
    exact abs_nonneg _
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ρ hρ
    exact recombLightcone_sinh_sq_bound A hρ

end HyperbolicLightconeMode

section FluctuationGrowthAndKappaScale

def conformalFluctuationGrowth (T₁ T₂ : ℝ) (p : ℕ) : ℝ :=
  (T₁ / T₂) ^ p

theorem conformalFluctuationGrowth_mono {T₁ T₁' T₂ : ℝ}
    (hT₂ : 0 < T₂) (hT₁ : 0 ≤ T₁) (hle : T₁ ≤ T₁') (p : ℕ) :
    conformalFluctuationGrowth T₁ T₂ p ≤ conformalFluctuationGrowth T₁' T₂ p := by
  unfold conformalFluctuationGrowth
  exact pow_le_pow_left₀ (div_nonneg hT₁ hT₂.le) (div_le_div_of_nonneg_right hle hT₂.le) p

theorem mannheim_recombination_growth_hierarchy
    {T_F T_R T_0 : ℝ}
    (hFR : T_F / T_R = 10 ^ 6) (hF0 : T_F / T_0 = 10 ^ 9) :
    conformalFluctuationGrowth T_F T_R 2 = 10 ^ 12 ∧
      conformalFluctuationGrowth T_F T_0 2 = 10 ^ 18 := by
  unfold conformalFluctuationGrowth
  rw [hFR, hF0]
  norm_num

def conformalKappaScaleRadius (κ : ℝ) : ℝ :=
  κ ^ (-(1 / 2 : ℝ))

def conformalRecombHorizon (aR negK cLog : ℝ) : ℝ :=
  2 * aR * negK ^ (-(1 / 2 : ℝ)) * cLog

theorem conformalKappaScaleRadius_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < conformalKappaScaleRadius κ := by
  unfold conformalKappaScaleRadius
  exact Real.rpow_pos_of_pos hκ _

theorem conformalKappaScaleRadius_rescale {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    conformalKappaScaleRadius (lam ^ (-2 : ℝ) * κ) =
      lam * conformalKappaScaleRadius κ := by
  unfold conformalKappaScaleRadius
  rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hκ.le, ← Real.rpow_mul hlam.le]
  norm_num

theorem conformalRecombHorizon_pos {aR negK cLog : ℝ}
    (ha : 0 < aR) (hk : 0 < negK) (hc : 0 < cLog) :
    0 < conformalRecombHorizon aR negK cLog := by
  unfold conformalRecombHorizon
  exact mul_pos (mul_pos (mul_pos (by norm_num) ha) (Real.rpow_pos_of_pos hk _)) hc

end FluctuationGrowthAndKappaScale

end InfoGeometry.Conformal.MannheimRecombinationAnisotropy
