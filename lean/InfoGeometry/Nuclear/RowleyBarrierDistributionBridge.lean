/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rowley–Satchler–Stelson (1991) Heavy-Ion Fusion Barrier Distribution Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Wong Energy-Weighted Fusion Product & Hill–Wheeler Transmission:**
   Defines `wongEnergyProduct R_B hbar_w V_B E = (R_B² ℏω / 2) log(1 + exp(2π (E - V_B) / ℏω))`
   and `barrierTransmission hbar_w V_B E = exp(...) / (1 + exp(...))` (`0 < T < 1`, `T(V_B) = 1/2`),
   proving exact first derivative
   `d/dE [wongEnergyProduct] = π R_B² * barrierTransmission`.
2. **Rowley–Satchler–Stelson Second Derivative (`D_B(E) = d²(E σ_Wong)/dE²`):**
   Proves `hasDerivAt_barrierTransmission_scaled` showing the scaled barrier distribution
   `rowleyBarrierDist R_B hbar_w V_B E` is the exact derivative of `π R_B² * barrierTransmission`.
3. **Symmetry, Unimodality, & Exact Peak Height:**
   - `rowleyBarrierDist_pos`: strictly positive everywhere for `R_B ≠ 0`, `0 < hbar_w`.
   - `rowleyBarrierDist_symm`: reflection symmetry around `E = V_B`.
   - `rowleyBarrierDist_at_barrier` and `rowleyBarrierDist_le_peak`: exact global maximum
     `π² R_B² / (2 ℏω)` attained at `E = V_B`.
4. **Exact Energy-Window Integral & Total Geometric Cross-Section Conservation:**
   - `rowleyBarrierDist_window_integral`: `∫ E in a..b, D_B(E) = π R_B² (T(b) - T(a))`.
   - `rowleyBarrierDist_univ_integral`: `∫ E : ℝ, D_B(E) = π R_B²` (independent of `ℏω`, `V_B`).
-/

namespace InfoGeometry.Nuclear.RowleyBarrierDistributionBridge

open MeasureTheory intervalIntegral Filter Topology

/-- Wong energy-weighted fusion cross-section `(E σ_Wong(E))` (up to geometric area units):
`(R_B² ℏω / 2) * log(1 + exp(2π (E - V_B) / ℏω))`. -/
noncomputable def wongEnergyProduct (R_B hbar_w V_B E : ℝ) : ℝ :=
  (R_B ^ 2 * hbar_w / 2) * Real.log (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w))

/-- Hill–Wheeler parabolic-barrier transmission probability
`T_HW(E) = exp(2π(E - V_B)/ℏω) / (1 + exp(2π(E - V_B)/ℏω))`. -/
noncomputable def barrierTransmission (hbar_w V_B E : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * (E - V_B) / hbar_w) /
    (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w))

/-- Rowley–Satchler–Stelson heavy-ion fusion barrier distribution `D_B(E) = d²(E σ_Wong)/dE²`. -/
noncomputable def rowleyBarrierDist (R_B hbar_w V_B E : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w) *
    (Real.exp (2 * Real.pi * (E - V_B) / hbar_w) /
      (1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) ^ 2)

theorem barrierTransmission_pos (hbar_w V_B E : ℝ) :
    0 < barrierTransmission hbar_w V_B E := by
  unfold barrierTransmission
  positivity

theorem barrierTransmission_lt_one (hbar_w V_B E : ℝ) :
    barrierTransmission hbar_w V_B E < 1 := by
  unfold barrierTransmission
  rw [div_lt_one (by positivity)]
  linarith

theorem barrierTransmission_at_barrier (hbar_w V_B : ℝ) :
    barrierTransmission hbar_w V_B V_B = 1 / 2 := by
  unfold barrierTransmission
  simp [sub_self]
  norm_num

private lemma hasDerivAt_exponent (hbar_w V_B E : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.pi * (x - V_B) / hbar_w)
      (2 * Real.pi / hbar_w) E := by
  have hsub : HasDerivAt (fun x : ℝ => x - V_B) 1 E :=
    (hasDerivAt_id E).sub_const V_B
  have hmul : HasDerivAt (fun x : ℝ => 2 * Real.pi * (x - V_B)) (2 * Real.pi * 1) E :=
    hsub.const_mul (2 * Real.pi)
  have hdiv := hmul.div_const hbar_w
  refine hdiv.congr_deriv ?_
  ring

/-- First derivative of the Wong energy-weighted fusion cross section:
`d/dE [E σ_Wong(E)] = π R_B² T_HW(E)`. -/
theorem hasDerivAt_wongEnergyProduct (R_B : ℝ) {hbar_w : ℝ} (hhw : hbar_w ≠ 0)
    (V_B E : ℝ) :
    HasDerivAt (wongEnergyProduct R_B hbar_w V_B)
      (Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B E) E := by
  have hexp := (hasDerivAt_exponent hbar_w V_B E).exp
  have hadd : HasDerivAt
      (fun x : ℝ => 1 + Real.exp (2 * Real.pi * (x - V_B) / hbar_w))
      (Real.exp (2 * Real.pi * (E - V_B) / hbar_w) * (2 * Real.pi / hbar_w)) E :=
    hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) ≠ 0 := by positivity
  have hlog := hadd.log hne
  have hscaled := hlog.const_mul (R_B ^ 2 * hbar_w / 2)
  refine hscaled.congr_deriv ?_
  unfold barrierTransmission
  field_simp [hhw]

/-- Second derivative (Rowley–Satchler–Stelson identity):
`d/dE [π R_B² T_HW(E)] = rowleyBarrierDist R_B hbar_w V_B E`. -/
theorem hasDerivAt_barrierTransmission_scaled (R_B : ℝ) {hbar_w : ℝ} (hhw : hbar_w ≠ 0)
    (V_B E : ℝ) :
    HasDerivAt (fun x : ℝ => Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B x)
      (rowleyBarrierDist R_B hbar_w V_B E) E := by
  have hexp := (hasDerivAt_exponent hbar_w V_B E).exp
  have hden : HasDerivAt
      (fun x : ℝ => 1 + Real.exp (2 * Real.pi * (x - V_B) / hbar_w))
      (Real.exp (2 * Real.pi * (E - V_B) / hbar_w) * (2 * Real.pi / hbar_w)) E :=
    hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) ≠ 0 := by positivity
  have hdiv := hexp.fun_div hden hne
  have hscaled := hdiv.const_mul (Real.pi * R_B ^ 2)
  refine hscaled.congr_deriv ?_
  unfold rowleyBarrierDist
  field_simp [hhw]
  ring

theorem rowleyBarrierDist_nonneg (R_B : ℝ) {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B E : ℝ) :
    0 ≤ rowleyBarrierDist R_B hbar_w V_B E := by
  unfold rowleyBarrierDist
  have hpref : 0 ≤ 2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (sq_nonneg R_B)) hhw.le
  exact mul_nonneg hpref (div_nonneg (Real.exp_pos _).le (sq_nonneg _))

theorem rowleyBarrierDist_pos {R_B : ℝ} (hR : R_B ≠ 0) {hbar_w : ℝ} (hhw : 0 < hbar_w)
    (V_B E : ℝ) :
    0 < rowleyBarrierDist R_B hbar_w V_B E := by
  unfold rowleyBarrierDist
  have hR2 : 0 < R_B ^ 2 := sq_pos_of_ne_zero hR
  have hpref : 0 < 2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w :=
    div_pos (mul_pos (mul_pos two_pos (pow_pos Real.pi_pos 2)) hR2) hhw
  exact mul_pos hpref (div_pos (Real.exp_pos _) (pow_pos (add_pos zero_lt_one (Real.exp_pos _)) 2))

/-- Reflection symmetry around the Coulomb barrier `V_B`: `D_B(V_B - δ) = D_B(V_B + δ)`. -/
theorem rowleyBarrierDist_symm (R_B hbar_w V_B δ : ℝ) :
    rowleyBarrierDist R_B hbar_w V_B (V_B - δ) =
      rowleyBarrierDist R_B hbar_w V_B (V_B + δ) := by
  unfold rowleyBarrierDist
  have hexp_neg :
      2 * Real.pi * (V_B - δ - V_B) / hbar_w =
        -(2 * Real.pi * (V_B + δ - V_B) / hbar_w) := by
    ring
  rw [hexp_neg, Real.exp_neg]
  set e := Real.exp (2 * Real.pi * (V_B + δ - V_B) / hbar_w)
  have he_ne : e ≠ 0 := Real.exp_ne_zero _
  have h1e : 1 + e ≠ 0 := by positivity
  have h1inv : 1 + e⁻¹ ≠ 0 := by positivity
  have hfrac : e⁻¹ / (1 + e⁻¹) ^ 2 = e / (1 + e) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1inv) (pow_ne_zero 2 h1e)]
    field_simp [he_ne]
    ring
  rw [hfrac]

theorem rowleyBarrierDist_at_barrier (R_B hbar_w V_B : ℝ) :
    rowleyBarrierDist R_B hbar_w V_B V_B = Real.pi ^ 2 * R_B ^ 2 / (2 * hbar_w) := by
  unfold rowleyBarrierDist
  simp [sub_self]
  ring

/-- Global barrier-peak bound: `D_B(E) ≤ π² R_B² / (2 ℏω) = D_B(V_B)`. -/
theorem rowleyBarrierDist_le_peak (R_B : ℝ) {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B E : ℝ) :
    rowleyBarrierDist R_B hbar_w V_B E ≤ Real.pi ^ 2 * R_B ^ 2 / (2 * hbar_w) := by
  unfold rowleyBarrierDist
  set e := Real.exp (2 * Real.pi * (E - V_B) / hbar_w)
  have h4 : 4 * e ≤ (1 + e) ^ 2 := by nlinarith [sq_nonneg (1 - e)]
  have hden : 0 < (1 + e) ^ 2 := by positivity
  have hfrac : e / (1 + e) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith [h4]
  have hpref : 0 ≤ 2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (sq_nonneg R_B)) hhw.le
  calc
    (2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w) * (e / (1 + e) ^ 2)
      ≤ (2 * Real.pi ^ 2 * R_B ^ 2 / hbar_w) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hfrac hpref
    _ = Real.pi ^ 2 * R_B ^ 2 / (2 * hbar_w) := by ring

private lemma continuous_rowleyBarrierDist (R_B : ℝ) (hbar_w V_B : ℝ) :
    Continuous (rowleyBarrierDist R_B hbar_w V_B) := by
  unfold rowleyBarrierDist
  have hexp_cont : Continuous (fun E : ℝ => Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) := by
    continuity
  refine continuous_const.mul (hexp_cont.div ((continuous_const.add hexp_cont).pow 2) ?_)
  intro E
  exact (pow_pos (add_pos zero_lt_one (Real.exp_pos _)) 2).ne'

/-- Exact finite-window barrier integral:
`∫ E in a..b, D_B(E) = π R_B² * (T_HW(b) - T_HW(a))`. -/
theorem rowleyBarrierDist_window_integral (R_B : ℝ) {hbar_w : ℝ} (hhw : 0 < hbar_w)
    (V_B a b : ℝ) :
    (∫ E in a..b, rowleyBarrierDist R_B hbar_w V_B E) =
      Real.pi * R_B ^ 2 * (barrierTransmission hbar_w V_B b - barrierTransmission hbar_w V_B a) := by
  have hint : IntervalIntegrable (rowleyBarrierDist R_B hbar_w V_B) volume a b :=
    (continuous_rowleyBarrierDist R_B hbar_w V_B).intervalIntegrable a b
  have hderiv : ∀ E ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B x)
        (rowleyBarrierDist R_B hbar_w V_B E) E :=
    fun E _ => hasDerivAt_barrierTransmission_scaled R_B hhw.ne' V_B E
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma tendsto_barrierTransmission_atBot {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B : ℝ) :
    Tendsto (barrierTransmission hbar_w V_B) atBot (𝓝 0) := by
  have hsub : Tendsto (fun E : ℝ => E - V_B) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-V_B) tendsto_id
  have hlin : Tendsto (fun E : ℝ => (2 * Real.pi / hbar_w) * (E - V_B)) atBot atBot := by
    have hc : 0 < 2 * Real.pi / hbar_w := div_pos (mul_pos two_pos Real.pi_pos) hhw
    exact hsub.const_mul_atBot hc
  have hexp : Tendsto (fun E : ℝ => Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) atBot (𝓝 0) := by
    have hfun : (fun E : ℝ => Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) =
        fun E : ℝ => Real.exp ((2 * Real.pi / hbar_w) * (E - V_B)) := by
      ext E
      ring_nf
    rw [hfun]
    exact Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun E : ℝ => 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hdiv := hexp.div hden one_ne_zero
  refine hdiv.congr' (Eventually.of_forall fun E => rfl) |>.mono_right (by simp)

private lemma tendsto_barrierTransmission_atTop {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B : ℝ) :
    Tendsto (barrierTransmission hbar_w V_B) atTop (𝓝 1) := by
  have hsub : Tendsto (fun E : ℝ => E - V_B) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-V_B) tendsto_id
  have hlin : Tendsto (fun E : ℝ => (2 * Real.pi / hbar_w) * (E - V_B)) atTop atTop := by
    have hc : 0 < 2 * Real.pi / hbar_w := div_pos (mul_pos two_pos Real.pi_pos) hhw
    exact hsub.const_mul_atTop hc
  have hexp_inv :
      Tendsto (fun E : ℝ => Real.exp (-(2 * Real.pi * (E - V_B) / hbar_w))) atTop (𝓝 0) := by
    have hfun : (fun E : ℝ => Real.exp (-(2 * Real.pi * (E - V_B) / hbar_w))) =
        fun E : ℝ => Real.exp (-((2 * Real.pi / hbar_w) * (E - V_B))) := by
      ext E
      ring_nf
    rw [hfun]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hden :
      Tendsto (fun E : ℝ => 1 + Real.exp (-(2 * Real.pi * (E - V_B) / hbar_w))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp_inv
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  rw [div_one] at hinv
  have heq : ∀ E : ℝ, 1 / (1 + Real.exp (-(2 * Real.pi * (E - V_B) / hbar_w))) =
      barrierTransmission hbar_w V_B E := by
    intro E
    unfold barrierTransmission
    rw [Real.exp_neg]
    have he_ne : Real.exp (2 * Real.pi * (E - V_B) / hbar_w) ≠ 0 := Real.exp_ne_zero _
    have h1e : 1 + Real.exp (2 * Real.pi * (E - V_B) / hbar_w) ≠ 0 := by positivity
    have h1inv : 1 + (Real.exp (2 * Real.pi * (E - V_B) / hbar_w))⁻¹ ≠ 0 := by positivity
    field_simp [he_ne, h1e, h1inv]
    ring
  exact hinv.congr heq

theorem integrable_rowleyBarrierDist (R_B : ℝ) {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B : ℝ) :
    Integrable (rowleyBarrierDist R_B hbar_w V_B) := by
  let a : ℕ → ℝ := fun n => -(n : ℝ)
  let b : ℕ → ℝ := fun n => (n : ℝ)
  have ha : Tendsto a atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop
  have hfi : ∀ n : ℕ, IntegrableOn (rowleyBarrierDist R_B hbar_w V_B) (Set.Ioc (a n) (b n)) volume :=
    fun n => (continuous_rowleyBarrierDist R_B hbar_w V_B).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hbound : ∀ᶠ n in atTop,
      (∫ E in a n..b n, ‖rowleyBarrierDist R_B hbar_w V_B E‖) ≤ Real.pi * R_B ^ 2 := by
    filter_upwards with n
    have hnorm : (fun E : ℝ => ‖rowleyBarrierDist R_B hbar_w V_B E‖) =
        rowleyBarrierDist R_B hbar_w V_B := by
      ext E
      exact Real.norm_of_nonneg (rowleyBarrierDist_nonneg R_B hhw V_B E)
    rw [hnorm, rowleyBarrierDist_window_integral R_B hhw V_B (a n) (b n)]
    have hdiff_le : barrierTransmission hbar_w V_B (b n) - barrierTransmission hbar_w V_B (a n) ≤ 1 := by
      linarith [barrierTransmission_lt_one hbar_w V_B (b n), barrierTransmission_pos hbar_w V_B (a n)]
    have hpref : 0 ≤ Real.pi * R_B ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg R_B)
    calc
      Real.pi * R_B ^ 2 * (barrierTransmission hbar_w V_B (b n) - barrierTransmission hbar_w V_B (a n))
        ≤ Real.pi * R_B ^ 2 * 1 := mul_le_mul_of_nonneg_left hdiff_le hpref
      _ = Real.pi * R_B ^ 2 := mul_one _
  exact integrable_of_intervalIntegral_norm_bounded (Real.pi * R_B ^ 2) hfi ha hb hbound

/-- **Geometric Fusion Area Conservation:**
Integrating the Rowley–Satchler–Stelson barrier distribution over all energies yields
`∫ E : ℝ, D_B(E) = π R_B²`, strictly independent of `V_B` and curvature `ℏω`. -/
theorem rowleyBarrierDist_univ_integral (R_B : ℝ) {hbar_w : ℝ} (hhw : 0 < hbar_w) (V_B : ℝ) :
    (∫ E : ℝ, rowleyBarrierDist R_B hbar_w V_B E) = Real.pi * R_B ^ 2 := by
  have hderiv : ∀ E : ℝ,
      HasDerivAt (fun x : ℝ => Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B x)
        (rowleyBarrierDist R_B hbar_w V_B E) E :=
    fun E => hasDerivAt_barrierTransmission_scaled R_B hhw.ne' V_B E
  have hint := integrable_rowleyBarrierDist R_B hhw V_B
  have hbot : Tendsto (fun x : ℝ => Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B x)
      atBot (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := Real.pi * R_B ^ 2)).mul
      (tendsto_barrierTransmission_atBot hhw V_B)
  have htop : Tendsto (fun x : ℝ => Real.pi * R_B ^ 2 * barrierTransmission hbar_w V_B x)
      atTop (𝓝 (Real.pi * R_B ^ 2)) := by
    simpa [mul_one] using (tendsto_const_nhds (x := Real.pi * R_B ^ 2)).mul
      (tendsto_barrierTransmission_atTop hhw V_B)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith [hftc]

end InfoGeometry.Nuclear.RowleyBarrierDistributionBridge
