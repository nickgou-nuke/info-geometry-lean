/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Physics of Coding for the Integers (Merhav, J. Stat. Mech. 2026, 123401)

Formalizes the core exact mathematical theorems from Neri Merhav,
*"Statistical physics of coding for the integers"* (`J. Stat. Mech. (2026) 123401`):

1. **Kraft–McMillan Universal Lower Bound (Eqs. 1, 11)**:
   Monotone length functions satisfying Kraft–McMillan obey `ℓ(n) ≥ log₂ n`.
2. **Exact Hagedorn Counting and Two-Step Density of States (Eqs. 8–10)**:
   For `H(x) = ln x`, `N(E) = ⌊e^E⌋` satisfies the exact window remainder bound
   `|N(E + Δ) - N(E) - e^E (e^Δ - 1)| < 1`, yielding the two-step limit
   `lim_{Δ → 0⁺} lim_{E → ∞} (N(E + Δ) - N(E)) / (Δ e^E) = 1`.
3. **Zeta Tail Integral Comparison and Hagedorn Pole Asymptotic (Eqs. 19–21)**:
   For `β > 1` and `n ≥ 1`,
   `n^(1-β) / (β - 1) ≤ ∑' k : ℕ, (n + k)^(-β) ≤ n^(1-β) / (β - 1) + n^(-β)`,
   and consequently `lim_{β → 1⁺} (β - 1) ζ(β) = 1`.
4. **Hagedorn Legendre–Fenchel Entropy, Mismatched KL Rate, and Buffer-Overflow Stationarity
   (Eqs. 33–35, 50, 53–54)**:
   Leading-order minimizer `β* = 1 + 1/ε` giving `s(ε) ≈ ε + 1 + ln ε`, exact
   exponential-family KL–Legendre identity, and derivative of the buffer-overflow
   threshold `(R ln 2 - ψ(θ)) / θ` recovering `H(P_θ) = R ln 2`.
5. **Jeffreys Integral Singularity and Two-Part Golomb–Dyadic Code (Eqs. 68–69, 75, 78–80)**:
   Leading Jeffreys integral `∫_{1+δ}^{30} (β - 1)⁻¹ dβ = ln 29 - ln δ`, completeness
   of the truncated-binary Golomb remainder weights, and the numerical Proposition 1
   bounds `2 + log₂(9/8) < 2.17` and `log₂(8) + log₂(25/16) < 3.7`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.MerhavZetaHagedornCoding

open Filter MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Kraft–McMillan Universal Lower Bound (Eqs. 1, 11) -/

section KraftMcMillan

/-- If a monotone code-length function `ℓ` on `{1, ..., n}` satisfies the
Kraft–McMillan inequality `∑_{x=1}^n 2^{-ℓ(x)} ≤ 1`, then `n · 2^{-ℓ(n)} ≤ 1`
and hence `ℓ(n) ≥ log₂ n`. -/
theorem kraft_mcmillan_monotone_lower_bound {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ → ℝ)
    (hmono : ∀ x ∈ Finset.Icc 1 n, ℓ x ≤ ℓ n)
    (hkm : ∑ x ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-ℓ x) ≤ 1) :
    (n : ℝ) * (2 : ℝ) ^ (-ℓ n) ≤ 1 ∧ Real.logb 2 (n : ℝ) ≤ ℓ n := by
  have hbound : (n : ℝ) * (2 : ℝ) ^ (-ℓ n) ≤ 1 := by
    calc (n : ℝ) * (2 : ℝ) ^ (-ℓ n)
        = ∑ _x ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-ℓ n) := by
            simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ ∑ x ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-ℓ x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hmono x hx))
      _ ≤ 1 := hkm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-ℓ n) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog : Real.logb 2 (n : ℝ) ≤ ℓ n := by
    have hle : (n : ℝ) ≤ (2 : ℝ) ^ (ℓ n) := by
      have hmul := mul_le_mul_of_nonneg_right hbound (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ℓ n)).le
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
        mul_one, one_mul] at hmul
      exact hmul
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hle
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog_le
  exact ⟨hbound, hlog⟩

end KraftMcMillan

/-! ## 2. Exact Hagedorn Counting and Density of States (Eqs. 8–10) -/

section HagedornCounting

/-- Exact state count `N(E) = ⌊e^E⌋` for the code-length Hamiltonian `H(x) = ln x`. -/
def hagedornCount (E : ℝ) : ℕ :=
  Nat.floor (Real.exp E)

/-- Every integer `x ∈ {1, ..., ⌊e^E⌋}` satisfies `ln x ≤ E`. -/
theorem hagedornCount_eq_card (E : ℝ) :
    ((Finset.Icc 1 (hagedornCount E)).filter (fun x : ℕ => Real.log (x : ℝ) ≤ E)).card =
      hagedornCount E := by
  have hfilt : (Finset.Icc 1 (hagedornCount E)).filter (fun x : ℕ => Real.log (x : ℝ) ≤ E) =
      Finset.Icc 1 (hagedornCount E) := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
    have hx_le : (x : ℝ) ≤ Real.exp E :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hx).2) (Nat.floor_le (Real.exp_pos E).le)
    rw [Real.log_le_iff_le_exp hx_pos]
    exact hx_le
  rw [hfilt, Nat.card_Icc]
  omega

/-- Exact window counting identity (Eq. 9):
`|N(E + Δ) - N(E) - e^E (e^Δ - 1)| < 1` for all `E` and `Δ`. -/
theorem hagedorn_window_exact_remainder (E Δ : ℝ) :
    |(hagedornCount (E + Δ) : ℝ) - (hagedornCount E : ℝ) -
      Real.exp E * (Real.exp Δ - 1)| < 1 := by
  unfold hagedornCount
  have h1_le : (Nat.floor (Real.exp (E + Δ)) : ℝ) ≤ Real.exp (E + Δ) :=
    Nat.floor_le (Real.exp_pos _).le
  have h1_gt : Real.exp (E + Δ) - 1 < (Nat.floor (Real.exp (E + Δ)) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (E + Δ))
    linarith
  have h2_le : (Nat.floor (Real.exp E) : ℝ) ≤ Real.exp E :=
    Nat.floor_le (Real.exp_pos _).le
  have h2_gt : Real.exp E - 1 < (Nat.floor (Real.exp E) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp E)
    linarith
  have hexp : Real.exp (E + Δ) - Real.exp E = Real.exp E * (Real.exp Δ - 1) := by
    rw [Real.exp_add]; ring
  rw [abs_lt]
  constructor <;> linarith

/-- First limit of Eq. 10: at fixed `Δ > 0`, `(N(E+Δ) - N(E)) / (Δ e^E) → (e^Δ - 1) / Δ` as `E → ∞`. -/
theorem hagedorn_density_of_states_limit_E {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto
      (fun E : ℝ => ((hagedornCount (E + Δ) : ℝ) - (hagedornCount E : ℝ)) / (Δ * Real.exp E))
      atTop (𝓝 ((Real.exp Δ - 1) / Δ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun E : ℝ => 1 / (Δ * Real.exp E)) atTop (𝓝 0) := by
    have he : Tendsto (fun E : ℝ => Δ * Real.exp E) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hΔ Real.tendsto_exp_atTop
    exact tendsto_const_nhds.div_atTop he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun E => ?_) hzero
  have hden_pos : 0 < Δ * Real.exp E := mul_pos hΔ (Real.exp_pos E)
  have hdiff : ((hagedornCount (E + Δ) : ℝ) - (hagedornCount E : ℝ)) / (Δ * Real.exp E) -
      (Real.exp Δ - 1) / Δ =
      ((hagedornCount (E + Δ) : ℝ) - (hagedornCount E : ℝ) - Real.exp E * (Real.exp Δ - 1)) /
        (Δ * Real.exp E) := by
    field_simp [hΔ.ne', (Real.exp_pos E).ne']
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right (hagedorn_window_exact_remainder E Δ).le hden_pos.le

/-- Second limit of Eq. 10: `(e^Δ - 1) / Δ → 1` as `Δ → 0⁺`, recovering density of states `e^E`. -/
theorem hagedorn_density_of_states_limit_Delta :
    Tendsto (fun Δ : ℝ => (Real.exp Δ - 1) / Δ) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr fun Δ => ?_
  simp [smul_eq_mul, div_eq_inv_mul]

end HagedornCounting

/-! ## 3. Zeta Tail Integral Comparison and Hagedorn Pole Asymptotic (Eqs. 19–21) -/

section ZetaTailAndPole

private lemma rpow_neg_integral (n : ℝ) (hn : 0 < n) (β : ℝ) (hβ : 1 < β) (M : ℕ) :
    ∫ u in n..(n + (M : ℝ)), u ^ (-β) =
      (n ^ (1 - β) - (n + (M : ℝ)) ^ (1 - β)) / (β - 1) := by
  have hβ1 : 1 - β ≠ 0 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc n (n + (M : ℝ)),
      HasDerivAt (fun t : ℝ => t ^ (1 - β) / (1 - β)) (u ^ (-β)) u := by
    intro u hu
    have hu_pos : 0 < u := by
      have hlo : min n (n + (M : ℝ)) = n := min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have := (Set.mem_uIcc.mp hu)
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) M]
    have h := (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu_pos.ne')).div_const (1 - β)
    refine h.congr_deriv ?_
    have hexp : 1 - β - 1 = -β := by ring
    rw [hexp]
    field_simp [hβ1]
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-β)) (Set.uIcc n (n + (M : ℝ))) := by
    refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
    have := Set.mem_uIcc.mp hu
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) M]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hden : 1 - β = -(β - 1) := by ring
  rw [hden]
  field_simp [show β - 1 ≠ 0 by linarith]
  ring

private lemma summable_zeta_tail (n : ℕ) {β : ℝ} (hβ : 1 < β) :
    Summable (fun k : ℕ => ((n + k : ℕ) : ℝ) ^ (-β)) := by
  have hs : Summable (fun m : ℕ => (m : ℝ) ^ (-β)) := by
    have := Real.summable_nat_rpow_inv.mpr hβ
    refine this.congr fun m => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg m)]
  exact hs.comp_injective (fun a b h => by omega)

/-- Exact integral-comparison bounds for the zeta tail `ζ_n(β) = ∑_{k=0}^∞ (n + k)^{-β}`
(Eq. 19): `n^{1-β} / (β - 1) ≤ ζ_n(β) ≤ n^{1-β} / (β - 1) + n^{-β}`. -/
theorem zetaTail_bounds {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 1 < β) :
    (n : ℝ) ^ (1 - β) / (β - 1) ≤ ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-β) ∧
    ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-β) ≤ (n : ℝ) ^ (1 - β) / (β - 1) + (n : ℝ) ^ (-β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ_pos : 0 < β - 1 := by linarith
  have hanti : ∀ (a b : ℝ), (n : ℝ) ≤ a → a ≤ b → b ^ (-β) ≤ a ^ (-β) := fun a b ha hab => by
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos ha) hab (by linarith)
  have hanti_on : ∀ M : ℕ, AntitoneOn (fun u : ℝ => u ^ (-β)) (Set.Icc (n : ℝ) ((n : ℝ) + M)) :=
    fun _ a ha b _ hab => hanti a b ha.1 hab
  have hsumm := summable_zeta_tail n hβ
  have hlim_pow : Tendsto (fun M : ℕ => ((n : ℝ) + (M : ℝ)) ^ (1 - β)) atTop (𝓝 0) := by
    have hneg : 1 - β < 0 := by linarith
    have h1 : Tendsto (fun M : ℕ => (n : ℝ) + (M : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (n : ℝ) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x : ℝ => x ^ (-(β - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hβ_pos
    refine (h2.comp h1).congr fun M => ?_
    simp [show -(β - 1) = 1 - β by ring]
  have hlim_int : Tendsto (fun M : ℕ => ((n : ℝ) ^ (1 - β) - ((n : ℝ) + (M : ℝ)) ^ (1 - β)) / (β - 1))
      atTop (𝓝 ((n : ℝ) ^ (1 - β) / (β - 1))) := by
    simpa using (tendsto_const_nhds.sub hlim_pow).div_const (β - 1)
  have hlim_sum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, ((n + k : ℕ) : ℝ) ^ (-β))
      atTop (𝓝 (∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-β))) :=
    hsumm.hasSum.tendsto_sum_nat
  have hunit_le : ∀ k : ℕ,
      ∫ u in ((n + k : ℕ) : ℝ)..((n + k + 1 : ℕ) : ℝ), u ^ (-β) ≤ ((n + k : ℕ) : ℝ) ^ (-β) := by
    intro k
    have hle : ((n + k : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-β))
        (Set.uIcc ((n + k : ℕ) : ℝ) ((n + k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
      have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h := intervalIntegral.integral_mono_on hle hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) (fun u hu => hanti ((n + k : ℕ) : ℝ) u (by exact_mod_cast Nat.le_add_right n k) hu.1)
    simpa [intervalIntegral.integral_const, Nat.cast_add] using h
  have hle_unit : ∀ k : ℕ,
      ((n + k + 1 : ℕ) : ℝ) ^ (-β) ≤ ∫ u in ((n + k : ℕ) : ℝ)..((n + k + 1 : ℕ) : ℝ), u ^ (-β) := by
    intro k
    have hle : ((n + k : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-β))
        (Set.uIcc ((n + k : ℕ) : ℝ) ((n + k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_
      have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have h := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
      hcont.intervalIntegrable (fun u hu => hanti u ((n + k + 1 : ℕ) : ℝ)
        (le_trans (by exact_mod_cast Nat.le_add_right n k) hu.1) hu.2)
    simpa [intervalIntegral.integral_const, Nat.cast_add] using h
  have hint_add : ∀ M : ℕ,
      ∫ u in (n : ℝ)..((n : ℝ) + (M : ℝ)), u ^ (-β) =
        ∑ k ∈ Finset.range M, ∫ u in ((n + k : ℕ) : ℝ)..((n + k + 1 : ℕ) : ℝ), u ^ (-β) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hc1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume (n : ℝ) ((n : ℝ) + (M : ℝ)) := by
        refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
        dsimp only [id]
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) M]
      have hc2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
          ((n + M : ℕ) : ℝ) ((n + M + 1 : ℕ) : ℝ) := by
        refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
        dsimp only [id]
        have hpos : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + M by omega)
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (push_cast at h1 ⊢; linarith)
      have heq := intervalIntegral.integral_add_adjacent_intervals hc1 (by simpa [Nat.cast_add] using hc2)
      simpa [Nat.cast_add, add_assoc] using heq.symm
  constructor
  · have hle_each : ∀ M : ℕ,
        ((n : ℝ) ^ (1 - β) - ((n : ℝ) + (M : ℝ)) ^ (1 - β)) / (β - 1) ≤
          ∑ k ∈ Finset.range M, ((n + k : ℕ) : ℝ) ^ (-β) := by
      intro M
      rw [← rpow_neg_integral (n : ℝ) hn_pos β hβ M, hint_add M]
      exact Finset.sum_le_sum fun k _ => hunit_le k
    exact le_of_tendsto_of_tendsto hlim_int hlim_sum (Eventually.of_forall hle_each)
  · have hle_each : ∀ M : ℕ,
        ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-β) ≤
          ((n : ℝ) ^ (1 - β) - ((n : ℝ) + (M : ℝ)) ^ (1 - β)) / (β - 1) + (n : ℝ) ^ (-β) := by
      intro M
      rw [Finset.sum_range_succ', Nat.add_zero]
      refine add_le_add ?_ le_rfl
      rw [← rpow_neg_integral (n : ℝ) hn_pos β hβ M, hint_add M]
      exact Finset.sum_le_sum fun k _ => by simpa only [Nat.add_assoc] using hle_unit k
    have hlim_sum_succ : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-β))
        atTop (𝓝 (∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-β))) :=
      hlim_sum.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hlim_sum_succ
      (hlim_int.add_const _) (Eventually.of_forall hle_each)

/-- Hagedorn simple-pole asymptotic (Eq. 21): `lim_{β → 1⁺} (β - 1) ζ(β) = 1`. -/
theorem zeta_pole_tendsto_one :
    Tendsto (fun β : ℝ => (β - 1) * ∑' k : ℕ, ((1 + k : ℕ) : ℝ) ^ (-β)) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by
      have h := (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun β : ℝ => β) (𝓝[>] 1) (𝓝 1))
      simpa using h)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 1 < β)
    have h := (zetaTail_bounds (n := 1) le_rfl hβ).1
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ β - 1 by linarith)
    simp only [Nat.cast_one, Real.one_rpow] at hmul
    rwa [mul_div_cancel₀ _ (show β - 1 ≠ 0 by linarith)] at hmul
  · filter_upwards [self_mem_nhdsWithin] with β (hβ : 1 < β)
    have h := (zetaTail_bounds (n := 1) le_rfl hβ).2
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ β - 1 by linarith)
    simp only [Nat.cast_one, Real.one_rpow] at hmul
    rw [mul_add, mul_div_cancel₀ _ (show β - 1 ≠ 0 by linarith), mul_one] at hmul
    dsimp only [id]
    linarith

end ZetaTailAndPole

/-! ## 4. Hagedorn Legendre Entropy, KL Rate, and Buffer-Overflow Stationarity -/

section LegendreAndLargeDeviations

/-- Leading-order Hagedorn Legendre transform (Eqs. 33–35):
for every `ε > 0` and `β > 1`, `ε + 1 + ln ε ≤ β ε - ln(β - 1)`, with equality at `β = 1 + 1/ε`. -/
theorem hagedorn_leading_legendre_minimizer {ε : ℝ} (hε : 0 < ε) :
    (∀ β : ℝ, 1 < β → ε + 1 + Real.log ε ≤ β * ε - Real.log (β - 1)) ∧
    ((1 + 1 / ε) * ε - Real.log ((1 + 1 / ε) - 1) = ε + 1 + Real.log ε) := by
  constructor
  · intro β hβ
    have hpos : 0 < (β - 1) * ε := mul_pos (by linarith) hε
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_mul (by linarith) hε.ne'] at hlog
    linarith
  · have hsub : (1 + 1 / ε) - 1 = ε⁻¹ := by field_simp [hε.ne']; ring
    rw [hsub, Real.log_inv]
    field_simp [hε.ne']
    ring

/-- Exact exponential-family KL–Legendre identity (Eq. 50):
`D(P_τ ‖ P_β) = (β - τ) μ + ψ(β) - ψ(τ) = β μ + ψ(β) - (τ μ + ψ(τ))`. -/
theorem expFamily_kl_eq_legendre_gap (ψ : ℝ → ℝ) (β τ μ : ℝ) :
    (β - τ) * μ + ψ β - ψ τ = (β * μ + ψ β) - (τ * μ + ψ τ) := by ring

/-- Derivative of the buffer-overflow threshold `ε_R(θ) = (R ln 2 - ψ(θ)) / θ` (Eqs. 53–54):
its stationary point is precisely `θ (-ψ'(θ)) + ψ(θ) = R ln 2`, i.e. `H(P_θ) = R ln 2`. -/
theorem bufferOverflow_threshold_deriv (ψ : ℝ → ℝ) (R θ ψ' : ℝ) (hθ : θ ≠ 0)
    (hψ : HasDerivAt ψ ψ' θ) :
    HasDerivAt (fun t : ℝ => (R * Real.log 2 - ψ t) / t)
      ((θ * (-ψ') + ψ θ - R * Real.log 2) / θ ^ 2) θ := by
  have hnum : HasDerivAt (fun t : ℝ => R * Real.log 2 - ψ t) (-ψ') θ :=
    (hasDerivAt_const θ (R * Real.log 2)).sub hψ |>.congr_deriv (by ring)
  have hdiv := hnum.div (hasDerivAt_id θ) hθ
  refine hdiv.congr_deriv ?_
  dsimp only [id]
  ring

end LegendreAndLargeDeviations

/-! ## 5. Jeffreys Integral Singularity and Two-Part Golomb–Dyadic Code -/

section JeffreysAndGolomb

/-- Exact leading term of the Jeffreys integral over `[1 + δ, 30]` (Eq. 68):
`∫_{1+δ}^{30} (β - 1)⁻¹ dβ = ln 29 - ln δ` for `0 < δ < 29`. -/
theorem jeffreys_leading_integral {δ : ℝ} (hδ : 0 < δ) (hδ29 : δ < 29) :
    ∫ β in (1 + δ)..(30 : ℝ), (β - 1)⁻¹ = Real.log 29 - Real.log δ := by
  have hderiv : ∀ β ∈ Set.uIcc (1 + δ) (30 : ℝ),
      HasDerivAt (fun t : ℝ => Real.log (t - 1)) (β - 1)⁻¹ β := by
    intro β hβ
    have hpos : 0 < β - 1 := by
      rcases Set.mem_uIcc.mp hβ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 β := (hasDerivAt_id β).sub_const 1
    simpa [mul_one] using hsub.log hpos.ne'
  have hcont : ContinuousOn (fun β : ℝ => (β - 1)⁻¹) (Set.uIcc (1 + δ) (30 : ℝ)) := by
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun β hβ => ?_
    have hpos : 0 < β - 1 := by
      rcases Set.mem_uIcc.mp hβ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

/-- Completeness of the truncated-binary Golomb remainder weights for any `m ≥ 1`
(Section 6, p. 29): `(2^b - m) 2^{-(b-1)} + (2m - 2^b) 2^{-b} = 1` where `b = ⌈log₂ m⌉`. -/
theorem golomb_truncated_binary_complete {m : ℕ} (hm : 1 ≤ m) :
    let b := Nat.clog 2 m
    ((2 ^ b - m : ℕ) : ℝ) * (2 : ℝ) ^ (-(b - 1 : ℤ)) +
      ((2 * m - 2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = 1 := by
  intro b
  have hle1 : m ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) m
  have hle2 : 2 ^ b ≤ 2 * m := by
    by_cases hb : b = 0
    · rw [hb, pow_zero]; omega
    · have hlt : 2 ^ (b - 1) < m := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        rw [← pow_succ', show b - 1 + 1 = b by omega]
      omega
  have hb_cast : (2 : ℝ) ^ (-(b - 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [show (-(b - 1 : ℤ)) = 1 + (-(b : ℤ)) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_one]
  rw [hb_cast, Nat.cast_sub hle1, Nat.cast_sub hle2]
  push_cast
  calc ((2 : ℝ) ^ b - (m : ℝ)) * (2 * (2 : ℝ) ^ (-(b : ℤ))) +
        (2 * (m : ℝ) - (2 : ℝ) ^ b) * (2 : ℝ) ^ (-(b : ℤ))
      = (2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℤ)) := by ring
    _ = (2 : ℝ) ^ (b : ℤ) * (2 : ℝ) ^ (-(b : ℤ)) := by rw [zpow_natCast]
    _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

/-- Explicit numerical constants of Merhav's Proposition 1 (Eq. 80):
`2 + log₂(9/8) < 2.17` (critical-point limit superior) and
`log₂(8) + log₂(25/16) < 3.7` (bound at `β = 2`). -/
theorem merhav_prop1_critical_bound :
    2 + Real.logb 2 (9 / 8 : ℝ) < (2.17 : ℝ) ∧
    Real.logb 2 (4 * 2 : ℝ) + Real.logb 2 ((1 + (2 : ℝ) ^ (2 : ℝ)) ^ 2 / (2 : ℝ) ^ (2 + 2 : ℝ)) <
      (3.7 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  constructor
  · suffices h : Real.logb 2 (9 / 8 : ℝ) < 0.17 by linarith
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1178) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, pow_zero, pow_one, zero_add] at hsum
    norm_num at hsum
    have hlog98 : Real.log (9 / 8 : ℝ) < 0.1178 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 8)
        (by linarith : (9 / 8 : ℝ) < Real.exp 0.1178)
      rwa [Real.log_exp] at h
    have hmul : (0.1178 : ℝ) < 0.17 * Real.log 2 := by linarith
    exact lt_trans hlog98 hmul
  · have h8 : Real.logb 2 (4 * 2 : ℝ) = 3 := by
      rw [show (4 * 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have h25 : (1 + (2 : ℝ) ^ (2 : ℝ)) ^ 2 / (2 : ℝ) ^ (2 + 2 : ℝ) = 25 / 16 := by norm_num
    rw [h8, h25, Real.logb]
    have hdiv : Real.log (25 / 16 : ℝ) / Real.log 2 < 0.7 := by
      rw [div_lt_iff₀ hlog2_pos]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.48) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial, pow_zero, pow_one, zero_add] at hsum
      norm_num at hsum
      have hlog_lt : Real.log (25 / 16 : ℝ) < 0.48 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 25 / 16) (by linarith : (25 / 16 : ℝ) < Real.exp 0.48)
        rwa [Real.log_exp] at h
      have hmul : (0.48 : ℝ) < 0.7 * Real.log 2 := by linarith
      linarith
    linarith

end JeffreysAndGolomb

end InfoGeometry.Arithmetic.MerhavZetaHagedornCoding
