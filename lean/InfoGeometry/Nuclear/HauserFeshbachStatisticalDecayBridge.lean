/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hauser–Feshbach Statistical Decay, Reciprocity, & Optical-Model Unitarity Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Optical-Model `S`-Matrix Unitarity & Transmission Coefficient (`T_ℓ = 1 - |S_ℓ|²`):**
   Proves `0 ≤ T_ℓ ≤ 1` for contractive elastic `S`-matrix elements `‖S‖ ≤ 1`,
   elastic limit `T_ℓ = 0 ↔ ‖S‖ = 1`, maximal absorption `T_ℓ = 1 ↔ S = 0`,
   and the partial-wave reaction cross-section unitarity bound
   `0 ≤ σ_reac,ℓ ≤ (π / k²) (2ℓ + 1)`.
2. **Hauser–Feshbach Branching Ratios & Flux Conservation:**
   Defines `hfBranching T c = T c / ∑ d, T d`, proving nonnegativity, unit bound,
   sum-to-one probability normalization, overall transmission scaling invariance,
   and exact channel-sum conservation `∑ b, hfCrossSection k g T a b = hfFormationCS (k a) (g a) (T a)`.
3. **Time-Reversal Detailed-Balance Reciprocity:**
   Proves `k a ^ 2 * g b * σ_{a → b} = k b ^ 2 * g a * σ_{b → a}` identically for any
   compound-nucleus channel space `(k, g, T)`.
4. **Weisskopf–Ewing Evaporation Rate Cancellation:**
   Proves exact cancellation of the common compound-nucleus level density `ρ_cn` in
   statistical exit-channel branching ratios.
-/

namespace InfoGeometry.Nuclear.HauserFeshbachStatisticalDecayBridge

/-- Optical-model partial-wave transmission coefficient `T(S) = 1 - ‖S‖²`. -/
noncomputable def opticalTransmission (S : ℂ) : ℝ :=
  1 - ‖S‖ ^ 2

theorem opticalTransmission_bounds {S : ℂ} (hS : ‖S‖ ≤ 1) :
    0 ≤ opticalTransmission S ∧ opticalTransmission S ≤ 1 := by
  unfold opticalTransmission
  have hnorm : 0 ≤ ‖S‖ := norm_nonneg S
  have hsq_le : ‖S‖ ^ 2 ≤ 1 := by nlinarith [hnorm, hS]
  have hsq_nonneg : 0 ≤ ‖S‖ ^ 2 := sq_nonneg ‖S‖
  exact ⟨by linarith [hsq_le], by linarith [hsq_nonneg]⟩

theorem opticalTransmission_eq_zero_iff {S : ℂ} (hS : ‖S‖ ≤ 1) :
    opticalTransmission S = 0 ↔ ‖S‖ = 1 := by
  unfold opticalTransmission
  have hnorm : 0 ≤ ‖S‖ := norm_nonneg S
  constructor
  · intro h
    nlinarith [hnorm, hS, h]
  · intro h
    rw [h]
    ring

theorem opticalTransmission_eq_one_iff (S : ℂ) :
    opticalTransmission S = 1 ↔ S = 0 := by
  unfold opticalTransmission
  constructor
  · intro h
    have hsq : ‖S‖ ^ 2 = 0 := by linarith [h]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

/-- Partial-wave reaction cross section `(π / k²) (2ℓ + 1) (1 - ‖S‖²)`. -/
noncomputable def partialWaveReactionCS (k : ℝ) (ℓ : ℕ) (S : ℂ) : ℝ :=
  (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) * opticalTransmission S

theorem partialWaveReactionCS_le_unitarity {k : ℝ} (hk : 0 < k) (ℓ : ℕ)
    {S : ℂ} (hS : ‖S‖ ≤ 1) :
    0 ≤ partialWaveReactionCS k ℓ S ∧
      partialWaveReactionCS k ℓ S ≤ (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) := by
  unfold partialWaveReactionCS
  have ⟨hT0, hT1⟩ := opticalTransmission_bounds hS
  have hpref : 0 ≤ (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk2 : 0 < k ^ 2 := pow_pos hk 2
    positivity
  constructor
  · exact mul_nonneg hpref hT0
  · calc
      (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) * opticalTransmission S
        ≤ (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left hT1 hpref
      _ = (Real.pi / k ^ 2) * (2 * (ℓ : ℝ) + 1) := mul_one _

/-- Hauser–Feshbach statistical decay branching fraction `T c / ∑ d, T d`. -/
noncomputable def hfBranching {m : ℕ} (T : Fin m → ℝ) (c : Fin m) : ℝ :=
  T c / ∑ d : Fin m, T d

theorem hfBranching_nonneg {m : ℕ} {T : Fin m → ℝ}
    (hT : ∀ d, 0 ≤ T d) (c : Fin m) :
    0 ≤ hfBranching T c := by
  unfold hfBranching
  have hsum : 0 ≤ ∑ d : Fin m, T d := Finset.sum_nonneg (fun d _ => hT d)
  exact div_nonneg (hT c) hsum

theorem hfBranching_le_one {m : ℕ} {T : Fin m → ℝ}
    (hT : ∀ d, 0 ≤ T d) (hsum : 0 < ∑ d : Fin m, T d) (c : Fin m) :
    hfBranching T c ≤ 1 := by
  unfold hfBranching
  rw [div_le_one hsum]
  exact Finset.single_le_sum (fun d _ => hT d) (Finset.mem_univ c)

theorem hfBranching_sum_eq_one {m : ℕ} {T : Fin m → ℝ}
    (hsum : ∑ d : Fin m, T d ≠ 0) :
    ∑ c : Fin m, hfBranching T c = 1 := by
  unfold hfBranching
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hsum]

theorem hfBranching_scale_invariant {m : ℕ} (T : Fin m → ℝ)
    {α : ℝ} (hα : α ≠ 0) (c : Fin m) :
    hfBranching (fun d => α * T d) c = hfBranching T c := by
  unfold hfBranching
  rw [← Finset.mul_sum]
  exact mul_div_mul_left (T c) (∑ d : Fin m, T d) hα

/-- Compound-nucleus formation cross section `(π / k²) * g * T_a`. -/
noncomputable def hfFormationCS (k g T_a : ℝ) : ℝ :=
  (Real.pi / k ^ 2) * g * T_a

/-- Hauser–Feshbach channel-to-channel cross section `σ_{a → b} = σ_CN(a) * B(b)`. -/
noncomputable def hfCrossSection {m : ℕ} (k g T : Fin m → ℝ) (a b : Fin m) : ℝ :=
  hfFormationCS (k a) (g a) (T a) * hfBranching T b

theorem hfCrossSection_sum_eq_formation {m : ℕ} (k g : Fin m → ℝ)
    {T : Fin m → ℝ} (hsum : ∑ d : Fin m, T d ≠ 0) (a : Fin m) :
    ∑ b : Fin m, hfCrossSection k g T a b = hfFormationCS (k a) (g a) (T a) := by
  unfold hfCrossSection
  rw [← Finset.mul_sum, hfBranching_sum_eq_one hsum, mul_one]

/-- **Hauser–Feshbach Detailed-Balance Reciprocity:**
`k_a² g_b σ_{a → b} = k_b² g_a σ_{b → a}` for all open channels `a, b` (`k a ≠ 0`, `k b ≠ 0`). -/
theorem hfCrossSection_reciprocity {m : ℕ} {k : Fin m → ℝ}
    (hk : ∀ c, k c ≠ 0) (g T : Fin m → ℝ) (a b : Fin m) :
    k a ^ 2 * g b * hfCrossSection k g T a b =
      k b ^ 2 * g a * hfCrossSection k g T b a := by
  unfold hfCrossSection hfFormationCS hfBranching
  have hka : k a ≠ 0 := hk a
  have hkb : k b ≠ 0 := hk b
  field_simp [hka, hkb]

/-- Weisskopf–Ewing differential statistical evaporation weight `(ρ_res / (2π ρ_cn)) * T_b`. -/
noncomputable def weisskopfRate (ρ_res ρ_cn T_b : ℝ) : ℝ :=
  (ρ_res / (2 * Real.pi * ρ_cn)) * T_b

/-- Exact cancellation of the compound-nucleus total level density `ρ_cn` inside statistical
exit-channel branching ratios. -/
theorem weisskopf_branching_independent_of_cn_density {m : ℕ}
    (ρ_res T : Fin m → ℝ) {ρ_cn : ℝ} (hρ : ρ_cn ≠ 0) (b : Fin m) :
    hfBranching (fun c => weisskopfRate (ρ_res c) ρ_cn (T c)) b =
      hfBranching (fun c => ρ_res c * T c) b := by
  have hrate : ∀ c : Fin m,
      weisskopfRate (ρ_res c) ρ_cn (T c) =
        (1 / (2 * Real.pi * ρ_cn)) * (ρ_res c * T c) := by
    intro c
    unfold weisskopfRate
    ring
  simp_rw [hrate]
  have hpref : (1 / (2 * Real.pi * ρ_cn)) ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hρ)
  exact hfBranching_scale_invariant (fun c => ρ_res c * T c) hpref b

end InfoGeometry.Nuclear.HauserFeshbachStatisticalDecayBridge
