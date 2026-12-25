/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balaban RG 1-Loop Asymptotic Freedom & Uniform Colimit Gap Bounds

Formalizes the constructive 1-loop non-Abelian running coupling and finite-stage
Balaban ultraviolet stability recurrence:
1. **1-Loop Asymptotic Freedom (`ymRunningCouplingSq`):**
   `g²(t) = g₀² / (1 + 2 * b₀ * g₀² * t)` for `b₀ > 0`, `g₀² > 0`, `t ≥ 0`:
   - UV positivity and uniform upper bound `0 < g²(t) ≤ g₀²` (no UV Landau pole),
   - UV monotonicity `t₁ ≤ t₂ → g²(t₂) ≤ g²(t₁)`,
   - exact RG semigroup additivity `(g²(t₁ + t₂))⁻¹ = (g²(t₁))⁻¹ + 2 * b₀ * t₂`,
   - exact Callan–Symanzik 1-loop β-function ODE
     `HasDerivAt (ymRunningCouplingSq g0Sq b0) (-2 * b0 * (ymRunningCouplingSq g0Sq b0 t) ^ 2) t`.
2. **Balaban Inductive Gap Stability:**
   If finite-stage gaps `Δ k` satisfy `Δ (k + 1) ≥ c k * Δ k` with `0 < c k` and
   `Δ 0 > 0`, then `Δ n ≥ (∏ k ∈ Finset.range n, c k) * Δ 0 > 0` for every stage `n`.
   (Note: this establishes uniform positive lower bounds for finite-stage/product-bounded
   RG recurrences, not a full 4D continuum measure construction.)
-/

noncomputable section

namespace InfoGeometry.Canonical.BalabanRGAsymptoticFreedomGapBridge

section AsymptoticFreedom

/-- 1-loop non-Abelian running coupling squared `g²(t) = g₀² / (1 + 2 * b₀ * g₀² * t)`
    where `t = log (μ / μ₀) ≥ 0` in the UV (`b₀ > 0`). -/
def ymRunningCouplingSq (g0Sq b0 t : ℝ) : ℝ :=
  g0Sq / (1 + 2 * b0 * g0Sq * t)

lemma ym_denom_pos {g0Sq b0 t : ℝ} (hg : 0 < g0Sq) (hb : 0 < b0) (ht : 0 ≤ t) :
    0 < 1 + 2 * b0 * g0Sq * t := by
  have hnonneg : 0 ≤ 2 * b0 * g0Sq * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb.le) hg.le) ht
  linarith [hnonneg]

/-- **UV Positivity:** `g²(t) > 0` for all `t ≥ 0` (no finite-scale UV breakdown). -/
theorem ymRunningCouplingSq_pos {g0Sq b0 t : ℝ}
    (hg : 0 < g0Sq) (hb : 0 < b0) (ht : 0 ≤ t) :
    0 < ymRunningCouplingSq g0Sq b0 t := by
  unfold ymRunningCouplingSq
  exact div_pos hg (ym_denom_pos hg hb ht)

/-- **UV Uniform Boundedness:** `g²(t) ≤ g₀²` for all `t ≥ 0`. -/
theorem ymRunningCouplingSq_le_init {g0Sq b0 t : ℝ}
    (hg : 0 < g0Sq) (hb : 0 < b0) (ht : 0 ≤ t) :
    ymRunningCouplingSq g0Sq b0 t ≤ g0Sq := by
  unfold ymRunningCouplingSq
  have hden : 1 ≤ 1 + 2 * b0 * g0Sq * t := by
    have hnonneg : 0 ≤ 2 * b0 * g0Sq * t :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb.le) hg.le) ht
    linarith [hnonneg]
  exact div_le_self hg.le hden

/-- **Asymptotic Freedom Monotonicity:** `t₁ ≤ t₂ → g²(t₂) ≤ g²(t₁)`. -/
theorem ymRunningCouplingSq_antitone {g0Sq b0 t₁ t₂ : ℝ}
    (hg : 0 < g0Sq) (hb : 0 < b0) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ymRunningCouplingSq g0Sq b0 t₂ ≤ ymRunningCouplingSq g0Sq b0 t₁ := by
  unfold ymRunningCouplingSq
  have hden1 : 0 < 1 + 2 * b0 * g0Sq * t₁ := ym_denom_pos hg hb ht₁
  have hden12 : 1 + 2 * b0 * g0Sq * t₁ ≤ 1 + 2 * b0 * g0Sq * t₂ := by
    have h2bg : 0 ≤ 2 * b0 * g0Sq := mul_nonneg (mul_nonneg (by norm_num) hb.le) hg.le
    nlinarith [h12, h2bg]
  exact div_le_div_of_nonneg_left hg.le hden1 hden12

/-- **1-Loop RG Semigroup Additivity:**
    `(g²(t₁ + t₂))⁻¹ = (g²(t₁))⁻¹ + 2 * b₀ * t₂`. -/
theorem ymRunningCouplingSq_inv_add {g0Sq b0 t₁ t₂ : ℝ} (hg : g0Sq ≠ 0) :
    (ymRunningCouplingSq g0Sq b0 (t₁ + t₂))⁻¹ =
      (ymRunningCouplingSq g0Sq b0 t₁)⁻¹ + 2 * b0 * t₂ := by
  unfold ymRunningCouplingSq
  field_simp [hg]
  ring

/-- **Callan–Symanzik 1-Loop β-Function ODE:**
    `d/dt (g²(t)) = -2 * b₀ * (g²(t))²`. -/
theorem hasDerivAt_ymRunningCouplingSq {g0Sq b0 t : ℝ}
    (hg : 0 < g0Sq) (hb : 0 < b0) (ht : 0 ≤ t) :
    HasDerivAt (ymRunningCouplingSq g0Sq b0)
      (-2 * b0 * (ymRunningCouplingSq g0Sq b0 t) ^ 2) t := by
  have hden : 1 + 2 * b0 * g0Sq * t ≠ 0 := (ym_denom_pos hg hb ht).ne'
  have hline : HasDerivAt (fun s : ℝ => 1 + 2 * b0 * g0Sq * s) (2 * b0 * g0Sq) t := by
    simpa [mul_one] using (((hasDerivAt_id t).const_mul (2 * b0 * g0Sq)).const_add (1 : ℝ))
  have hinv := hline.inv hden
  have hmul := hinv.const_mul g0Sq
  have hmul' : HasDerivAt (ymRunningCouplingSq g0Sq b0)
      (g0Sq * (-(2 * b0 * g0Sq) / (1 + 2 * b0 * g0Sq * t) ^ 2)) t := by
    convert hmul using 1
    ext s
    simp [ymRunningCouplingSq, div_eq_mul_inv]
  convert hmul' using 1
  unfold ymRunningCouplingSq
  field_simp [hden]

end AsymptoticFreedom

section BalabanInductiveGap

/-- **Balaban Inductive RG Gap Lower Bound:**
    If `Δ (k + 1) ≥ c k * Δ k` with `0 < c k` for all `k` and `0 < Δ 0`,
    then `Δ n ≥ (∏ k ∈ Finset.range n, c k) * Δ 0 > 0` for every stage `n`. -/
theorem balaban_inductive_gap_lower_bound
    (Δ c : ℕ → ℝ)
    (hΔ0 : 0 < Δ 0)
    (hc_pos : ∀ k, 0 < c k)
    (hstep : ∀ k, c k * Δ k ≤ Δ (k + 1)) :
    ∀ n : ℕ, (∏ k ∈ Finset.range n, c k) * Δ 0 ≤ Δ n ∧
      0 < (∏ k ∈ Finset.range n, c k) * Δ 0 := by
  intro n
  induction n with
  | zero =>
      simp [hΔ0]
  | succ k ih =>
      have hprod_pos : 0 < (∏ i ∈ Finset.range (k + 1), c i) * Δ 0 := by
        rw [Finset.prod_range_succ]
        exact mul_pos (mul_pos (Finset.prod_pos fun i _ => hc_pos i) (hc_pos k)) hΔ0
      refine ⟨?_, hprod_pos⟩
      calc (∏ i ∈ Finset.range (k + 1), c i) * Δ 0
          = c k * ((∏ i ∈ Finset.range k, c i) * Δ 0) := by
              rw [Finset.prod_range_succ]; ring
        _ ≤ c k * Δ k := mul_le_mul_of_nonneg_left ih.1 (hc_pos k).le
        _ ≤ Δ (k + 1) := hstep k

end BalabanInductiveGap

end InfoGeometry.Canonical.BalabanRGAsymptoticFreedomGapBridge
