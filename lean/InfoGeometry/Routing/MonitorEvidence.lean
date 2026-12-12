/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.MonitorRisk
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Monitor Evidence Monotonicity: Total Variation and Pearson Divergence

Formalizes exact quantitative trade-offs between irreducible Bayes risk and
information-theoretic evidence under finite observations `v : X → O`:

1. `totalVariationSep` & `two_bayesRisk_add_tv`:
   `2 * bayesRisk w v y + totalVariationSep w v y = ∑ x, w x` unconditionally,
   connecting minimum monitor error directly to L1 class separation.
2. `tv_coarsen_le`:
   data-processing inequality for total variation separation under any
   post-processing/coarsening `f : O₂ → O₁`.
3. `chiSqSep` & `chiSqSep_coarsen_le`:
   Sedrakyan / Cauchy–Schwarz proof that Pearson χ² class separation cannot
   increase under observation coarsening `f : O₂ → O₁`.
-/

namespace InfoGeometry.Routing.MonitorEvidence

open scoped BigOperators
open InfoGeometry.Routing.MonitorRisk

section TotalVariationAndBayes

variable {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]

/-- Total variation separation `∑ o, |posWeight o - negWeight o|` across fibers. -/
def totalVariationSep (w : X → ℝ) (v : X → O) (y : X → Bool) : ℝ :=
  ∑ o : O, |posWeight w v y o - negWeight w v y o|

/-- Scalar identity `2 * min a b + |a - b| = a + b`. -/
theorem two_mul_min_add_abs_sub (a b : ℝ) :
    2 * min a b + |a - b| = a + b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

/-- **Exact Le Cam / Bayes–TV Identity:**
`2 * bayesRisk w v y + totalVariationSep w v y = ∑ x, w x`. -/
theorem two_bayesRisk_add_tv (w : X → ℝ) (v : X → O) (y : X → Bool) :
    2 * bayesRisk w v y + totalVariationSep w v y = ∑ x : X, w x := by
  unfold bayesRisk totalVariationSep
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum :
      (∑ o : O, (2 * min (posWeight w v y o) (negWeight w v y o) +
          |posWeight w v y o - negWeight w v y o|)) =
        ∑ o : O, fiberWeight w v o := by
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [two_mul_min_add_abs_sub, fiberWeight_eq_pos_add_neg]
  rw [hsum, sum_fiberWeight]

/-- Class-marginal minimum upper bound on Bayes risk (`R* ≤ min P₁ P₀`). -/
theorem bayesRisk_le_class_min (w : X → ℝ) (v : X → O) (y : X → Bool) :
    bayesRisk w v y ≤
      min (∑ x : X, if y x = true then w x else 0)
          (∑ x : X, if y x = false then w x else 0) := by
  rw [← sum_posWeight w v y, ← sum_negWeight w v y]
  apply le_min
  · exact Finset.sum_le_sum fun o _ => min_le_left _ _
  · exact Finset.sum_le_sum fun o _ => min_le_right _ _

end TotalVariationAndBayes

section DataProcessing

variable {X O₁ O₂ : Type*} [Fintype X] [Fintype O₁] [Fintype O₂] [DecidableEq O₁] [DecidableEq O₂]

/-- **Total Variation Data Processing Inequality:** Coarsening an observation cannot increase
total variation separation between classes. -/
theorem tv_coarsen_le (w : X → ℝ) (v : X → O₂) (f : O₂ → O₁) (y : X → Bool) :
    totalVariationSep w (f ∘ v) y ≤ totalVariationSep w v y := by
  have h1 := two_bayesRisk_add_tv w v y
  have h2 := two_bayesRisk_add_tv w (f ∘ v) y
  have hr := bayesRisk_coarsen_le w v f y
  linarith

/-- Pearson `χ²`-divergence between two nonnegative fiber distributions `a, b : O → ℝ`:
`∑_{b o > 0} (a o - b o)^2 / b o`. -/
noncomputable def chiSqFiber {O : Type*} [Fintype O] (a b : O → ℝ) : ℝ :=
  ∑ o : O, if 0 < b o then (a o - b o) ^ 2 / b o else 0

/-- Sedrakyan / Cauchy–Schwarz fiberwise inequality for nonnegative weights. -/
theorem sedrakyan_sum_le {ι : Type*} (s : Finset ι) (u b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (habs : ∀ i ∈ s, b i = 0 → u i = 0) :
    (∑ i ∈ s, u i) ^ 2 ≤
      (∑ i ∈ s, b i) * (∑ i ∈ s, if 0 < b i then (u i) ^ 2 / b i else 0) := by
  let g : ι → ℝ := fun i => Real.sqrt (b i)
  let f : ι → ℝ := fun i => if 0 < b i then u i / Real.sqrt (b i) else 0
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hpos : 0 < b i
    · have hs : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp [f, g, hpos, div_mul_cancel₀ _ hs]
    · have hb0 : b i = 0 := le_antisymm (not_lt.mp hpos) (hb i hi)
      simp [f, g, hpos, habs i hi hb0]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [hfg] at hcs
  have hg2 : ∑ i ∈ s, g i ^ 2 = ∑ i ∈ s, b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Real.sq_sqrt (hb i hi)
  have hf2 :
      ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, if 0 < b i then (u i) ^ 2 / b i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hpos : 0 < b i
    · simp only [f, hpos, ↓reduceIte, div_pow, Real.sq_sqrt (hb i hi)]
    · simp [f, hpos]
  rw [hf2, hg2, mul_comm] at hcs
  exact hcs

omit [DecidableEq O₂] in
/-- **Pearson `χ²` Data Processing Inequality:** Aggregating observation fibers along `f : O₂ → O₁`
cannot increase the Pearson separation `chiSqFiber`. -/
theorem chiSqFiber_coarsen_le (a b : O₂ → ℝ) (f : O₂ → O₁)
    (hb : ∀ o : O₂, 0 ≤ b o) (habs : ∀ o : O₂, b o = 0 → a o = 0) :
    chiSqFiber (fun q => ∑ o : O₂, if f o = q then a o else 0)
        (fun q => ∑ o : O₂, if f o = q then b o else 0) ≤
      chiSqFiber a b := by
  let a₁ : O₁ → ℝ := fun q => ∑ o : O₂, if f o = q then a o else 0
  let b₁ : O₁ → ℝ := fun q => ∑ o : O₂, if f o = q then b o else 0
  have hpart :
      chiSqFiber a b =
        ∑ q : O₁, ∑ o : O₂, if f o = q then (if 0 < b o then (a o - b o) ^ 2 / b o else 0) else 0 := by
    unfold chiSqFiber
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp
  change chiSqFiber a₁ b₁ ≤ chiSqFiber a b
  rw [hpart]
  unfold chiSqFiber
  refine Finset.sum_le_sum fun q _ => ?_
  let s : Finset O₂ := Finset.univ.filter fun o => f o = q
  have hb_s : ∀ o ∈ s, 0 ≤ b o := fun o _ => hb o
  have habs_s : ∀ o ∈ s, b o = 0 → a o - b o = 0 := fun o _ h0 => by
    rw [habs o h0, h0, sub_zero]
  have hsed := sedrakyan_sum_le s (fun o => a o - b o) b hb_s habs_s
  have hsum_u : ∑ o ∈ s, (a o - b o) = a₁ q - b₁ q := by
    simp only [s, a₁, b₁, Finset.sum_filter, Finset.sum_sub_distrib]
  have hsum_b : ∑ o ∈ s, b o = b₁ q := by
    simp only [s, b₁, Finset.sum_filter]
  have hsum_q :
      ∑ o ∈ s, (if 0 < b o then (a o - b o) ^ 2 / b o else 0) =
        ∑ o : O₂, if f o = q then (if 0 < b o then (a o - b o) ^ 2 / b o else 0) else 0 := by
    simp only [s, Finset.sum_filter]
  rw [hsum_u, hsum_b, hsum_q] at hsed
  split_ifs with hpos
  · exact (div_le_iff₀' hpos).mpr hsed
  · exact Finset.sum_nonneg fun o _ => by
      split_ifs
      · exact div_nonneg (sq_nonneg _) (hb o)
      · exact le_rfl
      · exact le_rfl

end DataProcessing

end InfoGeometry.Routing.MonitorEvidence
