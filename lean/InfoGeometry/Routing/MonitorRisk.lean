/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.ProofNGram
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Monitor Bayes Risk, Fiber Decomposition, and Observation Refinement

Formalizes the irreducible Bayes classification error of an arbitrary monitor
`v : X → O` predicting a binary target `y : X → Bool` on a weighted finite state
space `(X, w)`:

1. `fiberWeight`, `posWeight`, `negWeight`, and `monitorError`:
   decomposes total error `monitorError w v y d` fiberwise over observations `o : O`.
2. `bayesRule` and `bayesRisk`:
   proves `bayesRisk_le_monitorError` (`bayesRisk w v y ≤ monitorError w v y d` for
   every rule `d : O → Bool`) and exact attainment by `bayesRule`.
3. `bayesRisk_eq_zero_iff`:
   exact separability criterion (`bayesRisk = 0 ↔ ∀ o, posWeight o = 0 ∨ negWeight o = 0`).
4. `bayesRisk_coarsen_le` & `bayesRisk_prefix_refine_le`:
   data-processing / refinement monotonicity showing that coarsening an observation
   via `f : O₂ → O₁` can never decrease irreducible Bayes error, specialized to
   longer tactic prefix histories via `ProofNGram.suffix_nested`.
-/

namespace InfoGeometry.Routing.MonitorRisk

open scoped BigOperators
open InfoGeometry.Routing.ProofNGram

section FiberRisk

variable {X O : Type*} [Fintype X] [DecidableEq O]

/-- Total weight landing in observation fiber `o : O`. -/
def fiberWeight (w : X → ℝ) (v : X → O) (o : O) : ℝ :=
  ∑ x : X, if v x = o then w x else 0

/-- Positive-class (`y x = true`) weight inside fiber `o : O`. -/
def posWeight (w : X → ℝ) (v : X → O) (y : X → Bool) (o : O) : ℝ :=
  ∑ x : X, if v x = o ∧ y x = true then w x else 0

/-- Negative-class (`y x = false`) weight inside fiber `o : O`. -/
def negWeight (w : X → ℝ) (v : X → O) (y : X → Bool) (o : O) : ℝ :=
  ∑ x : X, if v x = o ∧ y x = false then w x else 0

/-- Weighted classification error of a decision rule `d : O → Bool`. -/
def monitorError (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) : ℝ :=
  ∑ x : X, if d (v x) ≠ y x then w x else 0

/-- Pointwise Bayes-optimal decision rule on each fiber `o : O`. -/
noncomputable def bayesRule (w : X → ℝ) (v : X → O) (y : X → Bool) (o : O) : Bool :=
  by
    classical
    exact decide (negWeight w v y o ≤ posWeight w v y o)

theorem fiberWeight_eq_pos_add_neg (w : X → ℝ) (v : X → O) (y : X → Bool) (o : O) :
    posWeight w v y o + negWeight w v y o = fiberWeight w v o := by
  unfold posWeight negWeight fiberWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hv : v x = o
  · cases hy : y x <;> simp [hv]
  · simp [hv]

theorem posWeight_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v : X → O) (y : X → Bool) (o : O) :
    0 ≤ posWeight w v y o :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

theorem negWeight_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v : X → O) (y : X → Bool) (o : O) :
    0 ≤ negWeight w v y o :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

variable [Fintype O]

/-- Irreducible Bayes error across observation fibers `o : O`. -/
def bayesRisk (w : X → ℝ) (v : X → O) (y : X → Bool) : ℝ :=
  ∑ o : O, min (posWeight w v y o) (negWeight w v y o)

theorem sum_fiberWeight (w : X → ℝ) (v : X → O) :
    ∑ o : O, fiberWeight w v o = ∑ x : X, w x := by
  unfold fiberWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq]

theorem sum_posWeight (w : X → ℝ) (v : X → O) (y : X → Bool) :
    ∑ o : O, posWeight w v y o = ∑ x : X, if y x = true then w x else 0 := by
  unfold posWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases y x <;> simp [Finset.sum_ite_eq]

theorem sum_negWeight (w : X → ℝ) (v : X → O) (y : X → Bool) :
    ∑ o : O, negWeight w v y o = ∑ x : X, if y x = false then w x else 0 := by
  unfold negWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases y x <;> simp [Finset.sum_ite_eq]

/-- Exact fiberwise decomposition of any monitor classifier's error. -/
theorem monitorError_eq_fiber_sum (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) :
    monitorError w v y d =
      ∑ o : O, if d o = true then negWeight w v y o else posWeight w v y o := by
  unfold monitorError negWeight posWeight
  have hswap :
      (∑ o : O,
          if d o = true then (∑ x : X, if v x = o ∧ y x = false then w x else 0)
          else (∑ x : X, if v x = o ∧ y x = true then w x else 0)) =
        ∑ o : O, ∑ x : X,
          if v x = o then (if d o ≠ y x then w x else 0) else 0 := by
    refine Finset.sum_congr rfl fun o _ => ?_
    cases hd : d o <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hv : v x = o <;> cases hy : y x <;> simp [hv]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hv : v x = o <;> cases hy : y x <;> simp [hv]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq]

/-- **Bayes Optimality Lower Bound:** No decision rule `d : O → Bool` can achieve smaller error
than `bayesRisk w v y`. -/
theorem bayesRisk_le_monitorError (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) :
    bayesRisk w v y ≤ monitorError w v y d := by
  rw [monitorError_eq_fiber_sum]
  unfold bayesRisk
  refine Finset.sum_le_sum fun o _ => ?_
  cases hd : d o <;> simp

/-- The pointwise Bayes rule achieves `bayesRisk` with equality. -/
theorem monitorError_bayesRule (w : X → ℝ) (v : X → O) (y : X → Bool) :
    monitorError w v y (bayesRule w v y) = bayesRisk w v y := by
  rw [monitorError_eq_fiber_sum]
  unfold bayesRisk
  refine Finset.sum_congr rfl fun o _ => ?_
  classical
  change (if decide (negWeight w v y o ≤ posWeight w v y o) = true
      then negWeight w v y o else posWeight w v y o) =
    min (posWeight w v y o) (negWeight w v y o)
  by_cases h : negWeight w v y o ≤ posWeight w v y o
  · simp [h]
  · simp [h, min_eq_left (le_of_not_ge h)]

theorem bayesRisk_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v : X → O) (y : X → Bool) :
    0 ≤ bayesRisk w v y :=
  Finset.sum_nonneg fun o _ =>
    le_min (posWeight_nonneg hw v y o) (negWeight_nonneg hw v y o)

/-- Zero irreducible error iff every observation fiber is monochromatic (`y` is constant on
positive-weight support within each fiber). -/
theorem bayesRisk_eq_zero_iff {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v : X → O) (y : X → Bool) :
    bayesRisk w v y = 0 ↔ ∀ o : O, posWeight w v y o = 0 ∨ negWeight w v y o = 0 := by
  unfold bayesRisk
  rw [Finset.sum_eq_zero_iff_of_nonneg fun o _ =>
    le_min (posWeight_nonneg hw v y o) (negWeight_nonneg hw v y o)]
  constructor
  · intro h o
    have h0 := h o (Finset.mem_univ o)
    rcases le_total (posWeight w v y o) (negWeight w v y o) with hpn | hnp
    · exact Or.inl (by rwa [min_eq_left hpn] at h0)
    · exact Or.inr (by rwa [min_eq_right hnp] at h0)
  · intro h o _
    rcases h o with hp | hn
    · exact le_antisymm ((min_le_left _ _).trans hp.le)
        (le_min (posWeight_nonneg hw v y o) (negWeight_nonneg hw v y o))
    · exact le_antisymm ((min_le_right _ _).trans hn.le)
        (le_min (posWeight_nonneg hw v y o) (negWeight_nonneg hw v y o))

end FiberRisk

section Refinement

/-- Irreducible Bayes risk summed over an explicit finite subset `s : Finset O` of fibers
containing the image of `v`. -/
def bayesRiskOn {X O : Type*} [Fintype X] [DecidableEq O]
    (s : Finset O) (w : X → ℝ) (v : X → O) (y : X → Bool) : ℝ :=
  ∑ o ∈ s, min (posWeight w v y o) (negWeight w v y o)

theorem bayesRisk_eq_bayesRiskOn {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) :
    bayesRisk w v y = bayesRiskOn Finset.univ w v y :=
  rfl

theorem posWeight_comp_on {X O₁ O₂ : Type*} [Fintype X] [DecidableEq O₁] [DecidableEq O₂]
    (s₂ : Finset O₂) (v : X → O₂) (hs₂ : ∀ x : X, v x ∈ s₂)
    (w : X → ℝ) (f : O₂ → O₁) (y : X → Bool) (q : O₁) :
    posWeight w (f ∘ v) y q = ∑ o ∈ s₂, if f o = q then posWeight w v y o else 0 := by
  unfold posWeight
  have hswap :
      (∑ o ∈ s₂, if f o = q then (∑ x : X, if v x = o ∧ y x = true then w x else 0) else 0) =
        ∑ x : X, ∑ o ∈ s₂, if f o = q then (if v x = o ∧ y x = true then w x else 0) else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hfx : f (v x) = q <;> cases y x
  · simp [hfx]
  · have hite : ∀ o ∈ s₂,
        (if f o = q then if v x = o ∧ true = true then w x else 0 else 0) =
          if v x = o then w x else 0 := by
      intro o _
      by_cases ho : v x = o
      · subst ho; simp [hfx]
      · simp [ho]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq]
    simp [hfx, hs₂ x]
  · simp [hfx]
  · have hsum : (∑ o ∈ s₂, if f o = q then if v x = o then w x else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      split_ifs with hfq hv
      · exact (hfx (hv ▸ hfq)).elim
      · rfl
      · rfl
    simp [hfx, hsum]

theorem negWeight_comp_on {X O₁ O₂ : Type*} [Fintype X] [DecidableEq O₁] [DecidableEq O₂]
    (s₂ : Finset O₂) (v : X → O₂) (hs₂ : ∀ x : X, v x ∈ s₂)
    (w : X → ℝ) (f : O₂ → O₁) (y : X → Bool) (q : O₁) :
    negWeight w (f ∘ v) y q = ∑ o ∈ s₂, if f o = q then negWeight w v y o else 0 := by
  unfold negWeight
  have hswap :
      (∑ o ∈ s₂, if f o = q then (∑ x : X, if v x = o ∧ y x = false then w x else 0) else 0) =
        ∑ x : X, ∑ o ∈ s₂, if f o = q then (if v x = o ∧ y x = false then w x else 0) else 0 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hfx : f (v x) = q <;> cases y x
  · have hite : ∀ o ∈ s₂,
        (if f o = q then if v x = o ∧ false = false then w x else 0 else 0) =
          if v x = o then w x else 0 := by
      intro o _
      by_cases ho : v x = o
      · subst ho; simp [hfx]
      · simp [ho]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq]
    simp [hfx, hs₂ x]
  · simp [hfx]
  · have hsum : (∑ o ∈ s₂, if f o = q then if v x = o then w x else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      split_ifs with hfq hv
      · exact (hfx (hv ▸ hfq)).elim
      · rfl
      · rfl
    simp [hfx, hsum]
  · simp [hfx]

/-- Fiberwise refinement monotonicity on any finite cover `s₂` and its image `s₂.image f`. -/
theorem bayesRiskOn_coarsen_le {X O₁ O₂ : Type*} [Fintype X] [DecidableEq O₁] [DecidableEq O₂]
    (s₂ : Finset O₂) (v : X → O₂) (hs₂ : ∀ x : X, v x ∈ s₂)
    (w : X → ℝ) (f : O₂ → O₁) (y : X → Bool) :
    bayesRiskOn s₂ w v y ≤ bayesRiskOn (s₂.image f) w (f ∘ v) y := by
  unfold bayesRiskOn
  have hpart :
      (∑ o ∈ s₂, min (posWeight w v y o) (negWeight w v y o)) =
        ∑ q ∈ s₂.image f, ∑ o ∈ s₂,
          if f o = q then min (posWeight w v y o) (negWeight w v y o) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o ho => ?_
    have hq : f o ∈ s₂.image f := Finset.mem_image_of_mem f ho
    symm
    simp [Finset.sum_ite_eq, hq]
  rw [hpart]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [posWeight_comp_on s₂ v hs₂, negWeight_comp_on s₂ v hs₂]
  apply le_min
  · refine Finset.sum_le_sum fun o _ => ?_
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  · refine Finset.sum_le_sum fun o _ => ?_
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl

variable {X O₁ O₂ : Type*} [Fintype X] [Fintype O₁] [Fintype O₂] [DecidableEq O₁] [DecidableEq O₂]

/-- **Observation Refinement Monotonicity (`bayesRisk_coarsen_le`):**
Coarsening an observation `v : X → O₂` by a map `f : O₂ → O₁` cannot decrease the
irreducible Bayes error. -/
theorem bayesRisk_coarsen_le (w : X → ℝ) (v : X → O₂) (f : O₂ → O₁) (y : X → Bool) :
    bayesRisk w v y ≤ bayesRisk w (f ∘ v) y := by
  have h1 : bayesRisk w v y = bayesRiskOn (Finset.univ : Finset O₂) w v y := rfl
  have h2 : bayesRisk w (f ∘ v) y = bayesRiskOn (Finset.univ : Finset O₁) w (f ∘ v) y := rfl
  rw [h1, h2]
  have hsub := bayesRiskOn_coarsen_le (Finset.univ : Finset O₂) v (fun x => Finset.mem_univ (v x))
    w f y
  refine hsub.trans ?_
  have him : (Finset.univ : Finset O₂).image f ⊆ (Finset.univ : Finset O₁) := Finset.subset_univ _
  have hzero :
      ∀ q ∈ (Finset.univ : Finset O₁), q ∉ (Finset.univ : Finset O₂).image f →
        min (posWeight w (f ∘ v) y q) (negWeight w (f ∘ v) y q) = 0 := by
    intro q _ hq
    have hpos : posWeight w (f ∘ v) y q = 0 := by
      unfold posWeight
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hc
      · exact (hq (Finset.mem_image.mpr ⟨v x, Finset.mem_univ _, hc.1⟩)).elim
      · rfl
    have hneg : negWeight w (f ∘ v) y q = 0 := by
      unfold negWeight
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hc
      · exact (hq (Finset.mem_image.mpr ⟨v x, Finset.mem_univ _, hc.1⟩)).elim
      · rfl
    rw [hpos, hneg, min_self]
  unfold bayesRiskOn
  exact Finset.sum_le_sum_of_subset_of_nonneg him (fun q hq hqnot => (hzero q hq hqnot).ge)

/-- Adding more past-tactic context (`a ≤ b` in `ProofNGram.suffix`) cannot increase the
irreducible Bayes error over the empirical key set of the dataset. -/
theorem bayesRiskOn_prefix_refine_le {Goal Token : Type*} [DecidableEq Goal] [DecidableEq Token]
    (w : X → ℝ) (g : X → Goal) (past : X → List Token) (y : X → Bool)
    {a b : ℕ} (hab : a ≤ b) :
    let v_b : X → Goal × List Token := fun x => (g x, suffix b (past x))
    let v_a : X → Goal × List Token := fun x => (g x, suffix a (past x))
    bayesRiskOn (Finset.univ.image v_b) w v_b y ≤
      bayesRiskOn (Finset.univ.image v_a) w v_a y := by
  intro v_b v_a
  let f : Goal × List Token → Goal × List Token := fun k => (k.1, suffix a k.2)
  have hcomp : v_a = f ∘ v_b := by
    funext x
    exact Prod.ext rfl (suffix_nested hab (past x)).symm
  have him : (Finset.univ.image v_b).image f = Finset.univ.image v_a := by
    rw [Finset.image_image, hcomp]
  rw [← him, hcomp]
  exact bayesRiskOn_coarsen_le (Finset.univ.image v_b) v_b
    (fun x => Finset.mem_image_of_mem v_b (Finset.mem_univ x)) w f y

end Refinement

end InfoGeometry.Routing.MonitorRisk
