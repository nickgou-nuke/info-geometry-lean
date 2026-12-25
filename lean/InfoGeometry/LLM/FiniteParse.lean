/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.GrammarOperatorBridge
import Mathlib.Data.Finset.SymmDiff

/-!
# Finite parse events and their conditional probabilities

Reconstructed on 2026-12-15 from the preserved typed grammar owners. These
are new source versions, rather than a byte recovery of the earlier file.

Event masses are defined before normalization, so zero-weight alternatives
and raw corpus weights remain meaningful. A forest's existing positive
evidence hypothesis is used only when its posterior is formed. A selected
forest need not enumerate all parses or establish almost-sure termination.
-/

noncomputable section

namespace InfoGeometry.LLM.FiniteParse

open Convexity FiniteParseForest
open scoped symmDiff

section Events

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Unnormalized mass of a finite event in the common label space. -/
def eventMass (w : D → ℝ) (s : Finset D) : ℝ :=
  ∑ d, if d ∈ s then w d else 0

@[simp] theorem eventMass_empty (w : D → ℝ) : eventMass w ∅ = 0 := by
  simp [eventMass]

@[simp] theorem eventMass_univ (w : D → ℝ) : eventMass w Finset.univ = ∑ d, w d := by
  simp [eventMass]

theorem eventMass_nonneg (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    0 ≤ eventMass w s := by
  apply Finset.sum_nonneg
  intro d _
  by_cases hd : d ∈ s <;> simp [hd, hw d]

theorem eventMass_mono (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    {s t : Finset D} (h : s ⊆ t) : eventMass w s ≤ eventMass w t := by
  apply Finset.sum_le_sum
  intro d _
  by_cases hs : d ∈ s
  · simp [hs, h hs]
  · by_cases ht : d ∈ t <;> simp [hs, ht, hw d]

/-- The weight of the symmetric difference is the squared-indicator distance
between two events, expressed through their separate masses and overlap. -/
theorem eventMass_symmDiff (w : D → ℝ) (s t : Finset D) :
    eventMass w (s ∆ t) =
      eventMass w s + eventMass w t - 2 * eventMass w (s ∩ t) := by
  classical
  unfold eventMass
  calc
    (∑ d, if d ∈ s ∆ t then w d else 0) =
        ∑ d, ((if d ∈ s then w d else 0) + (if d ∈ t then w d else 0) -
          2 * (if d ∈ s ∩ t then w d else 0)) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hs : d ∈ s <;> by_cases ht : d ∈ t <;>
        simp [Finset.mem_symmDiff, hs, ht] <;> ring
    _ = (∑ d, if d ∈ s then w d else 0) +
        (∑ d, if d ∈ t then w d else 0) -
        2 * (∑ d, if d ∈ s ∩ t then w d else 0) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

theorem eventMass_le_total (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    eventMass w s ≤ ∑ d, w d := by
  simpa only [eventMass_univ] using eventMass_mono w hw (Finset.subset_univ s)

/-- A zero-mass event contains only zero-weight alternatives. -/
theorem eventMass_eq_zero_iff (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    eventMass w s = 0 ↔ ∀ d ∈ s, w d = 0 := by
  have hn : ∀ d ∈ (Finset.univ : Finset D), 0 ≤ if d ∈ s then w d else 0 := by
    intro d _
    by_cases hd : d ∈ s <;> simp [hd, hw d]
  constructor
  · intro hm d hd
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hm d (Finset.mem_univ d)
    simpa [hd] using hz
  · intro h
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d ∈ s
    · simp [hd, h d hd]
    · simp [hd]

/-- Restriction and its complement partition the original mass. -/
theorem eventMass_add_compl (w : D → ℝ) (s : Finset D) :
    eventMass w s + eventMass w sᶜ = ∑ d, w d := by
  rw [eventMass, eventMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∈ s <;> simp [hd]

theorem probability_event_le_one (p : StdSimplex ℝ D) (s : Finset D) :
    eventMass p.weights s ≤ 1 := by
  simpa only [p.total_of_fintype] using
    eventMass_le_total p.weights (fun d => p.nonneg d) s

end Events

section Forest

variable {N V D : Type*} [Fintype N] [Fintype V] [Fintype D]
  {g : Grammar N V} {a : N} {sentence : List V}

/-- The existing exponentially reweighted law on a selected typed forest. -/
abbrev posterior (f : g.Forest a sentence D) (score : D → ℝ) : StdSimplex ℝ D :=
  GrammarOperatorBridge.posterior f score

theorem posterior_weights (f : g.Forest a sentence D) (score : D → ℝ) (d : D) :
    (posterior f score).weights d =
      g.weight (f.parse d) * Real.exp (score d) /
        ∑ e, g.weight (f.parse e) * Real.exp (score e) := by
  unfold posterior GrammarOperatorBridge.posterior
  rw [InfoGeometry.QuantumContext.GrammarAttention.tilt_weights]
  rfl

theorem posterior_zero (f : g.Forest a sentence D) (d : D) :
    (posterior f 0).weights d =
      g.weight (f.parse d) / ∑ e, g.weight (f.parse e) :=
  GrammarOperatorBridge.unscored f d

theorem posterior_forbidden (f : g.Forest a sentence D) (score : D → ℝ) (d : D) :
    (posterior f score).weights d = 0 ↔ g.weight (f.parse d) = 0 :=
  GrammarOperatorBridge.forbidden_iff f score d

theorem posterior_nonneg (f : g.Forest a sentence D) (score : D → ℝ) (d : D) :
    0 ≤ (posterior f score).weights d :=
  (posterior f score).nonneg d

theorem posterior_total (f : g.Forest a sentence D) (score : D → ℝ) :
    (∑ d, (posterior f score).weights d) = 1 :=
  (posterior f score).total_of_fintype

/-- Conditioning divides an entire event mass by the same forest evidence. -/
theorem posterior_zero_event [DecidableEq D] (f : g.Forest a sentence D) (s : Finset D) :
    eventMass (posterior f 0).weights s =
      eventMass (fun d => g.weight (f.parse d)) s / ∑ e, g.weight (f.parse e) := by
  rw [eventMass, eventMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∈ s <;> simp [hd, posterior_zero]

/-- An instantiated two-parse forest witnesses the conditional law's scope. -/
theorem two_parse_posterior (d : Bool) :
    (posterior AmbiguousSentence.forest 0).weights d = 1 / 2 := by
  rw [posterior_zero]
  norm_num [AmbiguousSentence.forest, Fintype.sum_bool, AmbiguousSentence.tree_weight]

end Forest

end InfoGeometry.LLM.FiniteParse
