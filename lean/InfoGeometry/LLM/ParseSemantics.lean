/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.FiniteParse
import InfoGeometry.LLM.ContextReduction
import InfoGeometry.LLM.SemanticDensity

/-!
# Parse events as unnormalized semantic operators

Reconstructed on 2026-12-15 using the preserved Gram-operator owner.
Feature columns need not be orthogonal or distinct. The same ensemble is
used for every event, so inclusion gives a positive difference and reversed
kernel inclusion. These statements do not follow from an arbitrary quantum
channel or from a linguistic hierarchy without its event map.
-/

noncomputable section

namespace InfoGeometry.LLM.ParseSemantics

open Matrix FiniteParse

variable {D W : Type*} [Fintype D] [DecidableEq D]

/-- Restrict the common labelled ensemble to an event and forget its label. -/
abbrev eventDensity (w : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) : Matrix W W ℝ :=
  SemanticDensity.density w U s

theorem eventDensity_apply (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) (s : Finset D) (i j : W) :
    eventDensity w U s i j =
      ∑ d, if d ∈ s then w d * (U i d * U j d) else 0 :=
  SemanticDensity.density_apply w hw U s i j

theorem eventDensity_from_joint (w : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) :
    InfoGeometry.Quantum.ContextReduction.traceContext
        (InfoGeometry.Quantum.ContextReduction.joint (SemanticDensity.amplitude w U s)) =
      eventDensity w U s :=
  SemanticDensity.from_joint w U s

/-- Disjoint events contribute additively even when their features coincide. -/
theorem eventDensity_add_disjoint (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) {s t : Finset D} (h : Disjoint s t) :
    eventDensity w U (s ∪ t) = eventDensity w U s + eventDensity w U t := by
  ext i j
  rw [eventDensity_apply w hw, Matrix.add_apply, eventDensity_apply w hw,
    eventDensity_apply w hw, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : d ∈ s
  · have ht : d ∉ t := fun ht => Finset.disjoint_left.mp h hs ht
    simp [hs, ht]
  · by_cases ht : d ∈ t <;> simp [hs, ht]

theorem eventDensity_refinement (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) {s t : Finset D} (h : s ⊆ t) :
    eventDensity w U t - eventDensity w U s = eventDensity w U (t \ s) :=
  SemanticDensity.refinement w hw U h

variable [Fintype W]

theorem eventDensity_posSemidef (w : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) :
    (eventDensity w U s).PosSemidef :=
  SemanticDensity.positive w U s

/-- Unit feature columns make the trace the raw event mass. -/
theorem trace_eventDensity (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D) :
    trace (eventDensity w U s) = eventMass w s :=
  SemanticDensity.trace_mass w hw U hu s

theorem eventDensity_refinement_posSemidef (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) {s t : Finset D} (h : s ⊆ t) :
    (eventDensity w U t - eventDensity w U s).PosSemidef :=
  SemanticDensity.refinement_positive w hw U h

/-- Support inclusion is represented by reversed annihilator inclusion. -/
theorem eventDensity_kernel_antitone (w : D → ℝ) (U : Matrix W D ℝ)
    {s t : Finset D} (h : s ⊆ t) (v : W → ℝ)
    (hv : eventDensity w U t *ᵥ v = 0) :
    eventDensity w U s *ᵥ v = 0 :=
  SemanticDensity.null_antitone w U h v hv

/-- With unit features a vanishing operator is exactly a zero-mass event. -/
theorem eventDensity_eq_zero_iff (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D) :
    eventDensity w U s = 0 ↔ eventMass w s = 0 := by
  constructor
  · intro h
    simpa only [h, Matrix.trace_zero] using (trace_eventDensity w hw U hu s).symm
  · intro h
    have hz := (eventMass_eq_zero_iff w hw s).mp h
    ext i j
    rw [eventDensity_apply w hw]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d ∈ s
    · simp [hd, hz d hd]
    · simp [hd]

/-- Normalize after event selection, using the existing trace-normalization
operation. The state theorem below requires positive event mass. -/
def conditionalEventDensity (w : D → ℝ) (U : Matrix W D ℝ) (s : Finset D) :
    Matrix W W ℝ :=
  ContextReduction.normalize (eventDensity w U s)

theorem conditionalEventDensity_state (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D)
    (hm : 0 < eventMass w s) :
    (conditionalEventDensity w U s).PosSemidef ∧
      trace (conditionalEventDensity w U s) = 1 := by
  have hρ : 0 < trace (eventDensity w U s) := by
    rw [trace_eventDensity w hw U hu]
    exact hm
  exact ⟨ContextReduction.normalize_posSemidef _ (eventDensity_posSemidef w U s) hρ,
    ContextReduction.trace_normalize _ hρ⟩

/-- Conditioning the joint labelled state and then tracing the parse label
agrees with conditioning the event operator. -/
theorem conditionalEventDensity_from_joint (w : D → ℝ) (U : Matrix W D ℝ)
    (s : Finset D) :
    InfoGeometry.Quantum.ContextReduction.traceContext
        (ContextReduction.normalize
          (InfoGeometry.Quantum.ContextReduction.joint (SemanticDensity.amplitude w U s))) =
      conditionalEventDensity w U s := by
  rw [← ContextReduction.normalize_traceContext, SemanticDensity.from_joint]
  rfl

end InfoGeometry.LLM.ParseSemantics
