/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.WordGNS
import InfoGeometry.LLM.ParseSemantics

/-!
# Agreement of finite grammar, attention, GNS and density readouts

Reconstructed on 2026-12-15 from preserved real finite owners.
All three readouts use the same selected event and probability law. Their
scalar probabilities agree; the states themselves can have different
carriers and different feature geometry. The square-root basis ket is
distinct from the query and key vectors that generated its scores.
-/

noncomputable section

namespace InfoGeometry.LLM.GrammarAttention

open Matrix Convexity FiniteParse

variable {D W : Type*} [Fintype D] [DecidableEq D]

/-- Reading a zero-one event indicator is its classical event probability. -/
theorem event_readout (p : StdSimplex ℝ D) (s : Finset D) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout p
        (fun d => if d ∈ s then (1 : ℝ) else 0) =
      eventMass p.weights s := by
  rw [InfoGeometry.QuantumContext.GrammarAttention.ruleReadout_eq]
  simp [eventMass, smul_eq_mul, mul_ite]

/-- Attention, the cyclic event-vector norm, and the feature-operator trace
give one scalar when their underlying law and event are identical. -/
theorem event_agreement [Fintype W] (p : StdSimplex ℝ D)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout p
        (fun d => if d ∈ s then (1 : ℝ) else 0) =
      ‖WordGNS.eventKet p.weights s‖ ^ 2 ∧
    trace (ParseSemantics.eventDensity p.weights U s) =
      ‖WordGNS.eventKet p.weights s‖ ^ 2 := by
  have hr := event_readout p s
  have hg := WordGNS.eventKet_norm_sq p.weights (fun d => p.nonneg d) s
  have hd := ParseSemantics.trace_eventDensity p.weights (fun d => p.nonneg d) U hu s
  exact ⟨hr.trans hg.symm, hd.trans hg.symm⟩

/-- All event readouts vanish together, with no division by the zero mass. -/
theorem event_readout_zero_iff [Fintype W] (p : StdSimplex ℝ D)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) (s : Finset D) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout p
        (fun d => if d ∈ s then (1 : ℝ) else 0) = 0 ↔
      WordGNS.eventKet p.weights s = 0 ∧ ParseSemantics.eventDensity p.weights U s = 0 := by
  rw [event_readout,
    WordGNS.eventKet_eq_zero_iff_mass_eq_zero p.weights (fun d => p.nonneg d),
    ParseSemantics.eventDensity_eq_zero_iff p.weights (fun d => p.nonneg d) U hu]
  exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

section Forest

open FiniteParseForest

variable {N V : Type*} [Fintype N] [Fintype V] {g : Grammar N V}
  {a : N} {sentence : List V}

/-- Event readout under an external score is the event's tilted raw mass
divided by the whole selected forest's tilted mass. -/
theorem posterior_event_readout (f : g.Forest a sentence D) (score : D → ℝ)
    (s : Finset D) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout (posterior f score)
        (fun d => if d ∈ s then (1 : ℝ) else 0) =
      eventMass (fun d => g.weight (f.parse d) * Real.exp (score d)) s /
        ∑ e, g.weight (f.parse e) * Real.exp (score e) := by
  rw [event_readout, eventMass, eventMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∈ s <;> simp [hd, posterior_weights]

theorem posterior_zero_event_readout (f : g.Forest a sentence D) (s : Finset D) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout (posterior f 0)
        (fun d => if d ∈ s then (1 : ℝ) else 0) =
      eventMass (fun d => g.weight (f.parse d)) s / ∑ e, g.weight (f.parse e) := by
  rw [event_readout, posterior_zero_event]

/-- This Born formula concerns the alternative basis, not raw query-key scores. -/
theorem posterior_basis_born (f : g.Forest a sentence D) (score : D → ℝ) (d : D) :
    (inner ℝ (EuclideanSpace.single d 1)
      (InfoGeometry.QuantumContext.GrammarAttention.ket (posterior f score))) ^ 2 =
      g.weight (f.parse d) * Real.exp (score d) /
        ∑ e, g.weight (f.parse e) * Real.exp (score e) := by
  rw [InfoGeometry.QuantumContext.GrammarAttention.ruleBorn, posterior_weights]

end Forest

/-- Ordinary projective softmax is recovered for a positive constant prior. -/
theorem flat_event_readout {n : ℕ} (score : Fin (n + 1) → ℝ)
    (s : Finset (Fin (n + 1))) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout
        (InfoGeometry.QuantumContext.GrammarAttention.tilt (fun _ => 1) score
          (fun _ => zero_le_one) InfoGeometry.QuantumContext.GrammarAttention.flat_mass)
        (fun d => if d ∈ s then (1 : ℝ) else 0) =
      ∑ d, if d ∈ s then
        InfoGeometry.Geometry.ProjectiveExponentialAffineBridge.softmax score d else 0 := by
  rw [event_readout]
  simp only [eventMass, InfoGeometry.QuantumContext.GrammarAttention.flat_tilt]

theorem two_parse_event_readout (d : Bool) :
    InfoGeometry.QuantumContext.GrammarAttention.ruleReadout
        (posterior AmbiguousSentence.forest 0)
        (fun e => if e ∈ ({d} : Finset Bool) then (1 : ℝ) else 0) = 1 / 2 := by
  rw [event_readout]
  cases d <;> norm_num [eventMass, Fintype.sum_bool, two_parse_posterior]

end InfoGeometry.LLM.GrammarAttention
