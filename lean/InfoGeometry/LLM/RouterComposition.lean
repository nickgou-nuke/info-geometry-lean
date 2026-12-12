/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MixtureOfExperts
import InfoGeometry.LLM.NGramRoutingGeometry
import InfoGeometry.LLM.TrialityMoE
import Mathlib.Tactic

/-!
# Conditional Router Composition, Interaction Energy, and Active-Set Conditioning

Establishes three foundational composition laws connecting `MixtureOfExperts`,
`NGramRoutingGeometry`, and `TrialityMoE`:

1. `example_router_closed_form`: the illustrative `‖x‖ + e` router in
   `Canonical.MoE` cancels all input dependence cleanly, reducing to a constant
   distribution `exp(-β e) / ∑ f, exp(-β f)`.
2. `interactionEnergy` / `gibbsProb`: a genuine context–memory–expert bilinear
   coupling `-(⟨w_e, x⟩ + ⟨u_e, m⟩ + ⟨x, B_e m⟩)` whose Gibbs probabilities form
   a normalized positive simplex distribution and satisfy active-set conditioning
   (`restricted_gibbs_eq_conditioned`).
3. `condition_completed_router`: conditioning an `Option E` completed router
   probability table onto its selected active expert subset `S` recovers the exact
   normalized conditional distribution over `S`.
-/

namespace InfoGeometry.LLM.RouterComposition

open scoped BigOperators
open InfoGeometry.Canonical.MoE
open InfoGeometry.LLM.TrialityMoE

section IllustrativeRouterLimitation

/-- Exact closed form for `InfoGeometry.Canonical.MoE.normalizedWeights`: the `exp(-β ‖x i‖)`
token-norm factor cancels identically between numerator and partition function, so the
illustrative router weights do not depend on `x`. -/
theorem example_router_closed_form {Tok V : Type*} [Fintype Tok] [DecidableEq Tok]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) [Nonempty (Fin n)] (β : ℝ) (x : Tok → V) (i : Tok) (e : Fin n) :
    normalizedWeights n β x i e =
      Real.exp (-β * (e : ℝ)) / ∑ f : Fin n, Real.exp (-β * (f : ℝ)) := by
  unfold normalizedWeights routerPartition unnormalizedWeights routerEnergy
  have hfactor : ∀ f : Fin n,
      Real.exp (-β * (‖x i‖ + (f : ℝ))) =
        Real.exp (-β * ‖x i‖) * Real.exp (-β * (f : ℝ)) := by
    intro f
    have harg : -β * (‖x i‖ + (f : ℝ)) = -β * ‖x i‖ + (-β * (f : ℝ)) := by ring
    rw [harg, Real.exp_add]
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  have hpos : Real.exp (-β * ‖x i‖) ≠ 0 := (Real.exp_pos _).ne'
  exact mul_div_mul_left _ _ hpos

end IllustrativeRouterLimitation

section ContextualGibbs

/-- Genuine contextual interaction energy between state `x`, retrieved memory `m`,
and expert `e`: linear state, linear memory, and bilinear cross-coupling terms. -/
noncomputable def interactionEnergy {E V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (w : E → V) (u : E → M) (B : E → M → V) (x : V) (m : M) (e : E) : ℝ :=
  -(inner ℝ (w e) x + inner ℝ (u e) m + inner ℝ x (B e m))

/-- Unnormalized Gibbs weight at inverse temperature `β`. -/
noncomputable def gibbsWeight {E : Type*} (score : E → ℝ) (β : ℝ) (e : E) : ℝ :=
  Real.exp (β * score e)

/-- Partition function over finite expert family `E`. -/
noncomputable def gibbsPartition {E : Type*} [Fintype E] (score : E → ℝ) (β : ℝ) : ℝ :=
  ∑ e : E, gibbsWeight score β e

/-- Full conditional Gibbs probability distribution over finite expert family `E`. -/
noncomputable def gibbsProb {E : Type*} [Fintype E] (score : E → ℝ) (β : ℝ) (e : E) : ℝ :=
  gibbsWeight score β e / gibbsPartition score β

theorem gibbsWeight_pos {E : Type*} (score : E → ℝ) (β : ℝ) (e : E) :
    0 < gibbsWeight score β e :=
  Real.exp_pos _

theorem gibbsPartition_pos {E : Type*} [Fintype E] [Nonempty E]
    (score : E → ℝ) (β : ℝ) :
    0 < gibbsPartition score β := by
  unfold gibbsPartition
  exact Finset.sum_pos (fun e _ => gibbsWeight_pos score β e) Finset.univ_nonempty

theorem gibbsProb_nonneg {E : Type*} [Fintype E] [Nonempty E]
    (score : E → ℝ) (β : ℝ) (e : E) :
    0 ≤ gibbsProb score β e :=
  div_nonneg (gibbsWeight_pos score β e).le (gibbsPartition_pos score β).le

theorem gibbsProb_sum_one {E : Type*} [Fintype E] [Nonempty E]
    (score : E → ℝ) (β : ℝ) :
    ∑ e : E, gibbsProb score β e = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (gibbsPartition_pos score β).ne'

/-- Conditioning the full Gibbs distribution onto an active subset `S` cancels the full
partition function and recovers the restricted softmax over `S`. -/
theorem restricted_gibbs_eq_conditioned {E : Type*} [Fintype E] [Nonempty E]
    (score : E → ℝ) (β : ℝ) (S : Finset E) (e : E) :
    gibbsProb score β e / (∑ f ∈ S, gibbsProb score β f) =
      gibbsWeight score β e / ∑ f ∈ S, gibbsWeight score β f := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  have hZ : gibbsPartition score β ≠ 0 := (gibbsPartition_pos score β).ne'
  exact div_div_div_cancel_right₀ hZ _ _

end ContextualGibbs

section CompletedRouterConditioning

/-- Conditioning a completed `Option E` probability vector (whose `none` mass plus outside-`S`
mass is `< 1`) onto active shortlist `S` recovers normalized conditional probabilities over `S`. -/
theorem condition_completed_router {E : Type*} [Fintype E] [DecidableEq E]
    (p : Option E → ℝ) (S : Finset E)
    (hsum : (∑ e : E, p (some e)) + p none = 1)
    (hdiscard : p none + ∑ e ∈ Finset.univ \ S, p (some e) < 1) :
    (∑ e ∈ S, p (some e) / (1 - (p none + ∑ f ∈ Finset.univ \ S, p (some f)))) = 1 ∧
      ∀ e ∈ S,
        p (some e) / (1 - (p none + ∑ f ∈ Finset.univ \ S, p (some f))) =
          p (some e) / ∑ f ∈ S, p (some f) := by
  have hpart := Finset.sum_sdiff (f := fun e => p (some e)) (Finset.subset_univ S)
  have hden : 1 - (p none + ∑ f ∈ Finset.univ \ S, p (some f)) = ∑ f ∈ S, p (some f) := by
    linarith [hsum, hpart]
  have hS_pos : 0 < ∑ f ∈ S, p (some f) := by
    linarith [hdiscard, hden]
  have hS_ne : (∑ f ∈ S, p (some f)) ≠ 0 := hS_pos.ne'
  simp_rw [hden]
  constructor
  · rw [← Finset.sum_div, div_self hS_ne]
  · intro e _
    trivial

/-- Shared-plus-active decomposition from `TrialityMoE.SharedRoutedMoEBlock` paired with
a contextually injected representation. -/
theorem shared_routed_context_output {X V E : Type*} [Fintype E] [DecidableEq E]
    [AddCommMonoid V] [Module ℝ V]
    (B : SharedRoutedMoEBlock (X := X) (V := V) (E := E)) (x : X) :
    B.output x = B.shared x + B.routed.activeOutput x :=
  B.output_eq_shared_plus_active x

end CompletedRouterConditioning

end InfoGeometry.LLM.RouterComposition
