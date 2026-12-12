/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.EngramConditionalMemory
import InfoGeometry.Routing.BalancedContext
import InfoGeometry.LLM.RouterComposition
import InfoGeometry.LLM.PeirceRouter
import InfoGeometry.LLM.ProofNGramRecall

/-!
# Conditional Memory Routing Bridge

Unifies the deterministic memory, causal prefix, conditional Gibbs, balanced
displacement, noncommutative Peirce corner, and empirical proof-retrieval owners:

1. `empirical_scatter_eq_frozenAvg`: connects empirical n-gram conditional probabilities
   to normalized adjoint scatter `Hᵀ *ᵥ 1_{f = e}` over fiber counts.
2. `cached_gibbs_cut_preserved`: combines cached memory injection error bounds
   (`cache_preserves_cut`) with strict Gibbs probability ordering and conditioned
   restricted-softmax recovery.
3. `peirce_involution_bank_projection`: chains commuting involution pairs directly
   through the induced tripotent `T = (1 / 2) • (K₁ + K₂)` to exact shared-center
   projection across all eight peripheral Peirce sectors.
4. `balanced_joint_interaction_displacement`: equates double-centered score pairing
   against `BipartiteLogCoupling.interaction U` with Jeffreys `edgeCost` and the
   BKM logarithmic-mean displacement forms.
5. `gibbs_tiebreak_preserves_empirical_hits`: shows any contextual Gibbs router
   distribution supplies a valid `[0, 1]` secondary score `(1 / 2) * gibbsProb`
   preserving raw empirical hit optimality.
-/

namespace InfoGeometry.LLM.MemoryRoutingBridge

open InfoGeometry.Routing.EngramConditionalMemory
open Matrix
open DeterministicArgmaxAttention
open InfoGeometry.Routing.AttentionPolytope
open InfoGeometry.Routing.BalancedContext
open InfoGeometry.LLM.RouterComposition
open InfoGeometry.LLM.PeirceRouter
open InfoGeometry.LLM.ProofNGramRecall
open InfoGeometry.Physics.Algebra
open InfoGeometry.Probability.BipartiteLogCoupling
open InfoGeometry.LLM.CausalNGramMemory

section ScatterAndEmpiricalBridge

/-- Reading the empirical conditional tactic frequency `empiricalCond h f (h t) e`
agrees identically with normalizing the deterministic adjoint scatter of the
action indicator by the bucket size `fiberCount h (h t)`. -/
theorem empirical_scatter_eq_frozenAvg {n m : ℕ} {E : Type*} [DecidableEq E]
    (h : Fin n → Fin m) (f : Fin n → E) (t : Fin n) (e : E) :
    empiricalCond h f (h t) e =
      (((deterministicAttention h)ᵀ).mulVec (actionIndicator f e) (h t)) /
        (fiberCount h (h t) : ℝ) := by
  rw [empirical_eq_frozen h f t e, normalized_scatter_eq_frozenAvg h (actionIndicator f e) t]

end ScatterAndEmpiricalBridge

section CachedGibbsRoutingBridge

/-- Under the cache perturbation margin of `cache_preserves_cut`, the full Gibbs
distribution at the cached residual representation strictly separates active experts
`i ∈ S` from excluded experts `j ∉ S`, while conditioning on `S` recovers the restricted
softmax over `S`. -/
theorem cached_gibbs_cut_preserved
    {H B E V : Type*} [Fintype H] [Fintype E] [Nonempty E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : H → B) (table cache : B → V) (gate : H → V → V → ℝ)
    (score : E → V → ℝ) (x : V) (L ε δ M β : ℝ) (S : Finset E)
    (hβ : 0 < β)
    (hL : 0 ≤ L)
    (hlip : ∀ e y z, |score e y - score e z| ≤ L * ‖y - z‖)
    (hrow : ∀ h, ‖cache (a h) - table (a h)‖ ≤ ε)
    (hsize : ∀ h, ‖table (a h)‖ ≤ M)
    (hgate : ∀ h, ‖gate h x (cache (a h))‖ ≤ 1)
    (hdelta : ∀ h, ‖gate h x (cache (a h)) - gate h x (table (a h))‖ ≤ δ)
    (hmargin : ∀ i ∈ S, ∀ j ∉ S,
      2 * L * (Fintype.card H : ℝ) * (ε + δ * M) <
        score i (x + CausalNGramMemory.injectMemory a table gate x) -
          score j (x + CausalNGramMemory.injectMemory a table gate x)) :
    let x₁ : V := x + CausalNGramMemory.injectMemory a cache gate x
    let p : E → ℝ := gibbsProb (fun e => score e x₁) β
    (∀ i ∈ S, ∀ j ∉ S, p j < p i) ∧
      (∀ e, p e / (∑ f ∈ S, p f) =
        gibbsWeight (fun e => score e x₁) β e /
          ∑ f ∈ S, gibbsWeight (fun e => score e x₁) β f) := by
  intro x₁ p
  have hcut :=
    cache_preserves_cut a table cache gate score x L ε δ M S
      hL hlip hrow hsize hgate hdelta hmargin
  refine ⟨?_, ?_⟩
  · intro i hi j hj
    have hs : score j x₁ < score i x₁ := hcut i hi j hj
    have hZ : 0 < gibbsPartition (fun e => score e x₁) β :=
      gibbsPartition_pos (fun e => score e x₁) β
    have hexp :
        Real.exp (β * score j x₁) < Real.exp (β * score i x₁) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hβ)
    exact div_lt_div_of_pos_right hexp hZ
  · intro e
    exact restricted_gibbs_eq_conditioned (fun e => score e x₁) β S e

end CachedGibbsRoutingBridge

section PeirceAndInvolutionBridge

/-- Any commuting involution pair `(K₁, K₂)` generates a tripotent
`e = (1 / 2) • (K₁ + K₂)` whose `(zero, zero)` Peirce projection isolates the
shared operator corner across all eight peripheral bank sectors (`card = 8`). -/
theorem peirce_involution_bank_projection {R : Type*} [Ring R] [Algebra ℝ R]
    {K₁ K₂ : R} (h₁ : K₁ * K₁ = 1) (h₂ : K₂ * K₂ = 1) (hcomm : K₁ * K₂ = K₂ * K₁)
    (Yshared : R) (w : PeripheralSector → ℝ) (Y : PeripheralSector → R) :
    let e : R := (1 / 2 : ℝ) • (K₁ + K₂)
    Fintype.card PeripheralSector = 8 ∧
      jointPeirceProjector e .zero .zero (peirceBankMixture e Yshared w Y) =
        jointPeirceProjector e .zero .zero Yshared := by
  intro e
  have he : e * e * e = e := tripotent_of_commuting_involutions K₁ K₂ h₁ h₂ hcomm
  exact ⟨peripheralSector_card, peirceBankMixture_shared_projection he Yshared w Y⟩

end PeirceAndInvolutionBridge

section BalancedDisplacementBridge

/-- Combining `balanced_displacement` with `joint_displacement`: under matched
marginals and logarithmic-ratio ansatz `interaction U + φ + ψ`, the uncentered score
pairing `⟨P - Q, U⟩_F` equals Jeffreys KL and both BKM logarithmic-mean displacements. -/
theorem balanced_joint_interaction_displacement
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (P Q : I → J → ℝ) (U : Matrix I J ℝ) (φ : I → ℝ) (ψ : J → ℝ)
    (hP : ∀ i j, 0 < P i j) (hQ : ∀ i j, 0 < Q i j)
    (hrow : ∀ i, ∑ j, P i j = ∑ j, Q i j)
    (hcol : ∀ j, ∑ i, P i j = ∑ i, Q i j)
    (hansatz : ∀ i j, Real.log (P i j) - Real.log (Q i j) = interaction U i j + φ i + ψ j) :
    (∑ i, ∑ j, (P i j - Q i j) * U i j) = (∑ i, ∑ j, edgeCost (P i j) (Q i j)) ∧
      (∑ i, ∑ j, (P i j - Q i j) * U i j) =
        (∑ i, ∑ j, (P i j - Q i j) ^ 2 / logMean (P i j) (Q i j)) := by
  have hjoint := joint_displacement P Q U hrow hcol
  have hdisp := balanced_displacement P Q (interaction U) φ ψ hP hQ hrow hcol hansatz
  refine ⟨?_, ?_⟩
  · rw [← hjoint, hdisp.1]
  · rw [← hjoint, hdisp.2.2]

end BalancedDisplacementBridge

section GibbsRecallTiebreakBridge

/-- Any contextual Gibbs probability vector `gibbsProb score β` takes values in `[0, 1]`,
so using `(1 / 2 : ℝ) * gibbsProb score β` as a secondary ranking bonus strictly
preserves empirical recall hit optimality across all contexts and budgets. -/
theorem gibbs_tiebreak_preserves_empirical_hits
    {X B E : Type*} [Fintype X] [Fintype E] [DecidableEq B] [DecidableEq E] [Nonempty E]
    (a : X → B) (f : X → E) (score : E → ℝ) (β : ℝ) (b : B) (S : Finset E)
    (hscore : ∀ i ∈ S, ∀ j ∉ S,
      (empiricalCount a f b j : ℝ) + (1 / 2 : ℝ) * gibbsProb score β j ≤
        (empiricalCount a f b i : ℝ) + (1 / 2 : ℝ) * gibbsProb score β i) :
    ∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S := by
  refine bounded_unit_tiebreak_preserves_hits a f (gibbsProb score β) b S ?_ hscore
  intro e
  refine ⟨gibbsProb_nonneg score β e, ?_⟩
  have hle :
      gibbsProb score β e ≤ ∑ f : E, gibbsProb score β f :=
    Finset.single_le_sum (fun f _ => gibbsProb_nonneg score β f) (Finset.mem_univ e)
  rw [gibbsProb_sum_one] at hle
  exact hle

end GibbsRecallTiebreakBridge

end InfoGeometry.LLM.MemoryRoutingBridge
