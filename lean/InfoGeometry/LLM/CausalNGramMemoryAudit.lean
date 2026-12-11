/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.NGramRoutingGeometry

/-!
# Regression cases and axiom report for causal memory
-/

noncomputable section
namespace InfoGeometry.LLM.CausalNGramMemory.Audit

open InfoGeometry.LLM.CliffordCantorGraphRouting
open InfoGeometry.Epistemology.VariationalRG
open InfoGeometry.Canonical.DeltaKernelIdentity (deltaKernel)
open InfoGeometry.Probability.BipartiteLogCoupling (interaction)
open InfoGeometry.Spectrometry.TableBalancing (diagonalScale rowSum colSum)

/-- Two widths, chronological order and an incomplete initial window. -/
theorem suffix_examples :
    let a := address (fun h : Bool => if h then 3 else 2)
      (fun _ xs => xs) (Token := ℕ)
    a [8, 3, 4, 5] false = [4, 5] ∧ a [8, 3, 4, 5] true = [3, 4, 5] ∧
    a [8] true = [8] := by
  decide

/-- Two heads request one row of value four. Dropping either gate changes the result. -/
theorem two_heads_one_row :
    (footprint (fun _ : Bool => false)).card = 1 ∧
    injectMemory (fun _ : Bool => false) (fun b => if b then (9 : ℝ) else 4)
      (fun h _ _ => if h then 1 / 4 else 1 / 2) 1 = 4 := by
  constructor
  · decide
  · norm_num [injectMemory, Fintype.sum_bool]

/-- Even an injective table cannot restore the first token from a width-one head. -/
theorem cannot_decode_first :
    ¬ ∃ d : (Unit → List ℕ) → Option ℕ,
      List.head? = d ∘ (fun xs => id ∘ address (fun _ => 1) (fun _ w => w) xs) := by
  intro h
  have hf := (decode_iff_constant_on_collisions (Token := ℕ) (H := Unit)
    (fun _ => 1) (fun _ w => w) id Function.injective_id List.head?).mp h
  have bad := hf [1, 7] [2, 7] rfl
  simp at bad

/-- No selected experts puts all mass on the auxiliary outcome. -/
theorem all_masked {Node F V : Type*} {n : ℕ} [Nonempty (Fin n)]
    (R : RouterGeometry (X := V) (Node := Node) (F := F) (n := n))
    (α β γ τ : ℝ) (v : V) :
    (completedRouter R (fun _ => ⟨fun _ => false⟩) α β γ τ (fun _ : Unit => v)).T () none = 1 := by
  simpa [completedRouter] using routingSoftmaxWeight_sum_one R α β γ τ v

def uniformPair : ProbDist Bool where
  p _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- A collided hash cannot be scaled to uniform output even with uniform input. -/
theorem no_uniform_balance :
    let K := (hashKernel (fun _ : Bool => false)).T
    ¬ ∃ r c : Bool → ℝ, (∀ x, 0 < r x) ∧ (∀ b, 0 < c b) ∧
      rowSum (diagonalScale r c K) = uniformPair.p ∧
      colSum (diagonalScale r c K) = uniformPair.p := by
  intro K h
  have he := (positive_scaling_iff_hash_load (fun _ => false) uniformPair
    (fun _ => by norm_num [uniformPair]) uniformPair.p).mp h
  have hb := congrFun he true
  rw [hash_load] at hb
  norm_num [uniformPair] at hb

/-- Positive conditional weights chosen so that both marginals are uniform. -/
def correlatedRoute : MarkovKernel Bool Bool where
  T x e := if x = e then 3 / 4 else 1 / 4
  nonneg x e := by split <;> norm_num
  sum_one x := by cases x <;> norm_num [Fintype.sum_bool]

/-- The joint table has diagonal entries 3/8 and off-diagonal entries 1/8.
The arithmetic marginals alone cannot detect its nonzero interaction. -/
theorem balanced_but_dependent :
    let J := joint id uniformPair correlatedRoute
    J.mulVec 1 = uniformPair.p ∧ J.transpose.mulVec 1 = uniformPair.p ∧
      interaction (fun i j => Real.log (J i j)) ≠ 0 := by
  have hm : (pushforward (hashKernel (id : Bool → Bool)) uniformPair).p = uniformPair.p := by
    funext b
    cases b <;> norm_num [pushforward, hashKernel, deltaKernel, uniformPair, Fintype.sum_bool]
  have he : (pushforward correlatedRoute uniformPair).p = uniformPair.p := by
    funext e
    cases e <;> norm_num [pushforward, correlatedRoute, uniformPair, Fintype.sum_bool]
  refine ⟨(joint_memory_marginal _ _ _).trans hm, (joint_expert_marginal _ _ _).trans he, ?_⟩
  intro hz
  have hind := (interaction_zero_iff_independent id uniformPair correlatedRoute (by
    intro b e
    refine ⟨b, rfl, by norm_num [uniformPair], ?_⟩
    cases b <;> cases e <;> norm_num [correlatedRoute])).mp hz
  rw [hm, he] at hind
  have bad := congrFun (congrFun hind true) true
  norm_num [joint_apply, uniformPair, correlatedRoute, Matrix.vecMulVec, Finset.sum_filter,
    Fintype.sum_bool] at bad

end InfoGeometry.LLM.CausalNGramMemory.Audit

open InfoGeometry.LLM.CausalNGramMemory

#print axioms address
#print axioms address_at_cut
#print axioms address_of_suffix
#print axioms decode_iff_constant_on_collisions
#print axioms footprint
#print axioms footprint_card_le
#print axioms footprint_full_iff
#print axioms injectMemory
#print axioms injectMemory_grouped
#print axioms injectMemory_closed
#print axioms injectMemory_eq_of_agree
#print axioms prefetch_active_experts
#print axioms injectMemory_error_le

#print axioms hashKernel
#print axioms hash_load
#print axioms scaled_hash_rigid
#print axioms positive_scaling_iff_hash_load
#print axioms completedRouter
#print axioms joint
#print axioms joint_apply
#print axioms joint_memory_marginal
#print axioms joint_expert_marginal
#print axioms memory_marginal_contraction
#print axioms joint_pos_iff
#print axioms scaled_joint_interaction
#print axioms interaction_zero_iff_independent
#print axioms ngram_active_traffic

#print axioms Audit.suffix_examples
#print axioms Audit.two_heads_one_row
#print axioms Audit.cannot_decode_first
#print axioms Audit.all_masked
#print axioms Audit.uniformPair
#print axioms Audit.no_uniform_balance
#print axioms Audit.correlatedRoute
#print axioms Audit.balanced_but_dependent
