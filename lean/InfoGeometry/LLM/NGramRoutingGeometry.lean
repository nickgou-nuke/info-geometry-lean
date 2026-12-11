/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.CausalNGramMemory
import InfoGeometry.Canonical.DeltaKernelIdentity
import InfoGeometry.Epistemology.VariationalRG
import InfoGeometry.Probability.AitchisonContingency
import InfoGeometry.Spectrometry.MatrixLogCentering

/-!
# Hash load, expert traffic and log interactions

An observation may be a token position or a position paired with a head.
A deterministic address is a Markov kernel. Its arithmetic pushforward is
the only feasible column marginal once the row masses are fixed. The joint
row-key/expert table can have structural zeros. Logarithmic analysis below
requires positive traffic in every cell.
-/

noncomputable section
open scoped BigOperators
namespace InfoGeometry.LLM.CausalNGramMemory

open InfoGeometry.Epistemology.VariationalRG
open InfoGeometry.Canonical.DeltaKernelIdentity
open InfoGeometry.Probability.BipartiteLogCoupling
open InfoGeometry.Probability.AitchisonContingency
open InfoGeometry.Spectrometry.TableBalancing (diagonalScale rowSum colSum)

variable {X B E : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- Rows index observations and columns index memory locations. -/
def hashKernel (a : X → B) : MarkovKernel X B where
  T x b := deltaKernel (a x) b
  nonneg x b := by unfold deltaKernel; split <;> simp
  sum_one x := by simp [deltaKernel]

/-- Repeated addresses accumulate the full weight of their fiber. -/
theorem hash_load (a : X → B) (p : ProbDist X) (b : B) :
    (pushforward (hashKernel a) p).p b = ∑ x with a x = b, p.p x := by
  rw [Finset.sum_filter]
  change (∑ x, p.p x * deltaKernel (a x) b) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : a x = b <;> simp [deltaKernel, hx]

/-- Diagonal scaling of a one-hot row cannot redistribute mass within it. -/
theorem scaled_hash_rigid (a : X → B) (r : X → ℝ) (c : B → ℝ) (w : X → ℝ)
    (hr : rowSum (diagonalScale r c (hashKernel a).T) = w) :
    diagonalScale r c (hashKernel a).T = fun x b => w x * (hashKernel a).T x b := by
  funext x b
  have hx := congrFun hr x
  simp [rowSum, diagonalScale, hashKernel, deltaKernel] at hx
  by_cases h : a x = b
  · subst b
    simpa [diagonalScale, hashKernel, deltaKernel] using hx
  · simp [diagonalScale, hashKernel, deltaKernel, h]

/-- A necessary and sufficient feasibility test, without an iteration limit. -/
theorem positive_scaling_iff_hash_load (a : X → B) (p : ProbDist X)
    (hp : ∀ x, 0 < p.p x) (q : B → ℝ) :
    (∃ r : X → ℝ, ∃ c : B → ℝ, (∀ x, 0 < r x) ∧ (∀ b, 0 < c b) ∧
      rowSum (diagonalScale r c (hashKernel a).T) = p.p ∧
      colSum (diagonalScale r c (hashKernel a).T) = q) ↔
    q = (pushforward (hashKernel a) p).p := by
  constructor
  · rintro ⟨r, c, _, _, hr, hc⟩
    rw [← hc, scaled_hash_rigid a r c p.p hr]
    rfl
  · rintro rfl
    refine ⟨p.p, fun _ => 1, hp, fun _ => one_pos, ?_, ?_⟩
    · funext x
      simp [rowSum, diagonalScale, hashKernel, deltaKernel]
    · funext b
      simp [colSum, diagonalScale, pushforward]

section Mask
open InfoGeometry.LLM.CliffordCantorGraphRouting
variable {V Node F : Type*} {n : ℕ} [Nonempty (Fin n)]

/-- The extra outcome records the discarded softmax mass. It never denotes
the shared expert, which is a separate additive path. -/
def completedRouter (R : RouterGeometry (X := V) (Node := Node) (F := F) (n := n))
    (mask : V → SparseMask n) (α β γ τ : ℝ) (state : X → V) :
    MarkovKernel X (Option (Fin n)) where
  T x
    | some e => maskedRoutingWeight R (mask (state x)) α β γ τ (state x) e
    | none => ∑ e, if (mask (state x)).active e then 0
        else routingSoftmaxWeight R α β γ τ (state x) e
  nonneg x o := by
    cases o with
    | some e => exact maskedRoutingWeight_nonneg R _ _ _ _ _ (state x) e
    | none =>
      apply Finset.sum_nonneg
      intro e _
      split
      · exact le_rfl
      · exact routingSoftmaxWeight_nonneg R _ _ _ _ _ e
  sum_one x := by
    rw [Fintype.sum_option]
    dsimp only
    rw [← Finset.sum_add_distrib, ← routingSoftmaxWeight_sum_one R α β γ τ (state x)]
    apply Finset.sum_congr rfl
    intro e _
    cases h : (mask (state x)).active e <;> simp [maskedRoutingWeight, h]

end Mask

section Joint
variable [DecidableEq X] [Fintype E]

/-- Joint traffic with a deterministic memory address and arbitrary stochastic
expert routing. The expert kernel may depend on the updated hidden state. -/
def joint (a : X → B) (p : ProbDist X) (route : MarkovKernel X E) :
    Matrix B E ℝ :=
  (Matrix.of (hashKernel a).T).transpose * Matrix.diagonal p.p * Matrix.of route.T

theorem joint_apply (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (b : B) (e : E) :
    joint a p route b e = ∑ x with a x = b, p.p x * route.T x e := by
  classical
  simpa [joint, hashKernel, deltaKernel, Finset.sum_filter] using
    diagonal_core_is_peak_sum (Matrix.of (hashKernel a).T).transpose p.p
      (Matrix.of route.T).transpose b e

theorem joint_memory_marginal (a : X → B) (p : ProbDist X) (route : MarkovKernel X E) :
    (joint a p route).mulVec 1 = (pushforward (hashKernel a) p).p := by
  classical
  have h := triFactor_row_marginal (Matrix.of (hashKernel a).T).transpose
    (Matrix.diagonal p.p) (Matrix.of route.T).transpose route.sum_one
  have hd : (Matrix.diagonal p.p).mulVec 1 = p.p := by
    funext x
    simp [Matrix.mulVec_diagonal]
  rw [Matrix.transpose_transpose, hd] at h
  refine h.trans ?_
  funext b
  simp [pushforward, Matrix.mulVec, dotProduct, mul_comm]

theorem joint_expert_marginal (a : X → B) (p : ProbDist X) (route : MarkovKernel X E) :
    (joint a p route).transpose.mulVec 1 = (pushforward route p).p := by
  classical
  have h := triFactor_col_marginal (Matrix.of (hashKernel a).T).transpose
    (Matrix.diagonal p.p) (Matrix.of route.T).transpose (hashKernel a).sum_one
  have hd : (Matrix.diagonal p.p).mulVec 1 = p.p := by
    funext x
    simp [Matrix.mulVec_diagonal]
  rw [Matrix.transpose_transpose, Matrix.diagonal_transpose, hd] at h
  refine h.trans ?_
  funext e
  simp [pushforward, Matrix.mulVec, dotProduct, mul_comm]

/-- The memory marginal contracts in the repository's unhalved ℓ¹ convention,
even when the two streams use distinct expert kernels. -/
theorem memory_marginal_contraction (a : X → B) (p q : ProbDist X)
    (r s : MarkovKernel X E) :
    (∑ b, |(joint a p r).mulVec 1 b - (joint a q s).mulVec 1 b|) ≤ distTV p q := by
  rw [joint_memory_marginal, joint_memory_marginal]
  exact markov_tv_contraction (hashKernel a) p q

/-- The exact support test distinguishes unreachable rows from masked experts. -/
theorem joint_pos_iff (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (b : B) (e : E) :
    0 < joint a p route b e ↔ ∃ x, a x = b ∧ 0 < p.p x ∧ 0 < route.T x e := by
  rw [joint_apply, Finset.sum_pos_iff_of_nonneg
    (fun x _ => mul_nonneg (p.nonneg x) (route.nonneg x e))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, pos_of_mul_pos_left h (route.nonneg x e), pos_of_mul_pos_right h (p.nonneg x)⟩
  · rintro ⟨x, hx, hp, hr⟩
    exact ⟨x, hx, mul_pos hp hr⟩

/-- Under full traffic coverage, the interaction after positive scaling is
computed from the unscaled log table and its arithmetic means of logarithms. -/
theorem scaled_joint_interaction [DecidableEq E] [Nonempty B] [Nonempty E]
    (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (cover : ∀ b e, ∃ x, a x = b ∧ 0 < p.p x ∧ 0 < route.T x e)
    (r : B → ℝ) (c : E → ℝ) (hr : ∀ b, 0 < r b) (hc : ∀ e, 0 < c e)
    (b : B) (e : E) :
    let L : Matrix B E ℝ := fun i j => Real.log (joint a p route i j)
    interaction (fun i j => Real.log (r i * joint a p route i j * c j)) b e =
      L b e - rowLogMean L b - colLogMean L e + grandMean L := by
  have hp := fun i j => (joint_pos_iff a p route i j).mpr (cover i j)
  rw [log_scaling_invariant _ _ _ hp hr hc]
  exact interaction_apply _ _ _

open InfoGeometry.Spectrometry.MatrixLogCentering (interaction_apply_eq_doubleCenter)
open InfoGeometry.Spectrometry.TableBalancing
  (entryLog logInteraction_zero_iff_rank_one balanced_rank_one_unique)

/-- With full support, vanishing log interaction detects statistical
independence of the memory address and the routing outcome. -/
theorem interaction_zero_iff_independent [DecidableEq E] [Nonempty B] [Nonempty E]
    (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (cover : ∀ b e, ∃ x, a x = b ∧ 0 < p.p x ∧ 0 < route.T x e) :
    interaction (fun b e => Real.log (joint a p route b e)) = 0 ↔
    joint a p route =
      Matrix.vecMulVec (pushforward (hashKernel a) p).p (pushforward route p).p := by
  have hp := fun i j => (joint_pos_iff a p route i j).mpr (cover i j)
  have hr (b : B) : rowSum (joint a p route) b = (pushforward (hashKernel a) p).p b := by
    simpa [rowSum, Matrix.mulVec, dotProduct] using congrFun (joint_memory_marginal a p route) b
  have hc (e : E) : colSum (joint a p route) e = (pushforward route p).p e := by
    simpa [colSum, Matrix.mulVec, dotProduct] using congrFun (joint_expert_marginal a p route) e
  constructor
  · intro hz
    obtain ⟨u, v, _, _, huv⟩ :=
      (logInteraction_zero_iff_rank_one (joint a p route) hp).mp (by
        intro b e
        refine (interaction_apply_eq_doubleCenter (Matrix.of (entryLog (joint a p route))) b e).symm.trans ?_
        exact congrFun (congrFun hz b) e)
    rw [huv] at hr hc ⊢
    exact balanced_rank_one_unique u v _ _ hr hc (pushforward (hashKernel a) p).sum_one
  · intro h
    have hb (b : B) : 0 < (pushforward (hashKernel a) p).p b := by
      rw [← hr]
      exact Finset.sum_pos (fun e _ => hp b e) Finset.univ_nonempty
    have he (e : E) : 0 < (pushforward route p).p e := by
      rw [← hc]
      exact Finset.sum_pos (fun b _ => hp b e) Finset.univ_nonempty
    rw [h]
    exact log_product_zero _ _ hb he

end Joint

section Traffic
open InfoGeometry.LLM.CliffordCantorGraphRouting
variable [DecidableEq X] {Token H V Node F : Type*} [Fintype H]
variable [AddCommMonoid V] [Module ℝ V] {n : ℕ} [Nonempty (Fin n)]

/-- At a specified head, the cell for an actual expert is a sum over
observations with that address and an active post-memory expert mask. -/
theorem ngram_active_traffic (p : ProbDist X) (seen : X → List Token)
    (width : H → ℕ) (key : H → List Token → B) (h : H)
    (table : B → V) (gate : H → V → V → ℝ) (state : X → V)
    (R : RouterGeometry (X := V) (Node := Node) (F := F) (n := n))
    (mask : V → SparseMask n) (α β γ τ : ℝ) (b : B) (e : Fin n) :
    let addr := fun x => address width key (seen x)
    let y := fun x => injectMemory (addr x) table gate (state x)
    joint (fun x => addr x h) p (completedRouter R mask α β γ τ y) b (some e) =
      ∑ x with addr x h = b ∧ (mask (y x)).active e = true,
        p.p x * routingSoftmaxWeight R α β γ τ (y x) e := by
  intro addr y
  rw [joint_apply, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : addr x h = b
  · cases hm : (mask (y x)).active e <;> simp [completedRouter, maskedRoutingWeight, ha, hm]
  · simp [ha]

end Traffic
end InfoGeometry.LLM.CausalNGramMemory
