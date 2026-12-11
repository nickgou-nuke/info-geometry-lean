/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.NGramRoutingGeometry
import InfoGeometry.Routing.ProofNGram

/-!
# Support, ranking and dependence for a finite log of proof actions

The address uses only the observed prefix. The label is the next action.
Repeated actions may have distinct observation IDs. Positive cells determine
empirical support. Vanishing minors detect independence even with zero cells.
-/

noncomputable section

namespace InfoGeometry.LLM.ProofNGramTraffic

open InfoGeometry.LLM.CausalNGramMemory
open InfoGeometry.Routing.ProofNGram
open InfoGeometry.Epistemology.VariationalRG
open InfoGeometry.Canonical.DeltaKernelIdentity
open InfoGeometry.Spectrometry.TableBalancing
open InfoGeometry.Probability.BipartiteLogCoupling (interaction)

section Histories

variable {Token H B V X E : Type*}

/-- The reader must see the prefix before the target action. Each head then
hashes precisely the history component of the corresponding proof key. -/
theorem address_before_action {Goal : Type*} (width : H → ℕ)
    (key : H → List Token → B) (past future : List Token) (goal : Goal) (h : H) :
    address width key ((past ++ future).take past.length) h =
      key h (keyAt (width h) past.length goal past).2 := by
  rw [address_at_cut]
  simp only [keyAt, List.take_length, address, suffix]

/-- For an injective table the exact support is decodable from the fetched
tuple iff using the joint address as a bucket preserves every support. -/
theorem support_decoder_iff_bucket_exact [DecidableEq Token] [DecidableEq E]
    [DecidableEq (H → B)] (width : H → ℕ) (key : H → List Token → B)
    (table : B → V) (ht : Function.Injective table)
    (rows : Finset X) (history : X → List Token) (label : X → E) :
    (∃ decode : (H → V) → Finset E, support rows history label =
      decode ∘ (fun xs => table ∘ address width key xs)) ↔
    ∀ xs, support rows (address width key ∘ history) label (address width key xs) =
      support rows history label xs :=
  (decode_iff_constant_on_collisions width key table ht (support rows history label)).trans
    (bucket_exact_iff rows history label (address width key)).symm

end Histories

variable {X B E : Type*} [Fintype X] [DecidableEq X] [Fintype B]
  [DecidableEq B] [Fintype E]

section LoggedActions

variable [DecidableEq E]

/-- With positive observation weights, exactly the recorded labels have positive mass. -/
theorem positive_iff_recorded (a : X → B) (f : X → E) (p : ProbDist X)
    (hp : ∀ x, 0 < p.p x) (b : B) (e : E) :
    0 < joint a p (hashKernel f) b e ↔ e ∈ support Finset.univ a f b := by
  rw [joint_pos_iff, mem_support]
  simp only [Finset.mem_univ, true_and, hp, hashKernel, deltaKernel]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, ?_⟩
    by_contra h
    simp [h] at he
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, by simp [he]⟩

/-- Row and column rescaling preserves the exact set of candidate labels.
Zero cells are allowed and no logarithms are used. -/
theorem scaled_positive_support (a : X → B) (f : X → E) (p : ProbDist X)
    (hp : ∀ x, 0 < p.p x) (r : B → ℝ) (c : E → ℝ)
    (hr : ∀ b, 0 < r b) (hc : ∀ e, 0 < c e) (b : B) :
    (Finset.univ.filter fun e => 0 < diagonalScale r c (joint a p (hashKernel f)) b e) =
      support Finset.univ a f b := by
  apply Finset.ext
  intro e
  constructor
  · intro he
    have h : 0 < r b * joint a p (hashKernel f) b e * c e := (Finset.mem_filter.mp he).2
    exact (positive_iff_recorded a f p hp b e).mp
      ((mul_pos_iff_of_pos_left (hr b)).mp ((mul_pos_iff_of_pos_right (hc e)).mp h))
  · intro he
    have h := (positive_iff_recorded a f p hp b e).mpr he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, mul_pos (mul_pos (hr b) h) (hc e)⟩

/-- The budget for complete recall can be read off the scaled traffic table. -/
theorem budget_iff_scaled_width (a : X → B) (f : X → E) (p : ProbDist X)
    (hp : ∀ x, 0 < p.p x) (r : B → ℝ) (c : E → ℝ)
    (hr : ∀ b, 0 < r b) (hc : ∀ e, 0 < c e) (k : ℕ) :
    (∃ table : B → Finset E, (∀ b, (table b).card ≤ k) ∧ ∀ x, f x ∈ table (a x)) ↔
      ∀ b, (Finset.univ.filter fun e =>
        0 < diagonalScale r c (joint a p (hashKernel f)) b e).card ≤ k := by
  simpa only [scaled_positive_support a f p hp r c hr hc, Finset.mem_univ, forall_true_left]
    using budget_iff Finset.univ a f k

/-- Uniform probability on the observation IDs, not on distinct actions. -/
def uniformRows (X : Type*) [Fintype X] [Nonempty X] : ProbDist X where
  p _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

variable [Nonempty X]

/-- A joint cell is the corresponding fiber count divided by the total sample size. -/
theorem uniform_joint_frequency (a : X → B) (f : X → E) (b : B) (e : E) :
    joint a (uniformRows X) (hashKernel f) b e =
      (frequency (Finset.univ.filter fun x => a x = b) f e : ℝ) / Fintype.card X := by
  rw [joint_apply, frequency, div_eq_mul_inv]
  simp only [hashKernel, deltaKernel, uniformRows, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Ranking an unscaled uniform traffic row by mass maximizes recovered
observations in that context, including repeated actions and arbitrary ties. -/
theorem uniform_joint_hits_maximal (a : X → B) (f : X → E) (b : B)
    (chosen other : Finset E) (hsize : other.card ≤ chosen.card)
    (htop : ∀ e ∈ chosen, ∀ j ∉ chosen,
      joint a (uniformRows X) (hashKernel f) b j ≤ joint a (uniformRows X) (hashKernel f) b e) :
    ((Finset.univ.filter fun x => a x = b).filter fun x => f x ∈ other).card ≤
      ((Finset.univ.filter fun x => a x = b).filter fun x => f x ∈ chosen).card := by
  apply empirical_hits_maximal _ f chosen other hsize
  intro e he j hj
  have h := htop e he j hj
  rw [uniform_joint_frequency, uniform_joint_frequency,
    div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := X))] at h
  exact_mod_cast h

end LoggedActions

section Dependence

/-- The sum of all oriented minors based at one cell is its displacement
from the product of its marginals. This uses normalization, including on
sparse tables where some row or column masses can vanish. -/
theorem sum_minors_eq_residual (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (i : B) (j : E) :
    let J := joint a p route
    (∑ k, ∑ l, (J i j * J k l - J i l * J k j)) =
      J i j - (pushforward (hashKernel a) p).p i * (pushforward route p).p j := by
  intro J
  let m := (pushforward (hashKernel a) p).p
  have hr (b : B) : ∑ e, J b e = m b := by
    simpa [J, m, Matrix.mulVec, dotProduct] using congrFun (joint_memory_marginal a p route) b
  have hc : ∑ b, J b j = (pushforward route p).p j := by
    simpa [J, Matrix.mulVec, dotProduct] using congrFun (joint_expert_marginal a p route) j
  have hm : ∑ k, m k = 1 := (pushforward (hashKernel a) p).sum_one
  calc
    _ = ∑ k, (J i j * m k - m i * J k j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hr, hr]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm, hc, mul_one]

/-- Sparse independence test. There is no assumption of positive cell mass. -/
theorem joint_minors_zero_iff_independent (a : X → B) (p : ProbDist X)
    (route : MarkovKernel X E) :
    let J := joint a p route
    (∀ i k j l, J i j * J k l - J i l * J k j = 0) ↔
      J = Matrix.vecMulVec (pushforward (hashKernel a) p).p (pushforward route p).p := by
  intro J
  constructor
  · intro hz
    ext i j
    apply sub_eq_zero.mp
    change J i j - (pushforward (hashKernel a) p).p i * (pushforward route p).p j = 0
    exact (sum_minors_eq_residual a p route i j).symm.trans
      (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => hz i k j l)
  · intro h i k j l
    rw [h]
    simp only [Matrix.vecMulVec_apply]
    ring

/-- Each minor gains a nonzero factor under positive diagonal scaling.
The scaled table need not have unit mass or the original marginals. -/
theorem scaled_minor_zero_iff {I F : Type*} (M : I → F → ℝ) (r : I → ℝ) (c : F → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (i k : I) (j l : F) :
    diagonalScale r c M i j * diagonalScale r c M k l -
      diagonalScale r c M i l * diagonalScale r c M k j = 0 ↔
    M i j * M k l - M i l * M k j = 0 := by
  have hg : 0 < r i * r k * c j * c l :=
    mul_pos (mul_pos (mul_pos (hr i) (hr k)) (hc j)) (hc l)
  rw [diagonalScale_minor, mul_eq_zero, or_iff_right hg.ne']

/-- On a fully observed table the polynomial criterion agrees with the
zero interaction of the double-centered entrywise logarithms. -/
theorem joint_minors_zero_iff_log_interaction [DecidableEq E] [Nonempty B] [Nonempty E]
    (a : X → B) (p : ProbDist X) (route : MarkovKernel X E)
    (cover : ∀ b e, ∃ x, a x = b ∧ 0 < p.p x ∧ 0 < route.T x e) :
    let J := joint a p route
    (∀ i k j l, J i j * J k l - J i l * J k j = 0) ↔
      interaction (fun i j => Real.log (J i j)) = 0 :=
  (joint_minors_zero_iff_independent a p route).trans
    (interaction_zero_iff_independent a p route cover).symm

end Dependence

end InfoGeometry.LLM.ProofNGramTraffic
