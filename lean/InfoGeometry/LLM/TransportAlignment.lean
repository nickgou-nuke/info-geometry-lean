/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AttentionTransportBridge
import InfoGeometry.LLM.BalancedAttention
import InfoGeometry.LLM.CyclicAlignment
import InfoGeometry.LLM.JointParseAlignment
import InfoGeometry.LLM.MaskedBirkhoff
import InfoGeometry.LLM.ParseMarginals
import InfoGeometry.LLM.ReadoutTransport
import InfoGeometry.LLM.ReadoutWitness

/-!
# One Gibbs kernel, two different feasible sets

The full-support kernel T is a fixed bistochastic plan. At the matched cost
C = -ε log T, it gives the unrestricted optimum. On the cyclic hull the
linear part is constant, so the uniform plan is the unique minimizer there.
The exact gaps against each optimizer are ε times generalized KL.
-/

noncomputable section
namespace InfoGeometry.BalancedAttention

open Matrix
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Thermodynamics.SinkhornBirkhoff
open InfoGeometry.Quantum.KrausSinkhorn

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

def cyclicCost (E : RegularizationParam) : TransportPlan (Fin 3) (Fin 3) :=
  fun i j => -E.eps * Real.log (cyclicMaskWitness i j)

def uniformThree : M₃ := Matrix.of fun _ _ => 1 / 3

/-- Exact optimality certificate of the dense, unconstrained plan. -/
theorem unrestricted_cyclic_gap (E : RegularizationParam) (P : M₃)
    (hp : P ∈ doublyStochastic ℝ (Fin 3)) :
    freeEnergy E (cyclicCost E) P - freeEnergy E (cyclicCost E) cyclicMaskWitness =
        E.eps * matrixKL P cyclicMaskWitness ∧
      freeEnergy E (cyclicCost E) cyclicMaskWitness ≤ freeEnergy E (cyclicCost E) P ∧
      (freeEnergy E (cyclicCost E) P = freeEnergy E (cyclicCost E) cyclicMaskWitness ↔
        P = cyclicMaskWitness) := by
  let A := transition cyclicMaskWitness
  have hn := fun i j => (cyclicMaskWitness_pos i j).le
  obtain ⟨_, hr, hc⟩ := mem_doublyStochastic_iff_sum.mp cyclicMaskWitness_bistochastic
  have hi : push A 1 = 1 := by
    unfold A
    rw [push_transition _ hn]
    simp only [Matrix.one_apply_eq, mul_one, hr, diagonal_one]
  have ht : pull A 1 = 1 := by
    unfold A
    rw [pull_transition _ hn]
    simp only [Matrix.one_apply_eq, mul_one, hc, diagonal_one]
  have ha : krausTransition A = cyclicMaskWitness := krausTransition_transition _ hn
  have h := kraus_log_cost_gap A
    (by simpa only [pull, push, Matrix.mul_one, transpose_transpose] using ht)
    (by simpa only [push, Matrix.mul_one] using hi)
    (by rw [ha]; exact cyclicMaskWitness_pos) E P hp
  unfold cyclicCost
  simpa only [ha] using h

/-- On the restricted polytope every linear score contribution agrees.
The entropic part alone breaks the tie and selects the uniform table. -/
theorem restricted_cyclic_gap (E : RegularizationParam) (P : M₃)
    (hp : P ∈ alignmentHull (Set.range cyclicShift)) :
    freeEnergy E (cyclicCost E) P - freeEnergy E (cyclicCost E) uniformThree =
        E.eps * matrixKL P uniformThree ∧
      freeEnergy E (cyclicCost E) uniformThree ≤ freeEnergy E (cyclicCost E) P ∧
      (freeEnergy E (cyclicCost E) P = freeEnergy E (cyclicCost E) uniformThree ↔
        P = uniformThree) := by
  have hu : uniformThree ∈ alignmentHull (Set.range cyclicShift) :=
    uniform_mem_cyclic_alignmentHull
  let S : ScalingPotentials (Fin 3) (Fin 3) :=
    ⟨fun _ => 1 / 3, fun _ => 1, fun _ => by norm_num, fun _ => zero_lt_one⟩
  have hS : sinkhornCoupling E 0 S = fun i j => uniformThree i j := by
    funext i j
    simp [sinkhornCoupling, S, gibbsKernel, uniformThree]
  have hP := alignmentHull_subset_doublyStochastic _ hp
  have hU := alignmentHull_subset_doublyStochastic _ hu
  have hr (i : Fin 3) : rowMass P i = rowMass (sinkhornCoupling E 0 S) i := by
    rw [hS]
    exact (sum_row_of_mem_doublyStochastic hP i).trans (sum_row_of_mem_doublyStochastic hU i).symm
  have hc (j : Fin 3) : colMass P j = colMass (sinkhornCoupling E 0 S) j := by
    rw [hS]
    exact (sum_col_of_mem_doublyStochastic hP j).trans (sum_col_of_mem_doublyStochastic hU j).symm
  have hcost : linearCost (cyclicCost E) P = linearCost (cyclicCost E) uniformThree :=
    (cyclicMaskWitness_cost (fun x => -E.eps * Real.log x) P hp).trans
      (cyclicMaskWitness_cost (fun x => -E.eps * Real.log x) uniformThree hu).symm
  have hgap : freeEnergy E (cyclicCost E) P - freeEnergy E (cyclicCost E) uniformThree =
      E.eps * matrixKL P uniformThree := by
    have h := freeEnergy_gap E 0 S P hr hc
    rw [hS] at h
    have hz (Q : M₃) : linearCost 0 Q = 0 := by simp [linearCost]
    change freeEnergy E 0 P - freeEnergy E 0 uniformThree = E.eps * matrixKL P uniformThree at h
    rw [← h]
    simp only [freeEnergy, hcost, hz, zero_add, add_sub_add_left_eq_sub]
  have hn : ∀ i j, 0 ≤ P i j := fun _ _ => nonneg_of_mem_doublyStochastic hP
  have hpos : ∀ i j, 0 < uniformThree i j := by intros; norm_num [uniformThree]
  refine ⟨hgap, ?_, ?_⟩
  · rw [← sub_nonneg, hgap]
    exact mul_nonneg E.eps_pos.le (matrixKL_nonneg P uniformThree hn hpos)
  · rw [← sub_eq_zero, hgap, mul_eq_zero, or_iff_right E.eps_ne_zero]
    exact matrixKL_eq_zero_iff P uniformThree hn hpos

end InfoGeometry.BalancedAttention
