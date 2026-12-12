/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorTraffic
import InfoGeometry.LLM.ProofNGramTraffic

/-!
# Balancing binary evidence

Two probability tables may be related by a positive row and column scaling.
On sparse tables we use support and polynomial minors. Only on strictly
positive tables do we take entrywise logarithms for the Aitchison interaction.
-/

namespace InfoGeometry.LLM.MonitorScaling

open InfoGeometry.LLM.MonitorTraffic
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.LLM.ProofNGramTraffic (scaled_minor_zero_iff)
open InfoGeometry.Spectrometry.TableBalancing (diagonalScale entryLog logInteraction_zero_iff_rank_one)
open InfoGeometry.Spectrometry.MatrixLogCentering (interaction_apply_eq_doubleCenter)
open InfoGeometry.Probability.BipartiteLogCoupling (interaction log_product_zero)
open InfoGeometry.Probability.AitchisonContingency (frobeniusSq frobeniusSq_eq_zero)

variable {O : Type*} {J K : Matrix Bool O ℝ}

theorem separated_scale_iff (r : Bool → ℝ) (c : O → ℝ)
    (hr : ∀ b, 0 < r b) (hc : ∀ o, 0 < c o)
    (hs : ∀ b o, K b o = diagonalScale r c J b o) :
    Separated K ↔ Separated J := by
  unfold Separated
  refine forall_congr' fun o => ?_
  simp only [hs, diagonalScale, mul_eq_zero, (hr false).ne', (hr true).ne', (hc o).ne',
    false_or, or_false]

variable [Fintype O] [DecidableEq O]

/-- Includes any attained Sinkhorn scaling with positive factors and total mass one.
No assumption of positive entries or convergence of an iteration is needed. -/
theorem scaled_log_zero_iff (hJ : IsProbTraffic J) (hK : IsProbTraffic K)
    (r : Bool → ℝ) (c : O → ℝ) (hr : ∀ b, 0 < r b) (hc : ∀ o, 0 < c o)
    (hs : ∀ b o, K b o = diagonalScale r c J b o) :
    logModularMap (normMatrix K) = 0 ↔ logModularMap (normMatrix J) = 0 := by
  rw [log_zero_iff hK, log_zero_iff hJ, ← independent_iff_minors_zero hK,
    ← independent_iff_minors_zero hJ, separated_scale_iff r c hr hc hs]
  refine or_congr ?_ Iff.rfl
  refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun j => forall_congr' fun l => ?_
  simp only [hs, scaled_minor_zero_iff J r c hr hc]

/-- With strictly positive traffic, zero supported modular log and zero
Aitchison interaction energy have the same locus. The two functions have
different domains once zeros occur. -/
theorem positive_log_zero_iff_energy [Nonempty O] (hJ : IsProbTraffic J)
    (hp : ∀ b o, 0 < J b o) :
    logModularMap (normMatrix J) = 0 ↔
      frobeniusSq (interaction (fun b o => Real.log (J b o))) = 0 := by
  have hn : ¬ Separated J := by
    intro h
    obtain ⟨o⟩ := ‹Nonempty O›
    exact (h o).elim (hp false o).ne' (hp true o).ne'
  rw [frobeniusSq_eq_zero, log_zero_iff hJ, or_iff_left hn]
  constructor
  · intro h
    have hr (i : Bool) : 0 < rowMargin J i :=
      Finset.sum_pos (fun j _ => hp i j) Finset.univ_nonempty
    have hc (j : O) : 0 < colMargin J j :=
      Finset.sum_pos (fun i _ => hp i j) Finset.univ_nonempty
    rw [h]
    exact log_product_zero _ _ hr hc
  · intro hz
    obtain ⟨u, v, _, _, huv⟩ := (logInteraction_zero_iff_rank_one J hp).mp (by
      intro i j
      refine (interaction_apply_eq_doubleCenter (Matrix.of (entryLog J)) i j).symm.trans ?_
      exact congrFun (congrFun hz i) j)
    apply (independent_iff_minors_zero hJ).mp
    intro i k j l
    rw [huv]
    simp only [Matrix.vecMulVec_apply]
    apply sub_eq_zero.mpr
    ac_rfl

end InfoGeometry.LLM.MonitorScaling
