/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficConnected

/-!
# Binary observation tables and the supported modular logarithm

If a single observation has both labels, it connects the two rows. If each
observation has at most one label, normalized rows have disjoint supports.
Both uninformative and perfectly separating views can have zero logarithm.
-/

namespace InfoGeometry.LLM.MonitorTraffic

open scoped BigOperators Matrix
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.LLM.TrafficConnected

variable {O : Type*} {J : Matrix Bool O ℝ}

/-- Each observation determines the label on positive mass. Empty columns are allowed. -/
def Separated (J : Matrix Bool O ℝ) : Prop :=
  ∀ o, J false o = 0 ∨ J true o = 0

variable [Fintype O]

theorem connected_of_not_separated (hJ : IsProbTraffic J) (h : ¬ Separated J) :
    RowGraphConnected J := by
  unfold Separated at h
  obtain ⟨o, ho⟩ := not_forall.mp h
  have pos (i : Bool) : 0 < J i o := by
    apply lt_of_le_of_ne (hJ.1 i o)
    cases i
    · exact fun he => ho (Or.inl he.symm)
    · exact fun he => ho (Or.inr he.symm)
  intro i k _ _
  exact Relation.ReflTransGen.single ⟨o, pos i, pos k⟩

theorem separated_offdiag (h : Separated J) {i k : Bool} (hne : i ≠ k) :
    leftGram (normMatrix J) i k = 0 := by
  simp only [leftGram, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  have hz : J i o = 0 ∨ J k o = 0 := by
    cases i <;> cases k
    · exact False.elim (hne rfl)
    · exact h o
    · exact (h o).symm
    · exact False.elim (hne rfl)
  rcases hz with hi | hk
  · simp [normMatrix, hi]
  · simp [normMatrix, hk]

private theorem separated_dot (h : Separated J) (v : Bool → ℝ) (i : Bool) :
    (∑ k, leftGram (normMatrix J) i k * v k) =
      leftGram (normMatrix J) i i * v i := by
  refine Finset.sum_eq_single i ?_ ?_
  · intro k _ hk
    rw [separated_offdiag h hk.symm, zero_mul]
  · exact fun hi => False.elim (hi (Finset.mem_univ _))

/-- On each active label the fixed marginal vector forces a unit diagonal. -/
theorem separated_diag (hJ : IsProbTraffic J) (h : Separated J) {i : Bool}
    (hi : ActiveRow J i) : leftGram (normMatrix J) i i = 1 := by
  have hfix := congrFun (leftGram_normMatrix_mulVec_sqrtRow hJ) i
  simp only [Matrix.mulVec, dotProduct] at hfix
  rw [separated_dot h (sqrtRowMargin J) i] at hfix
  have hp : 0 < sqrtRowMargin J i := Real.sqrt_pos.mpr hi
  apply mul_right_cancel₀ hp.ne'
  rw [one_mul]
  exact hfix

theorem separated_partialIsometry (hJ : IsProbTraffic J) (h : Separated J) :
    IsPartialIsometry (normMatrix J) := by
  change leftGram (normMatrix J) * normMatrix J = normMatrix J
  ext i o
  rw [Matrix.mul_apply, separated_dot h (fun k => normMatrix J k o) i]
  by_cases hi : rowMargin J i = 0
  · rw [normMatrix_eq_zero_of_rowMargin hi o, mul_zero]
  · rw [separated_diag hJ h ((activeRow_iff_rowMargin_ne_zero hJ i).mpr hi), one_mul]

/-- Exact dichotomy without positivity assumptions on the individual marginals. -/
theorem log_zero_iff [DecidableEq O] (hJ : IsProbTraffic J) :
    logModularMap (normMatrix J) = 0 ↔
      J = Matrix.vecMulVec (rowMargin J) (colMargin J) ∨ Separated J := by
  by_cases h : Separated J
  · have ht := traffic_log_zero_iff hJ
    have hz := (ht.1.trans ht.2.1).mpr (separated_partialIsometry hJ h)
    exact iff_of_true hz (Or.inr h)
  · rw [or_iff_left h]
    exact connected_log_zero_iff_independent hJ (connected_of_not_separated hJ h)

end InfoGeometry.LLM.MonitorTraffic
