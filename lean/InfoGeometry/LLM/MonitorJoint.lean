/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorEvidence
import InfoGeometry.LLM.MonitorTraffic

/-!
# Binary decisions as normalized label-by-observation traffic

The denominating weight is fixed before the observation map is selected.
An observation may have zero mass. An empty experiment has well-defined
error counts but supplies no probability distribution.
-/

namespace InfoGeometry.LLM.MonitorJoint

open InfoGeometry.LLM.MonitorRisk
open InfoGeometry.LLM.MonitorTraffic
open InfoGeometry.LLM.MonitorEvidence
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.ProofTrafficRigidity

variable {S O : Type*} [Fintype S] [Fintype O] [DecidableEq O]
variable (w : S → ℕ) (label : S → Bool) (view : S → O)

/-- Unused observations stay at zero, without adding a pseudocount. -/
noncomputable def joint : Matrix Bool O ℝ :=
  fun b o => (mass w label view o b : ℝ) / (↑(∑ s, w s) : ℝ)

theorem sum_mass :
    (∑ b : Bool, ∑ o, mass w label view o b) = ∑ s, w s := by
  unfold mass
  simp_rw [Finset.sum_fiberwise]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases label s <;> simp

theorem joint_probability (hw : (∑ s, w s) ≠ 0) :
    IsProbTraffic (joint w label view) := by
  constructor
  · intro b o
    unfold joint
    positivity
  · simp only [joint, ← Finset.sum_div, ← Nat.cast_sum, sum_mass]
    exact div_self (by exact_mod_cast hw)

theorem separated_iff_risk_zero (hw : (∑ s, w s) ≠ 0) :
    Separated (joint w label view) ↔ risk w label view = 0 := by
  have ht : (↑(∑ s, w s) : ℝ) ≠ 0 := by exact_mod_cast hw
  simp only [Separated, joint, div_eq_zero_iff, ht, or_false, Nat.cast_eq_zero,
    risk, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), Finset.mem_univ,
    forall_const]
  exact forall_congr' fun o => by omega

/-- A binary experiment has vanishing modular logarithm at either extreme.
The rank test detects the uninformative case, and decision risk detects the
perfect case. Both apply to a constant label. -/
theorem log_zero_iff_rank_one_or_zero_risk (hw : (∑ s, w s) ≠ 0) :
    let J := joint w label view
    logModularMap (normMatrix J) = 0 ↔ (normMatrix J).rank = 1 ∨ risk w label view = 0 := by
  have hJ := joint_probability w label view hw
  exact (log_zero_iff hJ).trans
    (or_congr (independent_iff_rank_normMatrix_eq_one hJ)
      (separated_iff_risk_zero w label view hw))

/-- A positive-risk informative experiment is exactly the nonzero-log case. -/
theorem log_ne_zero_iff (hw : (∑ s, w s) ≠ 0) :
    let J := joint w label view
    logModularMap (normMatrix J) ≠ 0 ↔ 0 < pearsonDependence J ∧ 0 < risk w label view := by
  intro J
  have hJ : IsProbTraffic J := joint_probability w label view hw
  rw [ne_eq, log_zero_iff hJ, ← pearsonDependence_eq_zero_iff_independent hJ,
    separated_iff_risk_zero w label view hw, not_or]
  exact and_congr ⟨fun hn => lt_of_le_of_ne (pearson_bounds hJ).1 (fun he => hn he.symm),
    fun hp => hp.ne'⟩ Nat.pos_iff_ne_zero.symm

/-- Under positive multiplicities the observation fibers themselves suffice to
test the two endpoints. Neither criterion needs a numerical matrix logarithm. -/
theorem log_zero_iff_minors_or_decode (hw : (∑ s, w s) ≠ 0) (hs : ∀ s, w s ≠ 0) :
    let J := joint w label view
    logModularMap (normMatrix J) = 0 ↔
      (∀ i k j l, J i j * J k l - J i l * J k j = 0) ∨
      Function.FactorsThrough label view := by
  have hJ := joint_probability w label view hw
  exact (log_zero_iff hJ).trans
    (or_congr (independent_iff_minors_zero hJ).symm
      ((separated_iff_risk_zero w label view hw).trans (risk_zero_iff_factors view label w hs)))

end InfoGeometry.LLM.MonitorJoint
