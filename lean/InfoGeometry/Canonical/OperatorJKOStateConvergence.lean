/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.OperatorJKOStep

set_option autoImplicit false

/-!
# State convergence from a linear metric dissipation bound

The operator JKO owner proves summability of the penalties from a lower energy
bound, and state convergence from summability of metric steps. This file proves
the intervening implication when the penalty controls the actual metric step
linearly. It does not infer this bound from the usual squared-distance JKO
penalty; that stronger route needs additional hypotheses on the step sizes.
-/

namespace InfoGeometry.Canonical.OperatorJKOStateConvergence

open InfoGeometry.Canonical.OperatorJKOStep
open Filter

variable {Weight : Type*}
variable {P : OperatorJKOPotential Weight}
variable (Γ : OperatorJKOPath P)

/-- If each penalty dominates a fixed positive multiple of the metric step,
then a connected JKO path with lower-bounded energy converges in a complete
pseudometric state space. The proof factors through summable penalties and
the existing complete-space convergence theorem. -/
theorem previousState_tendsto_of_penalty_dominates_distance
    [PseudoMetricSpace Weight] [CompleteSpace Weight]
    (hChain : ∀ n, (Γ.step n).next = (Γ.step (n + 1)).previous)
    (lowerBound c : ℝ)
    (hLower : ∀ n, lowerBound ≤ P.energy (Γ.step n).previous)
    (hc : 0 < c)
    (hPenalty : ∀ n,
      c * dist (Γ.step n).next (Γ.step n).previous ≤
        P.penalty (Γ.step n).stepSize (Γ.step n).next (Γ.step n).previous) :
    ∃ limit : Weight,
      Tendsto (fun n => (Γ.step n).previous) atTop (nhds limit) := by
  have hPenaltyNonneg :
      ∀ n, 0 ≤ P.penalty (Γ.step n).stepSize (Γ.step n).next (Γ.step n).previous :=
    fun n => P.penalty_nonneg _ _ _
  have hPenaltySummable :
      Summable (fun n => P.penalty (Γ.step n).stepSize (Γ.step n).next (Γ.step n).previous) := by
    refine summable_of_sum_range_le (c := P.energy (Γ.step 0).previous - lowerBound)
      hPenaltyNonneg (fun N => ?_)
    have hdrop :
        ∑ n ∈ Finset.range N,
            P.penalty (Γ.step n).stepSize (Γ.step n).next (Γ.step n).previous ≤
          ∑ n ∈ Finset.range N,
            (P.energy (Γ.step n).previous - P.energy (Γ.step (n + 1)).previous) :=
      Finset.sum_le_sum fun n _ => by
        rw [← hChain n]
        exact Γ.penalty_le_energy_drop_step n
    have htel :
        ∑ n ∈ Finset.range N,
            (P.energy (Γ.step n).previous - P.energy (Γ.step (n + 1)).previous) =
          P.energy (Γ.step 0).previous - P.energy (Γ.step N).previous :=
      Finset.sum_range_sub' (fun n => P.energy (Γ.step n).previous) N
    linarith [hdrop, htel, hLower N]
  have hScaledSummable : Summable (fun n =>
      c * dist (Γ.step n).next (Γ.step n).previous) :=
    hPenaltySummable.of_nonneg_of_le
      (fun n => mul_nonneg hc.le (dist_nonneg)) hPenalty
  have hDistanceSummable : Summable (fun n =>
      dist (Γ.step n).next (Γ.step n).previous) := by
    convert hScaledSummable.div_const c using 1
    ext n
    field_simp [hc.ne']
  have hStepDist :
      Summable (fun n => dist ((Γ.step n).previous) ((Γ.step (n + 1)).previous)) := by
    refine hDistanceSummable.congr fun n => ?_
    rw [← hChain n, dist_comm]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hStepDist)

end InfoGeometry.Canonical.OperatorJKOStateConvergence
