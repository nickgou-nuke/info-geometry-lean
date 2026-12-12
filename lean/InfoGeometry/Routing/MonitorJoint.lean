/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.MonitorRisk
import InfoGeometry.Routing.MonitorTraffic

set_option autoImplicit false

/-!
# Joint Multi-Monitor Observation and Disagreement Certification

Analyzes combining two monitors `v₁ : X → O₁` and `v₂ : X → O₂`, and binary
verdict disagreement between `v₁, v₂ : X → Bool`:

1. `jointObs` & `bayesRisk_joint_le_left` / `bayesRisk_joint_le_right`:
   jointly observing `(v₁ x, v₂ x)` achieves Bayes error no larger than either
   individual monitor alone.
2. `disagreeWeight`, `disagreeWeight_symm`, `disagreeWeight_triangle`:
   pseudometric triangle inequality for weighted disagreement between binary
   verdicts.
3. `abs_monitorError_sub_le_disagree` & `disagree_eq_offDiag_verdictTraffic`:
   the disagreement mass equals the off-diagonal probability `J true false + J false true`
   of the binary `verdictTraffic` table and bounds `|err(v₁) - err(v₂)|` from above.
4. `error_le_disagree_of_agree_sound`:
   external checker certification — if `v₂` certifies `v₁ = y` whenever `v₁ = v₂`,
   then `monitorError w v₁ y id ≤ disagreeWeight w v₁ v₂`.
-/

namespace InfoGeometry.Routing.MonitorJoint

open scoped BigOperators
open InfoGeometry.Routing.MonitorRisk
open InfoGeometry.Routing.MonitorTraffic

section JointObservation

variable {X O₁ O₂ : Type*} [Fintype X] [Fintype O₁] [Fintype O₂] [DecidableEq O₁] [DecidableEq O₂]

/-- Combined multi-monitor observation `(v₁ x, v₂ x)`. -/
def jointObs (v₁ : X → O₁) (v₂ : X → O₂) (x : X) : O₁ × O₂ :=
  (v₁ x, v₂ x)

theorem bayesRisk_joint_le_left (w : X → ℝ) (v₁ : X → O₁) (v₂ : X → O₂) (y : X → Bool) :
    bayesRisk w (jointObs v₁ v₂) y ≤ bayesRisk w v₁ y :=
  bayesRisk_coarsen_le w (jointObs v₁ v₂) Prod.fst y

theorem bayesRisk_joint_le_right (w : X → ℝ) (v₁ : X → O₁) (v₂ : X → O₂) (y : X → Bool) :
    bayesRisk w (jointObs v₁ v₂) y ≤ bayesRisk w v₂ y :=
  bayesRisk_coarsen_le w (jointObs v₁ v₂) Prod.snd y

theorem bayesRisk_joint_le_min (w : X → ℝ) (v₁ : X → O₁) (v₂ : X → O₂) (y : X → Bool) :
    bayesRisk w (jointObs v₁ v₂) y ≤ min (bayesRisk w v₁ y) (bayesRisk w v₂ y) :=
  le_min (bayesRisk_joint_le_left w v₁ v₂ y) (bayesRisk_joint_le_right w v₁ v₂ y)

end JointObservation

section BinaryDisagreement

variable {X : Type*} [Fintype X]

/-- Total weight of instances where two binary verdicts `v₁, v₂ : X → Bool` disagree. -/
def disagreeWeight (w : X → ℝ) (v₁ v₂ : X → Bool) : ℝ :=
  ∑ x : X, if v₁ x ≠ v₂ x then w x else 0

theorem disagreeWeight_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v₁ v₂ : X → Bool) :
    0 ≤ disagreeWeight w v₁ v₂ :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

theorem disagreeWeight_symm (w : X → ℝ) (v₁ v₂ : X → Bool) :
    disagreeWeight w v₁ v₂ = disagreeWeight w v₂ v₁ := by
  unfold disagreeWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ne_comm]

theorem disagreeWeight_triangle {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (v₁ v₂ v₃ : X → Bool) :
    disagreeWeight w v₁ v₃ ≤ disagreeWeight w v₁ v₂ + disagreeWeight w v₂ v₃ := by
  unfold disagreeWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases v₁ x <;> cases v₂ x <;> cases v₃ x <;> simp [hw x]

theorem monitorError_id_eq_disagreeWeight (w : X → ℝ) (v y : X → Bool) :
    monitorError w v y id = disagreeWeight w v y :=
  rfl

/-- Difference in classification errors of two binary monitors is bounded by their
disagreement weight: `|err(v₁) - err(v₂)| ≤ disagreeWeight w v₁ v₂`. -/
theorem abs_monitorError_sub_le_disagree {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (v₁ v₂ y : X → Bool) :
    |monitorError w v₁ y id - monitorError w v₂ y id| ≤ disagreeWeight w v₁ v₂ := by
  rw [monitorError_id_eq_disagreeWeight, monitorError_id_eq_disagreeWeight]
  have h1 := disagreeWeight_triangle hw v₁ v₂ y
  have h2 := disagreeWeight_triangle hw v₂ v₁ y
  rw [disagreeWeight_symm w v₂ v₁] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Disagreement mass between binary monitors equals the sum of off-diagonal entries
`J true false + J false true` of the joint traffic matrix `verdictTraffic w v₁ v₂`. -/
theorem disagreeWeight_eq_offDiag_verdictTraffic (w : X → ℝ) (v₁ v₂ : X → Bool) :
    disagreeWeight w v₁ v₂ =
      verdictTraffic w v₁ v₂ true false + verdictTraffic w v₁ v₂ false true := by
  unfold disagreeWeight verdictTraffic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases v₁ x <;> cases v₂ x <;> simp

/-- **Certified Agreement Bound:** If a secondary verifier `v₂` ensures correctness whenever
`v₁` and `v₂` agree (`v₁ x = v₂ x → v₁ x = y x`), then any remaining error of `v₁` is
bounded by `disagreeWeight w v₁ v₂`. -/
theorem monitorError_le_disagree_of_agree_sound {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (v₁ v₂ y : X → Bool) (hsound : ∀ x : X, v₁ x = v₂ x → v₁ x = y x) :
    monitorError w v₁ y id ≤ disagreeWeight w v₁ v₂ := by
  unfold monitorError disagreeWeight
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h12 : v₁ x = v₂ x
  · have hy : v₁ x = y x := hsound x h12
    simp [← h12, hy]
  · simp only [id_eq, h12, ne_eq, not_false_eq_true, ↓reduceIte]
    split_ifs <;> simp [hw x]

end BinaryDisagreement

end InfoGeometry.Routing.MonitorJoint
