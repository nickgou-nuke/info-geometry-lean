/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FinitePointedGamma
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Option

/-!
# Finite pointed aggregation, discarded mass, and cemetery completion

The non-basepoint coordinates of a finite pointed distribution carry at most
unit mass. A pointed map may delete coordinates. The missing mass becomes an
ordinary probability at the basepoint after `complete`; its naturality is
proved for the actual fiber-sum operation.

This file concerns deterministic partial maps of finite sets. It does not
identify such maps with general stochastic kernels or construct a Day tensor.
-/

noncomputable section

open scoped BigOperators NNReal

namespace InfoGeometry.Categorical.FinitePointedGammaProbability

open InfoGeometry.Categorical.FinitePointedGamma

section Additive

variable {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq β]
variable [AddCommMonoid A]

/-- Only fibers landing at non-basepoint coordinates contribute active mass. -/
theorem sum_push (f : α → Option β) (w : α → A) :
    (∑ j, push f w j) = ∑ i, if f i = none then 0 else w i := by
  classical
  simp only [push]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases h : f i with
  | none => simp
  | some j => simp

/-- The discarded fiber is kept explicitly in the conservation identity. -/
theorem mass_split (f : α → Option β) (w : α → A) :
    (∑ i, w i) = (∑ j, push f w j) + ∑ i, if f i = none then w i else 0 := by
  classical
  rw [sum_push, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = none <;> simp [h]

/-- An ordinary total map is the nondeleting sector of pointed aggregation. -/
theorem sum_push_total (f : α → β) (w : α → A) :
    (∑ j, push (fun i => some (f i)) w j) = ∑ i, w i := by
  rw [sum_push]
  simp

end Additive

section Nonnegative

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Nonnegative active mass can decrease, but cannot increase. -/
theorem sum_push_le (f : α → Option β) (w : α → ℝ≥0) :
    (∑ j, push f w j) ≤ ∑ i, w i := by
  rw [sum_push]
  exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)

/-- The finite subprobability budget is preserved by every pointed map. -/
theorem push_budget (f : α → Option β) (w : α → ℝ≥0)
    (hw : (∑ i, w i) ≤ 1) : (∑ j, push f w j) ≤ 1 :=
  (sum_push_le f w).trans hw

/-- Mass preservation is equivalent to zero weight on every deleted point. -/
theorem sum_push_eq_iff (f : α → Option β) (w : α → ℝ≥0) :
    (∑ j, push f w j) = (∑ i, w i) ↔ ∀ i, f i = none → w i = 0 := by
  classical
  constructor
  · intro hmass
    have hsplit := mass_split f w
    rw [hmass] at hsplit
    have hzero : (∑ i, if f i = none then w i else 0) = 0 := by
      apply add_left_cancel (a := ∑ i, w i)
      simpa only [add_zero] using hsplit.symm
    intro i hi
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset α)) =>
        show (0 : ℝ≥0) ≤ if f j = none then w j else 0 from zero_le)).mp hzero
    simpa [hi] using hterm i (Finset.mem_univ i)
  · intro h
    have hzero : (∑ i, if f i = none then w i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : f i = none
      · simp [hi, h i hi]
      · simp [hi]
    simpa only [hzero, add_zero] using (mass_split f w).symm

/-- The normalized active face is not preserved by all pointed maps. -/
theorem normalized_face_not_preserved :
    ∃ (f : Fin 1 → Option (Fin 1)) (w : Fin 1 → ℝ≥0),
      (∑ i, w i) = 1 ∧ (∑ j, push f w j) = 0 := by
  refine ⟨fun _ => none, fun _ => 1, ?_, ?_⟩ <;> simp [push]

/-- Complete active weights by putting the missing mass at the basepoint.
The unit-mass theorem below requires the explicit budget hypothesis. -/
def complete (w : α → ℝ≥0) : Option α → ℝ≥0
  | none => 1 - ∑ i, w i
  | some i => w i

@[simp] theorem complete_none (w : α → ℝ≥0) :
    complete w none = 1 - ∑ i, w i := rfl

@[simp] theorem complete_some (w : α → ℝ≥0) (i : α) :
    complete w (some i) = w i := rfl

/-- Completion is a finite probability including its cemetery point. -/
theorem sum_complete (w : α → ℝ≥0) (hw : (∑ i, w i) ≤ 1) :
    (∑ i, complete w i) = 1 := by
  rw [Fintype.sum_option]
  simpa only [complete] using tsub_add_cancel_of_le hw

/-- The map on completed coordinates sends the old cemetery point to itself. -/
def cemeteryMap (f : α → Option β) : Option α → Option β :=
  fun i => i.bind f

omit [Fintype β] in
/-- Completion and actual probability pushforward agree on every active fiber. -/
theorem push_complete_some (f : α → Option β) (w : α → ℝ≥0) (j : β) :
    push (fun i => some (cemeteryMap f i)) (complete w) (some j) = push f w j := by
  classical
  simp [push, Fintype.sum_option, cemeteryMap, complete]

/-- Adding the cemetery mass commutes with the finite pointed pushforward.
The left side is a total probability pushforward on the completed sets. -/
theorem complete_natural (f : α → Option β) (w : α → ℝ≥0)
    (hw : (∑ i, w i) ≤ 1) :
    push (fun i => some (cemeteryMap f i)) (complete w) = complete (push f w) := by
  classical
  have hleft : (∑ j, push (fun i => some (cemeteryMap f i)) (complete w) j) = 1 := by
    rw [sum_push_total, sum_complete w hw]
  have hright := sum_complete (push f w) (push_budget f w hw)
  have hactive :
      (∑ j, push (fun i => some (cemeteryMap f i)) (complete w) (some j)) =
      ∑ j, complete (push f w) (some j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact push_complete_some f w j
  funext j
  cases j with
  | some j => exact push_complete_some f w j
  | none =>
    rw [Fintype.sum_option, hactive] at hleft
    rw [Fintype.sum_option] at hright
    exact add_right_cancel (hleft.trans hright.symm)

end Nonnegative

end InfoGeometry.Categorical.FinitePointedGammaProbability
