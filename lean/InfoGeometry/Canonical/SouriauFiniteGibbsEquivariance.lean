/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance
open scoped BigOperators
variable {X : Type*} [Fintype X] [Nonempty X]

def partition (C : X → ℝ) : ℝ := ∑ x, Real.exp (-C x)
def probability (C : X → ℝ) (x : X) : ℝ := Real.exp (-C x) / partition C
def expectation (C A : X → ℝ) : ℝ := ∑ x, probability C x * A x
def covariance (C A B : X → ℝ) : ℝ :=
  expectation C (fun x => A x * B x) - expectation C A * expectation C B
def entropy (C : X → ℝ) : ℝ := Real.log (partition C) + expectation C C

theorem partition_pos (C : X → ℝ) : 0 < partition C :=
  Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty

theorem probability_sum (C : X → ℝ) : ∑ x, probability C x = 1 := by
  unfold probability
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (partition_pos C).ne'

/-- The affine cost shift is the finite Gibbs analogue of the Souriau cocycle. -/
theorem partition_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c) :
    partition D = Real.exp (-c) * partition C := by
  unfold partition
  rw [← Equiv.sum_comp e (fun x => Real.exp (-D x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [h, ← Real.exp_add]
  congr 1
  ring

theorem massieu_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c) :
    Real.log (partition D) = Real.log (partition C) - c := by
  rw [partition_transport C D e c h,
    Real.log_mul (Real.exp_pos _).ne' (partition_pos C).ne', Real.log_exp]
  ring

theorem probability_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c) (x : X) :
    probability D (e x) = probability C x := by
  unfold probability
  rw [partition_transport C D e c h, h, neg_add, Real.exp_add]
  field_simp [(partition_pos C).ne', (Real.exp_pos (-c)).ne']

theorem expectation_transport (C D A B : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c) (hA : ∀ x, B (e x) = A x) :
    expectation D B = expectation C A := by
  unfold expectation
  rw [← Equiv.sum_comp e (fun x => probability D x * B x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [probability_transport C D e c h, hA]

theorem covariance_transport (C D A B A' B' : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c)
    (hA : ∀ x, A' (e x) = A x) (hB : ∀ x, B' (e x) = B x) :
    covariance D A' B' = covariance C A B := by
  unfold covariance
  rw [expectation_transport C D A A' e c h hA,
    expectation_transport C D B B' e c h hB]
  rw [expectation_transport C D (fun x => A x * B x) (fun x => A' x * B' x) e c h]
  intro x
  rw [hA, hB]

theorem expectation_add_const (C A : X → ℝ) (a : ℝ) :
    expectation C (fun x => A x + a) = expectation C A + a := by
  unfold expectation
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, probability_sum, one_mul]

theorem entropy_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x + c) : entropy D = entropy C := by
  unfold entropy
  rw [massieu_transport C D e c h,
    expectation_transport C D (fun x => C x+c) D e c h h,
    expectation_add_const]
  ring

end InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance
