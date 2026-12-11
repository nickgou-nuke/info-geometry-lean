/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Tactic
set_option autoImplicit false

namespace InfoGeometry.Quantum.BostConnesCrossedProduct

open Complex Real

noncomputable section


variable {R : Type*} [Ring R]

def crossedProductRelation (Sp : R) (A alphaA : R) : Prop :=
  Sp * A = alphaA * Sp

def cyclotomicPhase (r : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((r : ℝ) : ℂ))

theorem cyclotomic_phase_add (r1 r2 : ℚ) :
    cyclotomicPhase (r1 + r2) = cyclotomicPhase r1 * cyclotomicPhase r2 := by
  unfold cyclotomicPhase
  rw [← Complex.exp_add]
  have : 2 * Real.pi * Complex.I * (((r1 + r2 : ℚ) : ℝ) : ℂ) =
         2 * Real.pi * Complex.I * ((r1 : ℝ) : ℂ) +
         2 * Real.pi * Complex.I * ((r2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this]

/-! ### The concrete multiplicative shift on arithmetic sequences -/

/-- The sequence-space shift indexed by a positive integer. -/
def arithmeticShift (n : ℕ+) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun k => if n.val ∣ k then f (k / n.val) else 0

/-- The reverse-index map paired with `arithmeticShift`. -/
def arithmeticShiftReverseIndex (n : ℕ+) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun k => f (n.val * k)

/-- Applying the reverse-index map after the arithmetic shift recovers every sequence. -/
theorem arithmeticShiftReverseIndex_arithmeticShift (n : ℕ+) (f : ℕ → ℂ) :
    arithmeticShiftReverseIndex n (arithmeticShift n f) = f := by
  funext k
  simp [arithmeticShiftReverseIndex, arithmeticShift, Nat.mul_div_left, n.pos.ne']

/-- The forward round trip keeps precisely the entries indexed by multiples of `n`. -/
theorem arithmeticShift_arithmeticShiftReverseIndex (n : ℕ+) (f : ℕ → ℂ) :
    arithmeticShift n (arithmeticShiftReverseIndex n f) =
      fun k => if n.val ∣ k then f k else 0 := by
  funext k
  by_cases hk : n.val ∣ k
  · have hdiv : n.val * (k / n.val) = k := Nat.mul_div_cancel' hk
    simp [arithmeticShift, arithmeticShiftReverseIndex, hk, hdiv]
  · simp [arithmeticShift, arithmeticShiftReverseIndex, hk]

/-- The range projection of the arithmetic shift is not the identity for index two. -/
theorem arithmeticShift_rangeProjection_ne_id :
    arithmeticShift 2 (arithmeticShiftReverseIndex 2 (fun _ => (1 : ℂ))) ≠
      (fun _ => (1 : ℂ)) := by
  intro h
  have h₁ := congrFun h 1
  norm_num [arithmeticShift, arithmeticShiftReverseIndex] at h₁

theorem galois_crossed_product_equivariance
    (g : R →+* R) (alpha : R →+* R) (Sp A : R)
    (h_comm : ∀ x, g (alpha x) = alpha (g x))
    (h_rel : crossedProductRelation Sp A (alpha A)) :
    crossedProductRelation (g Sp) (g A) (alpha (g A)) := by
  unfold crossedProductRelation at *
  calc
    g Sp * g A = g (Sp * A) := (map_mul g Sp A).symm
    _ = g (alpha A * Sp) := by rw [h_rel]
    _ = g (alpha A) * g Sp := map_mul g (alpha A) Sp
    _ = alpha (g A) * g Sp := by rw [h_comm]
