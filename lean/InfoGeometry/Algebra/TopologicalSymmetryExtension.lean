/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A finite nonsplit extension

An additive example of the obstruction to splitting discussed in
Freed–Moore–Teleman, §1.4. The reduction from Z/4 to Z/2 has no additive
section. The coefficient group here is finite, unlike the complex scalar
extension in the paper.
-/

namespace InfoGeometry.Algebra.TopologicalSymmetryExtension

/-- Reduction modulo two. -/
def reduction : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

theorem reduction_surjective : Function.Surjective reduction := by
  decide

/-- No element of order dividing two lies over the nonzero class. -/
theorem no_order_two_lift (a : ZMod 4) (ha : a + a = 0) : reduction a ≠ 1 := by
  have h : ∀ b : ZMod 4, b + b = 0 → reduction b ≠ 1 := by decide
  exact h a ha

theorem no_additive_section :
    ¬ ∃ s : ZMod 2 →+ ZMod 4, ∀ x, reduction (s x) = x := by
  rintro ⟨s, hs⟩
  have h : s 1 + s 1 = 0 := by
    rw [← map_add]
    have htwo : (1 + 1 : ZMod 2) = 0 := by decide
    rw [htwo, map_zero]
  exact no_order_two_lift (s 1) h (hs 1)

/-- The carry cocycle associated to the chosen representatives 0 and 1. -/
def carry (x y : ZMod 2) : ZMod 2 := x * y

/-- The representative in {0, 1} of a residue modulo two. -/
def bitLift (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

theorem reduction_bitLift (x : ZMod 2) : reduction (bitLift x) = x := by
  have h : ∀ a : ZMod 2, reduction (bitLift a) = a := by decide
  exact h x

/-- Addition of representatives differs by twice the carry. -/
theorem bitLift_add (x y : ZMod 2) :
    bitLift (x + y) + 2 * ((carry x y).val : ZMod 4) = bitLift x + bitLift y := by
  have h : ∀ a b : ZMod 2,
      bitLift (a + b) + 2 * ((carry a b).val : ZMod 4) = bitLift a + bitLift b := by decide
  exact h x y

theorem carry_cocycle (x y z : ZMod 2) :
    carry x y + carry (x + y) z = carry y z + carry x (y + z) := by
  unfold carry
  ring

/-- A nonzero cocycle class obstructs removing this carry by rephasing. -/
theorem carry_not_coboundary :
    ¬ ∃ f : ZMod 2 → ZMod 2, ∀ x y, f x + f y - f (x + y) = carry x y := by
  rintro ⟨f, hf⟩
  have h0 := hf 0 0
  have h1 := hf 1 1
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [carry, zero_add, zero_mul] at h0
  simp only [carry, htwo, one_mul] at h1
  have hf0 : f 0 = 0 := by linear_combination h0
  rw [hf0] at h1
  have hself : f 1 + f 1 = 0 := by
    have h : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h _
  rw [hself, sub_zero] at h1
  exact zero_ne_one h1

end InfoGeometry.Algebra.TopologicalSymmetryExtension
