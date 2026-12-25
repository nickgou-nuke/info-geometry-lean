/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Finite associator obstruction

An additive, trivial-action model of the 3-cocycle controlling the associator
in Freed–Moore–Teleman, §4.4.1. The cocycle equation is the scalar pentagon.
This module constructs a nontrivial example on the additive group of ZMod 2.
-/

namespace InfoGeometry.Algebra.TopologicalSymmetryAssociator

/-- Inhomogeneous differential on 2-cochains for the trivial action. -/
def d2 {G A : Type*} [Add G] [AddCommGroup A]
    (f : G → G → A) (x y z : G) : A :=
  f y z - f (x + y) z + f x (y + z) - f x y

/-- Inhomogeneous differential on 3-cochains for the trivial action. -/
def d3 {G A : Type*} [Add G] [AddCommGroup A]
    (k : G → G → G → A) (w x y z : G) : A :=
  k x y z - k (w + x) y z + k w (x + y) z - k w x (y + z) + k w x y

/-- The cocycle identity is the additive pentagon equation. -/
theorem pentagon_iff {G A : Type*} [Add G] [AddCommGroup A]
    (k : G → G → G → A) (w x y z : G) :
    d3 k w x y z = 0 ↔
      k x y z + k w (x + y) z + k w x y =
        k (w + x) y z + k w x (y + z) := by
  have he : d3 k w x y z =
      (k x y z + k w (x + y) z + k w x y) -
        (k (w + x) y z + k w x (y + z)) := by
    unfold d3
    abel
  rw [he, sub_eq_zero]

/-- A trilinear representative on the additive group of a commutative ring. -/
def cubic {R : Type*} [Mul R] (x y z : R) : R := x * y * z

theorem cubic_cocycle {R : Type*} [CommRing R] (w x y z : R) :
    d3 cubic w x y z = 0 := by
  unfold d3 cubic
  ring

theorem d3_d2 {G A : Type*} [AddSemigroup G] [AddCommGroup A]
    (f : G → G → A) (w x y z : G) :
    d3 (d2 f) w x y z = 0 := by
  unfold d3 d2
  simp only [add_assoc]
  abel

/-- Changing the associator by a coboundary preserves the pentagon. -/
theorem cocycle_change {G A : Type*} [AddSemigroup G] [AddCommGroup A]
    (k : G → G → G → A) (f : G → G → A)
    (hk : ∀ w x y z, d3 k w x y z = 0) (w x y z : G) :
    d3 (fun a b c => k a b c + d2 f a b c) w x y z = 0 := by
  calc
    d3 (fun a b c => k a b c + d2 f a b c) w x y z =
        d3 k w x y z + d3 (d2 f) w x y z := by
      unfold d3
      dsimp
      abel
    _ = 0 := by rw [hk, d3_d2, add_zero]

/-- The mod-two cubic is nontrivial even among unnormalized 2-cochains.
It therefore cannot be removed by a change of skeletal associator. -/
theorem cubic_mod_two_not_coboundary :
    ¬ ∃ f : ZMod 2 → ZMod 2 → ZMod 2,
      ∀ x y z, d2 f x y z = cubic x y z := by
  rintro ⟨f, hf⟩
  have h01 := hf 0 0 1
  have h10 := hf 1 0 0
  have h11 := hf 1 1 1
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [d2, cubic, zero_add, add_zero, zero_mul, mul_zero,
    one_mul, htwo] at h01 h10 h11
  have he01 : f 0 1 = f 0 0 := by linear_combination h01
  have he10 : f 1 0 = f 0 0 := by linear_combination -h10
  rw [he01, he10] at h11
  have : (0 : ZMod 2) = 1 := by linear_combination h11
  exact zero_ne_one this

end InfoGeometry.Algebra.TopologicalSymmetryAssociator
