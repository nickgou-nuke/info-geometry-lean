/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Noncommutative Jacobson Radical, Circle Operation, and Quasi-Regularity

This module develops Perlis–Jacobson quasi-regularity and the Jacobson radical
over an **arbitrary noncommutative ring `[Ring A]`**:

1. **Perlis–Jacobson Circle Operation**:
   `circleMul a b := a + b - a * b`, associativity `circleMul_assoc`, unit `0`,
   and `1 - circleMul a b = (1 - a) * (1 - b)`.
2. **Quasi-Regularity & Nilpotent Units**:
   `IsQuasiRegular a ↔ IsUnit (1 - a)`, Jacobson commutation
   `IsQuasiRegular (a * b) ↔ IsQuasiRegular (b * a)`, and explicit geometric-sum
   unit witness for nilpotent elements (`a^n = 0 → IsUnit (1 - a)`).
3. **Noncommutative Jacobson Radical (`jacobsonRad A`)**:
   Equivalence between left- and right-sided definitions (`mem_jacobsonRad_iff_right`),
   closure under `0`, negation, addition, left/right multiplication by arbitrary ring
   elements, absence of nonzero idempotents, unit stability `u + x`, and containment
   of every nil left ideal.
-/

namespace InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory

section CircleAndQuasiRegular

variable {A : Type*} [Ring A]

/-- Perlis–Jacobson circle composition `a ∘ b = a + b - a * b`. -/
def circleMul (a b : A) : A :=
  a + b - a * b

theorem circleMul_assoc (a b c : A) :
    circleMul (circleMul a b) c = circleMul a (circleMul b c) := by
  dsimp [circleMul]
  noncomm_ring

@[simp]
theorem circleMul_zero (a : A) : circleMul a 0 = a := by
  dsimp [circleMul]
  simp

@[simp]
theorem zero_circleMul (a : A) : circleMul 0 a = a := by
  dsimp [circleMul]
  simp

theorem one_sub_circleMul (a b : A) :
    1 - circleMul a b = (1 - a) * (1 - b) := by
  dsimp [circleMul]
  noncomm_ring

/-- Right quasi-regularity: existence of a right circle-inverse. -/
def IsRightQuasiRegular (a : A) : Prop :=
  ∃ b : A, circleMul a b = 0

/-- Left quasi-regularity: existence of a left circle-inverse. -/
def IsLeftQuasiRegular (a : A) : Prop :=
  ∃ b : A, circleMul b a = 0

/-- Two-sided Perlis–Jacobson quasi-regularity. -/
def IsQuasiRegular (a : A) : Prop :=
  IsLeftQuasiRegular a ∧ IsRightQuasiRegular a

theorem isRightQuasiRegular_iff_right_inv {a : A} :
    IsRightQuasiRegular a ↔ ∃ b : A, (1 - a) * b = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1 - b, ?_⟩
    rw [← one_sub_circleMul, hb, sub_zero]
  · rintro ⟨b, hb⟩
    refine ⟨1 - b, ?_⟩
    have hone : 1 - circleMul a (1 - b) = 1 := by
      rw [one_sub_circleMul, sub_sub_cancel, hb]
    calc
      circleMul a (1 - b) = 1 - (1 - circleMul a (1 - b)) := by noncomm_ring
      _ = 1 - 1 := by rw [hone]
      _ = 0 := sub_self 1

theorem isLeftQuasiRegular_iff_left_inv {a : A} :
    IsLeftQuasiRegular a ↔ ∃ b : A, b * (1 - a) = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1 - b, ?_⟩
    rw [← one_sub_circleMul, hb, sub_zero]
  · rintro ⟨b, hb⟩
    refine ⟨1 - b, ?_⟩
    have hone : 1 - circleMul (1 - b) a = 1 := by
      rw [one_sub_circleMul, sub_sub_cancel, hb]
    calc
      circleMul (1 - b) a = 1 - (1 - circleMul (1 - b) a) := by noncomm_ring
      _ = 1 - 1 := by rw [hone]
      _ = 0 := sub_self 1

/-- In any noncommutative ring, `a` is quasi-regular if and only if `1 - a` is a unit. -/
theorem isQuasiRegular_iff_isUnit_one_sub {a : A} :
    IsQuasiRegular a ↔ IsUnit (1 - a) := by
  rw [IsQuasiRegular, isLeftQuasiRegular_iff_left_inv, isRightQuasiRegular_iff_right_inv]
  constructor
  · rintro ⟨⟨bL, hbL⟩, ⟨bR, hbR⟩⟩
    have hEq : bL = bR := by
      calc
        bL = bL * ((1 - a) * bR) := by rw [hbR, mul_one]
        _ = (bL * (1 - a)) * bR := (mul_assoc _ _ _).symm
        _ = bR := by rw [hbL, one_mul]
    subst hEq
    exact ⟨⟨1 - a, bL, hbR, hbL⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨↑u⁻¹, ?_⟩, ⟨↑u⁻¹, ?_⟩⟩
    · rw [← hu]; exact u.inv_mul
    · rw [← hu]; exact u.mul_inv

/-- Quasi-regularity of products commutes in any noncommutative ring:
`IsQuasiRegular (a * b) ↔ IsQuasiRegular (b * a)`. -/
theorem isQuasiRegular_mul_comm (a b : A) :
    IsQuasiRegular (a * b) ↔ IsQuasiRegular (b * a) := by
  rw [isQuasiRegular_iff_isUnit_one_sub, isQuasiRegular_iff_isUnit_one_sub]
  exact isUnit_one_sub_mul_comm a b

private theorem one_sub_mul_geom_sum (a : A) (n : ℕ) :
    (1 - a) * (∑ i ∈ Finset.range n, a ^ i) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      noncomm_ring

private theorem geom_sum_mul_one_sub (a : A) (n : ℕ) :
    (∑ i ∈ Finset.range n, a ^ i) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      noncomm_ring

/-- Any nilpotent element `a` in a noncommutative ring yields an explicit unit `1 - a`
with inverse `∑ i ∈ Finset.range n, a ^ i`. -/
theorem isUnit_one_sub_of_nilpotent {a : A} {n : ℕ} (hn : a ^ n = 0) :
    IsUnit (1 - a) := by
  refine ⟨⟨1 - a, ∑ i ∈ Finset.range n, a ^ i, ?_, ?_⟩, rfl⟩
  · rw [one_sub_mul_geom_sum, hn, sub_zero]
  · rw [geom_sum_mul_one_sub, hn, sub_zero]

theorem isQuasiRegular_of_nilpotent {a : A} {n : ℕ} (hn : a ^ n = 0) :
    IsQuasiRegular a :=
  isQuasiRegular_iff_isUnit_one_sub.mpr (isUnit_one_sub_of_nilpotent hn)

end CircleAndQuasiRegular

section JacobsonRadical

variable {A : Type*} [Ring A]

/-- The Jacobson radical of an arbitrary noncommutative ring `A`:
`{ x : A | ∀ a : A, IsUnit (1 - a * x) }`. -/
def jacobsonRad (A : Type*) [Ring A] : Set A :=
  { x : A | ∀ a : A, IsUnit (1 - a * x) }

theorem mem_jacobsonRad_iff_right {x : A} :
    x ∈ jacobsonRad A ↔ ∀ a : A, IsUnit (1 - x * a) :=
  forall_congr' fun a => isUnit_one_sub_mul_comm a x

theorem mem_jacobsonRad_iff_quasiRegular_left {x : A} :
    x ∈ jacobsonRad A ↔ ∀ a : A, IsQuasiRegular (a * x) :=
  forall_congr' fun _ => isQuasiRegular_iff_isUnit_one_sub.symm

theorem zero_mem_jacobsonRad : (0 : A) ∈ jacobsonRad A := by
  intro a
  rw [mul_zero, sub_zero]
  exact isUnit_one

theorem neg_mem_jacobsonRad {x : A} (hx : x ∈ jacobsonRad A) :
    -x ∈ jacobsonRad A := by
  intro a
  have h : 1 - a * (-x) = 1 - (-a) * x := by noncomm_ring
  rw [h]
  exact hx (-a)

theorem left_mul_mem_jacobsonRad (r : A) {x : A} (hx : x ∈ jacobsonRad A) :
    r * x ∈ jacobsonRad A := by
  intro a
  rw [← mul_assoc]
  exact hx (a * r)

theorem right_mul_mem_jacobsonRad {x : A} (hx : x ∈ jacobsonRad A) (r : A) :
    x * r ∈ jacobsonRad A := by
  rw [mem_jacobsonRad_iff_right] at hx ⊢
  intro a
  rw [mul_assoc]
  exact hx (r * a)

/-- **Two-Sided Ideal Closure under Addition** for `jacobsonRad A` over an arbitrary
noncommutative ring. -/
theorem add_mem_jacobsonRad {x y : A}
    (hx : x ∈ jacobsonRad A) (hy : y ∈ jacobsonRad A) :
    x + y ∈ jacobsonRad A := by
  intro a
  rcases hx a with ⟨u, hu⟩
  rcases hy ((↑u⁻¹ : A) * a) with ⟨v, hv⟩
  have hfact : 1 - a * (x + y) = (u : A) * (v : A) := by
    calc
      1 - a * (x + y) = (1 - a * x) - ((u : A) * (↑u⁻¹ : A)) * (a * y) := by
            rw [u.mul_inv, one_mul]
            noncomm_ring
      _ = (u : A) - (u : A) * (((↑u⁻¹ : A) * a) * y) := by
            rw [hu]
            noncomm_ring
      _ = (u : A) * (1 - ((↑u⁻¹ : A) * a) * y) := by noncomm_ring
      _ = (u : A) * (v : A) := by rw [hv]
  rw [hfact]
  exact (u * v).isUnit

theorem sub_mem_jacobsonRad {x y : A}
    (hx : x ∈ jacobsonRad A) (hy : y ∈ jacobsonRad A) :
    x - y ∈ jacobsonRad A := by
  rw [sub_eq_add_neg]
  exact add_mem_jacobsonRad hx (neg_mem_jacobsonRad hy)

/-- The Jacobson radical of a noncommutative ring contains no nonzero idempotents. -/
theorem eq_zero_of_isIdempotent_mem_jacobsonRad {p : A}
    (hp : IsIdempotent p) (hpJ : p ∈ jacobsonRad A) : p = 0 := by
  rcases hpJ 1 with ⟨u, hu⟩
  rw [one_mul] at hu
  have hpu : p * (u : A) = 0 := by
    calc
      p * (u : A) = p * (1 - p) := by rw [← hu]
      _ = p - p * p := by noncomm_ring
      _ = 0 := by rw [hp, sub_self]
  calc
    p = p * ((u : A) * (↑u⁻¹ : A)) := by rw [u.mul_inv, mul_one]
    _ = (p * (u : A)) * (↑u⁻¹ : A) := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hpu, zero_mul]

/-- Perturbing any unit by an element of `jacobsonRad A` remains a unit. -/
theorem isUnit_unit_add_of_mem_jacobsonRad {x : A} (hx : x ∈ jacobsonRad A) (u : Aˣ) :
    IsUnit ((u : A) + x) := by
  have h1 : IsUnit (1 - (-(↑u⁻¹ : A)) * x) := hx (-(↑u⁻¹ : A))
  have hfact : (u : A) + x = (u : A) * (1 - (-(↑u⁻¹ : A)) * x) := by
    symm
    calc
      (u : A) * (1 - (-(↑u⁻¹ : A)) * x)
          = (u : A) + ((u : A) * (↑u⁻¹ : A)) * x := by noncomm_ring
      _ = (u : A) + x := by rw [u.mul_inv, one_mul]
  rw [hfact]
  exact u.isUnit.mul h1

/-- Every nil left ideal is contained in `jacobsonRad A`. -/
theorem subset_jacobsonRad_of_nil_leftIdeal {I : Set A}
    (hleft : ∀ a : A, ∀ x ∈ I, a * x ∈ I)
    (hnil : ∀ y ∈ I, ∃ n : ℕ, y ^ n = 0) :
    I ⊆ jacobsonRad A := by
  intro x hx a
  rcases hnil (a * x) (hleft a x hx) with ⟨n, hn⟩
  exact isUnit_one_sub_of_nilpotent hn

end JacobsonRadical

end InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
