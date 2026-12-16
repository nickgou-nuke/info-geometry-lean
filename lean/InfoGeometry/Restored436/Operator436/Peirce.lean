/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.Incidence
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Four additive corners of an idempotent

This ports the ring identities of the repository Peirce owners to the
standalone 4.36 package and constructs the additive decomposition explicitly.
-/

namespace InfoGeometry.Arithmetic.Peirce

variable {A : Type*} [Ring A]

def e (P : A) (b : Bool) : A := if b then P else 1 - P

theorem e_mul (P : A) (hp : P * P = P) (i j : Bool) :
    e P i * e P j = if i = j then e P i else 0 := by
  cases i <;> cases j <;> simp [e] <;> noncomm_ring [hp]

def corner (P : A) (i j : Bool) : AddSubgroup A where
  carrier := {x | e P i * x = x ∧ x * e P j = x}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hl, hr⟩ ⟨hl', hr'⟩; simp [mul_add, add_mul, hl, hr, hl', hr']
  neg_mem' := by rintro x ⟨hl, hr⟩; simp [hl, hr]

def cut (P : A) (hp : P * P = P) (i j : Bool) : A →+ corner P i j where
  toFun x := ⟨e P i * x * e P j, by
    constructor
    · rw [← mul_assoc, ← mul_assoc, e_mul P hp i i]
      simp
    · rw [mul_assoc, e_mul P hp j j]
      simp⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [mul_add, add_mul]

theorem fourfold (P x : A) :
    P * x * P + P * x * (1 - P) + (1 - P) * x * P + (1 - P) * x * (1 - P) = x := by
  noncomm_ring

theorem cut_corner (P : A) (hp : P * P = P) (i j k l : Bool)
    (x : corner P k l) :
    ((cut P hp i j x : corner P i j) : A) = if i = k ∧ j = l then (x : A) else 0 := by
  change e P i * (x : A) * e P j = _
  rw [← x.property.1, ← mul_assoc, e_mul P hp i k]
  by_cases hik : i = k
  · subst k
    simp only [ite_true, true_and]
    rw [x.property.1, ← x.property.2, mul_assoc, e_mul P hp l j]
    by_cases hjl : j = l
    · subst l
      simp
    · simp [hjl, Ne.symm hjl]
  · simp [hik]

/-- Every element is exactly its four additive corner components. -/
def decomposition (P : A) (hp : P * P = P) :
    A ≃+ ((corner P true true × corner P true false) ×
      (corner P false true × corner P false false)) where
  toFun x := ((cut P hp true true x, cut P hp true false x),
    (cut P hp false true x, cut P hp false false x))
  invFun x := x.1.1 + x.1.2 + x.2.1 + x.2.2
  left_inv x := fourfold P x
  right_inv x := by
    rcases x with ⟨⟨a,b⟩,c,d⟩
    apply Prod.ext
    all_goals apply Prod.ext
    all_goals apply Subtype.ext
    all_goals simp only [map_add, AddSubgroup.coe_add]
    all_goals simp only [cut_corner, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  map_add' x y := by simp

theorem grading_square (P : A) (hp : P * P = P) :
    (P - (1 - P)) * (P - (1 - P)) = 1 := by
  noncomm_ring [hp]

theorem off_diagonal_square (P : A) (hp : P * P = P) (x y : A) :
    (P * x * (1 - P)) ^ 2 = 0 ∧ ((1 - P) * y * P) ^ 2 = 0 := by
  constructor <;> simp only [pow_two]
  · calc
      _ = P * x * ((1 - P) * P) * x * (1 - P) := by noncomm_ring
      _ = 0 := by rw [sub_mul, one_mul, hp, sub_self]; simp
  · calc
      _ = (1 - P) * y * (P * (1 - P)) * y * P := by noncomm_ring
      _ = 0 := by rw [mul_sub, mul_one, hp, sub_self]; simp

/-- Corner multiplication keeps the outer indices and contracts the middle one. -/
def mulCorner (P : A) (i j k : Bool) (x : corner P i j) (y : corner P j k) :
    corner P i k :=
  ⟨(x : A) * y, by
    constructor
    · rw [← mul_assoc, x.property.1]
    · rw [mul_assoc, y.property.2]⟩

theorem anticommutator_diagonal (P : A)
    (x : corner P true false) (y : corner P false true) :
    ∃ a : corner P true true, ∃ b : corner P false false,
      (x : A) * y + (y : A) * x = (a : A) + b :=
  ⟨mulCorner P true false true x y, mulCorner P false true false y x, rfl⟩

theorem signed_anticommutator (P : A)
    (x : corner P true false) (y : corner P false true) :
    (x : A) * y - (y : A) * x =
      (P - (1 - P)) * ((x : A) * y + (y : A) * x) ∧
    (x : A) * y - (y : A) * x =
      ((x : A) * y + (y : A) * x) * (P - (1 - P)) := by
  have hx := x.property
  have hy := y.property
  change P * (x : A) = x ∧ (x : A) * (1 - P) = x at hx
  change (1 - P) * (y : A) = y ∧ (y : A) * P = y at hy
  have hyP : P * (y : A) = 0 := sub_eq_self.mp (by simpa only [sub_mul, one_mul] using hy.1)
  have hxP : (x : A) * P = 0 := sub_eq_self.mp (by simpa only [mul_sub, mul_one] using hx.2)
  constructor
  · simp only [sub_mul, mul_add, one_mul, ← mul_assoc, hx.1, hyP, zero_mul]
    abel
  · simp only [mul_sub, add_mul, mul_one, mul_assoc, hxP, hy.2, mul_zero]
    abel

/-- An invertible idempotent cannot supply nontrivial off-diagonal channels. -/
theorem unit_idempotent_collapses (P : A) (hp : P * P = P) (hu : IsUnit P)
    (x y : A) :
    P = 1 ∧ 1 - P = 0 ∧ P * x * (1 - P) = 0 ∧ (1 - P) * y * P = 0 := by
  have he : P = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hp
  simp [he]

/-- Apply the decomposition to the idempotent constructed from non-incidence. -/
def incidenceDecomposition {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (z w : ι → F) (h : dotProduct z w ≠ 0) :=
  decomposition (Incidence.projector z w h) (Incidence.projector_idem z w h)

end InfoGeometry.Arithmetic.Peirce
