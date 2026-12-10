/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import InfoGeometry.Canonical.KZResidueBracket

/-!
# Finite shuffle combinatorics and a degree-two commutator identity

This file formalizes the recursive list of interleavings and a conditional
degree-two identity in an associative algebra. It does not construct Chen
integrals, tangential-basepoint regularization, the KZ connection, or the
Drinfeld associator; consequently it makes no multiple-zeta coefficient
claim.
-/

namespace InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge

abbrev Letter := Fin 2
abbrev Word := List Letter

def letterZero : Letter := 0
def letterOne : Letter := 1

/-- The list of shuffles of two words, with repeated interleavings retained. -/
def listShuffle : Word → Word → List Word
  | [], ys => [ys]
  | xs, [] => [xs]
  | x :: xs, y :: ys =>
      (listShuffle xs (y :: ys)).map (x :: ·) ++
      (listShuffle (x :: xs) ys).map (y :: ·)

@[simp] theorem listShuffle_nil_left (ys : Word) : listShuffle [] ys = [ys] := by
  simp [listShuffle]

@[simp] theorem listShuffle_nil_right (xs : Word) : listShuffle xs [] = [xs] := by
  cases xs <;> simp [listShuffle]

/-- Commutativity of the recursive shuffle enumerator, with enumeration order
ignored via `List.Perm`. -/
theorem listShuffle_perm_comm (xs ys : Word) :
    List.Perm (listShuffle xs ys) (listShuffle ys xs) := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp
  | cons x xs ih =>
      induction ys with
      | nil =>
          simp
      | cons y ys ihys =>
          simp only [listShuffle]
          have hfirst :
              List.Perm
                ((listShuffle xs (y :: ys)).map (x :: ·) ++
                  (listShuffle (x :: xs) ys).map (y :: ·))
                ((listShuffle (y :: ys) xs).map (x :: ·) ++
                  (listShuffle ys (x :: xs)).map (y :: ·)) :=
            ((ih (y :: ys)).map (x :: ·)).append (ihys.map (y :: ·))
          exact hfirst.trans List.perm_append_comm

theorem weight_two_shuffle :
    listShuffle [letterZero] [letterOne] =
      [[letterZero, letterOne], [letterOne, letterZero]] := by
  simp [listShuffle]

theorem weight_two_shuffle_commutative :
    listShuffle [letterOne] [letterZero] =
      [[letterOne, letterZero], [letterZero, letterOne]] := by
  simp [listShuffle]

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- Degree-two tensor with the two word coefficients. -/
def degreeTwoTensor (e₀ e₁ : B) (c₀₁ c₁₀ : ℝ) : B :=
  c₀₁ • (e₀ * e₁) + c₁₀ • (e₁ * e₀)

/-- The associative-algebra commutator from the KZ residue owner. -/
abbrev lieBracket (e₀ e₁ : B) : B :=
  InfoGeometry.Canonical.KZLogarithmicConnection.bracket e₀ e₁

/-- If the two coefficients are opposite, the degree-two tensor is exactly a
scalar multiple of the commutator. The coefficient condition is explicit;
deriving it from regularized iterated integrals remains outside this file. -/
theorem degreeTwoTensor_eq_commutator (e₀ e₁ : B) (c₀₁ c₁₀ : ℝ)
    (hcoeff : c₀₁ + c₁₀ = 0) :
    degreeTwoTensor e₀ e₁ c₀₁ c₁₀ = c₀₁ • lieBracket e₀ e₁ := by
  have hc₁₀ : c₁₀ = -c₀₁ := eq_neg_of_add_eq_zero_right hcoeff
  change c₀₁ • (e₀ * e₁) + c₁₀ • (e₁ * e₀) =
    c₀₁ • (e₀ * e₁ - e₁ * e₀)
  rw [hc₁₀, smul_sub, neg_smul]
  abel

end InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge
