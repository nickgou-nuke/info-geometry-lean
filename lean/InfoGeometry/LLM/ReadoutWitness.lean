/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

@[expose] public section

/-!
# Rational two-coordinate witness for loss of coherence

A change of orthonormal basis and a random relabeling agree on measured
diagonal data. Their outputs on the first basis state have distinct
off-diagonal entries. The change of basis is itself a single orthogonal
conjugation. The obstruction here concerns only permutation conjugations.
-/

namespace InfoGeometry.BalancedAttention.ReadoutWitness

abbrev Table := Fin 2 → Fin 2 → Rat

def diagonal (x y : Rat) : Table :=
  fun i j => if i = j then (if i = 0 then x else y) else 0

def rotation : Table :=
  fun i j => if i = j then 3 / 5 else if i = 0 then -4 / 5 else 4 / 5

/-- Both products in U X Uᵀ, with the two inner sums expanded. -/
def conjugate (U X : Table) : Table := fun i j =>
  (U i 0 * X 0 0 + U i 1 * X 1 0) * U j 0 +
  (U i 0 * X 0 1 + U i 1 * X 1 1) * U j 1

/-- The weighted sum of the identity and swapped permutation actions. -/
def relabel (a b : Rat) (X : Table) : Table :=
  fun i j => a * X i j + b * X (i + 1) (j + 1)

theorem orthogonal :
    (∀ i j, conjugate rotation (diagonal 1 1) i j = diagonal 1 1 i j) ∧
    (∀ i j, conjugate (fun i j => rotation j i) (diagonal 1 1) i j = diagonal 1 1 i j) := by
  decide +kernel

theorem probability_weights :
    (0 : Rat) ≤ 9 / 25 ∧ (0 : Rat) ≤ 16 / 25 ∧ (9 / 25 + 16 / 25 : Rat) = 1 := by
  decide +kernel

theorem conjugate_diagonal (x y : Rat) (i j : Fin 2) :
    conjugate rotation (diagonal x y) i j =
      rotation i 0 * rotation j 0 * x + rotation i 1 * rotation j 1 * y := by
  change (rotation i 0 * x + rotation i 1 * 0) * rotation j 0 +
    (rotation i 0 * 0 + rotation i 1 * y) * rotation j 1 = _
  rw [Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.zero_add, Rat.mul_assoc,
    Rat.mul_assoc (rotation i 1) y, Rat.mul_comm x, Rat.mul_comm y,
    Rat.mul_assoc, Rat.mul_assoc]

/-- The same probability weights reproduce both measured coordinates for
every diagonal input, including unnormalized inputs. -/
theorem measured_agreement (x y : Rat) (i : Fin 2) :
    conjugate rotation (diagonal x y) i i =
      relabel (9 / 25) (16 / 25) (diagonal x y) i i := by
  rw [conjugate_diagonal]
  have cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide +kernel
  have h₀ : (3 / 5 : Rat) * (3 / 5) = 9 / 25 := by decide +kernel
  have h₁ : (-4 / 5 : Rat) * (-4 / 5) = 16 / 25 := by decide +kernel
  have h₂ : (4 / 5 : Rat) * (4 / 5) = 16 / 25 := by decide +kernel
  rcases cases i with rfl | rfl
  · change (3 / 5 : Rat) * (3 / 5) * x + (-4 / 5) * (-4 / 5) * y =
      9 / 25 * x + 16 / 25 * y
    rw [h₀, h₁]
  · change (4 / 5 : Rat) * (4 / 5) * x + (3 / 5) * (3 / 5) * y =
      9 / 25 * y + 16 / 25 * x
    rw [h₂, h₀, Rat.add_comm]

theorem first_state_coherence :
    conjugate rotation (diagonal 1 0) 0 1 = 12 / 25 := by decide +kernel

/-- Even arbitrary signed coefficients cannot reproduce this basis-state
output by the two permutation conjugations. -/
theorem cannot_relabel (a b : Rat) :
    conjugate rotation (diagonal 1 0) ≠ relabel a b (diagonal 1 0) := by
  intro h
  have he := congrArg (fun X : Table => X 0 1) h
  change conjugate rotation (diagonal 1 0) 0 1 = a * 0 + b * 0 at he
  rw [first_state_coherence, Rat.mul_zero, Rat.mul_zero, Rat.add_zero] at he
  exact (by decide +kernel : (12 / 25 : Rat) ≠ 0) he

end InfoGeometry.BalancedAttention.ReadoutWitness
