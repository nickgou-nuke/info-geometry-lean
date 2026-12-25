/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golden-field coefficient form used in the icosian construction

An element of `ℚ(√5)` is represented here by its rational coordinates
`a + b√5`.  For four quaternion coordinates, the usual quaternionic squared
norm has coefficient pair `(x,y)` when written as `x + y√5`.  Baez's modified
form is `x + y`; this file proves directly that it is positive definite on the
eight rational coefficient coordinates.

This is the scalar-form calculation only.  It does not construct the icosian
ring, the binary icosahedral set, or an identification with the `E₈` lattice.
-/

namespace InfoGeometry.Canonical.IcosianGoldenCoefficientForm

/-- Rational coordinates for `a + b√5`. -/
abbrev GoldenCoeff := ℚ × ℚ

/-- Multiplication in the quadratic coefficient model, using `(√5)² = 5`. -/
def goldenMul (x y : GoldenCoeff) : GoldenCoeff :=
  (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The nontrivial Galois conjugation `a + b√5 ↦ a - b√5`. -/
def goldenConjugate (x : GoldenCoeff) : GoldenCoeff := (x.1, -x.2)

@[simp] theorem goldenConjugate_involutive (x : GoldenCoeff) :
    goldenConjugate (goldenConjugate x) = x := by
  ext <;> simp [goldenConjugate]

theorem goldenConjugate_mul (x y : GoldenCoeff) :
    goldenConjugate (goldenMul x y) =
      goldenMul (goldenConjugate x) (goldenConjugate y) := by
  ext <;> simp [goldenConjugate, goldenMul] <;> ring

/-- Coefficients of the sum of four squares in the golden quadratic field. -/
def quaternionNormParts (q : Fin 4 → GoldenCoeff) : GoldenCoeff :=
  (∑ i : Fin 4, ((q i).1 ^ 2 + 5 * (q i).2 ^ 2),
   ∑ i : Fin 4, 2 * (q i).1 * (q i).2)

/-- The modified norm `x + y` for the coefficient pair `(x,y)`. -/
def modifiedNormSq (q : Fin 4 → GoldenCoeff) : ℚ :=
  (quaternionNormParts q).1 + (quaternionNormParts q).2

/-- The modified norm is a sum of positive-definite two-variable forms. -/
theorem modifiedNormSq_eq_sum_squares (q : Fin 4 → GoldenCoeff) :
    modifiedNormSq q =
      ∑ i : Fin 4, (((q i).1 + (q i).2) ^ 2 + 4 * (q i).2 ^ 2) := by
  unfold modifiedNormSq quaternionNormParts
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Baez's modified golden-field norm is strictly positive on every nonzero
four-tuple of quaternion coordinates. -/
theorem modifiedNormSq_pos {q : Fin 4 → GoldenCoeff} (hq : q ≠ 0) :
    0 < modifiedNormSq q := by
  rw [modifiedNormSq_eq_sum_squares]
  have hex : ∃ i : Fin 4, q i ≠ (0, 0) := by
    by_contra h
    push_neg at h
    apply hq
    funext i
    exact h i
  rcases hex with ⟨i, hi⟩
  have hpair : (q i).1 ≠ 0 ∨ (q i).2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hi (Prod.ext h.1 h.2)
  have hterm : 0 < ((q i).1 + (q i).2) ^ 2 + 4 * (q i).2 ^ 2 := by
    have hsome : (q i).1 + (q i).2 ≠ 0 ∨ (q i).2 ≠ 0 := by
      by_cases hsum : (q i).1 + (q i).2 = 0
      · right
        intro hb
        rcases hpair with ha | hb'
        · exact ha (by linarith)
        · exact hb' hb
      · exact Or.inl hsum
    rcases hsome with hsum | hb
    · have hsq : 0 < ((q i).1 + (q i).2) ^ 2 := sq_pos_of_ne_zero hsum
      nlinarith [sq_nonneg ((q i).2)]
    · have hsq : 0 < ((q i).2) ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg ((q i).1 + (q i).2)]
  have hnonneg : ∀ j : Fin 4,
      0 ≤ ((q j).1 + (q j).2) ^ 2 + 4 * (q j).2 ^ 2 := by
    intro j
    positivity
  have hle := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin 4 =>
      ((q j).1 + (q j).2) ^ 2 + 4 * (q j).2 ^ 2)
    (fun j hj => hnonneg j) (Finset.mem_univ i)
  linarith

end InfoGeometry.Canonical.IcosianGoldenCoefficientForm

#print axioms InfoGeometry.Canonical.IcosianGoldenCoefficientForm.goldenConjugate_mul
#print axioms InfoGeometry.Canonical.IcosianGoldenCoefficientForm.modifiedNormSq_eq_sum_squares
#print axioms InfoGeometry.Canonical.IcosianGoldenCoefficientForm.modifiedNormSq_pos
