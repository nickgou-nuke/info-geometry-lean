/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.FiniteParitySupertrace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Parity insertion, trace pairings, and the positivity obstruction

This module reuses the native real matrix carrier, diagonal parity operator,
supertrace, and oddness predicate from `FiniteParitySupertrace`.

For `Gamma = parityOperator sign` with `sign i ^ 2 = 1`, inserting `Gamma`
in the argument of the supertrace recovers the ordinary trace. Consequently,
replacing the trace in `tr((Gamma * X) * Y)` by supertrace gives `tr(X * Y)`.
The other direction of the exchange is already the definition
`supertrace sign (X * Y) = tr(Gamma * (X * Y))`.

The existing owner supplies graded cyclicity. Here opposite-sign matrix units
give an actual nonzero odd-sector witness, and positivity is characterized on
the entire native positive-semidefinite cone: a weighted supertrace is
nonnegative there exactly when every weight is nonnegative. For involutive
signs this forces every sign to be `+1`. A negative parity direction supplies
a positive coordinate projector of ordinary trace one and supertrace minus one.

These are finite matrix statements. No supermanifold, integrability, positive
state normalization, or modular operator is constructed.
-/

noncomputable section

namespace InfoGeometry.Canonical.ParityTraceFormExchange

open InfoGeometry.OperatorAlgebra.FiniteParitySupertrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A second grading insertion recovers ordinary trace on every matrix. -/
theorem supertrace_parity_mul (sign : n → ℝ)
    (hsign : ∀ i, sign i ^ 2 = 1) (A : Matrix n n ℝ) :
    supertrace sign (parityOperator sign * A) = Matrix.trace A := by
  change Matrix.trace (parityOperator sign * (parityOperator sign * A)) = _
  rw [← Matrix.mul_assoc, parityOperator_sq sign hsign, one_mul]

/-- Replacing trace by supertrace in the grading-inserted pairing recovers
the ordinary bilinear trace pairing, without an oddness assumption. -/
theorem supertrace_inserted_pairing (sign : n → ℝ)
    (hsign : ∀ i, sign i ^ 2 = 1) (X Y : Matrix n n ℝ) :
    supertrace sign ((parityOperator sign * X) * Y) = Matrix.trace (X * Y) := by
  rw [Matrix.mul_assoc, supertrace_parity_mul sign hsign]

/-- A coordinate matrix unit detects its actual parity weight. -/
theorem supertrace_single_diagonal (sign : n → ℝ) (i : n) (a : ℝ) :
    supertrace sign (Matrix.single i i a) = sign i * a := by
  rw [supertrace_eq_sum_sign_mul_diagonal]
  simp [Matrix.single, mul_ite]

omit [Fintype n] in
private theorem coordinateProjector_posSemidef (i : n) :
    (Matrix.single i i (1 : ℝ)).PosSemidef := by
  rw [← Matrix.diagonal_single]
  apply Matrix.PosSemidef.diagonal
  intro j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- Positivity on the full native matrix cone is equivalent to nonnegativity
of every diagonal weight. No involution assumption is needed. -/
theorem supertrace_nonneg_on_posSemidef_iff (sign : n → ℝ) :
    (∀ A : Matrix n n ℝ, A.PosSemidef → 0 ≤ supertrace sign A) ↔
      ∀ i, 0 ≤ sign i := by
  constructor
  · intro h i
    have hi := h (Matrix.single i i (1 : ℝ)) (coordinateProjector_posSemidef i)
    simpa only [supertrace_single_diagonal, mul_one] using hi
  · intro h A hA
    rw [supertrace_eq_sum_sign_mul_diagonal]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) hA.diag_nonneg

/-- For a genuine sign grading, positivity forces the grading to be trivial. -/
theorem parity_supertrace_nonneg_iff_all_positive (sign : n → ℝ)
    (hsign : ∀ i, sign i ^ 2 = 1) :
    (∀ A : Matrix n n ℝ, A.PosSemidef → 0 ≤ supertrace sign A) ↔
      ∀ i, sign i = 1 := by
  rw [supertrace_nonneg_on_posSemidef_iff]
  constructor
  · intro h i
    rcases sq_eq_one_iff.mp (hsign i) with hi | hi
    · exact hi
    · have hnonneg := h i
      rw [hi] at hnonneg
      norm_num at hnonneg
  · intro h i
    rw [h i]
    exact zero_le_one

/-- Every negative parity direction yields a positive, idempotent native
matrix of trace one and negative supertrace. -/
theorem exists_positive_projector_negative_supertrace (sign : n → ℝ)
    (i : n) (hi : sign i = -1) :
    ∃ P : Matrix n n ℝ,
      P.PosSemidef ∧ P * P = P ∧ Matrix.trace P = 1 ∧
        supertrace sign P = -1 := by
  refine ⟨Matrix.single i i 1, coordinateProjector_posSemidef i, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [supertrace_single_diagonal, hi, mul_one]

private theorem isOdd_single_of_opposite_signs (sign : n → ℝ)
    (i j : n) (hij : sign i = -sign j) :
    IsOdd sign (Matrix.single i j (1 : ℝ)) := by
  apply (isOdd_iff_entries sign _).2
  intro a b
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      simpa only [Matrix.single_apply_same, mul_one, one_mul] using hij
    · simp [Matrix.single, hj]
  · simp [Matrix.single, hi]

/-- Opposite parity sectors supply nonzero odd products whose supertrace
changes sign when their order is reversed. The witnesses are matrix units. -/
theorem exists_odd_pairing_opposite_values (sign : n → ℝ) (i j : n)
    (hi : sign i = 1) (hj : sign j = -1) :
    ∃ X Y : Matrix n n ℝ,
      IsOdd sign X ∧ IsOdd sign Y ∧
        supertrace sign (X * Y) = 1 ∧ supertrace sign (Y * X) = -1 := by
  refine ⟨Matrix.single i j 1, Matrix.single j i 1, ?_, ?_, ?_, ?_⟩
  · apply isOdd_single_of_opposite_signs
    rw [hi, hj]
    norm_num
  · apply isOdd_single_of_opposite_signs
    rw [hi, hj]
  · simp only [Matrix.single_mul_single_same,
      supertrace_single_diagonal, mul_one, hi]
  · simp only [Matrix.single_mul_single_same,
      supertrace_single_diagonal, mul_one, hj]

/-- The standard `1|1` grading is an explicit counterexample to ordinary
symmetry of the supertrace product on odd tangent directions. -/
theorem two_by_two_odd_pairing_not_symmetric :
    ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      IsOdd (![1, -1] : Fin 2 → ℝ) X →
      IsOdd (![1, -1] : Fin 2 → ℝ) Y →
      supertrace (![1, -1] : Fin 2 → ℝ) (X * Y) =
        supertrace (![1, -1] : Fin 2 → ℝ) (Y * X) := by
  obtain ⟨X, Y, hX, hY, hXY, hYX⟩ :=
    exists_odd_pairing_opposite_values (![1, -1] : Fin 2 → ℝ) 0 1
      (by norm_num) (by norm_num)
  intro h
  have heq := h X Y hX hY
  rw [hXY, hYX] at heq
  norm_num at heq

/-- The standard `1|1` grading has an actual positive trace-one projector
with supertrace minus one. -/
theorem two_by_two_positive_projector_negative_supertrace :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosSemidef ∧ P * P = P ∧ Matrix.trace P = 1 ∧
        supertrace (![1, -1] : Fin 2 → ℝ) P = -1 :=
  exists_positive_projector_negative_supertrace
    (![1, -1] : Fin 2 → ℝ) 1 (by norm_num)

end InfoGeometry.Canonical.ParityTraceFormExchange
