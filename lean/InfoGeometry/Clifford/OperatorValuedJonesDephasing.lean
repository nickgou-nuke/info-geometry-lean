/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.OperatorValuedJones
import InfoGeometry.Algebra.PeirceParityTorsion
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Grading commutators on the full operator-valued matrix algebra

The existing `Gamma_mat` and the native matrix units act on every matrix over
an arbitrary, possibly noncommutative ring. The square of the grading
commutator is four times the off-diagonal Peirce projection. Kernel recovery
explicitly assumes injective doubling. No star operation, positivity,
semigroup, modular group, or subfactor index is asserted here.
-/

namespace InfoGeometry.Clifford

open Matrix InfoGeometry.Algebra.PeirceDeWittChiralSplit

variable {B : Type*} [Ring B]

/-- The first native matrix unit is an idempotent over every ring. -/
theorem single00_isIdempotent :
    IsIdempotent (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B)) := by
  simp [IsIdempotent, Matrix.single_mul_single_same]

/-- The existing grading matrix is the native Peirce grading of `E00`. -/
theorem gamma_eq_grading_single00 :
    Gamma_mat (B := B) = grading (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gamma_mat, grading, compIdempotent]

/-- The Peirce odd part is the off-diagonal part of every `2 × 2` matrix. -/
theorem oddPart_single00_eq_sub_diagonal (X : Matrix (Fin 2) (Fin 2) B) :
    oddPart (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B)) X =
      X - Matrix.diagonal (Matrix.diag X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddPart, peirce10, peirce01, compIdempotent, Matrix.single_apply,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The first commutator keeps the orientation of the two off-diagonal entries. -/
theorem gamma_commutator_eq (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), X⁆ =
      !![0, (2 : ℕ) • X 0 1; -((2 : ℕ) • X 1 0), 0] := by
  ext i j
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Gamma_mat, two_mul]
  all_goals abel

/-- The double commutator is exactly four times diagonal pinching's complement.
This identity does not cancel four and is valid in every characteristic. -/
theorem gamma_double_commutator_eq (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), X⁆⁆ =
      (4 : ℕ) • (X - Matrix.diagonal (Matrix.diag X)) := by
  rw [gamma_eq_grading_single00]
  simp only [Ring.lie_def]
  rw [grading_double_commutator_eq_four_nsmul_oddPart single00_isIdempotent,
    oddPart_single00_eq_sub_diagonal]

/-- The idempotent double commutator is the off-diagonal projection without division. -/
theorem single00_double_commutator_eq (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B),
      ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B), X⁆⁆ =
      X - Matrix.diagonal (Matrix.diag X) := by
  simp only [Ring.lie_def]
  rw [← oddPart_eq_double_commutator single00_isIdempotent,
    oddPart_single00_eq_sub_diagonal]

/-- The idempotent-square kernel is exactly diagonal, without a torsion premise. -/
theorem single00_double_commutator_zero_iff (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B),
      ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B), X⁆⁆ = 0 ↔
      X = Matrix.diagonal (Matrix.diag X) := by
  rw [single00_double_commutator_eq, sub_eq_zero]

/-- The first idempotent commutator has the same characteristic-free kernel. -/
theorem single00_commutator_zero_iff (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B), X⁆ = 0 ↔
      X = Matrix.diagonal (Matrix.diag X) := by
  rw [Ring.lie_def, sub_eq_zero,
    ← oddPart_zero_iff_commute single00_isIdempotent,
    oddPart_single00_eq_sub_diagonal, sub_eq_zero]

/-- The first grading kernel retains exactly the additive two-torsion entries. -/
theorem gamma_commutator_zero_iff_two_torsion (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), X⁆ = 0 ↔
      (2 : ℕ) • X 0 1 = 0 ∧ (2 : ℕ) • X 1 0 = 0 := by
  rw [gamma_commutator_eq]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun Y : Matrix (Fin 2) (Fin 2) B => Y 0 1) h,
      by simpa using congrArg (fun Y : Matrix (Fin 2) (Fin 2) B => Y 1 0) h⟩
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- Injective doubling also recovers the diagonal from the first commutator. -/
theorem gamma_commutator_zero_iff
    (h2 : Function.Injective (fun b : B => (2 : ℕ) • b))
    (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), X⁆ = 0 ↔ X = Matrix.diagonal (Matrix.diag X) := by
  rw [gamma_commutator_zero_iff_two_torsion]
  constructor
  · rintro ⟨h01, h10⟩
    have hx01 : X 0 1 = 0 := h2 (by simpa using h01)
    have hx10 : X 1 0 = 0 := h2 (by simpa using h10)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx01, hx10]
  · intro h
    rw [h]
    simp

/-- The exact grading-square kernel condition retains additive four-torsion. -/
theorem gamma_double_commutator_zero_iff_four_torsion
    (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), X⁆⁆ = 0 ↔
      (4 : ℕ) • (X - Matrix.diagonal (Matrix.diag X)) = 0 := by
  rw [gamma_double_commutator_eq]

/-- Injective doubling of coefficients suffices to recover the diagonal kernel. -/
theorem gamma_double_commutator_zero_iff
    (h2 : Function.Injective (fun b : B => (2 : ℕ) • b))
    (X : Matrix (Fin 2) (Fin 2) B) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), X⁆⁆ = 0 ↔
      X = Matrix.diagonal (Matrix.diag X) := by
  rw [gamma_double_commutator_eq]
  constructor
  · intro h
    apply sub_eq_zero.mp
    ext i j
    apply h2
    apply h2
    have hij := congrArg (fun Y : Matrix (Fin 2) (Fin 2) B => Y i j) h
    simpa only [Matrix.smul_apply, Matrix.zero_apply,
      show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul,
      nsmul_zero, add_zero] using hij
  · intro h
    rw [sub_eq_zero.mpr h, smul_zero]

/-- The four native matrix units have commutator weights `0, 0, 2, -2`. -/
theorem gamma_matrix_unit_action :
    ⁅Gamma_mat (B := B), Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : B)⁆ = 0 ∧
    ⁅Gamma_mat (B := B), Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : B)⁆ = 0 ∧
    ⁅Gamma_mat (B := B), Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : B)⁆ =
      (2 : ℕ) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : B) ∧
    ⁅Gamma_mat (B := B), Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : B)⁆ =
      -((2 : ℕ) • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [gamma_commutator_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp

/-- Each off-diagonal unit has additive weight four; diagonal units are killed. -/
theorem gamma_double_commutator_single (i j : Fin 2) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), Matrix.single i j (1 : B)⁆⁆ =
      if i = j then 0 else (4 : ℕ) • Matrix.single i j (1 : B) := by
  rw [gamma_double_commutator_eq]
  ext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp

/-- Every operator-valued diagonal is annihilated by the first grading commutator. -/
@[simp] theorem gamma_commutator_diagonal (d : Fin 2 → B) :
    ⁅Gamma_mat (B := B), Matrix.diagonal d⁆ = 0 := by
  rw [gamma_commutator_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Diagonal entries may be unrelated and noncommuting; the square still vanishes. -/
@[simp] theorem gamma_double_commutator_diagonal (d : Fin 2 → B) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), Matrix.diagonal d⁆⁆ = 0 := by
  rw [gamma_double_commutator_eq]
  simp

/-- Coefficient scalar matrices are a special case of the diagonal kernel. -/
@[simp] theorem gamma_double_commutator_scalar (b : B) :
    ⁅Gamma_mat (B := B), ⁅Gamma_mat (B := B), Matrix.scalar (Fin 2) b⁆⁆ = 0 := by
  exact gamma_double_commutator_diagonal (fun _ => b)

/-- The coefficient scalar embedding commutes with each standard matrix unit.
This is relative commutation, not centrality in the full matrix algebra. -/
theorem single_commutes_coefficient_scalar (i j : Fin 2) (b : B) :
    Commute (Matrix.single i j (1 : B)) (Matrix.scalar (Fin 2) b) :=
  Matrix.mem_range_scalar_iff_commute_single'.mp ⟨b, rfl⟩ i j

end InfoGeometry.Clifford
