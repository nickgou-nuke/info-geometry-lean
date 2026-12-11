/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Faithful positive definite encoding of a rectangular real matrix

For a labeled rectangular matrix `X`, the upper right block of `encoding ε X`
is exactly `X`. The lower right Gram block therefore does not discard the
orientation information retained by the upper right block. When `ε > 0`, a
unit triangular congruence proves positive definiteness. The determinant,
inverse, trace normalization, and normalized decoder are finite matrix
statements. No Gibbs logarithm, information metric, or physical dynamics is
asserted here.

The off-diagonal Dirac square for arbitrary rectangular `X` is already owned
by `InfoGeometry.Canonical.FlavorDiracGram.diracBlock_sq`; this owner does not
duplicate that construction.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.DirectedBlockEncoding

open Matrix

variable {m n : Type*}
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A rectangular matrix is retained as a labeled off-diagonal block. -/
def encoding (ε : ℝ) (X : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks 1 X Xᵀ (Xᵀ * X + ε • 1)

@[simp] theorem encoding_toBlocks₁₁ (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).toBlocks₁₁ = 1 := rfl

@[simp] theorem encoding_toBlocks₁₂ (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).toBlocks₁₂ = X := rfl

@[simp] theorem encoding_toBlocks₂₁ (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).toBlocks₂₁ = Xᵀ := rfl

@[simp] theorem encoding_toBlocks₂₂ (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).toBlocks₂₂ = Xᵀ * X + ε • 1 := rfl

/-- Reading the upper right block is a left inverse, with no positivity assumption. -/
theorem encoding_injective (ε : ℝ) :
    Function.Injective (encoding (m := m) (n := n) ε) := by
  intro X Y h
  exact congrArg Matrix.toBlocks₁₂ h

/-- The unit triangular factor of the encoding. -/
def shear (X : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks 1 X 0 1

/-- The diagonal regularization factor. -/
def weight (ε : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks 1 0 0 (ε • 1)

theorem shear_mul_neg (X : Matrix m n ℝ) : shear X * shear (-X) = 1 := by
  simp [shear, Matrix.fromBlocks_multiply]

theorem shear_neg_mul (X : Matrix m n ℝ) : shear (-X) * shear X = 1 := by
  simp [shear, Matrix.fromBlocks_multiply]

theorem shear_isUnit (X : Matrix m n ℝ) : IsUnit (shear X) :=
  ⟨⟨shear X, shear (-X), shear_mul_neg X, shear_neg_mul X⟩, rfl⟩

/-- Exact triangular congruence; no commutation of rectangular factors is used. -/
theorem encoding_factorization (ε : ℝ) (X : Matrix m n ℝ) :
    encoding ε X = (shear X)ᵀ * weight ε * shear X := by
  simp [encoding, shear, weight, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]

theorem weight_eq_diagonal (ε : ℝ) :
    weight (m := m) (n := n) ε =
      diagonal (Sum.elim (fun _ : m => (1 : ℝ)) (fun _ : n => ε)) := by
  ext i j
  cases i <;> cases j <;> simp [weight, Matrix.diagonal, Matrix.one_apply]

theorem weight_posDef {ε : ℝ} (hε : 0 < ε) :
    (weight (m := m) (n := n) ε).PosDef := by
  rw [weight_eq_diagonal]
  apply Matrix.PosDef.diagonal
  intro i
  cases i with
  | inl i => exact zero_lt_one
  | inr j => exact hε

/-- Every real rectangular matrix has a positive definite encoding for `ε > 0`. -/
theorem encoding_posDef {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) :
    (encoding ε X).PosDef := by
  rw [encoding_factorization]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (weight_posDef (m := m) (n := n) hε).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (shear_isUnit X))

/-- The Schur complement of the identity block is exactly the regularizer. -/
theorem encoding_schur (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).toBlocks₂₂ -
      (encoding ε X).toBlocks₂₁ * (encoding ε X).toBlocks₁₂ = ε • 1 := by
  simp

/-- The determinant is independent of the encoded matrix. -/
theorem encoding_det (ε : ℝ) (X : Matrix m n ℝ) :
    (encoding ε X).det = ε ^ Fintype.card n := by
  rw [encoding, Matrix.det_fromBlocks_one₁₁]
  simp [Matrix.det_smul]

/-- Trace counts both labeled sectors and the complete rectangular Gram energy. -/
theorem encoding_trace (ε : ℝ) (X : Matrix m n ℝ) :
    Matrix.trace (encoding ε X) =
      (Fintype.card m : ℝ) + Matrix.trace (Xᵀ * X) + ε * Fintype.card n := by
  have hblocks : Matrix.trace (encoding ε X) =
      Matrix.trace (1 : Matrix m m ℝ) + Matrix.trace (Xᵀ * X + ε • 1) := by
    simp [encoding, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [hblocks, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one]
  simp only [smul_eq_mul, add_assoc]

/-- The inverse written as inverse triangular factors. -/
def inverseEncoding (ε : ℝ) (X : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  shear (-X) * weight ε⁻¹ * (shear (-X))ᵀ

/-- The explicit block formula retains the order of both Gram products. -/
theorem inverseEncoding_blocks (ε : ℝ) (X : Matrix m n ℝ) :
    inverseEncoding ε X =
      fromBlocks (1 + ε⁻¹ • (X * Xᵀ)) (-(ε⁻¹ • X))
        (-(ε⁻¹ • Xᵀ)) (ε⁻¹ • 1) := by
  simp [inverseEncoding, shear, weight, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul]

theorem weight_mul_inv {ε : ℝ} (hε : ε ≠ 0) :
    weight (m := m) (n := n) ε * weight ε⁻¹ = 1 := by
  simp [weight, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hε]

theorem encoding_mul_inverse {ε : ℝ} (hε : ε ≠ 0) (X : Matrix m n ℝ) :
    encoding ε X * inverseEncoding ε X = 1 := by
  calc
    encoding ε X * inverseEncoding ε X =
        (shear X)ᵀ * weight ε * (shear X * shear (-X)) *
          weight ε⁻¹ * (shear (-X))ᵀ := by
      rw [encoding_factorization, inverseEncoding]
      simp only [Matrix.mul_assoc]
    _ = (shear X)ᵀ * (weight ε * weight ε⁻¹) * (shear (-X))ᵀ := by
      rw [shear_mul_neg]
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (shear X)ᵀ * (shear (-X))ᵀ := by
      rw [weight_mul_inv hε, Matrix.mul_one]
    _ = 1 := by
      rw [← Matrix.transpose_mul, shear_neg_mul, Matrix.transpose_one]

theorem inverse_mul_encoding {ε : ℝ} (hε : ε ≠ 0) (X : Matrix m n ℝ) :
    inverseEncoding ε X * encoding ε X = 1 :=
  mul_eq_one_comm.mp (encoding_mul_inverse hε X)

theorem encoding_inv {ε : ℝ} (hε : ε ≠ 0) (X : Matrix m n ℝ) :
    (encoding ε X)⁻¹ = inverseEncoding ε X :=
  Matrix.inv_eq_right_inv (encoding_mul_inverse hε X)

/-- The scalar used in trace normalization. -/
def normalization (ε : ℝ) (X : Matrix m n ℝ) : ℝ :=
  (Matrix.trace (encoding ε X))⁻¹

/-- Trace normalization preserves the labeled matrix blocks up to one scalar. -/
def normalized (ε : ℝ) (X : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  normalization ε X • encoding ε X

@[simp] theorem normalized_toBlocks₁₁ (ε : ℝ) (X : Matrix m n ℝ) :
    (normalized ε X).toBlocks₁₁ = normalization ε X • 1 := rfl

@[simp] theorem normalized_toBlocks₁₂ (ε : ℝ) (X : Matrix m n ℝ) :
    (normalized ε X).toBlocks₁₂ = normalization ε X • X := rfl

/-- Any diagonal entry of the source block reads the common normalization. -/
theorem normalized_source_diagonal (ε : ℝ) (X : Matrix m n ℝ) (i : m) :
    normalized ε X (Sum.inl i) (Sum.inl i) = normalization ε X := by
  simp [normalized, encoding]

section NonemptySource

variable [Nonempty m]

theorem encoding_trace_pos {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) :
    0 < Matrix.trace (encoding ε X) := (encoding_posDef hε X).trace_pos

theorem normalization_pos {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) :
    0 < normalization ε X := inv_pos.mpr (encoding_trace_pos hε X)

theorem normalized_posDef {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) :
    (normalized ε X).PosDef :=
  (encoding_posDef hε X).smul (normalization_pos hε X)

theorem normalized_trace {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) :
    Matrix.trace (normalized ε X) = 1 := by
  simp [normalized, normalization, ne_of_gt (encoding_trace_pos hε X)]

/-- Recovery from a labeled source diagonal and the complete upper right block. -/
theorem normalized_decode {ε : ℝ} (hε : 0 < ε) (X : Matrix m n ℝ) (i : m) :
    (normalized ε X (Sum.inl i) (Sum.inl i))⁻¹ •
      (normalized ε X).toBlocks₁₂ = X := by
  rw [normalized_source_diagonal, normalized_toBlocks₁₂, smul_smul]
  simp [ne_of_gt (normalization_pos hε X)]

/-- Trace normalization remains injective because the source identity block fixes scale. -/
theorem normalized_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (normalized (m := m) (n := n) ε) := by
  intro X Y h
  obtain ⟨i⟩ := ‹Nonempty m›
  calc
    X = (normalized ε X (Sum.inl i) (Sum.inl i))⁻¹ •
        (normalized ε X).toBlocks₁₂ := (normalized_decode hε X i).symm
    _ = (normalized ε Y (Sum.inl i) (Sum.inl i))⁻¹ •
        (normalized ε Y).toBlocks₁₂ := by rw [h]
    _ = Y := normalized_decode hε Y i

end NonemptySource

end InfoGeometry.Canonical.DirectedBlockEncoding
