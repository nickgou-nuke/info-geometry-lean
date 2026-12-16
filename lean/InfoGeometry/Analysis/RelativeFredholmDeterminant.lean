/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Relative Fredholm Determinants, Sylvester Identity, and Feshbach Schur Reduction

This module formalizes Archetype 3's finite-rank block-elimination determinant reduction
and relative determinant multiplicativity over an arbitrary commutative ring
`[CommRing R]` (`Matrix m m R` and `Matrix r r R` with finite index types):

1. **Sylvester / Weinstein–Aronszajn Determinant Identity**:
   From block elimination on `sylvesterBlock U V₀ := fromBlocks 1 U (-V₀) 1`:
   - `sylvesterBlock_elim_left` and `sylvesterBlock_elim_right`
   - `sylvester_det_eq : (1 + U * V₀).det = (1 + V₀ * U).det`
2. **Schur-Complement Block Determinant & Feshbach Reduction**:
   - `schur_block_det_eq`: for `A * Ai = 1`, `(fromBlocks A B C D).det = A.det * (D - C * Ai * B).det`
   - `feshbach_det_reduction`: for `A * Ai = 1`,
     `(A + U * V₀).det = A.det * (1 + V₀ * Ai * U).det`
3. **Relative Determinant Cocycle / Multiplicativity**:
   - `relative_det_self : (A * Ai).det = 1`
   - `relative_det_mul : (C * Bi).det * (B * Ai).det = (C * Ai).det`
-/

namespace InfoGeometry.Analysis.RelativeFredholmDeterminant

section SylvesterAndFeshbach

variable {m r R : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [CommRing R]

/-- Block matrix `[[1, U], [-V₀, 1]]` realizing Sylvester's identity via LDU/UDL factorizations. -/
def sylvesterBlock (U : Matrix m r R) (V₀ : Matrix r m R) : Matrix (m ⊕ r) (m ⊕ r) R :=
  Matrix.fromBlocks (1 : Matrix m m R) U (-V₀) (1 : Matrix r r R)

theorem sylvesterBlock_elim_left (U : Matrix m r R) (V₀ : Matrix r m R) :
    sylvesterBlock U V₀ =
      Matrix.fromBlocks (1 : Matrix m m R) 0 (-V₀) 1 *
        Matrix.fromBlocks (1 : Matrix m m R) U 0 (1 + V₀ * U) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, Matrix.neg_mul]
  rw [add_left_comm, neg_add_cancel, add_zero]
  rfl

theorem sylvesterBlock_elim_right (U : Matrix m r R) (V₀ : Matrix r m R) :
    sylvesterBlock U V₀ =
      Matrix.fromBlocks (1 : Matrix m m R) U 0 1 *
        Matrix.fromBlocks (1 + U * V₀) 0 (-V₀) (1 : Matrix r r R) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, Matrix.mul_neg]
  rw [add_neg_cancel_right]
  rfl

/-- **Sylvester / Weinstein–Aronszajn Determinant Identity**:
`(1 + U * V₀).det = (1 + V₀ * U).det` over any commutative ring `R`. -/
theorem sylvester_det_eq (U : Matrix m r R) (V₀ : Matrix r m R) :
    (1 + U * V₀).det = (1 + V₀ * U).det := by
  have h1 : (sylvesterBlock U V₀).det = (1 + V₀ * U).det := by
    rw [sylvesterBlock_elim_left, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_one, one_mul]
  have h2 : (sylvesterBlock U V₀).det = (1 + U * V₀).det := by
    rw [sylvesterBlock_elim_right, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_one, one_mul, mul_one]
  exact h2.symm.trans h1

/-- **Certified Block-Elimination Schur Determinant**:
whenever `A * Ai = 1`, `(fromBlocks A B C D).det = A.det * (D - C * Ai * B).det`. -/
theorem schur_block_det_eq
    {A Ai : Matrix m m R} (hA : A * Ai = 1)
    (B : Matrix m r R) (C : Matrix r m R) (D : Matrix r r R) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * Ai * B).det := by
  have hfac : Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A 0 C (1 : Matrix r r R) *
        Matrix.fromBlocks (1 : Matrix m m R) (Ai * B) 0 (D - C * Ai * B) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    have hAB : A * (Ai * B) = B := by
      calc
        A * (Ai * B) = (A * Ai) * B := (Matrix.mul_assoc _ _ _).symm
        _ = (1 : Matrix m m R) * B := by rw [hA]
        _ = B := Matrix.one_mul B
    have hCD : C * (Ai * B) + (D - C * Ai * B) = D := by
      rw [← Matrix.mul_assoc C Ai B, add_sub_cancel]
    rw [hAB, hCD]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
  simp only [Matrix.det_one, mul_one, one_mul]

/-- **Feshbach / Finite-Rank Perturbation Determinant Reduction**:
for `A * Ai = 1` and perturbation `U * V₀`, `(A + U * V₀).det = A.det * (1 + V₀ * Ai * U).det`. -/
theorem feshbach_det_reduction
    {A Ai : Matrix m m R} (hA : A * Ai = 1)
    (U : Matrix m r R) (V₀ : Matrix r m R) :
    (A + U * V₀).det = A.det * (1 + V₀ * Ai * U).det := by
  have h1 : A + U * V₀ = A * (1 + (Ai * U) * V₀) := by
    calc
      A + U * V₀ = A * 1 + (A * Ai) * (U * V₀) := by rw [Matrix.mul_one, hA, Matrix.one_mul]
      _ = A * 1 + A * (Ai * U * V₀) := by simp only [Matrix.mul_assoc]
      _ = A * (1 + (Ai * U) * V₀) := (Matrix.mul_add _ _ _).symm
  rw [h1, Matrix.det_mul, sylvester_det_eq, Matrix.mul_assoc V₀ Ai U]

/-- Relative determinant self-normalization `(A * Ai).det = 1`. -/
theorem relative_det_self {A Ai : Matrix m m R} (hA : A * Ai = 1) :
    (A * Ai).det = 1 := by
  rw [hA, Matrix.det_one]

/-- Relative determinant chain / multiplicativity law:
whenever `B * Bi = 1`, `(C * Bi).det * (B * Ai).det = (C * Ai).det`. -/
theorem relative_det_mul
    {Ai B Bi C : Matrix m m R} (hB : B * Bi = 1) :
    (C * Bi).det * (B * Ai).det = (C * Ai).det := by
  have hcomm : (C * Bi).det * (B * Ai).det = C.det * Bi.det * (B.det * Ai.det) := by
    rw [Matrix.det_mul, Matrix.det_mul]
  have hdetB : B.det * Bi.det = 1 := by
    rw [← Matrix.det_mul, hB, Matrix.det_one]
  calc
    (C * Bi).det * (B * Ai).det = C.det * Bi.det * (B.det * Ai.det) := hcomm
    _ = C.det * (B.det * Bi.det) * Ai.det := by ring
    _ = C.det * 1 * Ai.det := by rw [hdetB]
    _ = (C * Ai).det := by rw [mul_one, Matrix.det_mul]

end SylvesterAndFeshbach

end InfoGeometry.Analysis.RelativeFredholmDeterminant
