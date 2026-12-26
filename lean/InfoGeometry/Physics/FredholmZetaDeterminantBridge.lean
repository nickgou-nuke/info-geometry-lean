/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.GradedSpectralBerezinian

set_option autoImplicit false

noncomputable section

namespace FredholmZetaDeterminantBridge

open Matrix GradedSpectralBerezinian

/-- Regularized determinant `det₂(I + A) = det(I + A) * exp(-Tr(A))`. -/
def regDet2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.det (1 + A) * Complex.exp (-Matrix.trace A)

/-- Graded regularized Berezinian `Ber₂(I + A) = det₂(I + A₀) / det₂(I + A₁)`. -/
def regBer2 {m n : ℕ} (A : GradedBlockOp m n) : ℂ :=
  regDet2 A.even / regDet2 A.odd

@[simp]
theorem regDet2_zero (n : ℕ) : regDet2 (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [regDet2]

theorem regDet2_eq_det_of_trace_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (htr : Matrix.trace A = 0) :
    regDet2 A = Matrix.det (1 + A) := by
  simp [regDet2, htr]

/-- **Hilbert–Schmidt Regularized Determinant Cocycle**:
    For `(I + A)(I + B) = I + (A + B + A * B)`,
    `det₂(I + A + B + AB) = det₂(I + A) * det₂(I + B) * exp(-Tr(AB))`. -/
theorem regDet2_mul_cocycle {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    regDet2 (A + B + A * B) =
      regDet2 A * regDet2 B * Complex.exp (-Matrix.trace (A * B)) := by
  unfold regDet2
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) + (A + B + A * B) = (1 + A) * (1 + B) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, add_assoc]
  rw [h1, Matrix.det_mul, Matrix.trace_add, Matrix.trace_add]
  have hexp : Complex.exp (-(Matrix.trace A + Matrix.trace B + Matrix.trace (A * B))) =
      Complex.exp (-Matrix.trace A) * Complex.exp (-Matrix.trace B) *
        Complex.exp (-Matrix.trace (A * B)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma scalar_neg_sub_eq_sub_neg (a b : ℂ) : -(a - b) = -a - -b := by
  ring

/-- **Graded Regularized Berezinian Cocycle**:
    `Ber₂(I + A + B + AB) = Ber₂(I + A) * Ber₂(I + B) * exp(-Str(AB))`. -/
theorem regBer2_mul_cocycle {m n : ℕ} (A B : GradedBlockOp m n) :
    regBer2 ⟨A.even + B.even + A.even * B.even, A.odd + B.odd + A.odd * B.odd⟩ =
      regBer2 A * regBer2 B * Complex.exp (-((A.mul B).str)) := by
  unfold regBer2 GradedBlockOp.str GradedBlockOp.mul
  rw [regDet2_mul_cocycle, regDet2_mul_cocycle]
  rw [scalar_neg_sub_eq_sub_neg, Complex.exp_sub]
  have h1 : Complex.exp (-Matrix.trace (A.odd * B.odd)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [h1]

end FredholmZetaDeterminantBridge
