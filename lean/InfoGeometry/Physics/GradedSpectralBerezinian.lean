/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.ArithmeticSpectralDeterminant

set_option autoImplicit false

noncomputable section

namespace GradedSpectralBerezinian

open Matrix
open ArithmeticSpectralDeterminant

/-- Graded block-diagonal operator `D = D₀ ⊕ D₁` on `ℂ^m ⊕ ℂ^n`. -/
@[ext]
structure GradedBlockOp (m n : ℕ) where
  even : Matrix (Fin m) (Fin m) ℂ
  odd : Matrix (Fin n) (Fin n) ℂ

namespace GradedBlockOp

def add {m n : ℕ} (A B : GradedBlockOp m n) : GradedBlockOp m n :=
  ⟨A.even + B.even, A.odd + B.odd⟩

def sub {m n : ℕ} (A B : GradedBlockOp m n) : GradedBlockOp m n :=
  ⟨A.even - B.even, A.odd - B.odd⟩

def mul {m n : ℕ} (A B : GradedBlockOp m n) : GradedBlockOp m n :=
  ⟨A.even * B.even, A.odd * B.odd⟩

def smul {m n : ℕ} (c : ℂ) (A : GradedBlockOp m n) : GradedBlockOp m n :=
  ⟨c • A.even, c • A.odd⟩

def one (m n : ℕ) : GradedBlockOp m n :=
  ⟨1, 1⟩

def inv {m n : ℕ} (A : GradedBlockOp m n) : GradedBlockOp m n :=
  ⟨A.even⁻¹, A.odd⁻¹⟩

/-- Supertrace `Str(D) = Tr(D₀) - Tr(D₁)`. -/
def str {m n : ℕ} (D : GradedBlockOp m n) : ℂ :=
  Matrix.trace D.even - Matrix.trace D.odd

/-- Berezinian `Ber(D) = det(D₀) / det(D₁)`. -/
def ber {m n : ℕ} (D : GradedBlockOp m n) : ℂ :=
  Matrix.det D.even / Matrix.det D.odd

/-- Graded resolvent `(zI - H)⁻¹ = (zI - H₀)⁻¹ ⊕ (zI - H₁)⁻¹`. -/
def resolvent {m n : ℕ} (H : GradedBlockOp m n) (z : ℂ) : GradedBlockOp m n :=
  ⟨ArithmeticSpectralDeterminant.resolvent H.even z,
   ArithmeticSpectralDeterminant.resolvent H.odd z⟩

/-- Graded characteristic Berezinian `Ber(zI - H) = det(zI - H₀) / det(zI - H₁)`. -/
def charBer {m n : ℕ} (H : GradedBlockOp m n) (z : ℂ) : ℂ :=
  charDet H.even z / charDet H.odd z

private lemma scalar_str_add (a b c d : ℂ) : (a + b) - (c + d) = (a - c) + (b - d) := by
  ring

private lemma scalar_ber_deriv_eq (d0 d1 p0 p1 t0 t1 : ℂ) (hd1 : d1 ≠ 0) :
    d0 / d1 * (t0 - t1) = (d0 * t0 * d1 - d0 * (d1 * t1)) / d1 ^ 2 := by
  field_simp [hd1]

theorem str_add {m n : ℕ} (A B : GradedBlockOp m n) :
    str (add A B) = str A + str B := by
  unfold str add
  rw [Matrix.trace_add, Matrix.trace_add]
  exact scalar_str_add _ _ _ _

theorem str_commutator {m n : ℕ} (A B : GradedBlockOp m n) :
    str (sub (mul A B) (mul B A)) = 0 := by
  unfold str sub mul
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm A.even B.even,
      Matrix.trace_mul_comm A.odd B.odd, sub_self, sub_self, sub_self]

theorem ber_one (m n : ℕ) : ber (one m n) = 1 := by
  simp [ber, one]

theorem ber_mul {m n : ℕ} (A B : GradedBlockOp m n) :
    ber (mul A B) = ber A * ber B := by
  simp [ber, mul, Matrix.det_mul, div_mul_div_comm]

theorem ber_inv {m n : ℕ} (A : GradedBlockOp m n)
    (he : IsUnit (Matrix.det A.even)) (ho : IsUnit (Matrix.det A.odd)) :
    ber (inv A) = (ber A)⁻¹ := by
  simp [ber, inv, he, ho, div_inv_eq_mul, mul_comm, div_eq_mul_inv]

/-- **Crucial Theorem (Algebraic / Derivative Form)**:
    For any finite-dimensional graded operator `H = H₀ ⊕ H₁` with `zI - H₀` and `zI - H₁`
    invertible, `d/dz Ber(zI - H) = Ber(zI - H) * Str((zI - H)⁻¹)`. -/
theorem hasDerivAt_charBer {m n : ℕ} (H : GradedBlockOp m n) {z : ℂ}
    (h0 : IsUnit (charDet H.even z)) (h1 : IsUnit (charDet H.odd z)) :
    HasDerivAt (charBer H) (charBer H z * str (resolvent H z)) z := by
  have hd0 := hasDerivAt_charDet H.even h0
  have hd1 := hasDerivAt_charDet H.odd h1
  have hne1 : charDet H.odd z ≠ 0 := h1.ne_zero
  have hdiv := hd0.div hd1 hne1
  convert hdiv using 1
  · rfl
  · unfold charBer GradedBlockOp.str resolvent
    exact scalar_ber_deriv_eq (charDet H.even z) (charDet H.odd z) 0 0
      (Matrix.trace (ArithmeticSpectralDeterminant.resolvent H.even z))
      (Matrix.trace (ArithmeticSpectralDeterminant.resolvent H.odd z)) hne1

/-- **Crucial Theorem (Logarithmic Derivative Form)**:
    On the slit plane, `d/dz log Ber(zI - H) = Str((zI - H)⁻¹)`. -/
theorem hasDerivAt_log_charBer {m n : ℕ} (H : GradedBlockOp m n) {z : ℂ}
    (h0 : IsUnit (charDet H.even z)) (h1 : IsUnit (charDet H.odd z))
    (hber : charBer H z ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log (charBer H w)) (str (resolvent H z)) z := by
  have hne : charBer H z ≠ 0 := Complex.slitPlane_ne_zero hber
  have hd := (hasDerivAt_charBer H h0 h1).clog hber
  convert hd using 1
  field_simp [hne]

end GradedBlockOp

end GradedSpectralBerezinian
