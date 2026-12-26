/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Para-Kahler Generating Potential, Complex QGT, and Krein-Hestenes Maurer-Cartan Split

Formalizes the real/imaginary & symmetric/skew-symmetric decomposition of the
logarithmic generating potential and Maurer-Cartan 1-form on top of
`CartanPeirceMaurerCartanMetricBridge`:

1. **Complex Quantum Geometric Tensor (QGT = `g_BKM + i * ω_Berry`)**:
   - `qgtForm K X Y := (Xᴴ * K * Y).trace`
   - `qgtForm_conj_symm`: `qgtForm K Y X = star (qgtForm K X Y)` when `Kᴴ = K`
   - `qgtMetric_symm`: `(qgtForm K X Y).re = (qgtForm K Y X).re`
   - `qgtBerry_skew`: `(qgtForm K Y X).im = -(qgtForm K X Y).im`
   - `qgtBerry_diag_zero`: `(qgtForm K X X).im = 0`
2. **Hermitian / Skew-Hermitian Maurer-Cartan Split (`Θ = Θ_herm + Θ_skew`)**:
   - `hermPart Θ`, `skewPart Θ`, `hermPart_add_skewPart`
   - `trace_hermPart_im_zero`: `(hermPart Θ).trace.im = 0` (radial Radon-Nikodym flow)
   - `trace_skewPart_re_zero`: `(skewPart Θ).trace.re = 0` (unitary Berry phase)
   - `trace_re_eq_hermPart`, `trace_im_eq_skewPart`
   - Graded block supertrace versions `blockStr_re_eq_hermPart`, `blockStr_im_eq_skewPart`
3. **Krein `J`-Adjoint Split (`A♯ = J Aᴴ J`)**:
   - `kreinAdjoint_involutive` when `J * J = 1` and `Jᴴ = J`
   - `kreinSymPart_add_kreinSkewPart`
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.ParaKahlerQGTGeneratingPotential

open Matrix Finset BigOperators

noncomputable section

/-! ## 1. Complex Quantum Geometric Tensor (QGT = `g_BKM + i * ω_Berry`) -/

section ComplexQGT

variable {n : Type*}

/-- Complex Quantum Geometric Tensor bilinear form `h(X, Y) = Tr(Xᴴ * K * Y)`. -/
def qgtForm [Fintype n] (K X Y : Matrix n n ℂ) : ℂ :=
  (Xᴴ * K * Y).trace

/-- Real part of QGT: the BKM Riemannian metric `g_BKM(X, Y) = Re Tr(Xᴴ * K * Y)`. -/
def qgtMetric [Fintype n] (K X Y : Matrix n n ℂ) : ℝ :=
  (qgtForm K X Y).re

/-- Imaginary part of QGT: the Berry symplectic 2-form `ω_Berry(X, Y) = Im Tr(Xᴴ * K * Y)`. -/
def qgtBerry [Fintype n] (K X Y : Matrix n n ℂ) : ℝ :=
  (qgtForm K X Y).im

/-- Hermitian conjugate symmetry of the complex QGT when `Kᴴ = K`. -/
theorem qgtForm_conj_symm [Fintype n] (K X Y : Matrix n n ℂ) (hK : Kᴴ = K) :
    qgtForm K Y X = star (qgtForm K X Y) := by
  unfold qgtForm
  have hstar : (Xᴴ * K * Y)ᴴ = Yᴴ * K * X := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK, Matrix.mul_assoc]
  calc (Yᴴ * K * X).trace
      = ((Xᴴ * K * Y)ᴴ).trace := by rw [hstar]
    _ = star ((Xᴴ * K * Y).trace) := Matrix.trace_conjTranspose _

/-- The real part `g_BKM` of the complex QGT is symmetric. -/
theorem qgtMetric_symm [Fintype n] (K X Y : Matrix n n ℂ) (hK : Kᴴ = K) :
    qgtMetric K X Y = qgtMetric K Y X := by
  unfold qgtMetric
  rw [qgtForm_conj_symm K X Y hK, Complex.star_def, Complex.conj_re]

/-- The imaginary part `ω_Berry` of the complex QGT is skew-symmetric. -/
theorem qgtBerry_skew [Fintype n] (K X Y : Matrix n n ℂ) (hK : Kᴴ = K) :
    qgtBerry K Y X = -qgtBerry K X Y := by
  unfold qgtBerry
  rw [qgtForm_conj_symm K X Y hK, Complex.star_def, Complex.conj_im]

/-- Diagonal vanishing of the Berry 2-form: `ω_Berry(X, X) = 0`. -/
theorem qgtBerry_diag_zero [Fintype n] (K X : Matrix n n ℂ) (hK : Kᴴ = K) :
    qgtBerry K X X = 0 := by
  have h := qgtBerry_skew K X X hK
  linear_combination (1 / 2 : ℝ) * h

end ComplexQGT

/-! ## 2. Hermitian / Skew-Hermitian Maurer-Cartan Split -/

section MaurerCartanSplit

variable {n : Type*}

/-- Hermitian (grade-0 / radial dilatation) part `(1/2) • (Θ + Θᴴ)`. -/
def hermPart (Θ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (Θ + Θᴴ)

/-- Skew-Hermitian (bivector / unitary Berry connection) part `(1/2) • (Θ - Θᴴ)`. -/
def skewPart (Θ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (Θ - Θᴴ)

/-- Exact Maurer-Cartan decomposition `Θ = Θ_herm + Θ_skew`. -/
theorem hermPart_add_skewPart (Θ : Matrix n n ℂ) :
    hermPart Θ + skewPart Θ = Θ := by
  unfold hermPart skewPart
  rw [← smul_add]
  have hadd : (Θ + Θᴴ) + (Θ - Θᴴ) = (2 : ℂ) • Θ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [two_mul]
    exact add_add_sub_cancel (Θ i j) (Θ i j) (Θᴴ i j)
  rw [hadd, smul_smul]
  norm_num

/-- `hermPart Θ` is Hermitian: `(hermPart Θ)ᴴ = hermPart Θ`. -/
theorem hermPart_isHermitian (Θ : Matrix n n ℂ) :
    (hermPart Θ)ᴴ = hermPart Θ := by
  unfold hermPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]

/-- `skewPart Θ` is skew-Hermitian: `(skewPart Θ)ᴴ = -skewPart Θ`. -/
theorem skewPart_isSkew (Θ : Matrix n n ℂ) :
    (skewPart Θ)ᴴ = -skewPart Θ := by
  unfold skewPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, ← smul_neg, neg_sub]

/-- The trace of `hermPart Θ` has zero imaginary part (purely real Radon-Nikodym flow). -/
theorem trace_hermPart_im_zero [Fintype n] (Θ : Matrix n n ℂ) :
    (hermPart Θ).trace.im = 0 := by
  have hconj : star (hermPart Θ).trace = (hermPart Θ).trace := by
    rw [← Matrix.trace_conjTranspose, hermPart_isHermitian]
  have him : -(hermPart Θ).trace.im = (hermPart Θ).trace.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- The trace of `skewPart Θ` has zero real part (purely imaginary Berry phase). -/
theorem trace_skewPart_re_zero [Fintype n] (Θ : Matrix n n ℂ) :
    (skewPart Θ).trace.re = 0 := by
  have hconj : star (skewPart Θ).trace = -(skewPart Θ).trace := by
    rw [← Matrix.trace_conjTranspose, skewPart_isSkew, Matrix.trace_neg]
  have hre : (skewPart Θ).trace.re = -(skewPart Θ).trace.re := by
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hconj
  linarith

/-- `Re(Tr Θ) = Re(Tr Θ_herm)`. -/
theorem trace_re_eq_hermPart [Fintype n] (Θ : Matrix n n ℂ) :
    Θ.trace.re = (hermPart Θ).trace.re := by
  conv_lhs => rw [← hermPart_add_skewPart Θ]
  rw [Matrix.trace_add, Complex.add_re, trace_skewPart_re_zero, add_zero]

/-- `Im(Tr Θ) = Im(Tr Θ_skew)`. -/
theorem trace_im_eq_skewPart [Fintype n] (Θ : Matrix n n ℂ) :
    Θ.trace.im = (skewPart Θ).trace.im := by
  conv_lhs => rw [← hermPart_add_skewPart Θ]
  rw [Matrix.trace_add, Complex.add_im, trace_hermPart_im_zero, zero_add]

/-- Graded supertrace `Str(Θ₊, Θ₋) = Tr(Θ₊) - Tr(Θ₋)` real part is driven solely by
    the Hermitian parts. -/
theorem blockStr_re_eq_hermPart {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Θ₁ : Matrix n₁ n₁ ℂ) (Θ₂ : Matrix n₂ n₂ ℂ) :
    (Θ₁.trace - Θ₂.trace).re =
      ((hermPart Θ₁).trace - (hermPart Θ₂).trace).re := by
  rw [Complex.sub_re, Complex.sub_re, trace_re_eq_hermPart Θ₁, trace_re_eq_hermPart Θ₂]

/-- Graded supertrace `Str(Θ₊, Θ₋) = Tr(Θ₊) - Tr(Θ₋)` imaginary part is driven solely by
    the skew-Hermitian parts. -/
theorem blockStr_im_eq_skewPart {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Θ₁ : Matrix n₁ n₁ ℂ) (Θ₂ : Matrix n₂ n₂ ℂ) :
    (Θ₁.trace - Θ₂.trace).im =
      ((skewPart Θ₁).trace - (skewPart Θ₂).trace).im := by
  rw [Complex.sub_im, Complex.sub_im, trace_im_eq_skewPart Θ₁, trace_im_eq_skewPart Θ₂]

end MaurerCartanSplit

/-! ## 3. Krein `J`-Adjoint Split (`A♯ = J Aᴴ J`) -/

section KreinSplit

variable {n : Type*}

/-- Krein `J`-adjoint `A♯ = J * Aᴴ * J` with respect to fundamental symmetry `J`. -/
def kreinAdjoint [Fintype n] (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  J * Aᴴ * J

/-- Involution property of the Krein adjoint when `J^2 = 1` and `Jᴴ = J`. -/
theorem kreinAdjoint_involutive [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ)
    (hJ2 : J * J = 1) (hJH : Jᴴ = J) :
    kreinAdjoint J (kreinAdjoint J A) = A := by
  unfold kreinAdjoint
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJH,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc J J (A * J),
    hJ2, Matrix.one_mul, Matrix.mul_assoc A J J, hJ2, Matrix.mul_one]

/-- Krein `J`-symmetric part `(1/2) • (A + J Aᴴ J)`. -/
def kreinSymPart [Fintype n] (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (A + kreinAdjoint J A)

/-- Krein `J`-skew part `(1/2) • (A - J Aᴴ J)`. -/
def kreinSkewPart [Fintype n] (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / 2 : ℂ)) • (A - kreinAdjoint J A)

/-- Exact Krein decomposition `A = A_J-sym + A_J-skew`. -/
theorem kreinSymPart_add_kreinSkewPart [Fintype n] (J A : Matrix n n ℂ) :
    kreinSymPart J A + kreinSkewPart J A = A := by
  unfold kreinSymPart kreinSkewPart
  rw [← smul_add]
  have hadd : (A + kreinAdjoint J A) + (A - kreinAdjoint J A) = (2 : ℂ) • A := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [two_mul]
    exact add_add_sub_cancel (A i j) (A i j) (kreinAdjoint J A i j)
  rw [hadd, smul_smul]
  norm_num

end KreinSplit

end

end InfoGeometry.Canonical.ParaKahlerQGTGeneratingPotential
