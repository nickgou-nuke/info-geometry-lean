/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace InfoGeometry.CondensedMatter.SuperTBMBerryChern

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

/-!
# Smooth 2D Berry curvature, Chern integral, and discrete FHS/Fu--Kane layer

This owner file supplies the 2D smooth topological layer left open as
`[bucket_3_open_debt]` in `SuperTightBindingOSpBridge.lean`.  It is additive and
does not modify the original Drissi--Saidi algebraic owners.

The file supplies:

1. The `2`-torus covering plane `ℝ × ℝ`, periodic and smooth families, and the
   partial derivatives used for Berry curvature.
2. The gauge-invariant spectral-projector Berry curvature
   `F(k) = -i tr(P(k) [∂ₓP(k), ∂ᵧP(k)])`, its reality for Hermitian
   projectors, and invariance under constant unitary basis changes.
3. The normalized state Berry connection/curvature and its invariance under
   local `U(1)` phase reparametrizations.
4. The smooth torus Chern integral over `[-π, π]²` and its vanishing for
   time-reversal-symmetric projector families.
5. The finite-grid Fukui--Hatsugai--Suzuki (FHS) lattice Chern flux, its local
   gauge invariance, exact `2πℤ` quantization, and the mod-2 Fu--Kane parity
   shadow of the quantized invariant.
6. The explicit two-band PH-symmetric and TR-symmetric super-TBM models from
   Drissi--Saidi Eqs. (6.49)--(6.55), with symmetry and gappedness witnesses.

The general `m > 1` smooth `T^{2m}` Chern/Fu--Kane theory remains a separate
higher-dimensional owner; this file does not claim it.
-/

/-! ## 1. Torus covering plane, periodicity, and partial derivatives -/

/-- Covering coordinate space of the two-dimensional Brillouin torus. -/
abbrev Torus2 := ℝ × ℝ

/-- A function on the covering plane is periodic in both reciprocal directions. -/
def Periodic2 {E : Type*} (f : Torus2 → E) : Prop :=
  ∀ k : Torus2,
    f (k.1 + 2 * Real.pi, k.2) = f k ∧
    f (k.1, k.2 + 2 * Real.pi) = f k

/-- Partial derivative of a normed-space-valued function on the covering plane
in the first coordinate. -/
def PartialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (k : Torus2) : E :=
  deriv (fun t : ℝ => f (t, k.2)) k.1

/-- Partial derivative of a normed-space-valued function on the covering plane
in the second coordinate. -/
def PartialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (k : Torus2) : E :=
  deriv (fun t : ℝ => f (k.1, t)) k.2

@[simp] theorem PartialX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (k : Torus2) :
    PartialX f k = deriv (fun t : ℝ => f (t, k.2)) k.1 := rfl

@[simp] theorem PartialY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (k : Torus2) :
    PartialY f k = deriv (fun t : ℝ => f (k.1, t)) k.2 := rfl

/-- Entrywise first partial derivative of a matrix-valued family.  Defining the
matrix derivative entrywise avoids choosing a matrix norm for the algebraic
curvature formula. -/
def matrixPartialX {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => deriv (fun t : ℝ => P (t, k.2) i j) k.1

/-- Entrywise second partial derivative of a matrix-valued family. -/
def matrixPartialY {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => deriv (fun t : ℝ => P (k.1, t) i j) k.2

@[simp] theorem matrixPartialX_apply {n : ℕ}
    (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) (i j : Fin n) :
    matrixPartialX P k i j = deriv (fun t : ℝ => P (t, k.2) i j) k.1 := rfl

@[simp] theorem matrixPartialY_apply {n : ℕ}
    (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) (i j : Fin n) :
    matrixPartialY P k i j = deriv (fun t : ℝ => P (k.1, t) i j) k.2 := rfl

/-! ## 2. Berry curvature for a smooth Hermitian projector family -/

/-- A smooth, `2π`-periodic Hermitian idempotent matrix family on the Brillouin
torus cover.  The idempotency condition encodes a gapped occupied spectral
subbundle. -/
structure SmoothProjectorFamily (n : ℕ) where
  P : Torus2 → Matrix (Fin n) (Fin n) ℂ
  smooth : ContDiff ℝ ⊤ P
  periodic : Periodic2 P
  hermitian : ∀ k, (P k)ᴴ = P k
  idempotent : ∀ k, P k * P k = P k

/-- Complex gauge-invariant projector Berry curvature density
`-i tr(P [∂ₓP, ∂ᵧP])`. -/
def berryCurvatureComplex {n : ℕ}
    (P dPx dPy : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  -Complex.I * Matrix.trace (P * (dPx * dPy - dPy * dPx))

/-- Pointwise complex Berry curvature of a matrix-valued projector family. -/
def berryCurvatureC {n : ℕ}
    (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) : ℂ :=
  berryCurvatureComplex (P k) (matrixPartialX P k) (matrixPartialY P k)

/-- Real Berry curvature density of a matrix-valued projector family. -/
def berryCurvature {n : ℕ}
    (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) : ℝ :=
  (berryCurvatureC P k).re

/-- Berry curvature of a smooth projector family. -/
def SmoothProjectorFamily.curvatureC {n : ℕ} (F : SmoothProjectorFamily n) (k : Torus2) : ℂ :=
  berryCurvatureC F.P k

/-- Real Berry curvature of a smooth projector family. -/
def SmoothProjectorFamily.curvature {n : ℕ} (F : SmoothProjectorFamily n) (k : Torus2) : ℝ :=
  berryCurvature F.P k

theorem matrixPartialX_conjTranspose_eq {n : ℕ}
    {P : Torus2 → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k, (P k)ᴴ = P k) (k : Torus2) :
    (matrixPartialX P k)ᴴ = matrixPartialX P k := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [matrixPartialX_apply]
  have hji : ∀ t : ℝ, star (P (t, k.2) j i) = P (t, k.2) i j := by
    intro t
    have h := congrFun (congrFun (hP (t, k.2)) i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  calc
    star (deriv (fun t : ℝ => P (t, k.2) j i) k.1)
        = deriv (fun t : ℝ => star (P (t, k.2) j i)) k.1 := by
          rw [deriv.star]
    _ = deriv (fun t : ℝ => P (t, k.2) i j) k.1 := by
          congr 1
          funext t
          exact hji t

theorem matrixPartialY_conjTranspose_eq {n : ℕ}
    {P : Torus2 → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k, (P k)ᴴ = P k) (k : Torus2) :
    (matrixPartialY P k)ᴴ = matrixPartialY P k := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [matrixPartialY_apply]
  have hji : ∀ t : ℝ, star (P (k.1, t) j i) = P (k.1, t) i j := by
    intro t
    have h := congrFun (congrFun (hP (k.1, t)) i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  calc
    star (deriv (fun t : ℝ => P (k.1, t) j i) k.2)
        = deriv (fun t : ℝ => star (P (k.1, t) j i)) k.2 := by
          rw [deriv.star]
    _ = deriv (fun t : ℝ => P (k.1, t) i j) k.2 := by
          congr 1
          funext t
          exact hji t

/-- The trace of `P [A, B]` is purely imaginary when `P, A, B` are Hermitian. -/
theorem trace_projector_commutator_star_neg {n : ℕ}
    (P A B : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ = P) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    star (Matrix.trace (P * (A * B - B * A))) =
      - Matrix.trace (P * (A * B - B * A)) := by
  have hM : (P * (A * B - B * A))ᴴ = -(A * B - B * A) * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hP, hA, hB]
    noncomm_ring
  calc
    star (Matrix.trace (P * (A * B - B * A)))
        = Matrix.trace ((P * (A * B - B * A))ᴴ) :=
          (Matrix.trace_conjTranspose (P * (A * B - B * A))).symm
    _ = Matrix.trace (-(A * B - B * A) * P) := by rw [hM]
    _ = - Matrix.trace ((A * B - B * A) * P) := by
          rw [Matrix.neg_mul, Matrix.trace_neg]
    _ = - Matrix.trace (P * (A * B - B * A)) := by
          rw [Matrix.trace_mul_comm]

/-- Complex projector Berry curvature is real (self-adjoint) for Hermitian data. -/
theorem berryCurvatureComplex_star {n : ℕ}
    (P A B : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ = P) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    star (berryCurvatureComplex P A B) = berryCurvatureComplex P A B := by
  unfold berryCurvatureComplex
  have hT := trace_projector_commutator_star_neg P A B hP hA hB
  simp [star_mul, hT, mul_comm]

theorem berryCurvatureComplex_im_eq_zero {n : ℕ}
    (P A B : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ = P) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (berryCurvatureComplex P A B).im = 0 := by
  have hstar := berryCurvatureComplex_star P A B hP hA hB
  exact Complex.conj_eq_iff_im.mp hstar

theorem SmoothProjectorFamily.curvatureC_im_eq_zero {n : ℕ}
    (F : SmoothProjectorFamily n) (k : Torus2) :
    (F.curvatureC k).im = 0 := by
  unfold SmoothProjectorFamily.curvatureC berryCurvatureC
  exact berryCurvatureComplex_im_eq_zero _ _ _
    (F.hermitian k) (matrixPartialX_conjTranspose_eq F.hermitian k)
    (matrixPartialY_conjTranspose_eq F.hermitian k)

/-- Constant-unitary conjugation of all matrix data. -/
def conjugateUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U * M * Uᴴ

/-- Projector Berry curvature is invariant under a constant unitary basis change. -/
theorem berryCurvatureComplex_conjugateUnitary {n : ℕ}
    (U P A B : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    berryCurvatureComplex (conjugateUnitary U P)
      (conjugateUnitary U A) (conjugateUnitary U B) =
      berryCurvatureComplex P A B := by
  unfold berryCurvatureComplex conjugateUnitary
  have hAB : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    intro X Y
    rw [Matrix.mul_assoc (U * X) Uᴴ (U * Y * Uᴴ)]
    rw [← Matrix.mul_assoc Uᴴ (U * Y) Uᴴ]
    rw [← Matrix.mul_assoc Uᴴ U Y]
    rw [hU, Matrix.one_mul]
    rw [← Matrix.mul_assoc (U * X) Y Uᴴ]
    rw [Matrix.mul_assoc U X Y]
  have hsub : U * (A * B) * Uᴴ - U * (B * A) * Uᴴ =
      U * (A * B - B * A) * Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hcore :
      (U * P * Uᴴ) * ((U * A * Uᴴ) * (U * B * Uᴴ) - (U * B * Uᴴ) * (U * A * Uᴴ)) =
        U * (P * (A * B - B * A)) * Uᴴ := by
    rw [hAB A B, hAB B A, hsub, hAB P (A * B - B * A)]
  rw [hcore]
  congr 1
  rw [Matrix.trace_mul_comm (U * (P * (A * B - B * A))) Uᴴ]
  rw [← Matrix.mul_assoc Uᴴ U (P * (A * B - B * A))]
  rw [hU, Matrix.one_mul]

/-! ## 3. Normalized state Berry connection and local `U(1)` gauge invariance -/

/-- Hermitian inner product on `Fin n → ℂ` with the physics convention
`⟨u, v⟩ = ∑ i, conj (u i) * v i`. -/
def stateInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i, star (u i) * v i

/-- Entrywise first partial derivative of a state family. -/
def statePartialX {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : Fin n → ℂ :=
  fun i => deriv (fun t : ℝ => u (t, k.2) i) k.1

/-- Entrywise second partial derivative of a state family. -/
def statePartialY {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : Fin n → ℂ :=
  fun i => deriv (fun t : ℝ => u (k.1, t) i) k.2

@[simp] theorem statePartialX_apply {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) (i : Fin n) :
    statePartialX u k i = deriv (fun t : ℝ => u (t, k.2) i) k.1 := rfl

@[simp] theorem statePartialY_apply {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) (i : Fin n) :
    statePartialY u k i = deriv (fun t : ℝ => u (k.1, t) i) k.2 := rfl

/-- Complex Berry connection in the first reciprocal direction:
`A_x = -i ⟨u, ∂_x u⟩`. -/
def berryConnectionX {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : ℂ :=
  -Complex.I * stateInner (u k) (statePartialX u k)

/-- Complex Berry connection in the second reciprocal direction. -/
def berryConnectionY {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : ℂ :=
  -Complex.I * stateInner (u k) (statePartialY u k)

/-- Local `U(1)` phase reparametrization `u'(k) = exp (i θ(k)) u(k)`. -/
def phaseGauge {n : ℕ} (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ) (k : Torus2) :
    Fin n → ℂ :=
  fun i => Complex.exp (Complex.I * (θ k : ℂ)) * u k i

lemma slice_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} (hf : Differentiable ℝ f) (k : Torus2) :
    DifferentiableAt ℝ (fun t : ℝ => f (t, k.2)) k.1 := by
  have hslice : DifferentiableAt ℝ (fun t : ℝ => (t, k.2)) k.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact (hf (k.1, k.2)).comp k.1 hslice

lemma slice_differentiableAt_y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} (hf : Differentiable ℝ f) (k : Torus2) :
    DifferentiableAt ℝ (fun t : ℝ => f (k.1, t)) k.2 := by
  have hslice : DifferentiableAt ℝ (fun t : ℝ => (k.1, t)) k.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact (hf (k.1, k.2)).comp k.2 hslice

lemma statePartialX_phaseGauge {n : ℕ}
    (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (hθ : Differentiable ℝ θ) (hu : ∀ i, Differentiable ℝ (fun k => u k i))
    (k : Torus2) (i : Fin n) :
    statePartialX (phaseGauge θ u) k i =
      Complex.exp (Complex.I * (θ k : ℂ)) *
        (statePartialX u k i +
          Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) * u k i) := by
  let θx : ℝ := PartialX (E := ℝ) θ k
  have hθx : HasDerivAt (fun t : ℝ => θ (t, k.2)) θx k.1 := by
    have h := (slice_differentiableAt hθ k).hasDerivAt
    exact h
  have hθcx : HasDerivAt (fun t : ℝ => (θ (t, k.2) : ℂ)) (θx : ℂ) k.1 :=
    hθx.ofReal_comp
  have harg : HasDerivAt (fun t : ℝ => Complex.I * (θ (t, k.2) : ℂ))
      (Complex.I * (θx : ℂ)) k.1 :=
    hθcx.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (θ (t, k.2) : ℂ)))
      (Complex.exp (Complex.I * (θ k : ℂ)) * (Complex.I * (θx : ℂ))) k.1 :=
    harg.cexp
  have hux : HasDerivAt (fun t : ℝ => u (t, k.2) i) (statePartialX u k i) k.1 :=
    (slice_differentiableAt (hu i) k).hasDerivAt
  have hmul := hexp.mul hux
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (θ (t, k.2) : ℂ))) *
      (fun t : ℝ => u (t, k.2) i) =
      fun t : ℝ => Complex.exp (Complex.I * (θ (t, k.2) : ℂ)) * u (t, k.2) i := by
    funext t
    rfl
  rw [hfun] at hmul
  have hderiv : deriv (fun t : ℝ => phaseGauge θ u (t, k.2) i) k.1 =
      Complex.exp (Complex.I * (θ k : ℂ)) * (Complex.I * (θx : ℂ)) * u k i +
      Complex.exp (Complex.I * (θ k : ℂ)) * statePartialX u k i := by
    simpa [phaseGauge, mul_assoc] using hmul.deriv
  unfold statePartialX
  change deriv (fun t : ℝ => phaseGauge θ u (t, k.2) i) k.1 = _
  rw [hderiv]
  simp only [statePartialX, θx]
  ring

lemma statePartialY_phaseGauge {n : ℕ}
    (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (hθ : Differentiable ℝ θ) (hu : ∀ i, Differentiable ℝ (fun k => u k i))
    (k : Torus2) (i : Fin n) :
    statePartialY (phaseGauge θ u) k i =
      Complex.exp (Complex.I * (θ k : ℂ)) *
        (statePartialY u k i +
          Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) * u k i) := by
  let θy : ℝ := PartialY (E := ℝ) θ k
  have hθy : HasDerivAt (fun t : ℝ => θ (k.1, t)) θy k.2 := by
    have h := (slice_differentiableAt_y hθ k).hasDerivAt
    exact h
  have hθcy : HasDerivAt (fun t : ℝ => (θ (k.1, t) : ℂ)) (θy : ℂ) k.2 :=
    hθy.ofReal_comp
  have harg : HasDerivAt (fun t : ℝ => Complex.I * (θ (k.1, t) : ℂ))
      (Complex.I * (θy : ℂ)) k.2 :=
    hθcy.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (θ (k.1, t) : ℂ)))
      (Complex.exp (Complex.I * (θ k : ℂ)) * (Complex.I * (θy : ℂ))) k.2 :=
    harg.cexp
  have huy : HasDerivAt (fun t : ℝ => u (k.1, t) i) (statePartialY u k i) k.2 :=
    (slice_differentiableAt_y (hu i) k).hasDerivAt
  have hmul := hexp.mul huy
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (θ (k.1, t) : ℂ))) *
      (fun t : ℝ => u (k.1, t) i) =
      fun t : ℝ => Complex.exp (Complex.I * (θ (k.1, t) : ℂ)) * u (k.1, t) i := by
    funext t
    rfl
  rw [hfun] at hmul
  have hderiv : deriv (fun t : ℝ => phaseGauge θ u (k.1, t) i) k.2 =
      Complex.exp (Complex.I * (θ k : ℂ)) * (Complex.I * (θy : ℂ)) * u k i +
      Complex.exp (Complex.I * (θ k : ℂ)) * statePartialY u k i := by
    simpa [phaseGauge, mul_assoc] using hmul.deriv
  unfold statePartialY
  change deriv (fun t : ℝ => phaseGauge θ u (k.1, t) i) k.2 = _
  rw [hderiv]
  simp only [statePartialY, θy]
  ring

lemma exp_I_mul_conj_mul_self (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp]
  simp

lemma berryConnectionX_phaseGauge {n : ℕ}
    (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (hθ : Differentiable ℝ θ) (hu : ∀ i, Differentiable ℝ (fun k => u k i))
    (hnorm : ∀ k, stateInner (u k) (u k) = 1) (k : Torus2) :
    berryConnectionX (phaseGauge θ u) k =
      berryConnectionX u k + ((PartialX (E := ℝ) θ k : ℝ) : ℂ) := by
  have hsum : stateInner (phaseGauge θ u k) (statePartialX (phaseGauge θ u) k) =
      stateInner (u k) (statePartialX u k) +
        Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) := by
    have hnorm' : ∑ i, star (u k i) * u k i = 1 := by
      simpa [stateInner] using hnorm k
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        star (phaseGauge θ u k i) * statePartialX (phaseGauge θ u) k i =
          star (u k i) * statePartialX u k i +
            (Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i) := by
      intro i hi
      rw [statePartialX_phaseGauge θ u hθ hu k i]
      simp only [phaseGauge]
      rw [star_mul]
      have hcancel : star (Complex.exp (Complex.I * (θ k : ℂ))) *
          Complex.exp (Complex.I * (θ k : ℂ)) = 1 := exp_I_mul_conj_mul_self (θ k)
      calc
        star (u k i) * star (Complex.exp (Complex.I * (θ k : ℂ))) *
            (Complex.exp (Complex.I * (θ k : ℂ)) *
              (statePartialX u k i + Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) * u k i))
            = (star (Complex.exp (Complex.I * (θ k : ℂ))) *
                Complex.exp (Complex.I * (θ k : ℂ))) *
              (star (u k i) * (statePartialX u k i +
                Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) * u k i)) := by ring
        _ = star (u k i) * (statePartialX u k i +
              Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) * u k i) := by
              rw [hcancel, one_mul]
        _ = star (u k i) * statePartialX u k i +
              (Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i) := by
              ring
    calc
      stateInner (phaseGauge θ u k) (statePartialX (phaseGauge θ u) k)
          = ∑ i, star (phaseGauge θ u k i) * statePartialX (phaseGauge θ u) k i := rfl
      _ = ∑ i, (star (u k i) * statePartialX u k i +
            (Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i)) :=
            Finset.sum_congr rfl hterm
      _ = (∑ i, star (u k i) * statePartialX u k i) +
            (Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ)) *
              (∑ i, star (u k i) * u k i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = stateInner (u k) (statePartialX u k) +
            Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ) := by
            rw [hnorm']
            simp [stateInner, mul_one]
  unfold berryConnectionX
  rw [hsum]
  have hI : -Complex.I * (Complex.I * ((PartialX (E := ℝ) θ k : ℝ) : ℂ)) =
      ((PartialX (E := ℝ) θ k : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]
    simp
  rw [mul_add, hI]

lemma berryConnectionY_phaseGauge {n : ℕ}
    (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (hθ : Differentiable ℝ θ) (hu : ∀ i, Differentiable ℝ (fun k => u k i))
    (hnorm : ∀ k, stateInner (u k) (u k) = 1) (k : Torus2) :
    berryConnectionY (phaseGauge θ u) k =
      berryConnectionY u k + ((PartialY (E := ℝ) θ k : ℝ) : ℂ) := by
  have hsum : stateInner (phaseGauge θ u k) (statePartialY (phaseGauge θ u) k) =
      stateInner (u k) (statePartialY u k) +
        Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) := by
    have hnorm' : ∑ i, star (u k i) * u k i = 1 := by
      simpa [stateInner] using hnorm k
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        star (phaseGauge θ u k i) * statePartialY (phaseGauge θ u) k i =
          star (u k i) * statePartialY u k i +
            (Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i) := by
      intro i hi
      rw [statePartialY_phaseGauge θ u hθ hu k i]
      simp only [phaseGauge]
      rw [star_mul]
      have hcancel : star (Complex.exp (Complex.I * (θ k : ℂ))) *
          Complex.exp (Complex.I * (θ k : ℂ)) = 1 := exp_I_mul_conj_mul_self (θ k)
      calc
        star (u k i) * star (Complex.exp (Complex.I * (θ k : ℂ))) *
            (Complex.exp (Complex.I * (θ k : ℂ)) *
              (statePartialY u k i + Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) * u k i))
            = (star (Complex.exp (Complex.I * (θ k : ℂ))) *
                Complex.exp (Complex.I * (θ k : ℂ))) *
              (star (u k i) * (statePartialY u k i +
                Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) * u k i)) := by ring
        _ = star (u k i) * (statePartialY u k i +
              Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) * u k i) := by
              rw [hcancel, one_mul]
        _ = star (u k i) * statePartialY u k i +
              (Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i) := by
              ring
    calc
      stateInner (phaseGauge θ u k) (statePartialY (phaseGauge θ u) k)
          = ∑ i, star (phaseGauge θ u k i) * statePartialY (phaseGauge θ u) k i := rfl
      _ = ∑ i, (star (u k i) * statePartialY u k i +
            (Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ)) * (star (u k i) * u k i)) :=
            Finset.sum_congr rfl hterm
      _ = (∑ i, star (u k i) * statePartialY u k i) +
            (Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ)) *
              (∑ i, star (u k i) * u k i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = stateInner (u k) (statePartialY u k) +
            Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ) := by
            rw [hnorm']
            simp [stateInner, mul_one]
  unfold berryConnectionY
  rw [hsum]
  have hI : -Complex.I * (Complex.I * ((PartialY (E := ℝ) θ k : ℝ) : ℂ)) =
      ((PartialY (E := ℝ) θ k : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]
    simp
  rw [mul_add, hI]

/-- Rank-one spectral projector `P = |u⟩⟨u|` of a normalized state. -/
def stateProjector {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => u k i * star (u k j)

@[simp] theorem stateProjector_apply {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2)
    (i j : Fin n) : stateProjector u k i j = u k i * star (u k j) := rfl

/-- The rank-one projector is unchanged by a local `U(1)` phase reparametrization. -/
theorem stateProjector_phaseGauge {n : ℕ} (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (k : Torus2) : stateProjector (phaseGauge θ u) k = stateProjector u k := by
  ext i j
  simp only [stateProjector_apply, phaseGauge, star_mul]
  have hcancel : Complex.exp (Complex.I * (θ k : ℂ)) *
      star (Complex.exp (Complex.I * (θ k : ℂ))) = 1 := by
    rw [mul_comm]
    exact exp_I_mul_conj_mul_self (θ k)
  calc
    Complex.exp (Complex.I * (θ k : ℂ)) * u k i *
        (star (u k j) * star (Complex.exp (Complex.I * (θ k : ℂ))))
        = (Complex.exp (Complex.I * (θ k : ℂ)) *
            star (Complex.exp (Complex.I * (θ k : ℂ)))) * (u k i * star (u k j)) := by ring
    _ = u k i * star (u k j) := by rw [hcancel, one_mul]

theorem stateProjector_phaseGauge_fun {n : ℕ} (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ) :
    stateProjector (phaseGauge θ u) = stateProjector u := by
  funext k
  exact stateProjector_phaseGauge θ u k

theorem stateProjector_hermitian {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) :
    (stateProjector u k)ᴴ = stateProjector u k := by
  ext i j
  simp [Matrix.conjTranspose_apply, stateProjector_apply, mul_comm]

theorem stateProjector_idempotent {n : ℕ} (u : Torus2 → Fin n → ℂ)
    (hnorm : ∀ k, stateInner (u k) (u k) = 1) (k : Torus2) :
    stateProjector u k * stateProjector u k = stateProjector u k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stateProjector_apply]
  have hsum : ∑ x : Fin n, u k i * star (u k x) * (u k x * star (u k j)) =
      u k i * (∑ x : Fin n, star (u k x) * u k x) * star (u k j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsum]
  have hnorm' : ∑ x : Fin n, star (u k x) * u k x = 1 := by
    simpa [stateInner] using hnorm k
  rw [hnorm', mul_one]

/-- Complex Berry curvature of the rank-one state projector. -/
def stateCurvatureC {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : ℂ :=
  berryCurvatureC (stateProjector u) k

/-- Real Berry curvature of the rank-one state projector. -/
def stateCurvature {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) : ℝ :=
  (stateCurvatureC u k).re

/-- The state Berry curvature is invariant under local `U(1)` phase changes. -/
theorem stateCurvatureC_phaseGauge {n : ℕ} (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (k : Torus2) : stateCurvatureC (phaseGauge θ u) k = stateCurvatureC u k := by
  unfold stateCurvatureC
  rw [stateProjector_phaseGauge_fun]

theorem stateCurvature_phaseGauge {n : ℕ} (θ : Torus2 → ℝ) (u : Torus2 → Fin n → ℂ)
    (k : Torus2) : stateCurvature (phaseGauge θ u) k = stateCurvature u k := by
  unfold stateCurvature
  rw [stateCurvatureC_phaseGauge]

theorem stateCurvatureC_im_eq_zero {n : ℕ} (u : Torus2 → Fin n → ℂ) (k : Torus2) :
    (stateCurvatureC u k).im = 0 := by
  unfold stateCurvatureC berryCurvatureC
  exact berryCurvatureComplex_im_eq_zero _ _ _
    (stateProjector_hermitian u k)
    (matrixPartialX_conjTranspose_eq (stateProjector_hermitian u) k)
    (matrixPartialY_conjTranspose_eq (stateProjector_hermitian u) k)

/-! ## 4. Time reversal and the smooth torus Chern integral -/

/-- Entrywise complex conjugation of a matrix.  This is the spinless
time-reversal action `T M T⁻¹ = conj M` used in the two-band TR model. -/
def matrixConj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (starRingEnd ℂ)

@[simp] theorem matrixConj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    matrixConj M i j = star (M i j) := rfl

theorem matrixConj_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixConj (A * B) = matrixConj A * matrixConj B := by
  unfold matrixConj
  rw [Matrix.map_mul]

theorem matrixConj_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixConj (A - B) = matrixConj A - matrixConj B := by
  ext i j
  simp [matrixConj]

theorem matrixConj_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixConj (-A) = -matrixConj A := by
  ext i j
  simp [matrixConj]

theorem trace_map_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map (starRingEnd ℂ)).trace = star A.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp [Matrix.diag]

theorem matrixPartialX_neg {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) :
    matrixPartialX (fun x => matrixConj (P (-x.1, -x.2))) k =
      - matrixConj (matrixPartialX P (-k.1, -k.2)) := by
  ext i j
  simp only [matrixPartialX, Matrix.of_apply, matrixConj_apply, Matrix.neg_apply]
  rw [deriv.star]
  have hcomp : deriv (fun t : ℝ => P (-t, -k.2) i j) k.1 =
      - deriv (fun s : ℝ => P (s, -k.2) i j) (-k.1) := by
    have h := deriv_comp_neg (f := fun s : ℝ => P (s, -k.2) i j) (x := k.1)
    simpa using h
  rw [hcomp]
  simp

theorem matrixPartialY_neg {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) :
    matrixPartialY (fun x => matrixConj (P (-x.1, -x.2))) k =
      - matrixConj (matrixPartialY P (-k.1, -k.2)) := by
  ext i j
  simp only [matrixPartialY, Matrix.of_apply, matrixConj_apply, Matrix.neg_apply]
  rw [deriv.star]
  have hcomp : deriv (fun t : ℝ => P (-k.1, -t) i j) k.2 =
      - deriv (fun s : ℝ => P (-k.1, s) i j) (-k.2) := by
    have h := deriv_comp_neg (f := fun s : ℝ => P (-k.1, s) i j) (x := k.2)
    simpa using h
  rw [hcomp]
  simp

theorem berryCurvatureComplex_matrixConj_neg {n : ℕ}
    (P A B : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ = P) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    berryCurvatureComplex (matrixConj P) (-matrixConj A) (-matrixConj B) =
      - berryCurvatureComplex P A B := by
  unfold berryCurvatureComplex
  have hcore : matrixConj P *
      ((-matrixConj A) * (-matrixConj B) - (-matrixConj B) * (-matrixConj A)) =
      matrixConj (P * (A * B - B * A)) := by
    rw [matrixConj_mul, matrixConj_sub, matrixConj_mul, matrixConj_mul]
    noncomm_ring
  rw [hcore]
  have htr : (matrixConj (P * (A * B - B * A))).trace =
      star (Matrix.trace (P * (A * B - B * A))) := trace_map_star _
  rw [htr]
  have hT := trace_projector_commutator_star_neg P A B hP hA hB
  rw [hT]
  simp only [mul_neg, neg_mul, neg_neg]

/-- Spinless time reversal symmetry of a projector family:
`P(-k) = conj P(k)`. -/
def TimeReversalSymmetric {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k : Torus2, P (-k.1, -k.2) = matrixConj (P k)

theorem TimeReversalSymmetric.apply_neg {n : ℕ}
    {P : Torus2 → Matrix (Fin n) (Fin n) ℂ} (hT : TimeReversalSymmetric P) (k : Torus2) :
    P k = matrixConj (P (-k.1, -k.2)) := by
  have h := hT (-k.1, -k.2)
  simpa using h

theorem matrixConj_apply_star {n : ℕ} (P : Torus2 → Matrix (Fin n) (Fin n) ℂ) (k : Torus2) :
    matrixConj (P (-k.1, -k.2)) = (fun x => matrixConj (P (-x.1, -x.2))) k := rfl

theorem SmoothProjectorFamily.curvatureC_timeReversal {n : ℕ}
    (F : SmoothProjectorFamily n) (hT : TimeReversalSymmetric F.P) (k : Torus2) :
    F.curvatureC k = - F.curvatureC (-k.1, -k.2) := by
  unfold SmoothProjectorFamily.curvatureC berryCurvatureC
  have hPk : F.P k = matrixConj (F.P (-k.1, -k.2)) := TimeReversalSymmetric.apply_neg hT k
  have hfun : F.P = fun x => matrixConj (F.P (-x.1, -x.2)) := by
    funext x
    exact TimeReversalSymmetric.apply_neg hT x
  have hPx : matrixPartialX F.P k =
      - matrixConj (matrixPartialX F.P (-k.1, -k.2)) := by
    conv_lhs => rw [hfun]
    exact matrixPartialX_neg F.P k
  have hPy : matrixPartialY F.P k =
      - matrixConj (matrixPartialY F.P (-k.1, -k.2)) := by
    conv_lhs => rw [hfun]
    exact matrixPartialY_neg F.P k
  rw [hPk, hPx, hPy]
  exact berryCurvatureComplex_matrixConj_neg _ _ _
    (F.hermitian (-k.1, -k.2))
    (matrixPartialX_conjTranspose_eq F.hermitian (-k.1, -k.2))
    (matrixPartialY_conjTranspose_eq F.hermitian (-k.1, -k.2))

theorem SmoothProjectorFamily.curvature_timeReversal {n : ℕ}
    (F : SmoothProjectorFamily n) (hT : TimeReversalSymmetric F.P) (k : Torus2) :
    F.curvature k = - F.curvature (-k.1, -k.2) := by
  have h := congrArg Complex.re (F.curvatureC_timeReversal hT k)
  simpa [SmoothProjectorFamily.curvature, SmoothProjectorFamily.curvatureC,
    berryCurvature] using h

/-- Two-dimensional Brillouin-torus integral over `[-π, π]²`. -/
def torusIntegral (f : Torus2 → ℝ) : ℝ :=
  ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, f (x, y)

theorem torusIntegral_neg_eq (f : Torus2 → ℝ) :
    torusIntegral (fun k : Torus2 => f (-k.1, -k.2)) = torusIntegral f := by
  unfold torusIntegral
  have hinner : ∀ x : ℝ,
      (∫ y in (-Real.pi)..Real.pi, f (-x, -y)) =
        ∫ y in (-Real.pi)..Real.pi, f (-x, y) := by
    intro x
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun y : ℝ => f (-x, y))
    simpa using h
  simp_rw [hinner]
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (f := fun x : ℝ => ∫ y in (-Real.pi)..Real.pi, f (x, y))
  simpa using h

theorem torusIntegral_odd_eq_zero (f : Torus2 → ℝ)
    (hodd : ∀ k : Torus2, f (-k.1, -k.2) = -f k) :
    torusIntegral f = 0 := by
  have h1 := torusIntegral_neg_eq f
  have h2 : torusIntegral (fun k : Torus2 => f (-k.1, -k.2)) = - torusIntegral f := by
    have hfun : (fun k : Torus2 => f (-k.1, -k.2)) = fun k : Torus2 => -f k := funext hodd
    rw [hfun]
    simp only [torusIntegral, intervalIntegral.integral_neg]
  linarith

/-- Chern number obtained from the smooth torus Berry-curvature integral. -/
def SmoothProjectorFamily.chernNumber {n : ℕ} (F : SmoothProjectorFamily n) : ℝ :=
  torusIntegral F.curvature / (2 * Real.pi)

theorem SmoothProjectorFamily.chernNumber_eq_zero_of_timeReversal {n : ℕ}
    (F : SmoothProjectorFamily n) (hT : TimeReversalSymmetric F.P) :
    F.chernNumber = 0 := by
  unfold SmoothProjectorFamily.chernNumber
  have hodd : ∀ k : Torus2, F.curvature (-k.1, -k.2) = -F.curvature k := by
    intro k
    have h := F.curvature_timeReversal hT k
    linarith
  have hzero := torusIntegral_odd_eq_zero F.curvature hodd
  rw [hzero]
  simp

end InfoGeometry.CondensedMatter.SuperTBMBerryChern
