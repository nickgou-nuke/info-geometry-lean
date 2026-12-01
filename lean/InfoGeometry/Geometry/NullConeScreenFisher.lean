/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.QuantumContext.PetzDataProcessingMonotonicity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unit-determinant screen shapes and the matrix Fisher metric

This module connects the real symmetric-cone metric owned by
`InfoGeometry.Architecture.MatrixSymmetricCone` to the full two-parameter
unit-determinant positive-definite matrix chart
`Q(x,y) = y⁻¹ [[1,x],[x,x²+y²]]`, for `y > 0`.

The inverse is certified as both a left and a right matrix inverse, and the
tangent map is the actual Fréchet derivative. Pulling back the existing
matrix trace metric gives `(dx dx' + dy dy') / y²`. The logarithmic change of
coordinates `(z₁,z₂) ↦ (z₂, exp (-z₁))` then gives
`dz₁ dz₁' + exp (2*z₁) dz₂ dz₂'`.

The carrier is the native real `Fin 2` matrix space, including its off-diagonal
entries. These results concern this concrete shape chart and its metric;
they do not construct gravitational evolution, a phase-space quotient,
quantization, or a global homogeneous-space identification.
-/

noncomputable section

namespace InfoGeometry.Geometry.NullConeScreenFisher

open Matrix
open InfoGeometry.Architecture.MatrixSymmetricCone
open scoped Matrix.Norms.Elementwise

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The unit-determinant shape chart, written so its entries have simple derivatives. -/
def screenMatrix (p : ℝ × ℝ) : Mat2 :=
  !![p.2⁻¹, p.1 * p.2⁻¹;
     p.1 * p.2⁻¹, p.1 ^ 2 * p.2⁻¹ + p.2]

/-- The explicit inverse of the screen shape when the height is nonzero. -/
def screenInverse (p : ℝ × ℝ) : Mat2 :=
  !![p.1 ^ 2 * p.2⁻¹ + p.2, -(p.1 * p.2⁻¹);
     -(p.1 * p.2⁻¹), p.2⁻¹]

theorem screenMatrix_eq_scaled (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    screenMatrix p = p.2⁻¹ • !![1, p.1; p.1, p.1 ^ 2 + p.2 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [screenMatrix] <;> field_simp [hy]

theorem screenMatrix_isSymm (p : ℝ × ℝ) : (screenMatrix p).IsSymm := by
  change (screenMatrix p)ᵀ = screenMatrix p
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem screenMatrix_isHermitian (p : ℝ × ℝ) :
    (screenMatrix p).IsHermitian := by
  change (screenMatrix p)ᴴ = screenMatrix p
  ext i j
  fin_cases i <;> fin_cases j <;> simp [screenMatrix, Matrix.conjTranspose_apply]

theorem screenMatrix_det (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    (screenMatrix p).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [screenMatrix]
  field_simp [hy]
  ring

theorem screenInverse_mul_screenMatrix (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    screenInverse p * screenMatrix p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [screenInverse, screenMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hy] <;> ring

theorem screenMatrix_mul_screenInverse (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    screenMatrix p * screenInverse p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [screenInverse, screenMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hy] <;> ring

/-- The explicit inverse agrees with Mathlib's nonsingular matrix inverse. -/
theorem screenMatrix_inv (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    (screenMatrix p)⁻¹ = screenInverse p :=
  Matrix.inv_eq_left_inv (screenInverse_mul_screenMatrix p hy)

/-- Completing the square in the actual matrix quadratic form. -/
theorem screenMatrix_quadratic (p : ℝ × ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (screenMatrix p *ᵥ v) =
      (v 0 + p.1 * v 1) ^ 2 / p.2 + p.2 * (v 1) ^ 2 := by
  simp [screenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-- Positive height gives native matrix positive definiteness. -/
theorem screenMatrix_posDef (p : ℝ × ℝ) (hy : 0 < p.2) :
    (screenMatrix p).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (screenMatrix_isHermitian p)
  intro v hv
  rw [screenMatrix_quadratic]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact hv1
    simpa [hv1] using div_pos (sq_pos_of_ne_zero hv0) hy
  · have hfirst : 0 ≤ (v 0 + p.1 * v 1) ^ 2 / p.2 :=
      div_nonneg (sq_nonneg _) hy.le
    exact add_pos_of_nonneg_of_pos hfirst (mul_pos hy (sq_pos_of_ne_zero hv1))

/-- Two positive-height screen shapes do not commute on the real matrix carrier. -/
theorem screenMatrix_noncommutative :
    screenMatrix (0, 2) * screenMatrix (1, 1) ≠
      screenMatrix (1, 1) * screenMatrix (0, 2) := by
  intro h
  have h01 := congrArg (fun M : Mat2 => M 0 1) h
  norm_num [screenMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The full real `2 × 2` matrix carrier is noncommutative. This is the existing
owner `InfoGeometry.QuantumContext.mat2_real_noncomm`; the explicit screen
witnesses are recorded separately in `screenMatrix_noncommutative`. -/
theorem exists_noncommuting_screen_matrices :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.QuantumContext.mat2_real_noncomm

/-- A continuous linear matrix map; the next theorem identifies it with the derivative. -/
def screenDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Mat2 :=
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dy := ContinuousLinearMap.snd ℝ ℝ ℝ
  let di := (-(p.2 ^ 2)⁻¹) • dy
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j =>
      (!![di, p.1 • di + p.2⁻¹ • dx;
          p.1 • di + p.2⁻¹ • dx,
          p.1 ^ 2 • di + p.2⁻¹ • ((2 * p.1) • dx) + dy] :
        Matrix (Fin 2) (Fin 2) ((ℝ × ℝ) →L[ℝ] ℝ)) i j

theorem hasFDerivAt_screenMatrix (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    HasFDerivAt screenMatrix (screenDerivative p) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy' : HasFDerivAt (fun q : ℝ × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hi : HasFDerivAt (fun q : ℝ × ℝ => q.2⁻¹)
      ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_inv hy).comp_hasFDerivAt p hy'
  unfold screenMatrix screenDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  apply hasFDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa using hi
  · simpa using hx.fun_mul hi
  · simpa using hx.fun_mul hi
  · simpa [two_smul, two_mul] using ((hx.pow 2).fun_mul hi).fun_add hy'

/-- The matrix entries of the actual tangent map. -/
theorem screenDerivative_apply (p u : ℝ × ℝ) :
    screenDerivative p u =
      !![-u.2 / p.2 ^ 2, u.1 / p.2 - p.1 * u.2 / p.2 ^ 2;
         u.1 / p.2 - p.1 * u.2 / p.2 ^ 2,
         2 * p.1 * u.1 / p.2 + (1 - p.1 ^ 2 / p.2 ^ 2) * u.2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (-(p.2 ^ 2)⁻¹) * u.2 = -u.2 / p.2 ^ 2
    simp only [div_eq_mul_inv]
    ring
  · change p.1 * ((-(p.2 ^ 2)⁻¹) * u.2) + p.2⁻¹ * u.1 =
      u.1 / p.2 - p.1 * u.2 / p.2 ^ 2
    simp only [div_eq_mul_inv]
    ring
  · change p.1 * ((-(p.2 ^ 2)⁻¹) * u.2) + p.2⁻¹ * u.1 =
      u.1 / p.2 - p.1 * u.2 / p.2 ^ 2
    simp only [div_eq_mul_inv]
    ring
  · change p.1 ^ 2 * ((-(p.2 ^ 2)⁻¹) * u.2) +
        p.2⁻¹ * ((2 * p.1) * u.1) + u.2 =
      2 * p.1 * u.1 / p.2 + (1 - p.1 ^ 2 / p.2 ^ 2) * u.2
    simp only [div_eq_mul_inv]
    ring

theorem fderiv_screenMatrix (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    fderiv ℝ screenMatrix p = screenDerivative p :=
  (hasFDerivAt_screenMatrix p hy).fderiv

theorem screenDerivative_isSymm (p u : ℝ × ℝ) :
    (screenDerivative p u).IsSymm := by
  rw [screenDerivative_apply]
  change _ᵀ = _
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The shape tangent has zero logarithmic determinant variation. -/
theorem trace_screenInverse_mul_screenDerivative (p u : ℝ × ℝ) (hy : p.2 ≠ 0) :
    Matrix.trace (screenInverse p * screenDerivative p u) = 0 := by
  rw [screenDerivative_apply]
  simp [screenInverse, Matrix.trace, Fin.sum_univ_two]
  field_simp [hy]
  ring

/-- The full matrix Fisher metric pulls back to the upper-half-plane metric. -/
theorem fisherRaoMetric_screen_pullback (p u v : ℝ × ℝ) (hy : p.2 ≠ 0) :
    fisherRaoMetric (screenInverse p) (screenDerivative p u) (screenDerivative p v) =
      (u.1 * v.1 + u.2 * v.2) / p.2 ^ 2 := by
  rw [screenDerivative_apply, screenDerivative_apply]
  simp [fisherRaoMetric, screenInverse, Matrix.trace, Fin.sum_univ_two]
  field_simp [hy]
  ring

/-- The same pullback stated with native inverse and native Fréchet derivative. -/
theorem fisherRaoMetric_fderiv_screen_pullback (p u v : ℝ × ℝ) (hy : p.2 ≠ 0) :
    fisherRaoMetric (screenMatrix p)⁻¹
      (fderiv ℝ screenMatrix p u) (fderiv ℝ screenMatrix p v) =
      (u.1 * v.1 + u.2 * v.2) / p.2 ^ 2 := by
  rw [screenMatrix_inv p hy, fderiv_screenMatrix p hy]
  exact fisherRaoMetric_screen_pullback p u v hy

/-- Logarithmic coordinates for the positive height of a screen shape. -/
def logScreenCoordinates (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, Real.exp (-z.1))

theorem logScreenCoordinates_height_pos (z : ℝ × ℝ) :
    0 < (logScreenCoordinates z).2 := Real.exp_pos _

/-- The actual continuous linear derivative of the logarithmic coordinate change. -/
def logScreenDerivative (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.exp (-z.1) • -(ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem logScreenDerivative_apply (z u : ℝ × ℝ) :
    logScreenDerivative z u = (u.2, -Real.exp (-z.1) * u.1) := by
  simp [logScreenDerivative]

theorem hasFDerivAt_logScreenCoordinates (z : ℝ × ℝ) :
    HasFDerivAt logScreenCoordinates (logScreenDerivative z) z := by
  have hfirst : HasFDerivAt (fun q : ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  exact hsecond.prodMk hfirst.neg.exp

theorem hasFDerivAt_screenMatrix_logScreenCoordinates (z : ℝ × ℝ) :
    HasFDerivAt (fun q => screenMatrix (logScreenCoordinates q))
      ((screenDerivative (logScreenCoordinates z)).comp (logScreenDerivative z)) z :=
  (hasFDerivAt_screenMatrix (logScreenCoordinates z)
    (ne_of_gt (logScreenCoordinates_height_pos z))).comp z
      (hasFDerivAt_logScreenCoordinates z)

/-- In logarithmic screen coordinates the metric is `diag(1, exp (2*z₁))`. -/
theorem fisherRaoMetric_logScreen_pullback (z u v : ℝ × ℝ) :
    fisherRaoMetric (screenInverse (logScreenCoordinates z))
      (screenDerivative (logScreenCoordinates z) (logScreenDerivative z u))
      (screenDerivative (logScreenCoordinates z) (logScreenDerivative z v)) =
      u.1 * v.1 + Real.exp (2 * z.1) * u.2 * v.2 := by
  rw [fisherRaoMetric_screen_pullback _ _ _
    (ne_of_gt (logScreenCoordinates_height_pos z)),
    logScreenDerivative_apply, logScreenDerivative_apply]
  have hexp : Real.exp (2 * z.1) = Real.exp z.1 ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  simp only [logScreenCoordinates, Real.exp_neg, hexp]
  field_simp [Real.exp_ne_zero z.1]
  ring

/-- A native-inverse, native-derivative statement for the composed chart. -/
theorem fisherRaoMetric_fderiv_logScreen_pullback (z u v : ℝ × ℝ) :
    fisherRaoMetric (screenMatrix (logScreenCoordinates z))⁻¹
      (fderiv ℝ (fun q => screenMatrix (logScreenCoordinates q)) z u)
      (fderiv ℝ (fun q => screenMatrix (logScreenCoordinates q)) z v) =
      u.1 * v.1 + Real.exp (2 * z.1) * u.2 * v.2 := by
  rw [screenMatrix_inv _ (ne_of_gt (logScreenCoordinates_height_pos z)),
    (hasFDerivAt_screenMatrix_logScreenCoordinates z).fderiv]
  exact fisherRaoMetric_logScreen_pullback z u v

end InfoGeometry.Geometry.NullConeScreenFisher
