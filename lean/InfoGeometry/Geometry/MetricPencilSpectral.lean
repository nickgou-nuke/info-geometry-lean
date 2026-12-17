/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Relative matrix pencils and frame invariance

For a certified invertible reference matrix `P` and an arbitrary full matrix
`H`, the relative endomorphism is `P⁻¹ * H`. A common frame congruence
`(P, H) ↦ (C * P * Cᵀ, C * H * Cᵀ)` becomes similarity by `Cᵀ` on this
endomorphism. Consequently its native characteristic polynomial and native
algebra spectrum are frame invariant.

The ordered determinant factorization is
`det (P - z • H) = det P * det (1 - z • (P⁻¹ * H))`.
The eigenvalue pencil `μ • P - H` is treated separately, so a pencil parameter
is not silently identified with an eigenvalue or its reciprocal.

All matrices are unrestricted finite matrices. Matrix products are kept in
their given order; no commutation of `P`, `H`, or `C` is assumed. The coefficient
ring is commutative because these are ordinary determinants. In the real
specialization, transpose is the usual adjoint. Symmetry and positive
definiteness of the reference matrix are additional hypotheses in applications,
and are not claimed merely from its invertibility.
-/

noncomputable section

namespace InfoGeometry.Geometry.MetricPencilSpectral

open scoped Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Transpose of a native matrix unit, with both inverse identities proved. -/
def transposeUnit (C : (Matrix n n R)ˣ) : (Matrix n n R)ˣ where
  val := (C : Matrix n n R)ᵀ
  inv := (↑(C⁻¹) : Matrix n n R)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp] theorem transposeUnit_coe (C : (Matrix n n R)ˣ) :
    (transposeUnit C : Matrix n n R) = (C : Matrix n n R)ᵀ := rfl

@[simp] theorem transposeUnit_inv_coe (C : (Matrix n n R)ˣ) :
    (↑((transposeUnit C)⁻¹) : Matrix n n R) =
      (↑(C⁻¹) : Matrix n n R)ᵀ := rfl

/-- Simultaneous congruence of the invertible reference matrix. -/
def congruenceMetric (C P : (Matrix n n R)ˣ) : (Matrix n n R)ˣ :=
  C * P * transposeUnit C

/-- The same congruence on the unrestricted second matrix. -/
def congruenceMatrix (C : (Matrix n n R)ˣ) (H : Matrix n n R) : Matrix n n R :=
  (C : Matrix n n R) * H * (C : Matrix n n R)ᵀ

@[simp] theorem congruenceMetric_coe (C P : (Matrix n n R)ˣ) :
    (congruenceMetric C P : Matrix n n R) =
      (C : Matrix n n R) * (P : Matrix n n R) * (C : Matrix n n R)ᵀ := rfl

/-- The endomorphism obtained by raising with the certified reference inverse. -/
def relativeOperator (P : (Matrix n n R)ˣ) (H : Matrix n n R) : Matrix n n R :=
  (↑(P⁻¹) : Matrix n n R) * H

/-- The ordinary characteristic polynomial of the full relative operator. -/
def relativeCharpoly (P : (Matrix n n R)ˣ) (H : Matrix n n R) : Polynomial R :=
  (relativeOperator P H).charpoly

/-- Mathlib's native algebra spectrum of the full relative operator. -/
def relativeSpectrum (P : (Matrix n n R)ˣ) (H : Matrix n n R) : Set R :=
  spectrum R (relativeOperator P H)

/-- The determinant pencil with parameter multiplying `H`. -/
def metricPencil (P : (Matrix n n R)ˣ) (H : Matrix n n R) (z : R) :
    Matrix n n R :=
  (P : Matrix n n R) - z • H

/-- The eigenvalue pencil with parameter multiplying the reference matrix. -/
def spectralPencil (P : (Matrix n n R)ˣ) (H : Matrix n n R) (μ : R) :
    Matrix n n R :=
  μ • (P : Matrix n n R) - H

/-- The native unit inverse agrees with Mathlib's nonsingular matrix inverse. -/
theorem relativeOperator_eq_nonsing_inv (P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    relativeOperator P H = (P : Matrix n n R)⁻¹ * H := by
  simp only [relativeOperator, Matrix.coe_units_inv]

/-- Lowering the relative endomorphism recovers the original full matrix. -/
theorem metric_mul_relativeOperator (P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    (P : Matrix n n R) * relativeOperator P H = H := by
  simp only [relativeOperator, ← mul_assoc, Units.mul_inv, one_mul]

/-- Common congruence becomes similarity on the relative endomorphism. -/
theorem relativeOperator_congruence (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    relativeOperator (congruenceMetric C P) (congruenceMatrix C H) =
      (↑((transposeUnit C)⁻¹) : Matrix n n R) * relativeOperator P H *
        (transposeUnit C : Matrix n n R) := by
  change
    ((↑((transposeUnit C)⁻¹) : Matrix n n R) *
        ((↑(P⁻¹) : Matrix n n R) * (↑(C⁻¹) : Matrix n n R))) *
        ((C : Matrix n n R) * H * (C : Matrix n n R)ᵀ) =
      (↑((transposeUnit C)⁻¹) : Matrix n n R) *
        ((↑(P⁻¹) : Matrix n n R) * H) * (C : Matrix n n R)ᵀ
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The same identity written with the native nonsingular matrix inverse. -/
theorem inverse_congruence_relative (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    ((C : Matrix n n R) * (P : Matrix n n R) * (C : Matrix n n R)ᵀ)⁻¹ *
        ((C : Matrix n n R) * H * (C : Matrix n n R)ᵀ) =
      ((C : Matrix n n R)ᵀ)⁻¹ * ((P : Matrix n n R)⁻¹ * H) *
        (C : Matrix n n R)ᵀ := by
  simpa only [relativeOperator, Matrix.coe_units_inv, congruenceMetric_coe,
    congruenceMatrix, transposeUnit_coe] using relativeOperator_congruence C P H

/-- All coefficients of the relative characteristic polynomial are frame invariant. -/
theorem relativeCharpoly_congruence (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    relativeCharpoly (congruenceMetric C P) (congruenceMatrix C H) =
      relativeCharpoly P H := by
  unfold relativeCharpoly
  rw [relativeOperator_congruence]
  simpa only [Matrix.coe_units_inv] using
    Matrix.charpoly_units_conj' (transposeUnit C) (relativeOperator P H)

/-- Frame invariance holds for the actual native algebra spectrum. -/
theorem relativeSpectrum_congruence (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) :
    relativeSpectrum (congruenceMetric C P) (congruenceMatrix C H) =
      relativeSpectrum P H := by
  unfold relativeSpectrum
  rw [relativeOperator_congruence]
  exact spectrum.units_conjugate' (u := transposeUnit C)

/-- Ordered full-matrix factorization before applying the determinant. -/
theorem metricPencil_factor (P : (Matrix n n R)ˣ) (H : Matrix n n R) (z : R) :
    metricPencil P H z =
      (P : Matrix n n R) * (1 - z • relativeOperator P H) := by
  rw [mul_sub, mul_one, Matrix.mul_smul, metric_mul_relativeOperator]
  rfl

/-- The relative determinant identity needs no commutation of the two matrices. -/
theorem det_metricPencil (P : (Matrix n n R)ˣ) (H : Matrix n n R) (z : R) :
    (metricPencil P H z).det =
      (P : Matrix n n R).det * (1 - z • relativeOperator P H).det := by
  rw [metricPencil_factor, Matrix.det_mul]

/-- The pencil itself transforms by common congruence. -/
theorem metricPencil_congruence (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) (z : R) :
    metricPencil (congruenceMetric C P) (congruenceMatrix C H) z =
      (C : Matrix n n R) * metricPencil P H z * (C : Matrix n n R)ᵀ := by
  simp only [metricPencil, congruenceMetric_coe, congruenceMatrix,
    mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Congruence scales the pencil determinant by the square of the frame determinant. -/
theorem det_metricPencil_congruence (C P : (Matrix n n R)ˣ)
    (H : Matrix n n R) (z : R) :
    (metricPencil (congruenceMetric C P) (congruenceMatrix C H) z).det =
      (C : Matrix n n R).det ^ 2 * (metricPencil P H z).det := by
  rw [metricPencil_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [pow_two, mul_assoc, mul_comm]

/-- The eigenvalue pencil factors using the same ordered relative operator. -/
theorem spectralPencil_factor (P : (Matrix n n R)ˣ) (H : Matrix n n R) (μ : R) :
    spectralPencil P H μ =
      (P : Matrix n n R) * (μ • (1 : Matrix n n R) - relativeOperator P H) := by
  rw [mul_sub, Matrix.mul_smul, mul_one, metric_mul_relativeOperator]
  rfl

/-- Native characteristic-polynomial evaluation computes the eigenvalue pencil. -/
theorem det_spectralPencil (P : (Matrix n n R)ˣ) (H : Matrix n n R) (μ : R) :
    (spectralPencil P H μ).det =
      (P : Matrix n n R).det * (relativeCharpoly P H).eval μ := by
  have hs : Matrix.scalar n μ = μ • (1 : Matrix n n R) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [spectralPencil_factor, Matrix.det_mul, relativeCharpoly, Matrix.eval_charpoly, hs]

/-- Invertibility of the reference factor permits exact cancellation even over rings. -/
theorem det_spectralPencil_eq_zero_iff (P : (Matrix n n R)ˣ)
    (H : Matrix n n R) (μ : R) :
    (spectralPencil P H μ).det = 0 ↔ (relativeCharpoly P H).eval μ = 0 := by
  rw [det_spectralPencil]
  constructor
  · intro h
    have h' := congrArg (fun r : R => (↑(P⁻¹) : Matrix n n R).det * r) h
    simpa only [← mul_assoc, ← Matrix.det_mul, Units.inv_mul,
      Matrix.det_one, one_mul, mul_zero] using h'
  · intro h
    rw [h, mul_zero]

/-- Generalized eigenvectors are ordinary eigenvectors of the relative operator. -/
theorem relative_eigenvector_iff (P : (Matrix n n R)ˣ)
    (H : Matrix n n R) (μ : R) (v : n → R) :
    relativeOperator P H *ᵥ v = μ • v ↔
      H *ᵥ v = μ • ((P : Matrix n n R) *ᵥ v) := by
  constructor
  · intro h
    have h' := congrArg (fun w : n → R => (P : Matrix n n R) *ᵥ w) h
    simpa only [Matrix.mulVec_mulVec, metric_mul_relativeOperator,
      Matrix.mulVec_smul] using h'
  · intro h
    have h' := congrArg (fun w : n → R => (↑(P⁻¹) : Matrix n n R) *ᵥ w) h
    simpa only [relativeOperator, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Units.inv_mul, Matrix.one_mulVec] using h'

section Field

variable {K : Type*} [Field K]

/-- Over a field, singularity of the generalized eigenvalue pencil is exactly
membership in the native relative spectrum. -/
theorem mem_relativeSpectrum_iff_det_spectralPencil_eq_zero
    (P : (Matrix n n K)ˣ) (H : Matrix n n K) (μ : K) :
    μ ∈ relativeSpectrum P H ↔ (spectralPencil P H μ).det = 0 := by
  rw [relativeSpectrum, Matrix.mem_spectrum_iff_isRoot_charpoly]
  change (relativeCharpoly P H).eval μ = 0 ↔ (spectralPencil P H μ).det = 0
  exact (det_spectralPencil_eq_zero_iff P H μ).symm

end Field

end InfoGeometry.Geometry.MetricPencilSpectral
