/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularParaKahlerHessian
import InfoGeometry.Canonical.GradedModularKuboCurvature
import InfoGeometry.Canonical.ChiralHodgeIndexTrace

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularCartanHodgePeirce
open Matrix DrazinPeirceSpectralResolvent FaithfulModularDrazin
open SouriauMaurerCartanQuantization RealHodgeHarmonicProjector
open KleinEquivariantMaurerCartan
open ChiralHodgeDrazinAlgebra CurvatureDrazinSpectralJet

section MetricCartan
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- A metric self-adjoint idempotent, not necessarily Euclidean orthogonal. -/
def MetricSelfAdjoint (W P : Mat) : Prop := Pᵀ*W=W*P
def MetricSkew (W A : Mat) : Prop := Aᵀ*W= -(W*A)
def solder (P A : Mat) : Mat := (1-P)*A*P

theorem complement_selfadjoint (W P : Mat) (h : MetricSelfAdjoint W P) :
    MetricSelfAdjoint W (1-P) := by
  unfold MetricSelfAdjoint at *
  rw [transpose_sub,transpose_one,sub_mul,mul_sub,one_mul,mul_one,h]

theorem solder_metric_transpose (W P A : Mat)
    (hP : MetricSelfAdjoint W P) (hA : MetricSkew W A) :
    (solder P A)ᵀ*W = -(W*P*A*(1-P)) := by
  have hQ : (1-P)ᵀ*W=W*(1-P) := complement_selfadjoint W P hP
  unfold MetricSelfAdjoint at hP
  unfold MetricSkew at hA
  unfold solder
  rw [transpose_mul,transpose_mul]
  calc
    _ = Pᵀ*Aᵀ*((1-P)ᵀ*W) := by noncomm_ring
    _ = Pᵀ*Aᵀ*(W*(1-P)) := by rw [hQ]
    _ = Pᵀ*(Aᵀ*W)*(1-P) := by noncomm_ring
    _ = -(Pᵀ*W*A*(1-P)) := by rw [hA]; noncomm_ring
    _ = _ := by rw [hP]

/-- Metric-weighted Gauss/Peirce identity for Cartan generators.
The same W weights the two Gram products and the projected curvature. -/
theorem metric_cartan_peirce (W P A B : Mat) (hp : P*P=P)
    (hP : MetricSelfAdjoint W P) (hA : MetricSkew W A) (hB : MetricSkew W B) :
    W*compressedCurvature P A B =
      (solder P A)ᵀ*W*solder P B-(solder P B)ᵀ*W*solder P A := by
  rw [peirce_curvature P A B hp, solder_metric_transpose W P A hP hA,
    solder_metric_transpose W P B hP hB]
  unfold solder
  have hPP : ∀ M : Mat, P * (P * M) = P * M := fun M => by rw [← mul_assoc, hp]
  simp only [mul_assoc, neg_mul, sub_mul, mul_sub, one_mul, mul_one, hPP]
  abel

theorem metric_curvature_skew (W P A B : Mat) (hp : P*P=P)
    (hW : Wᵀ=W) (hP : MetricSelfAdjoint W P)
    (hA : MetricSkew W A) (hB : MetricSkew W B) :
    MetricSkew W (compressedCurvature P A B) := by
  have h := metric_cartan_peirce W P A B hp hP hA hB
  have ht := congrArg Matrix.transpose h
  simp only [transpose_mul,transpose_sub,hW,transpose_transpose] at ht
  unfold MetricSkew
  rw [ht,h]
  noncomm_ring

/-- No positive scalar curvature is manufactured by taking the ordinary
real trace of a metric-weighted skew curvature. -/
theorem metric_curvature_trace_zero (W P A B : Mat) (hp : P*P=P)
    (hW : Wᵀ=W) (hP : MetricSelfAdjoint W P)
    (hA : MetricSkew W A) (hB : MetricSkew W B) :
    (W*compressedCurvature P A B).trace=0 := by
  have hc := metric_curvature_skew W P A B hp hW hP hA hB
  unfold MetricSkew at hc
  have ht : (W*compressedCurvature P A B)ᵀ= -(W*compressedCurvature P A B) := by
    rw [transpose_mul,hW,hc]
  have h := congrArg Matrix.trace ht
  rw [Matrix.trace_transpose,Matrix.trace_neg] at h
  linarith

/-- The full Maurer--Cartan connection is flat, yet its compressed
curvature is measured by the BKM soldering Gram difference. -/
theorem flat_cartan_projected_curvature (W P : Mat) (hp : P*P=P)
    (hP : MetricSelfAdjoint W P)
    (D E : Mat →ₗ[ℝ] Mat) (hD : Leibniz D) (hE : Leibniz E)
    (U : Matˣ) (hA : MetricSkew W (theta D U))
    (hB : MetricSkew W (theta E U)) :
    curvature D E U=0 ∧
    W*compressedCurvature P (theta D U) (theta E U) =
      (solder P (theta D U))ᵀ*W*solder P (theta E U) -
        (solder P (theta E U))ᵀ*W*solder P (theta D U) :=
  ⟨maurerCartan_flat D E hD hE U,
    metric_cartan_peirce _ _ _ _ hp hP hA hB⟩

end MetricCartan

section Modular
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix (Mode n) (Mode n) ℝ

theorem kubo_metric_symmetric (p : n → ℝ) : (kuboMatrix p)ᵀ=kuboMatrix p := by
  simp [kuboMatrix]

theorem modular_radical_metric_selfadjoint (p : n → ℝ) :
    MetricSelfAdjoint (kuboMatrix p) (generatorDrazin p).radical := by
  unfold MetricSelfAdjoint
  rw [generator_radical]
  simp only [zeroProjector, kuboMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, mul_comm]

theorem modular_stable_metric_selfadjoint (p : n → ℝ) :
    MetricSelfAdjoint (kuboMatrix p) (generatorDrazin p).stable := by
  have h := complement_selfadjoint _ _ (modular_radical_metric_selfadjoint p)
  have he : 1-(generatorDrazin p).radical=(generatorDrazin p).stable := by
    unfold DrazinWitness.radical
    abel
  rwa [he] at h

/-- The modular active Grassmannian is equipped with the exact Kubo metric,
including the removable zero-gap part. -/
theorem modular_weighted_cartan (p : n → ℝ) (A B : Mat)
    (hA : MetricSkew (kuboMatrix p) A) (hB : MetricSkew (kuboMatrix p) B) :
    kuboMatrix p*compressedCurvature (generatorDrazin p).stable A B =
      (solder (generatorDrazin p).stable A)ᵀ*kuboMatrix p*
        solder (generatorDrazin p).stable B -
      (solder (generatorDrazin p).stable B)ᵀ*kuboMatrix p*
        solder (generatorDrazin p).stable A :=
  metric_cartan_peirce _ _ _ _ (generatorDrazin p).stable_idempotent
    (modular_stable_metric_selfadjoint p) hA hB

/-- The zero-frequency modular sector is weighted by the right density,
not deleted by the Drazin inverse. -/
theorem modular_harmonic_response (p : n → ℝ) (A B : Mat) :
    kuboMatrix p*compressedCurvature (generatorDrazin p).radical A B =
      rightWeight p*compressedCurvature (generatorDrazin p).radical A B :=
  GradedModularKuboCurvature.kubo_radical_curvature p A B

end Modular

section Hodge
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- A positive-metric Hodge Laplacian has no higher radical Laurent jets.
This is a genuine restriction, not a feature of all Drazin witnesses. -/
theorem hodge_higher_moments_zero (d W : Mat)
    (C : DrazinWitness (laplacian d dᵀ)) (j : ℕ) (hj : j ≠ 0) :
    moment (laplacian d dᵀ) C W j=0 := by
  unfold moment
  rw [symmetric_drazin_semisimple _ (hodge_symmetry d) C,zero_pow hj]
  simp

/-- Exact Hodge components and a genuine harmonic kernel. -/
theorem hodge_projector_package (d : Mat)
    (C : DrazinWitness (laplacian d dᵀ)) :
    exactProjector d dᵀ C.inverse+coexactProjector d dᵀ C.inverse+C.radical=1 ∧
    d*C.radical=0 ∧ dᵀ*C.radical=0 :=
  ⟨hodge_sum d dᵀ C,hodge_radical_harmonic d C⟩

end Hodge
end InfoGeometry.Canonical.ModularCartanHodgePeirce
end
