/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.LinearMap.Index

noncomputable section
namespace InfoGeometry.Canonical.ModularFiniteQuillenMetric

open InfoGeometry.Canonical.PrimeExponentialHessian
open scoped BigOperators

/-- Finite positive squared-spectrum zeta (real spectral parameter). -/
def spectralZeta {ι : Type*} (s : Finset ι) (eigen : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp (-z * Real.log (eigen i))

theorem spectral_zeta_zero {ι : Type*} (s : Finset ι) (eigen : ι → ℝ) :
    spectralZeta s eigen 0 = (s.card : ℝ) := by
  simp [spectralZeta]

theorem spectral_zeta_derivative_zero {ι : Type*} (s : Finset ι) (eigen : ι → ℝ) :
    HasDerivAt (spectralZeta s eigen) (-(∑ i ∈ s, Real.log (eigen i))) 0 := by
  unfold spectralZeta
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  convert (((hasDerivAt_id (0:ℝ)).neg.mul_const (Real.log (eigen i))).exp) using 1 <;> simp

/-- Log of the positive finite spectral norm correction, with the
chosen determinant rather than inverse-determinant convention. -/
def logNormCorrection {ι : Type*} (s : Finset ι) (eigen : ι → ℝ) : ℝ :=
  (∑ i ∈ s, Real.log (eigen i))/2

theorem finite_quillen_zeta {ι : Type*} (s : Finset ι) (eigen : ι → ℝ) :
    logNormCorrection s eigen = -deriv (spectralZeta s eigen) 0 / 2 := by
  rw [(spectral_zeta_derivative_zero s eigen).deriv]
  unfold logNormCorrection
  ring

theorem finite_quillen_band {ι : Type*} [DecidableEq ι]
    (eigen : ι → ℝ) {s t : Finset ι} (h : s ⊆ t) :
    logNormCorrection t eigen =
      logNormCorrection s eigen + logNormCorrection (t \ s) eigen := by
  unfold logNormCorrection
  have hh := Finset.sum_sdiff (f := fun i => Real.log (eigen i)) h
  linarith

theorem finite_quillen_norm_product {ι : Type*} (s : Finset ι) (eigen : ι → ℝ)
    (h : ∀ i ∈ s, 0 < eigen i) :
    Real.exp (2*logNormCorrection s eigen) = ∏ i ∈ s, eigen i := by
  unfold logNormCorrection
  rw [show 2*((∑ i ∈ s, Real.log (eigen i))/2) = ∑ i ∈ s, Real.log (eigen i) by ring,
    Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  exact Real.exp_log (h i hi)

/-- Positive mode of the modular Hessian model: D=H, D†D=H².
The zero kernel/cokernel modes are excluded from the positive zeta. -/
def hessianSpectrum (P : PrimeFamily) (t : ℝ) (_ : Unit) : ℝ :=
  P.hessian t ^ 2

def hessianLogNorm (P : PrimeFamily) (t : ℝ) : ℝ :=
  logNormCorrection (Finset.univ : Finset Unit) (hessianSpectrum P t)

theorem hessian_log_norm_eq (P : PrimeFamily) (t : ℝ) :
    hessianLogNorm P t = P.logHessian t := by
  unfold hessianLogNorm logNormCorrection hessianSpectrum PrimeFamily.logHessian
  simp [Real.log_pow]

def gradedLogNorm (P Q : PrimeFamily) (t : ℝ) : ℝ :=
  hessianLogNorm P t - hessianLogNorm Q t

theorem graded_log_norm_eq (P Q : PrimeFamily) (t : ℝ) :
    gradedLogNorm P Q t = logBer P Q t := by
  rw [ber_log_eq, gradedLogNorm, hessian_log_norm_eq, hessian_log_norm_eq]

theorem graded_norm_derivative (P Q : PrimeFamily) (t : ℝ) :
    HasDerivAt (gradedLogNorm P Q) (berConnection P Q t) t := by
  have h : gradedLogNorm P Q = logBer P Q := funext (graded_log_norm_eq P Q)
  rw [h]
  exact ber_connection P Q t

theorem graded_norm_second (P Q : PrimeFamily) (t : ℝ) :
    deriv (deriv (gradedLogNorm P Q)) t = berCurvature P Q t := by
  have h : deriv (gradedLogNorm P Q) = berConnection P Q :=
    funext (fun z => (graded_norm_derivative P Q z).deriv)
  rw [h, (ber_curvature P Q t).deriv]

/-- The positive norm correction yields an exact real logarithmic
differential. It is not the independent mixed circle-phase connection. -/
def normDifferential (P Q : PrimeFamily)
    (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  berConnection P Q x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem norm_differential_exact (P Q : PrimeFamily) (x : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => gradedLogNorm P Q z.1) x = normDifferential P Q x := by
  exact ((graded_norm_derivative P Q x.1).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fderiv

theorem norm_differential_flat (P Q : PrimeFamily) (x u v : ℝ × ℝ) :
    fderiv ℝ (fun z => normDifferential P Q z v) x u -
      fderiv ℝ (fun z => normDifferential P Q z u) x v = 0 := by
  have hd (w : ℝ × ℝ) : HasFDerivAt (fun z => normDifferential P Q z w)
      ((berCurvature P Q x.1*w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    ((ber_curvature P Q x.1).mul_const w.1).comp_hasFDerivAt x
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  rw [(hd v).fderiv, (hd u).fderiv]
  change (berCurvature P Q x.1*v.1)*u.1 -
    (berCurvature P Q x.1*u.1)*v.1 = 0
  ring

/-- A fixed finite-dimensional stabilization, with one invertible Hessian
mode and m kernel/n cokernel modes. Actual mathlib linear map. -/
def modularBlock (m n : ℕ) (H : ℝ) :
    (ℝ × (Fin m → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
  ((H • LinearMap.fst ℝ ℝ (Fin m → ℝ))).prod 0

theorem modular_block_apply (m n : ℕ) (H : ℝ) (x : ℝ × (Fin m → ℝ)) :
    modularBlock m n H x = (H*x.1, 0) := rfl

theorem modular_block_index (m n : ℕ) (H : ℝ) :
    (modularBlock m n H).index = (m : ℤ)-n := by
  rw [LinearMap.index_eq_of_finiteDimensional]
  simp [Module.finrank_prod]

theorem modular_block_kernel (m n : ℕ) (H : ℝ) (h : H ≠ 0)
    (x : ℝ × (Fin m → ℝ)) :
    x ∈ (modularBlock m n H).ker ↔ x.1 = 0 := by
  rw [LinearMap.mem_ker, modular_block_apply]
  simp [Prod.ext_iff, h]

/-- The arithmetic positive mode removes exactly one domain direction;
the actual kernel is canonically the specified zero-mode space. -/
def kernelEquiv (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    (modularBlock m n H).ker ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun x := x.1.2
  invFun u := ⟨(0,u), (modular_block_kernel m n H h (0,u)).2 rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((modular_block_kernel m n H h x.1).1 x.2).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_rank (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    Module.finrank ℝ (modularBlock m n H).ker = m := by
  simpa using (kernelEquiv m n H h).finrank_eq

theorem cokernel_rank (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    Module.finrank ℝ ((ℝ × (Fin n → ℝ)) ⧸ (modularBlock m n H).range) = n := by
  have hi := modular_block_index m n H
  rw [LinearMap.index_eq_finrank_sub, kernel_rank m n H h] at hi
  omega

/-- The transpose in the orthogonal scalar/zero-mode decomposition. -/
theorem modular_block_gram (m n : ℕ) (H : ℝ) :
    (modularBlock n m H).comp (modularBlock m n H) = modularBlock m m (H^2) := by
  apply LinearMap.ext
  intro x
  simp [modular_block_apply, pow_two, mul_assoc]

def arithmeticOperator (P : PrimeFamily) (m n : ℕ) (t : ℝ) :=
  modularBlock m n (P.hessian t)

theorem arithmetic_operator_index (P : PrimeFamily) (m n : ℕ) (t : ℝ) :
    (arithmeticOperator P m n t).index = (m : ℤ)-n :=
  modular_block_index m n (P.hessian t)

end InfoGeometry.Canonical.ModularFiniteQuillenMetric
