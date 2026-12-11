/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
The whitening argument is adapted from StatLean/Stat-Lean,
Copyright 2024 Junwei Lu and StatLean contributors, Apache License 2.0.
Source: StatLean/Minimaxity/ForMathlib/GaussianKLMulti.lean at
e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2.
https://github.com/StatLean/Stat-Lean/blob/e436d8a184421c2a0ed8db0b2688c6cd26a7f5a2/LICENSE
Modifications: extract a real-valued spectral nonnegativity theorem and use it
to remove ENNReal.ofReal clipping from the actual Gaussian KL evaluation.
-/

import InfoGeometry.Probability.GaussianKullbackLeibler
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
set_option autoImplicit false

/-!
# Real-valued Gaussian trace–logdet positivity

The KL evaluation has an extended nonnegative real codomain, so its
`ENNReal.ofReal` formula alone does not establish positivity of the real
expression. This file proves positivity spectrally and obtains its exact
`toReal` evaluation. Neither result assumes covariance commutativity.
-/

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace InfoGeometry.Probability

/-- The trace–logdet Burg expression is nonnegative on every real SPD matrix. -/
theorem posDef_trace_logdet_nonneg {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (hC : C.PosDef) :
    0 ≤ C.trace - Real.log C.det - d := by
  classical
  have htrace : ∑ i, hC.1.eigenvalues i = C.trace := by
    rw [hC.1.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hlog : ∑ i, Real.log (hC.1.eigenvalues i) = Real.log C.det := by
    rw [hC.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod (fun i _ => (hC.eigenvalues_pos i).ne')]
  have hsum : 0 ≤ ∑ i : Fin d,
      (hC.1.eigenvalues i - 1 - Real.log (hC.1.eigenvalues i)) := by
    exact Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, htrace, hlog] at hsum
  linarith

/-- The full relative covariance expression is nonnegative, even when the SPD
covariances do not commute and `B⁻¹*A` is not itself symmetric. -/
theorem relative_covariance_trace_logdet_nonneg {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ Real.log B.det - Real.log A.det + (B⁻¹ * A).trace - d := by
  classical
  have hBdetU : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hAdetne : A.det ≠ 0 := hA.det_pos.ne'
  have hBdetne : B.det ≠ 0 := hB.det_pos.ne'
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt B⁻¹ with hR_def
  have hBinv0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ B⁻¹ :=
    Matrix.nonneg_iff_posSemidef.mpr hB.inv.posSemidef
  have hRR : R * R = B⁻¹ := by
    rw [hR_def]
    exact CFC.sqrt_mul_sqrt_self B⁻¹ hBinv0
  have hRsa : IsSelfAdjoint R := by
    rw [hR_def]
    exact IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B⁻¹)
  have hRtransp : Rᵀ = R := by
    have h : star R = R := hRsa
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hRunit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hsq : R.det * R.det = B⁻¹.det := by rw [← Matrix.det_mul, hRR]
    rw [h0, mul_zero] at hsq
    exact hB.inv.det_pos.ne' hsq.symm
  have hRmulVecInj : Function.Injective R.mulVec :=
    Matrix.mulVec_injective_of_isUnit hRunit
  set C : Matrix (Fin d) (Fin d) ℝ := R * A * R with hC_def
  have hC : C.PosDef := by
    rw [hC_def]
    have h := hA.conjTranspose_mul_mul_same hRmulVecInj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRtransp] at h
  have hCdetB : C.det * B.det = A.det := by
    have h1 : C.det * B.det = A.det * ((R * R).det * B.det) := by
      rw [hC_def]
      simp only [Matrix.det_mul]
      ring
    rw [h1, hRR, ← Matrix.det_mul, Matrix.nonsing_inv_mul B hBdetU,
      Matrix.det_one, mul_one]
  have hlogdetC : Real.log C.det = Real.log A.det - Real.log B.det := by
    rw [eq_div_of_mul_eq hBdetne hCdetB, Real.log_div hAdetne hBdetne]
  have htraceC : C.trace = (B⁻¹ * A).trace := by
    rw [hC_def, Matrix.trace_mul_cycle, hRR]
  have h := posDef_trace_logdet_nonneg C hC
  rw [htraceC, hlogdetC] at h
  linarith

/-- The actual centered Gaussian KL is finite for strictly positive covariances. -/
theorem klDiv_multivariateGaussian_zero_ne_top {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B) ≠ ⊤ := by
  rw [klDiv_multivariateGaussian_zero A B hA hB]
  exact ENNReal.ofReal_ne_top

/-- Exact real-valued covariance KL formula; no clipping remains. -/
theorem toReal_klDiv_multivariateGaussian_zero {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B)).toReal
      = 2⁻¹ * (Real.log B.det - Real.log A.det + (B⁻¹ * A).trace - d) := by
  rw [klDiv_multivariateGaussian_zero A B hA hB,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (relative_covariance_trace_logdet_nonneg A B hA hB))]

/-- The centered Gaussian KL divergence satisfies the exact three-covariance
identity. The correction term is the trace pairing of the covariance
displacement from `Q` with the precision displacement from `Q`. -/
theorem toReal_klDiv_multivariateGaussian_zero_three_point {d : ℕ}
    (P Q R : Matrix (Fin d) (Fin d) ℝ)
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P)
      (multivariateGaussian 0 R)).toReal =
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P)
      (multivariateGaussian 0 Q)).toReal +
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Q)
      (multivariateGaussian 0 R)).toReal +
    (1 / 2 : ℝ) * Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) := by
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have htrace :
      (R⁻¹ * P).trace - (Q⁻¹ * P).trace - (R⁻¹ * Q).trace + d =
        Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) := by
    calc
      (R⁻¹ * P).trace - (Q⁻¹ * P).trace - (R⁻¹ * Q).trace + d =
          Matrix.trace (P * R⁻¹) - Matrix.trace (P * Q⁻¹) -
            Matrix.trace (Q * R⁻¹) + Matrix.trace (Q * Q⁻¹) := by
        rw [Matrix.trace_mul_comm R⁻¹ P, Matrix.trace_mul_comm Q⁻¹ P,
          Matrix.trace_mul_comm R⁻¹ Q, Matrix.mul_nonsing_inv Q hQunit,
          Matrix.trace_one, Fintype.card_fin]
      _ = Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) := by
        symm
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
        ring
  rw [toReal_klDiv_multivariateGaussian_zero P R hP hR,
    toReal_klDiv_multivariateGaussian_zero P Q hP hQ,
    toReal_klDiv_multivariateGaussian_zero Q R hQ hR]
  linear_combination (1 / 2 : ℝ) * htrace

/-- In dimension one, the covariance `1/4` lies in the unit log-determinant
Dikin interval about covariance `1`, while its exact Gaussian KL divergence
from covariance `1` exceeds the quadratic threshold `1/4`. -/
theorem scalar_gaussian_kl_exceeds_unit_dikin_quadratic_threshold :
    Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        (Matrix.diagonal fun _ : Fin 1 => (1 / 4 : ℝ) - 1) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        (Matrix.diagonal fun _ : Fin 1 => (1 / 4 : ℝ) - 1)) ≤ 1 ∧
    (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.diagonal fun _ : Fin 1 => (1 / 4 : ℝ)))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ))).toReal > (1 / 4 : ℝ) := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => (1 / 4 : ℝ)
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  constructor
  · norm_num [Matrix.trace, Matrix.diagonal, Matrix.mul_apply]
  ·
    have hP : P.PosDef := Matrix.PosDef.diagonal (by intro i; norm_num)
    have hI : I.PosDef := Matrix.PosDef.one
    have hdetP : P.det = (1 / 4 : ℝ) := by
      simp [P]
    have hdetI : I.det = (1 : ℝ) := by simp [I]
    have htrace : (I⁻¹ * P).trace = (1 / 4 : ℝ) := by
      simp [I, P, Matrix.trace, Matrix.diagonal]
    rw [toReal_klDiv_multivariateGaussian_zero P I hP hI]
    rw [hdetI, hdetP, htrace]
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have h := Real.lt_log_one_add_of_pos (x := 1) (by norm_num)
      norm_num at h ⊢
      exact h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, hlog4]
    simp only [Real.log_one]
    nlinarith [hlog2]

/-- The trace correction in the Gaussian three-point identity is the negative
Fisher–Rao pairing of the covariance displacement with the matrix direction
`-Q (R⁻¹-Q⁻¹) Q`. -/
theorem gaussian_precision_displacement_fisherRao_pairing {d : ℕ}
    (P Q R : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef) :
    InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric (Q⁻¹)
      (P - Q) (-(Q * (R⁻¹ - Q⁻¹) * Q)) =
      -(1 / 2 : ℝ) * Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) := by
  let U := P - Q
  let D := R⁻¹ - Q⁻¹
  have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hinvQ : Q⁻¹ * Q = (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.nonsing_inv_mul Q hQunit
  have hQinv : Q * Q⁻¹ = (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.mul_nonsing_inv Q hQunit
  have hproduct : Q⁻¹ * U * Q⁻¹ * (-(Q * D * Q)) =
      -(Q⁻¹ * U * D * Q) := by
    calc
      Q⁻¹ * U * Q⁻¹ * (-(Q * D * Q)) =
          -((Q⁻¹ * U) * (Q⁻¹ * Q) * D * Q) := by noncomm_ring
      _ = -(Q⁻¹ * U * D * Q) := by rw [hinvQ]; noncomm_ring
  have htrace : Matrix.trace (Q⁻¹ * U * D * Q) = Matrix.trace (U * D) := by
    calc
      Matrix.trace ((Q⁻¹ * U * D) * Q) =
          Matrix.trace (Q * (Q⁻¹ * U * D)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (U * D) := by
        congr 1
        calc
          Q * (Q⁻¹ * U * D) = (Q * Q⁻¹) * U * D := by noncomm_ring
          _ = U * D := by rw [hQinv]; noncomm_ring
  rw [InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric,
    hproduct, Matrix.trace_neg, htrace]
  ring

/-- Equality in the Gaussian three-point identity holds exactly when the
covariance displacement and precision displacement have zero trace pairing. -/
theorem toReal_klDiv_multivariateGaussian_zero_additive_iff {d : ℕ}
    (P Q R : Matrix (Fin d) (Fin d) ℝ)
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P)
      (multivariateGaussian 0 R)).toReal =
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P)
        (multivariateGaussian 0 Q)).toReal +
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Q)
        (multivariateGaussian 0 R)).toReal ↔
      InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric (Q⁻¹)
        (P - Q) (-(Q * (R⁻¹ - Q⁻¹) * Q)) = 0 := by
  rw [toReal_klDiv_multivariateGaussian_zero_three_point P Q R hP hQ hR]
  constructor
  · intro h
    have hzero : (1 / 2 : ℝ) * Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) = 0 :=
      add_eq_left.mp h
    rw [gaussian_precision_displacement_fisherRao_pairing P Q R hQ, neg_mul, hzero, neg_zero]
  · intro h
    rw [gaussian_precision_displacement_fisherRao_pairing P Q R hQ, neg_mul] at h
    have hhalf : (1 / 2 : ℝ) * Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) = 0 :=
      neg_eq_zero.mp h
    rw [hhalf, add_zero]

end InfoGeometry.Probability
