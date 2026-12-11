/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AnomalyStrainRotationWitness
import InfoGeometry.Canonical.CertifiedInverseKernel
import InfoGeometry.Canonical.GenericObliqueIdempotentAnomaly
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
set_option autoImplicit false

/-!
# One certified oblique operator with both chiral anomalies

The existing real matrix `AnomalyStrainRotationWitness.source` and its proved
Moore--Penrose and Drazin inverses are transported to the native Hilbert carrier
`EuclideanSpace ℝ (Fin 2)`. The resulting object is an actual
`CertifiedInverseKernel`, with all three projectors, both ordered commutators,
and the dilation gap computed on that same operator.

The right anomaly uses `[P_D, P_R]`; the older `EinsteinAnomaly` owner uses
`[P_R, P_D]`. Their signs are therefore opposite in this example. No claim
about a continuum anomaly or an analytic index follows from this finite witness.
-/

noncomputable section

namespace InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge

open AnomalyStrainRotationWitness

/-- The native two-dimensional real Hilbert carrier of the existing matrix witness. -/
@[reducible] def Plane := EuclideanSpace ℝ (Fin 2)

/-- Matrix action as a continuous linear endomorphism of the native Euclidean space. -/
def toCLM (M : Mat2) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

theorem toCLM_injective : Function.Injective toCLM := by
  intro M N h
  apply (Matrix.toLpLinAlgEquiv (R := ℝ) (n := Fin 2) 2).injective
  exact congrArg ContinuousLinearMap.toLinearMap h

@[simp] theorem toCLM_zero : toCLM (0 : Mat2) = 0 := by
  ext x i
  simp [toCLM]

@[simp] theorem toCLM_one : toCLM (1 : Mat2) = 1 := by
  ext x i
  simp [toCLM]

@[simp] theorem toCLM_add (M N : Mat2) : toCLM (M + N) = toCLM M + toCLM N := by
  ext x i
  simp [toCLM]

@[simp] theorem toCLM_sub (M N : Mat2) : toCLM (M - N) = toCLM M - toCLM N := by
  ext x i
  simp [toCLM]

@[simp] theorem toCLM_smul (c : ℝ) (M : Mat2) : toCLM (c • M) = c • toCLM M := by
  ext x i
  simp [toCLM]

@[simp] theorem toCLM_mul (M N : Mat2) : toCLM (M * N) = toCLM M * toCLM N := by
  ext x i
  simp [toCLM, Matrix.mulVec_mulVec]

@[simp] theorem toCLM_pow (M : Mat2) (k : ℕ) : toCLM (M ^ k) = toCLM M ^ k := by
  induction k with
  | zero => simp only [pow_zero, toCLM_one]
  | succ k ih => simp only [pow_succ, toCLM_mul, ih]

/-- Euclidean transport preserves the matrix involution and the Hilbert adjoint. -/
theorem toCLM_star (M : Mat2) : star (toCLM M) = toCLM (star M) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  change ContinuousLinearMap.adjoint
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) = _
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  exact congrArg LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm

@[simp] theorem toCLM_eq_zero_iff (M : Mat2) : toCLM M = 0 ↔ M = 0 := by
  constructor
  · intro h
    exact toCLM_injective (h.trans toCLM_zero.symm)
  · rintro rfl
    exact toCLM_zero

/-- The existing four Penrose identities survive native Hilbert-space transport. -/
theorem source_toCLM_moorePenrose :
    MoorePenrose.IsMoorePenroseInverse (toCLM source) (toCLM penrose) := by
  refine MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
  · simpa only [toCLM_mul] using
      congrArg toCLM source_moorePenrose.aba_eq_a
  · simpa only [toCLM_mul] using
      congrArg toCLM source_moorePenrose.bab_eq_b
  · simpa only [toCLM_mul, ← toCLM_star] using
      congrArg toCLM source_moorePenrose.ab_star
  · simpa only [toCLM_mul, ← toCLM_star] using
      congrArg toCLM source_moorePenrose.ba_star

/-- Transport the existing index-one Drazin certificate for the same source. -/
theorem source_toCLM_drazin :
    Drazin.IsDrazinInverse (toCLM source) (toCLM source) 1 := by
  refine Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · simpa only [toCLM_mul] using congrArg toCLM source_drazin.comm
  · simpa only [toCLM_mul] using congrArg toCLM source_drazin.idempotent
  · simpa only [toCLM_mul, toCLM_pow] using congrArg toCLM source_drazin.power

/-- One operator, with its actual Drazin and Moore--Penrose certificates. -/
def single2x2Kernel : CertifiedInverseKernel Plane where
  A := toCLM source
  A_D := toCLM source
  A_MP := toCLM penrose
  drazinIndex := 1
  hDrazin := source_toCLM_drazin
  hMoorePenrose := source_toCLM_moorePenrose

/-- The MP range projector of the source matrix. -/
def rangeProjectorMatrix : Mat2 := !![1, 0; 0, 0]

/-- The MP domain projector of the source matrix. -/
def domainProjectorMatrix : Mat2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem source_mul_penrose : source * penrose = rangeProjectorMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [source, penrose, rangeProjectorMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem penrose_mul_source : penrose * source = domainProjectorMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [source, penrose, domainProjectorMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The concrete source is the existing generic oblique idempotent over the reals. -/
theorem source_eq_genericOblique :
    source = GenericObliqueIdempotentAnomaly.oblique (R := ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [source, GenericObliqueIdempotentAnomaly.oblique,
      GenericObliqueIdempotentAnomaly.E00, GenericObliqueIdempotentAnomaly.E01,
      Matrix.single]

/-- The generic owner's historical `leftProjector` is this MP range projector. -/
theorem rangeProjectorMatrix_eq_genericProjector :
    rangeProjectorMatrix = GenericObliqueIdempotentAnomaly.leftProjector (R := ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rangeProjectorMatrix, GenericObliqueIdempotentAnomaly.leftProjector,
      GenericObliqueIdempotentAnomaly.E00, Matrix.single]

theorem spectralProjector_eq :
    single2x2Kernel.spectralProjector = toCLM source := by
  change toCLM source * toCLM source = toCLM source
  rw [← toCLM_mul, source_idempotent]

theorem mpRangeProjector_eq :
    single2x2Kernel.mpRangeProjector = toCLM rangeProjectorMatrix := by
  change toCLM source * toCLM penrose = _
  rw [← toCLM_mul, source_mul_penrose]

theorem metricProjector_eq :
    single2x2Kernel.metricProjector = toCLM domainProjectorMatrix := by
  change toCLM penrose * toCLM source = _
  rw [← toCLM_mul, penrose_mul_source]

/-- The certified right anomaly transports the already proved generic commutator. -/
theorem rightChiralAnomaly_eq_genericCommutator :
    single2x2Kernel.rightChiralAnomaly =
      toCLM (GenericObliqueIdempotentAnomaly.commutator
        (GenericObliqueIdempotentAnomaly.oblique (R := ℝ))
        GenericObliqueIdempotentAnomaly.leftProjector) := by
  change single2x2Kernel.spectralProjector * single2x2Kernel.mpRangeProjector -
    single2x2Kernel.mpRangeProjector * single2x2Kernel.spectralProjector = _
  rw [spectralProjector_eq, mpRangeProjector_eq,
    ← toCLM_mul, ← toCLM_mul, ← toCLM_sub,
    source_eq_genericOblique, rangeProjectorMatrix_eq_genericProjector]
  rfl

theorem rightChiralAnomaly_eq :
    single2x2Kernel.rightChiralAnomaly = toCLM (!![0, -1; 0, 0] : Mat2) := by
  rw [rightChiralAnomaly_eq_genericCommutator,
    GenericObliqueIdempotentAnomaly.oblique_commutator_leftProjector]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GenericObliqueIdempotentAnomaly.E01, Matrix.single]

theorem chiralAnomaly_eq :
    single2x2Kernel.chiralAnomaly =
      toCLM (!![1 / 2, 1 / 2; -1 / 2, -1 / 2] : Mat2) := by
  change single2x2Kernel.spectralProjector * single2x2Kernel.metricProjector -
    single2x2Kernel.metricProjector * single2x2Kernel.spectralProjector = _
  rw [spectralProjector_eq, metricProjector_eq,
    ← toCLM_mul, ← toCLM_mul, ← toCLM_sub]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [source, domainProjectorMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem dilationGap_eq :
    single2x2Kernel.dilationGap =
      toCLM (!![1 / 4, -1 / 4; -1 / 4, -1 / 4] : Mat2) := by
  change ((2 : ℝ)⁻¹) •
    (single2x2Kernel.mpRangeProjector - single2x2Kernel.metricProjector) = _
  rw [mpRangeProjector_eq, metricProjector_eq, ← toCLM_sub, ← toCLM_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rangeProjectorMatrix, domainProjectorMatrix]

theorem rightChiralAnomaly_ne_zero : single2x2Kernel.rightChiralAnomaly ≠ 0 := by
  rw [rightChiralAnomaly_eq_genericCommutator, ne_eq, toCLM_eq_zero_iff]
  exact GenericObliqueIdempotentAnomaly.oblique_commutator_nonzero

theorem chiralAnomaly_ne_zero : single2x2Kernel.chiralAnomaly ≠ 0 := by
  rw [chiralAnomaly_eq, ne_eq, toCLM_eq_zero_iff]
  intro h
  have h00 := congrArg (fun M : Mat2 => M 0 0) h
  norm_num at h00

theorem dilationGap_ne_zero : single2x2Kernel.dilationGap ≠ 0 := by
  rw [dilationGap_eq, ne_eq, toCLM_eq_zero_iff]
  intro h
  have h00 := congrArg (fun M : Mat2 => M 0 0) h
  norm_num at h00

theorem mpRangeProjector_ne_metricProjector :
    single2x2Kernel.mpRangeProjector ≠ single2x2Kernel.metricProjector := by
  rw [mpRangeProjector_eq, metricProjector_eq]
  intro h
  have h01 := congrArg (fun M : Mat2 => M 0 1) (toCLM_injective h)
  norm_num [rangeProjectorMatrix, domainProjectorMatrix] at h01

end InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge

#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.source_toCLM_moorePenrose
#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.source_toCLM_drazin
#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.single2x2Kernel
#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.rightChiralAnomaly_ne_zero
#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.chiralAnomaly_ne_zero
#print axioms InfoGeometry.Canonical.CertifiedObliqueAnomalyBridge.dilationGap_ne_zero
