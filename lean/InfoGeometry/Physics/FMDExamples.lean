/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.FMDVariationalEnergy
import InfoGeometry.Physics.FMDGaussianWidth
set_option autoImplicit false

/-!
# Concrete witnesses for the corrected FMD foundations

The positive two-level Hamiltonian `diag(1, 3)` and the unnormalized state
`(1, 1)` have mean energy `2`, second energy moment `5`, and variance `1`.
Their strict RMS/mean gap is a concrete counterexample to identifying the two
variational functionals, even for a Hamiltonian bounded below by the identity.

The axial parameter `β = (1/2, 0, 0)` with initial covariance `1` gives the
positive anisotropic covariance `diag(3/4, 1, 1)`, its certified precision
`diag(4/3, 1, 1)`, and Siegel amplitude precision `diag(2/3, 1/2, 1/2)`.
These are also witnessed by the actual covariance bilinear form of the native
Gaussian measure, rather than only by a chosen matrix name.
-/

noncomputable section

namespace InfoGeometry.Physics.FMDExamples

open Matrix
open scoped InnerProductSpace
open InfoGeometry.Physics.FMDVariationalEnergy
open InfoGeometry.Physics.FMDGaussianWidth
open InfoGeometry.OperatorAlgebra.MatrixGaussianKernel
open InfoGeometry.Analysis.RealOperatorGapCentering
open InfoGeometry.Architecture.MatrixSymmetricCone

local notation "TwoLevelSpace" => EuclideanSpace ℝ (Fin 2)

/-- A genuinely positive finite Hamiltonian with two distinct energies. -/
def twoLevelHamiltonian : TwoLevelSpace →L[ℝ] TwoLevelSpace :=
  linearMeanCLM (Matrix.diagonal ![(1 : ℝ), 3])

/-- This trial state has both energy components and is deliberately unnormalized. -/
def twoLevelState : TwoLevelSpace := WithLp.toLp 2 ![(1 : ℝ), 1]

private theorem twoLevelHamiltonian_apply (x : TwoLevelSpace) :
    twoLevelHamiltonian x = WithLp.toLp 2 ![x 0, 3 * x 1] := by
  ext i
  fin_cases i <;>
    simp [twoLevelHamiltonian, linearMean, Matrix.mulVec_diagonal]

theorem twoLevelHamiltonian_symmetric : twoLevelHamiltonian.IsSymmetric := by
  intro x y
  simpa [twoLevelHamiltonian] using
    (inner_linearMean (Matrix.diagonal ![(1 : ℝ), 3]) x y).symm

/-- The strict RMS/mean gap below persists despite a uniform positive lower bound. -/
theorem twoLevelHamiltonian_lower_bound :
    (1 : TwoLevelSpace →L[ℝ] TwoLevelSpace) ≤ twoLevelHamiltonian := by
  have hform : ∀ x : TwoLevelSpace, (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, twoLevelHamiltonian x⟫_ℝ := by
    intro x
    rw [twoLevelHamiltonian_apply, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
    nlinarith [sq_nonneg (x 1)]
  simpa only [one_smul] using
    (scalar_le_iff_quadratic twoLevelHamiltonian twoLevelHamiltonian_symmetric 1).mpr hform

theorem twoLevelState_ne_zero : twoLevelState ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : TwoLevelSpace => x 0) h
  norm_num [twoLevelState] at h0

theorem twoLevel_meanEnergy : meanEnergy twoLevelHamiltonian twoLevelState = 2 := by
  rw [meanEnergy_eq_inner_div, twoLevelHamiltonian_apply]
  norm_num [twoLevelState, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.real_norm_sq_eq, dotProduct, Fin.sum_univ_two]

theorem twoLevel_secondEnergyMoment :
    secondEnergyMoment twoLevelHamiltonian twoLevelState = 5 := by
  rw [secondEnergyMoment_eq_norm_div _ twoLevelHamiltonian_symmetric,
    twoLevelHamiltonian_apply]
  norm_num [twoLevelState, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The discrepancy between the two energy objectives has strictly positive variance. -/
theorem twoLevel_energyVariance : energyVariance twoLevelHamiltonian twoLevelState = 1 := by
  rw [energyVariance_eq_second_sub_mean_sq _ twoLevelHamiltonian_symmetric
    _ twoLevelState_ne_zero, twoLevel_secondEnergyMoment, twoLevel_meanEnergy]
  norm_num

/-- A concrete positive-Hamiltonian counterexample to replacing RMS energy by mean energy. -/
theorem twoLevel_mean_lt_rms :
    meanEnergy twoLevelHamiltonian twoLevelState <
      rmsEnergy twoLevelHamiltonian twoLevelState := by
  rw [twoLevel_meanEnergy, rmsEnergy, twoLevel_secondEnergyMoment]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

local notation "AxialSpace" => EuclideanSpace ℝ (Fin 3)
local notation "AxialMatrix" => Matrix (Fin 3) (Fin 3) ℝ

def axialBeta : Fin 3 → ℝ := ![(1 / 2 : ℝ), 0, 0]

private theorem axialBeta_sq : axialBeta ⬝ᵥ axialBeta = (1 / 4 : ℝ) := by
  norm_num [axialBeta, dotProduct, Fin.sum_univ_three]

private theorem axialBeta_subunit : axialBeta ⬝ᵥ axialBeta < 1 := by
  rw [axialBeta_sq]
  norm_num

theorem axial_covariance :
    contractedCovariance 1 axialBeta = Matrix.diagonal ![(3 / 4 : ℝ), 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [contractedCovariance,
      InfoGeometry.Geometry.RealGaussianWorldtube.covariance,
      axialBeta, Matrix.vecMulVec,
      Matrix.one_apply, Matrix.diagonal]

theorem axial_precision :
    contractedPrecision 1 axialBeta = Matrix.diagonal ![(4 / 3 : ℝ), 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [contractedPrecision,
      InfoGeometry.Geometry.RealGaussianWorldtube.precision,
      axialBeta, Matrix.vecMulVec,
      Matrix.one_apply, Matrix.diagonal, dotProduct, Fin.sum_univ_three]

/-- Both matrices in the explicit inverse pair are genuinely positive definite. -/
theorem axial_positive_inverse_pair :
    (contractedCovariance 1 axialBeta).PosDef ∧
      (contractedPrecision 1 axialBeta).PosDef ∧
      contractedCovariance 1 axialBeta * contractedPrecision 1 axialBeta = 1 := by
  exact ⟨covariance_posDef 1 axialBeta (by norm_num) axialBeta_subunit,
    precision_posDef 1 axialBeta (by norm_num) axialBeta_subunit,
    covariance_mul_precision 1 axialBeta (by norm_num) axialBeta_subunit.ne⟩

/-- The positive finite example cannot be represented by a scalar covariance. -/
theorem axial_covariance_not_scalar :
    ¬ ∃ r : ℝ, contractedCovariance 1 axialBeta = r • 1 := by
  exact axis_covariance_not_scalar 1 (1 / 2) (by norm_num) (by norm_num)

def axialLongitudinal : AxialSpace := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
def axialTransverse : AxialSpace := WithLp.toLp 2 ![(0 : ℝ), 1, 0]

/-- The actual native Gaussian law with this precision and zero mean. -/
def axialGaussian : MeasureTheory.Measure AxialSpace :=
  gaussianKernel (0 : AxialMatrix) (contractedPrecision 1 axialBeta) 0

/-- The probability covariance really contracts longitudinally and retains the
transverse variance, with zero cross-covariance in these two directions. -/
theorem axialGaussian_covariances :
    ProbabilityTheory.covarianceBilin axialGaussian axialLongitudinal axialLongitudinal =
        (3 / 4 : ℝ) ∧
      ProbabilityTheory.covarianceBilin axialGaussian axialTransverse axialTransverse = 1 ∧
      ProbabilityTheory.covarianceBilin axialGaussian axialLongitudinal axialTransverse = 0 := by
  have h (u v : AxialSpace) :
      ProbabilityTheory.covarianceBilin axialGaussian u v =
        1 * (u ⬝ᵥ v - (u ⬝ᵥ axialBeta) * (axialBeta ⬝ᵥ v)) :=
    gaussianKernel_covariance (0 : AxialMatrix) 1 axialBeta (by norm_num)
      axialBeta_subunit (0 : AxialSpace) u v
  constructor
  · rw [h axialLongitudinal axialLongitudinal]
    norm_num [axialLongitudinal, axialBeta, dotProduct, Fin.sum_univ_three]
  · constructor
    · rw [h axialTransverse axialTransverse]
      norm_num [axialTransverse, axialBeta, dotProduct, Fin.sum_univ_three]
    · rw [h axialLongitudinal axialTransverse]
      norm_num [axialLongitudinal, axialTransverse, axialBeta,
        dotProduct, Fin.sum_univ_three]

/-- The certified covariance inverse gives a nonzero Fisher tangent energy. -/
theorem axial_fisher_longitudinal :
    fisherRaoMetric (contractedCovariance 1 axialBeta)⁻¹
        (vecMulVec axialBeta axialBeta) (vecMulVec axialBeta axialBeta) =
      (1 / 18 : ℝ) := by
  rw [fisherRaoMetric_longitudinal 1 axialBeta (by norm_num) axialBeta_subunit.ne,
    axialBeta_sq]
  norm_num

/-- Zero phase and half the probability precision define a genuine Siegel point. -/
def axialSiegelPoint : InfoGeometry.Geometry.Cartan.RealSiegelSpace 3 :=
  contractedSiegelPoint 1 axialBeta (by norm_num) axialBeta_subunit
    (0 : AxialMatrix) Matrix.isSymm_zero

/-- The amplitude precision is half the probability precision in the stated convention. -/
theorem axialSiegelPoint_Y :
    axialSiegelPoint.Y = Matrix.diagonal ![(2 / 3 : ℝ), 1 / 2, 1 / 2] := by
  change (1 / 2 : ℝ) • contractedPrecision 1 axialBeta = _
  rw [axial_precision]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

end InfoGeometry.Physics.FMDExamples
