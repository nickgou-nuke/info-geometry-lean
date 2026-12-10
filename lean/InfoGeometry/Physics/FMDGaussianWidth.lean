/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.RealSiegelSpace
import InfoGeometry.Geometry.RealGaussianWorldtube
import InfoGeometry.OperatorAlgebra.MatrixGaussianKernel
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
set_option autoImplicit false

/-!
# Real anisotropic Gaussian covariance and precision

For `a > 0` and a real subunit vector `β`, the contracted covariance is
`a • (1 - β βᵀ)` and its precision is
`a⁻¹ • (1 + (1 - βᵀβ)⁻¹ • β βᵀ)`. Both ordered inverse laws and positive
definiteness are proved. The longitudinal contraction and unchanged transverse
directions are explicit; a nonzero axial contraction in dimension three cannot
be represented by one scalar width.

The actual Gaussian covariance is read through the existing native Gaussian
kernel owner. The existing Fisher matrix form receives a certified inverse.
For probability precision `P`, the Siegel coordinate is the real pair
`(-Q, P/2)`, corresponding to amplitude precision `P/2 + i Q`. In the
convention `ψ(x) = exp(-xᵀ W x / 2)`, Born probability precision is
`2 * Re W`. These matrix-coordinate statements do not construct an L² spinor.
No complex carrier is introduced here.

This is finite covariance geometry. An equal-time contracted scalar envelope
does not establish closure of a relativistic spinor wavepacket ansatz under
all boosts, nor closure under nonlinear radial UCOM transformations.
-/

noncomputable section

namespace InfoGeometry.Physics.FMDGaussianWidth

open Matrix
open InfoGeometry.Geometry.RealGaussianWorldtube
open InfoGeometry.OperatorAlgebra.MatrixGaussianKernel
open InfoGeometry.Architecture.MatrixSymmetricCone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Covariance of an isotropic Gaussian after the stated longitudinal contraction. -/
def contractedCovariance (a : ℝ) (β : n → ℝ) : Matrix n n ℝ :=
  a • covariance β

/-- Explicit precision; its interpretation as an inverse is proved below. -/
def contractedPrecision (a : ℝ) (β : n → ℝ) : Matrix n n ℝ :=
  a⁻¹ • precision β

private theorem outer_sq (β : n → ℝ) :
    vecMulVec β β * vecMulVec β β = (β ⬝ᵥ β) • vecMulVec β β := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- Direct multiplication certifies the covariance and precision relation. -/
theorem covariance_mul_precision (a : ℝ) (β : n → ℝ)
    (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1) :
    contractedCovariance a β * contractedPrecision a β = 1 := by
  calc
    _ = (a * a⁻¹) •
        (InfoGeometry.Geometry.RealGaussianWorldtube.covariance β *
          InfoGeometry.Geometry.RealGaussianWorldtube.precision β) := by
      simp only [contractedCovariance, contractedPrecision,
        covariance, precision,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    _ = 1 := by
      rw [mul_inv_cancel₀ ha, one_smul,
        InfoGeometry.Geometry.RealGaussianWorldtube.covariance_mul_precision_of_ne β hβ]

/-- The reverse product is certified as well. -/
theorem precision_mul_covariance (a : ℝ) (β : n → ℝ)
    (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1) :
    contractedPrecision a β * contractedCovariance a β = 1 :=
  calc
    contractedPrecision a β * contractedCovariance a β =
        (a⁻¹ * a) •
          (InfoGeometry.Geometry.RealGaussianWorldtube.precision β *
            InfoGeometry.Geometry.RealGaussianWorldtube.covariance β) := by
      simp only [contractedPrecision, contractedCovariance, precision, covariance,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    _ = 1 := by
      rw [inv_mul_cancel₀ ha, one_smul,
        InfoGeometry.Geometry.RealGaussianWorldtube.precision_mul_covariance_of_ne β hβ]

theorem covariance_inv (a : ℝ) (β : n → ℝ)
    (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1) :
    (contractedCovariance a β)⁻¹ = contractedPrecision a β :=
  Matrix.inv_eq_right_inv (covariance_mul_precision a β ha hβ)

theorem precision_inv (a : ℝ) (β : n → ℝ)
    (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1) :
    (contractedPrecision a β)⁻¹ = contractedCovariance a β :=
  Matrix.inv_eq_left_inv (covariance_mul_precision a β ha hβ)

/-- Positivity follows from a positive identity and a positive rank-one term. -/
theorem precision_posDef (a : ℝ) (β : n → ℝ)
    (ha : 0 < a) (hβ : β ⬝ᵥ β < 1) : (contractedPrecision a β).PosDef := by
  change (a⁻¹ • InfoGeometry.Geometry.RealGaussianWorldtube.precision β).PosDef
  exact (InfoGeometry.Geometry.RealGaussianWorldtube.precision_posDef β hβ).smul
    (inv_pos.mpr ha)

/-- The covariance is positive definite because it is the proved inverse of
the positive precision, without assuming the desired positivity as a field. -/
theorem covariance_posDef (a : ℝ) (β : n → ℝ)
    (ha : 0 < a) (hβ : β ⬝ᵥ β < 1) : (contractedCovariance a β).PosDef := by
  change (a • InfoGeometry.Geometry.RealGaussianWorldtube.covariance β).PosDef
  exact (InfoGeometry.Geometry.RealGaussianWorldtube.covariance_posDef β hβ).smul ha

/-- The covariance correction has no extra Lorentz-factor square. -/
theorem covariance_sub_isotropic (a : ℝ) (β : n → ℝ) :
    contractedCovariance a β - a • 1 = -a • vecMulVec β β := by
  change a • InfoGeometry.Geometry.RealGaussianWorldtube.covariance β - a • 1 = _
  exact InfoGeometry.Geometry.RealGaussianWorldtube.scaled_covariance_defect a β

/-- The actual quadratic covariance form, with all vector components retained. -/
theorem covariance_pair (a : ℝ) (β u v : n → ℝ) :
    u ⬝ᵥ (contractedCovariance a β *ᵥ v) =
      a * (u ⬝ᵥ v - (u ⬝ᵥ β) * (β ⬝ᵥ v)) := by
  simp only [contractedCovariance, covariance, smul_mulVec, sub_mulVec, one_mulVec,
    vecMulVec_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  simp only [op_smul_eq_smul, smul_eq_mul]
  ring

/-- The longitudinal vector has the contracted variance eigenvalue. -/
theorem covariance_mulVec_parallel (a : ℝ) (β : n → ℝ) :
    contractedCovariance a β *ᵥ β = (a * (1 - β ⬝ᵥ β)) • β := by
  unfold contractedCovariance
  rw [smul_mulVec,
    InfoGeometry.Geometry.RealGaussianWorldtube.covariance_mulVec_self]
  simp only [smul_smul]

/-- Every direction orthogonal to the boost vector keeps the original width. -/
theorem covariance_mulVec_perpendicular (a : ℝ) (β v : n → ℝ)
    (hv : β ⬝ᵥ v = 0) : contractedCovariance a β *ᵥ v = a • v := by
  unfold contractedCovariance
  rw [smul_mulVec,
    InfoGeometry.Geometry.RealGaussianWorldtube.covariance_mulVec_of_dotProduct_eq_zero
      β v hv]

/-- A nonzero axial contraction in three dimensions is genuinely anisotropic. -/
theorem axis_covariance_not_scalar (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ∃ r : ℝ, contractedCovariance a ![b, 0, 0] = r • 1 := by
  rintro ⟨r, hr⟩
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hr
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hr
  norm_num [contractedCovariance, covariance, Matrix.vecMulVec, Matrix.one_apply] at h0 h1
  have hz : a * b ^ 2 = 0 := by nlinarith
  exact (mul_ne_zero ha (pow_ne_zero 2 hb)) hz

/-- The native Gaussian kernel has precisely the proved anisotropic covariance. -/
theorem gaussianKernel_covariance
    {m : Type*} [Fintype m] (B : Matrix n m ℝ) (a : ℝ) (β : n → ℝ)
    (ha : 0 < a) (hβ : β ⬝ᵥ β < 1) (x : EuclideanSpace ℝ m)
    (u v : EuclideanSpace ℝ n) :
    ProbabilityTheory.covarianceBilin
        (gaussianKernel B (contractedPrecision a β) x) u v =
      a * (u ⬝ᵥ v - (u ⬝ᵥ β) * (β ⬝ᵥ v)) := by
  rw [covarianceBilin_gaussianKernel B _ (precision_posDef a β ha hβ),
    precision_inv a β ha.ne' hβ.ne]
  exact covariance_pair a β u v

private theorem precision_mul_outer
    (a : ℝ) (β : n → ℝ) (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1)
    : contractedPrecision a β * vecMulVec β β =
      (a⁻¹ * (1 - β ⬝ᵥ β)⁻¹) • vecMulVec β β := by
  have hd : 1 - β ⬝ᵥ β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  simp only [contractedPrecision, precision, smul_mul_assoc, add_mul, one_mul,
    outer_sq, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  field_simp [ha, hd]
  ring

/-- A closed Fisher-energy formula in the rank-one longitudinal direction.
The inverse argument is the actual certified covariance inverse. This is a
finite matrix tangent calculation, not a Fisher-to-gravity assertion. -/
theorem fisherRaoMetric_longitudinal
    (a : ℝ) (β : n → ℝ) (ha : a ≠ 0) (hβ : β ⬝ᵥ β ≠ 1) :
    fisherRaoMetric (contractedCovariance a β)⁻¹
        (vecMulVec β β) (vecMulVec β β) =
      (1 / 2 : ℝ) * (a⁻¹ * (1 - β ⬝ᵥ β)⁻¹) ^ 2 * (β ⬝ᵥ β) ^ 2 := by
  rw [covariance_inv a β ha hβ]
  unfold fisherRaoMetric
  rw [mul_assoc (contractedPrecision a β * vecMulVec β β)]
  simp only [precision_mul_outer a β ha hβ,
    smul_mul_assoc, mul_smul_comm, smul_smul, outer_sq,
    Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  ring

/-- Siegel coordinates for probability covariance `contractedCovariance`:
the positive amplitude precision is half the probability precision.
The phase precision is `Q`, so the first coordinate is `-Q`. -/
def contractedSiegelPoint {d : ℕ} (a : ℝ) (β : Fin d → ℝ)
    (ha : 0 < a) (hβ : β ⬝ᵥ β < 1) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsSymm) : InfoGeometry.Geometry.Cartan.RealSiegelSpace d where
  X := -Q
  Y := (1 / 2 : ℝ) • contractedPrecision a β
  X_symm := hQ.neg
  Y_symm := ((precision_posDef a β ha hβ).smul
    (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian.isSymm
  Y_posDef := (precision_posDef a β ha hβ).smul
    (by norm_num : (0 : ℝ) < 1 / 2)

end InfoGeometry.Physics.FMDGaussianWidth
