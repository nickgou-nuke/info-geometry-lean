/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.RealSiegelSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Real worldtube covariance and precision

For a real finite vector `b` with `b dot b < 1`, the equal-time worldtube
precision is `I + (1 - b dot b)⁻¹ b bᵀ`. Its inverse is `I - b bᵀ`.
Both inverse identities and positive definiteness are proved from the
constructed matrices. The covariance defect and precision defect differ by
the factor `(1 - b dot b)⁻¹`; confusing them gives the wrong width contraction.

The final construction transports the existing real Siegel phase/damping
pair through an invertible linear change of coordinates. None of these
finite matrix results asserts that an on-shell Dirac Gaussian is closed
under a physical Lorentz boost, or that a nonlinear UCOM radial flow is
metaplectic.
-/

noncomputable section

namespace InfoGeometry.Geometry.RealGaussianWorldtube

open Matrix

section Worldtube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance factor of the equal-time quadratic profile. -/
def covariance (b : ι → ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.vecMulVec b b

/-- Damping precision factor; its denominator is certified below. -/
def precision (b : ι → ℝ) : Matrix ι ι ℝ :=
  1 + (1 - b ⬝ᵥ b)⁻¹ • Matrix.vecMulVec b b

private theorem outer_square (b : ι → ℝ) :
    Matrix.vecMulVec b b * Matrix.vecMulVec b b =
      (b ⬝ᵥ b) • Matrix.vecMulVec b b := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem covariance_isSymm (b : ι → ℝ) : (covariance b).IsSymm := by
  change (1 - Matrix.vecMulVec b b)ᵀ = 1 - Matrix.vecMulVec b b
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]

theorem precision_isSymm (b : ι → ℝ) : (precision b).IsSymm := by
  change (1 + (1 - b ⬝ᵥ b)⁻¹ • Matrix.vecMulVec b b)ᵀ =
    1 + (1 - b ⬝ᵥ b)⁻¹ • Matrix.vecMulVec b b
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

/-- Precision is positive definite because it is identity plus a positive Gram term. -/
theorem precision_posDef (b : ι → ℝ) (hb : b ⬝ᵥ b < 1) :
    (precision b).PosDef := by
  have hB : (Matrix.vecMulVec b b).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star b
  exact (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).add_posSemidef
    (hB.smul (inv_nonneg.mpr (sub_pos.mpr hb).le))

/-- Exact right-inverse certificate for the full, potentially nondiagonal matrices. -/
theorem precision_mul_covariance_of_ne (b : ι → ℝ) (hb : b ⬝ᵥ b ≠ 1) :
    precision b * covariance b = 1 := by
  have hd : 1 - b ⬝ᵥ b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hc : (1 - b ⬝ᵥ b)⁻¹ - 1 - (1 - b ⬝ᵥ b)⁻¹ * (b ⬝ᵥ b) = 0 := by
    field_simp [hd]
    ring
  calc
    precision b * covariance b =
      1 + ((1 - b ⬝ᵥ b)⁻¹ - 1 -
        (1 - b ⬝ᵥ b)⁻¹ * (b ⬝ᵥ b)) • Matrix.vecMulVec b b := by
      simp only [precision, covariance, Matrix.mul_sub, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, outer_square, smul_smul]
      module
    _ = 1 := by rw [hc]; simp

/-- The reverse product is valid whenever the longitudinal factor is nonzero,
without requiring the vector to be subunit. -/
theorem covariance_mul_precision_of_ne (b : ι → ℝ) (hb : b ⬝ᵥ b ≠ 1) :
    covariance b * precision b = 1 := by
  have h := congrArg Matrix.transpose (precision_mul_covariance_of_ne b hb)
  simpa only [Matrix.transpose_mul, (covariance_isSymm b).eq,
    (precision_isSymm b).eq, Matrix.transpose_one] using h

/-- Identification with Mathlib's nonsingular inverse uses the positivity certificate. -/
theorem precision_inv_eq_covariance (b : ι → ℝ) (hb : b ⬝ᵥ b < 1) :
    (precision b)⁻¹ = covariance b := by
  have hdet : IsUnit (precision b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (precision_posDef b hb).isUnit
  calc
    (precision b)⁻¹ = (precision b)⁻¹ * (precision b * covariance b) := by
      rw [precision_mul_covariance_of_ne b (ne_of_lt hb), Matrix.mul_one]
    _ = ((precision b)⁻¹ * precision b) * covariance b := by
      rw [Matrix.mul_assoc]
    _ = covariance b := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

theorem covariance_posDef (b : ι → ℝ) (hb : b ⬝ᵥ b < 1) :
    (covariance b).PosDef := by
  rw [← precision_inv_eq_covariance b hb]
  exact (precision_posDef b hb).inv

/-- The covariance contracts only the component along the selected velocity. -/
theorem covariance_mulVec_self (b : ι → ℝ) :
    covariance b *ᵥ b = (1 - b ⬝ᵥ b) • b := by
  simp only [covariance, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  module

/-- Every transverse vector is fixed by the covariance. -/
theorem covariance_mulVec_of_dotProduct_eq_zero (b v : ι → ℝ)
    (hv : b ⬝ᵥ v = 0) : covariance b *ᵥ v = v := by
  simp [covariance, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hv]

/-- Every transverse vector is also fixed by the precision. -/
theorem precision_mulVec_of_dotProduct_eq_zero (b v : ι → ℝ)
    (hv : b ⬝ᵥ v = 0) : precision b *ᵥ v = v := by
  simp [precision, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hv]

/-- Correct width defect: there is no additional gamma-squared factor. -/
theorem scaled_covariance_defect (a : ℝ) (b : ι → ℝ) :
    a • covariance b - a • (1 : Matrix ι ι ℝ) =
      (-a) • Matrix.vecMulVec b b := by
  simp only [covariance, smul_sub]
  module

/-- The reciprocal factor occurs in the precision defect instead. -/
theorem scaled_precision_defect (a : ℝ) (b : ι → ℝ) :
    a • precision b - a • (1 : Matrix ι ι ℝ) =
      (a * (1 - b ⬝ᵥ b)⁻¹) • Matrix.vecMulVec b b := by
  simp only [precision, smul_add, smul_smul]
  module

end Worldtube

section RealSiegel

open InfoGeometry.Geometry.Cartan

/-- A subluminal worldtube gives an actual point of the existing real Siegel carrier. -/
def worldtubeSiegel {d : ℕ} (b : Fin d → ℝ) (hb : b ⬝ᵥ b < 1) :
    RealSiegelSpace d where
  X := 0
  Y := precision b
  X_symm := Matrix.isSymm_zero
  Y_symm := precision_isSymm b
  Y_posDef := precision_posDef b hb

/-- Invertible coordinate changes act by congruence on both phase and damping precision. -/
def siegelCongruence {d : ℕ} (Z : RealSiegelSpace d)
    (B : MatrixN d) (hB : IsUnit B) : RealSiegelSpace d where
  X := Bᵀ * Z.X * B
  Y := Bᵀ * Z.Y * B
  X_symm := by
    change (Bᵀ * Z.X * B)ᵀ = Bᵀ * Z.X * B
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Z.X_symm.eq, Matrix.mul_assoc]
  Y_symm := by
    change (Bᵀ * Z.Y * B)ᵀ = Bᵀ * Z.Y * B
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Z.Y_symm.eq, Matrix.mul_assoc]
  Y_posDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Z.Y_posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hB)

/-- The transported damping form evaluates on the transformed coordinates. -/
theorem siegelCongruence_damping {d : ℕ} (Z : RealSiegelSpace d)
    (B : MatrixN d) (hB : IsUnit B) (v : Fin d → ℝ) :
    v ⬝ᵥ ((siegelCongruence Z B hB).Y *ᵥ v) =
      (B *ᵥ v) ⬝ᵥ (Z.Y *ᵥ (B *ᵥ v)) := by
  change v ⬝ᵥ ((Bᵀ * Z.Y * B) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

end RealSiegel

end InfoGeometry.Geometry.RealGaussianWorldtube
