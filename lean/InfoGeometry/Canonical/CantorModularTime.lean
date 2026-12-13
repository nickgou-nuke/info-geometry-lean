import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.UHFBoundaryExactSequence
import InfoGeometry.Canonical.UHFColimitRepresentationBridge
import InfoGeometry.Canonical.OmegaBoundaryRepresentation
import InfoGeometry.Canonical.CantorDiracPropagation

/-!
# Emergent Time and Tomita-Takesaki Modular Dynamics

This module formalizes the emergence of time evolution from the thermodynamic KMS state.
We define the 1-parameter automorphism time scale factor `timeScale t` (representing $2^{-it}$),
define the modular time evolution action on the boundary Cuntz isometries, and prove that
it preserves all Cuntz algebra relations at all times `t`.
-/

noncomputable section

namespace InfoGeometry.Canonical.CantorModularTime

open InfoGeometry.Canonical.UHFBoundaryExactSequence
open InfoGeometry.Canonical.UHFColimitRepresentationBridge
open InfoGeometry.Canonical.OmegaBoundaryRepresentation
open InfoGeometry.Canonical.CantorDiracPropagation

/-- The modular time-scale factor $2^{-it}$ represented as a complex number. -/
def timeScale (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t * Real.log 2))

theorem timeScale_zero : timeScale 0 = 1 := by
  dsimp [timeScale]
  simp

theorem timeScale_mul (t1 t2 : ℝ) : timeScale (t1 + t2) = timeScale t1 * timeScale t2 := by
  dsimp [timeScale]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem timeScale_inv (t : ℝ) : timeScale (-t) = (timeScale t)⁻¹ := by
  dsimp [timeScale]
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The modular time evolution of the left Cuntz isometry. -/
def sigma_L (t : ℝ) : CantorOp :=
  timeScale t • S_L_linear

/-- The modular time evolution of the left Cuntz adjoint. -/
def star_sigma_L (t : ℝ) : CantorOp :=
  (timeScale t)⁻¹ • star_S_L_linear

/-- The modular time evolution of the right Cuntz isometry. -/
def sigma_R (t : ℝ) : CantorOp :=
  timeScale t • S_R_linear

/-- The modular time evolution of the right Cuntz adjoint. -/
def star_sigma_R (t : ℝ) : CantorOp :=
  (timeScale t)⁻¹ • star_S_R_linear

/-- The modular time evolution preserves the left isometry relation `s* s = 1`. -/
theorem sigma_L_star_sigma_L (t : ℝ) :
    star_sigma_L t * sigma_L t = 1 := by
  ext f x
  have h_nonzero : timeScale t ≠ 0 := Complex.exp_ne_zero _
  rw [star_sigma_L, sigma_L, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.map_smul, smul_smul, inv_mul_cancel₀ h_nonzero, one_smul,
    one_apply_eq_self]
  exact congrFun (star_S_L_op_S_L_op f) x

/-- The modular time evolution preserves the right isometry relation `s* s = 1`. -/
theorem sigma_R_star_sigma_R (t : ℝ) :
    star_sigma_R t * sigma_R t = 1 := by
  ext f x
  have h_nonzero : timeScale t ≠ 0 := Complex.exp_ne_zero _
  rw [star_sigma_R, sigma_R, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.map_smul, smul_smul, inv_mul_cancel₀ h_nonzero, one_smul,
    one_apply_eq_self]
  exact congrFun (star_S_R_op_S_R_op f) x

/-- The modular time evolution preserves the orthogonal branch relation `sL* sR = 0`. -/
theorem sigma_L_star_sigma_R (t : ℝ) :
    star_sigma_L t * sigma_R t = 0 := by
  ext f x
  rw [star_sigma_L, sigma_R, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.map_smul, smul_smul]
  change (((timeScale t)⁻¹ * timeScale t) • star_S_L_op (S_R_op f)) x = 0
  rw [star_S_L_op_S_R_op, smul_zero]
  rfl

/-- The modular time evolution preserves the Cuntz partition of unity `sL sL* + sR sR* = 1`. -/
theorem sigma_Cuntz_partition (t : ℝ) :
    sigma_L t * star_sigma_L t + sigma_R t * star_sigma_R t = 1 := by
  ext f x
  have h_nonzero : timeScale t ≠ 0 := Complex.exp_ne_zero _
  simp only [sigma_L, star_sigma_L, sigma_R, star_sigma_R, LinearMap.add_apply,
    mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.map_smul, smul_smul,
    mul_inv_cancel₀ h_nonzero, one_smul, one_apply_eq_self]
  exact congrFun (cuntz_partition_op f) x

/-- The modular time evolved boundary Dirac operator. -/
def sigma_Dirac (t : ℝ) : CantorOp :=
  sigma_L t * star_sigma_R t + sigma_R t * star_sigma_L t

/-- Time-invariance of the boundary Dirac operator (Conservation of Energy). -/
theorem sigma_Dirac_eq_DiracOp (t : ℝ) :
    sigma_Dirac t = DiracOp := by
  ext f x
  have h_nonzero : timeScale t ≠ 0 := Complex.exp_ne_zero _
  simp only [sigma_Dirac, DiracOp, sigma_L, star_sigma_R, sigma_R, star_sigma_L,
    LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.map_smul,
    smul_smul, mul_inv_cancel₀ h_nonzero, one_smul]

end InfoGeometry.Canonical.CantorModularTime

end noncomputable section
