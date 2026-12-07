/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.LorentzianSolderingObstructions
import InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
import InfoGeometry.OperatorAlgebra.RealWeylAdjointSpinRepresentation

/-!
# Lorentz equivariance of the four-dimensional Weyl-vector range

The paired Pauli vector is equivariant under the actual Weyl representation
`diag(g, (g⁻¹)ᴴ)`, for `g : SL(2, ℂ)`. Its lower block follows from adjugation.
This does not identify the full sixteen-dimensional real Peirce odd sector
with spacetime or construct the derivation lane required by `SolderingOneForm`.
-/

noncomputable section

namespace InfoGeometry.Canonical.LorentzianVectorSolderingEquivariance

open Matrix
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.Canonical.EmergentSpacetimeSolderingBridge
open InfoGeometry.Canonical.LorentzianSolderingObstructions
open InfoGeometry.OperatorAlgebra.MaurerCartanFrameTransport

open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
  (paravectorMat pauli4 lorentzDilationMat paravectorMat_lorentzDilation)
open InfoGeometry.OperatorAlgebra.RealWeylAdjointSpinRepresentation
  (SL2C rightWeyl rightWeyl_one rightWeyl_mul)

theorem pauliSoldering_eq_paravectorMat (v : FourVector) :
    pauliSolderingLinear v = paravectorMat v := by
  rw [pauliSolderingLinear_apply, pauliSoldering_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paravectorMat, pauli4, Fin.sum_univ_four,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma1,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma2,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma3] <;> ring

/-- Sigma-bar is the adjugate of sigma, including singular and null vectors. -/
theorem pauliSoldering_spatialFlip_eq_adjugate (v : FourVector) :
    pauliSolderingLinear (spatialFlipLinear v) = (pauliSolderingLinear v).adjugate := by
  simp only [pauliSolderingLinear_apply, pauliSoldering_eq, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatialFlipLinear] <;> ring

theorem pauliSoldering_lorentz_covariance (g : SL2C) (v : FourVector) :
    pauliSolderingLinear ((lorentzDilationMat (g : Mat2C)).mulVec v) =
      (g : Mat2C) * pauliSolderingLinear v * (g : Mat2C)ᴴ := by
  simp only [pauliSoldering_eq_paravectorMat]
  exact paravectorMat_lorentzDilation (g : Mat2C) v

/-- The lower block transforms by inverse adjoints, using the determinant-one certificate. -/
theorem pauliBar_lorentz_covariance (g : SL2C) (v : FourVector) :
    pauliSolderingLinear
        (spatialFlipLinear ((lorentzDilationMat (g : Mat2C)).mulVec v)) =
      (rightWeyl g : Mat2C) * pauliSolderingLinear (spatialFlipLinear v) *
        ((g⁻¹ : SL2C) : Mat2C) := by
  change _ = (((g⁻¹ : SL2C) : Mat2C)ᴴ) *
    pauliSolderingLinear (spatialFlipLinear v) * ((g⁻¹ : SL2C) : Mat2C)
  rw [pauliSoldering_spatialFlip_eq_adjugate, pauliSoldering_lorentz_covariance]
  simp only [Matrix.adjugate_mul_distrib, ← Matrix.adjugate_conjTranspose,
    Matrix.SpecialLinearGroup.coe_inv, pauliSoldering_spatialFlip_eq_adjugate, mul_assoc]

/-- The actual two Weyl factors, assembled in the existing block-matrix carrier. -/
def weylBlock (g : SL2C) : BlockMat2C :=
  evenBlock (g : Mat2C) (rightWeyl g : Mat2C)

@[simp] theorem weylBlock_one : weylBlock 1 = 1 := by
  simp only [weylBlock, rightWeyl_one, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenBlock]

theorem weylBlock_mul (g h : SL2C) : weylBlock (g * h) = weylBlock g * weylBlock h := by
  simp only [weylBlock, rightWeyl_mul, Matrix.SpecialLinearGroup.coe_mul,
    evenBlock_mul_evenBlock]

def weylBlockUnit (g : SL2C) : BlockMat2Cˣ where
  val := weylBlock g
  inv := weylBlock g⁻¹
  val_inv := by rw [← weylBlock_mul, mul_inv_cancel, weylBlock_one]
  inv_val := by rw [← weylBlock_mul, inv_mul_cancel, weylBlock_one]

/-- A group representation, rather than arbitrary grading-preserving isotropy. -/
def weylBlockRepresentation : SL2C →* BlockMat2Cˣ where
  toFun := weylBlockUnit
  map_one' := by apply Units.ext; exact weylBlock_one
  map_mul' g h := by apply Units.ext; exact weylBlock_mul g h

/-- Active conjugation intertwines with the already-owned real Lorentz matrix. -/
theorem weylVectorLinear_equivariant (g : SL2C) (v : FourVector) :
    (weylBlockUnit g : BlockMat2C) * weylVectorLinear v *
        (↑((weylBlockUnit g)⁻¹) : BlockMat2C) =
      weylVectorLinear ((lorentzDilationMat (g : Mat2C)).mulVec v) := by
  change evenBlock (g : Mat2C) (rightWeyl g : Mat2C) *
      oddBlock (pauliSolderingLinear v) (pauliSolderingLinear (spatialFlipLinear v)) *
      evenBlock ((g⁻¹ : SL2C) : Mat2C) (rightWeyl g⁻¹ : Mat2C) =
    oddBlock _ _
  rw [evenBlock_mul_oddBlock, oddBlock_mul_evenBlock]
  apply congrArg₂ oddBlock
  · change (g : Mat2C) * pauliSolderingLinear v *
      ((((g⁻¹ : SL2C)⁻¹ : SL2C) : Mat2C)ᴴ) = _
    rw [inv_inv]
    exact (pauliSoldering_lorentz_covariance g v).symm
  · exact (pauliBar_lorentz_covariance g v).symm

/-- The repository's frame transport uses inverse conjugation. -/
theorem weylVectorLinear_frameTransport (g : SL2C) (v : FourVector) :
    frameTransport (weylBlockUnit g)⁻¹ (weylVectorLinear v) =
      weylVectorLinear ((lorentzDilationMat (g : Mat2C)).mulVec v) := by
  simpa only [frameTransport, inv_inv] using weylVectorLinear_equivariant g v

/-- The correct real four-dimensional range is invariant under every such unit. -/
theorem weylVectorSubmodule_stable (g : SL2C) {X : BlockMat2C}
    (hX : X ∈ weylVectorSubmodule) :
    (weylBlockUnit g : BlockMat2C) * X * (↑((weylBlockUnit g)⁻¹) : BlockMat2C) ∈
      weylVectorSubmodule := by
  rcases hX with ⟨v, rfl⟩
  rw [weylVectorLinear_equivariant]
  exact ⟨_, rfl⟩

end InfoGeometry.Canonical.LorentzianVectorSolderingEquivariance
