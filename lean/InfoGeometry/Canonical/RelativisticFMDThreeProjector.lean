/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Finite three-projector kinematics for an RFMD packet contract

This owner formalizes positive packet-width parameters, their stipulated
longitudinal boost rescaling, and the exact screen/null-sector action of the
existing loxodromic matrix flow.  It also reuses the finite Majorana-projector
conjugacy to `P₀`.  It does not define a spacetime Gaussian, an overlap
integral, a spinor representation, or a physical RFMD solution.  In
particular, the light-front width laws below are parameter data; they do not
assert that the separate null-coordinate quadratic terms are a Minkowski
Gaussian.
-/

noncomputable section

namespace InfoGeometry.Canonical.RelativisticFMDThreeProjector

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.MajoranaHorizonFiniteProjector

/-- Positive transverse and light-front widths for the three-sector packet
parameter contract. -/
def LoxodromicFMDPacket : Type :=
  { p : ℝ × ℝ × ℝ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 }

def LoxodromicFMDPacket.sigmaPerp (q : LoxodromicFMDPacket) : ℝ := q.1.1
theorem LoxodromicFMDPacket.h_perp_pos (q : LoxodromicFMDPacket) : 0 < q.sigmaPerp := q.2.1
def LoxodromicFMDPacket.sigmaPlus (q : LoxodromicFMDPacket) : ℝ := q.1.2.1
theorem LoxodromicFMDPacket.h_plus_pos (q : LoxodromicFMDPacket) : 0 < q.sigmaPlus := q.2.2.1
def LoxodromicFMDPacket.sigmaMinus (q : LoxodromicFMDPacket) : ℝ := q.1.2.2
theorem LoxodromicFMDPacket.h_minus_pos (q : LoxodromicFMDPacket) : 0 < q.sigmaMinus := q.2.2.2

/-- The stipulated longitudinal boost action on light-front widths. -/
def boostPacketWidths (ζ : ℝ) (q : LoxodromicFMDPacket) : LoxodromicFMDPacket :=
  ⟨⟨q.sigmaPerp, Real.exp (2 * ζ) * q.sigmaPlus, Real.exp (-2 * ζ) * q.sigmaMinus⟩,
    q.h_perp_pos,
    mul_pos (Real.exp_pos _) q.h_plus_pos,
    mul_pos (Real.exp_pos _) q.h_minus_pos⟩

/-- The screen width and light-front width product are invariant under the
parameter rescaling, for every real rapidity. -/
theorem boost_preserves_screen_width_and_lightfront_area
    (ζ : ℝ) (q : LoxodromicFMDPacket) :
    (boostPacketWidths ζ q).sigmaPerp = q.sigmaPerp ∧
      (boostPacketWidths ζ q).sigmaPlus * (boostPacketWidths ζ q).sigmaMinus =
        q.sigmaPlus * q.sigmaMinus := by
  refine ⟨rfl, ?_⟩
  dsimp [boostPacketWidths]
  calc
    Real.exp (2 * ζ) * q.sigmaPlus * (Real.exp (-2 * ζ) * q.sigmaMinus) =
        (Real.exp (2 * ζ) * Real.exp (-2 * ζ)) * (q.sigmaPlus * q.sigmaMinus) := by ring
    _ = Real.exp (2 * ζ + -2 * ζ) * (q.sigmaPlus * q.sigmaMinus) := by
      rw [← Real.exp_add]
    _ = q.sigmaPlus * q.sigmaMinus := by simp

private theorem J3_mul_P0 : J3 * P0 = J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J3, P0, Matrix.mul_apply, Fin.sum_univ_four]

private theorem P0_mul_J3 : P0 * J3 = J3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J3, P0, Matrix.mul_apply, Fin.sum_univ_four]

private theorem J3_mul_P1 : J3 * P1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J3, P1, Matrix.mul_apply, Fin.sum_univ_four]

private theorem J3_mul_P2 : J3 * P2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J3, P2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Closed-form transverse spin rotation extended by the identity on the two
longitudinal sectors. -/
def screenRotation (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - P0) + Real.cos θ • P0 + Real.sin θ • J3

theorem screenRotation_mul_P0 (θ : ℝ) :
    screenRotation θ * P0 = Real.cos θ • P0 + Real.sin θ • J3 := by
  rw [screenRotation, add_mul, add_mul, sub_mul, one_mul,
    smul_mul_assoc, smul_mul_assoc, projectors_idempotent.2.2, J3_mul_P0]
  simp

theorem P0_mul_screenRotation (θ : ℝ) :
    P0 * screenRotation θ = Real.cos θ • P0 + Real.sin θ • J3 := by
  rw [screenRotation, mul_add, mul_add, mul_sub, mul_one,
    mul_smul_comm, mul_smul_comm, projectors_idempotent.2.2, P0_mul_J3]
  simp

/-- The transverse rotation preserves the screen on both sides. -/
theorem screenRotation_commutes_with_P0 (θ : ℝ) :
    screenRotation θ * P0 = P0 * screenRotation θ := by
  rw [screenRotation_mul_P0, P0_mul_screenRotation]

/-- The full loxodromic flow acts on the screen only by its `J₃` rotation;
its longitudinal rapidity does not enter this projected action. -/
theorem loxodromicFlow_mul_P0 (ζ θ : ℝ) :
    loxodromicFlow 1 ζ θ * P0 = Real.cos θ • P0 + Real.sin θ • J3 := by
  simp only [loxodromicFlow, mul_one, add_mul, smul_mul_assoc]
  obtain ⟨_, _, h10, _, h20, _⟩ := projectors_orthogonal
  rw [h10, h20, projectors_idempotent.2.2, J3_mul_P0]
  simp

/-- The same loxodromic flow scales the outgoing null sector by `e^ζ`. -/
theorem loxodromicFlow_mul_P1 (ζ θ : ℝ) :
    loxodromicFlow 1 ζ θ * P1 = Real.exp ζ • P1 := by
  simp only [loxodromicFlow, mul_one, add_mul, smul_mul_assoc]
  obtain ⟨_, h21, _, h01, _, _⟩ := projectors_orthogonal
  rw [projectors_idempotent.1, h21, h01, J3_mul_P1]
  simp

/-- The same loxodromic flow scales the incoming null sector by `e^(−ζ)`. -/
theorem loxodromicFlow_mul_P2 (ζ θ : ℝ) :
    loxodromicFlow 1 ζ θ * P2 = Real.exp (-ζ) • P2 := by
  simp only [loxodromicFlow, mul_one, add_mul, smul_mul_assoc]
  obtain ⟨h12, _, _, _, _, h02⟩ := projectors_orthogonal
  rw [h12, projectors_idempotent.2.1, h02, J3_mul_P2]
  simp

/-- Reduced Gaussian width factor `σᵢ σⱼ / (σᵢ + σⱼ)` used in the
finite-dimensional orbital prefactors. -/
def reducedWidthFactor (σᵢ σⱼ : ℝ) : ℝ := σᵢ * σⱼ / (σᵢ + σⱼ)

theorem reducedWidthFactor_scale (c σᵢ σⱼ : ℝ)
    (hc : 0 < c) (hᵢ : 0 < σᵢ) (hⱼ : 0 < σⱼ) :
    reducedWidthFactor (c * σᵢ) (c * σⱼ) = c * reducedWidthFactor σᵢ σⱼ := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsum : σᵢ + σⱼ ≠ 0 := (add_pos hᵢ hⱼ).ne'
  unfold reducedWidthFactor
  rw [show c * σᵢ + c * σⱼ = c * (σᵢ + σⱼ) by ring]
  field_simp [hc0, hsum]

/-- Under a common rapidity, the product of the outgoing and incoming reduced
width factors is invariant.  This is the exact prefactor cancellation available
without asserting a spacetime overlap integral. -/
theorem reducedWidthFactor_lightfront_product_invariant
    (ζ sigmaPlusI sigmaPlusJ sigmaMinusI sigmaMinusJ : ℝ)
    (hPlusI : 0 < sigmaPlusI) (hPlusJ : 0 < sigmaPlusJ)
    (hMinusI : 0 < sigmaMinusI) (hMinusJ : 0 < sigmaMinusJ) :
    reducedWidthFactor (Real.exp (2 * ζ) * sigmaPlusI)
        (Real.exp (2 * ζ) * sigmaPlusJ) *
      reducedWidthFactor (Real.exp (-2 * ζ) * sigmaMinusI)
        (Real.exp (-2 * ζ) * sigmaMinusJ) =
      reducedWidthFactor sigmaPlusI sigmaPlusJ *
        reducedWidthFactor sigmaMinusI sigmaMinusJ := by
  rw [reducedWidthFactor_scale (Real.exp (2 * ζ)) sigmaPlusI sigmaPlusJ
      (Real.exp_pos _) hPlusI hPlusJ,
    reducedWidthFactor_scale (Real.exp (-2 * ζ)) sigmaMinusI sigmaMinusJ
      (Real.exp_pos _) hMinusI hMinusJ]
  calc
    Real.exp (2 * ζ) * reducedWidthFactor sigmaPlusI sigmaPlusJ *
        (Real.exp (-2 * ζ) * reducedWidthFactor sigmaMinusI sigmaMinusJ) =
      (Real.exp (2 * ζ) * Real.exp (-2 * ζ)) *
        (reducedWidthFactor sigmaPlusI sigmaPlusJ *
          reducedWidthFactor sigmaMinusI sigmaMinusJ) := by ring
    _ = reducedWidthFactor sigmaPlusI sigmaPlusJ *
        reducedWidthFactor sigmaMinusI sigmaMinusJ := by
      rw [← Real.exp_add]
      simp

/-- The existing finite change of basis carries the Majorana/Cuntz screen
projector exactly to the horizon screen. -/
theorem majorana_screen_conjugates_to_P0 :
    majoranaToHorizonBasis * InfoGeometry.MajoranaKMSState.finiteProjector *
      horizonToMajoranaBasis = P0 :=
  finiteProjector_conjugates_to_horizonP0

section OverlapBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rapidity diagonal for the outgoing spin-½ block. -/
def rapidityDiagonalPlus (ζ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => Real.exp (ζ i / 2))

/-- Rapidity diagonal for the incoming spin-½ block. -/
def rapidityDiagonalMinus (ζ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => Real.exp (-ζ i / 2))

/-- Algebraic outgoing block obtained from a rest-frame overlap matrix. -/
def boostedPlusBlock (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  rapidityDiagonalPlus ζ * S₀ * rapidityDiagonalPlus ζ

/-- Algebraic incoming block obtained from a rest-frame overlap matrix. -/
def boostedMinusBlock (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  rapidityDiagonalMinus ζ * S₀ * rapidityDiagonalMinus ζ

/-- Entrywise form of `S⁺ = D₊ S₀ D₊`. This is a finite matrix identity; it
assumes the rest-frame block `S₀` has already been defined. -/
theorem boostedPlusBlock_apply (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) (i j : ι) :
    boostedPlusBlock ζ S₀ i j =
      Real.exp (ζ i / 2) * S₀ i j * Real.exp (ζ j / 2) := by
  simp [boostedPlusBlock, rapidityDiagonalPlus, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- Entrywise form of `S⁻ = D₋ S₀ D₋`. -/
theorem boostedMinusBlock_apply (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) (i j : ι) :
    boostedMinusBlock ζ S₀ i j =
      Real.exp (-ζ i / 2) * S₀ i j * Real.exp (-ζ j / 2) := by
  simp [boostedMinusBlock, rapidityDiagonalMinus, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- Exact determinant scaling for the outgoing block, without a numerical
conditioning or equilibration claim. -/
theorem boostedPlusBlock_det (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) :
    Matrix.det (boostedPlusBlock ζ S₀) =
      Matrix.det (rapidityDiagonalPlus ζ) * Matrix.det S₀ *
        Matrix.det (rapidityDiagonalPlus ζ) := by
  simp [boostedPlusBlock, Matrix.det_mul, mul_assoc]

/-- Exact determinant scaling for the incoming block. -/
theorem boostedMinusBlock_det (ζ : ι → ℝ) (S₀ : Matrix ι ι ℝ) :
    Matrix.det (boostedMinusBlock ζ S₀) =
      Matrix.det (rapidityDiagonalMinus ζ) * Matrix.det S₀ *
        Matrix.det (rapidityDiagonalMinus ζ) := by
  simp [boostedMinusBlock, Matrix.det_mul, mul_assoc]

end OverlapBlocks

end InfoGeometry.Canonical.RelativisticFMDThreeProjector
