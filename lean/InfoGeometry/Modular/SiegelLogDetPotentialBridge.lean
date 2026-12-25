/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.OperatorLogDetDikinGeometry
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

/-!
# Log-determinant potential under the finite Siegel action

This file composes the existing finite-dimensional Siegel imaginary-part
congruence with the native log-determinant congruence theorem. The resulting
identity is on `Matrix (Fin g) (Fin g) ℂ`; it makes no infinite-dimensional,
operator-logarithm, or Fredholm-determinant claim.
-/

noncomputable section

namespace InfoGeometry.Modular.SiegelLogDetPotentialBridge

open Matrix
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.GrandUnification
open InfoGeometry.Geometry.Cartan
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
open scoped ComplexOrder

/-- The negative log-determinant of the Siegel imaginary part changes under
the fractional-linear action by twice the logarithm of the determinant norm
of its genuine matrix automorphy factor `C * τ + D`.

The carrier is the finite complex matrix algebra `Matrix (Fin g) ℂ`. -/
theorem negLogDet_opIm_siegelSmul {g : ℕ}
    (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    negLogDet (opIm (siegelSmul γ τ).val) =
      negLogDet (opIm τ.val) +
        2 * Real.log ‖(siegelJ γ τ).det‖ := by
  let W := siegelJ γ τ
  let B := opIm τ.val
  have hBpos : B.PosDef := siegelUpperHalfSpace_opIm_posDef τ
  have hBunit : IsUnit B := hBpos.isUnit
  have hWunit : IsUnit W := siegelJ_isUnit γ τ
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hWunit
  have hWinvunit : IsUnit W⁻¹ := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    exact Matrix.isUnit_nonsing_inv_det W hWdet
  have hCunit : IsUnit (W⁻¹ᴴ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hWinvunit).star
  have hIm : opIm (siegelSmul γ τ).val = W⁻¹ᴴ * B * W⁻¹ := by
    simpa [W, B, siegelJ] using
      (opIm_fractionalLinear_congruence
        (realSymplectic_fromBlocks_isJUnitary γ).2
        (siegelJ_isUnit γ τ))
  have hcong := negLogDet_congr B W⁻¹ᴴ hBunit hCunit
  have hdetNorm : ‖(W⁻¹ᴴ).det‖ = ‖W.det‖⁻¹ := by
    simp [Matrix.det_conjTranspose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hdet_ne : W.det ≠ 0 := hWdet.ne_zero
  have hnorm_ne : ‖W.det‖ ≠ 0 := norm_ne_zero_iff.mpr hdet_ne
  have hlog : Real.log ‖(W⁻¹ᴴ).det‖ = -Real.log ‖W.det‖ := by
    rw [hdetNorm, Real.log_inv]
  calc
    negLogDet (opIm (siegelSmul γ τ).val) = negLogDet (W⁻¹ᴴ * B * W⁻¹) := by
      rw [hIm]
    _ = negLogDet B - 2 * Real.log ‖(W⁻¹ᴴ).det‖ := by
      simpa [Matrix.conjTranspose_conjTranspose] using hcong
    _ = negLogDet B + 2 * Real.log ‖W.det‖ := by
      rw [hlog]
      ring

/-- The real logarithm of the determinant automorphy factor satisfies the
additive cocycle identity induced by composition in `Sp2nR g`.

This is the shift appearing in `negLogDet_opIm_siegelSmul`; the identity uses
the matrix-valued cocycle `siegelJ_mul`, not a scalar replacement of the
fractional-linear action. -/
theorem siegelLogDetShift_mul {g : ℕ}
    (γ₁ γ₂ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    2 * Real.log ‖(siegelJ (γ₁ * γ₂) τ).det‖ =
      2 * Real.log ‖(siegelJ γ₁ (siegelSmul γ₂ τ)).det‖ +
        2 * Real.log ‖(siegelJ γ₂ τ).det‖ := by
  have hdet₁ : (siegelJ γ₁ (siegelSmul γ₂ τ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1
      (siegelJ_isUnit γ₁ (siegelSmul γ₂ τ))).ne_zero
  have hdet₂ : (siegelJ γ₂ τ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (siegelJ_isUnit γ₂ τ)).ne_zero
  have hnorm₁ : ‖(siegelJ γ₁ (siegelSmul γ₂ τ)).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hdet₁
  have hnorm₂ : ‖(siegelJ γ₂ τ).det‖ ≠ 0 := norm_ne_zero_iff.mpr hdet₂
  rw [siegelJ_mul, Matrix.det_mul, Complex.norm_mul, Real.log_mul hnorm₁ hnorm₂]
  ring

end InfoGeometry.Modular.SiegelLogDetPotentialBridge
