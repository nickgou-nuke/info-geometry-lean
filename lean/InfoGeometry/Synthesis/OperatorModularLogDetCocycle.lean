/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
import InfoGeometry.Algebraic.OperatorModularForms

set_option autoImplicit false

/-!
# Log-determinant covariance for the finite matrix Möbius action

For complex matrices, the operator-modular owner proves that the imaginary part
transforms by an adjoint congruence. This file composes that theorem with the
determinant and real logarithm, yielding the exact finite-dimensional
log-volume cocycle. No operator trace, infinite-dimensional determinant, or
analytic functional calculus is asserted here.
-/

namespace InfoGeometry.Synthesis.OperatorModularLogDetCocycle

open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Adjoint congruence preserves invertibility of the middle matrix when the
congruence factor is invertible. -/
theorem det_ne_zero_adjoint_congruence {n : ℕ} (A B : Mat n)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (star A * B * A).det ≠ 0 := by
  have hstar : (star A).det = star A.det := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.det_conjTranspose A
  rw [Matrix.det_mul, Matrix.det_mul, hstar]
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hA) hB) hA

/-- Exact log-volume cocycle for the `Sp₂` fractional action on a finite
complex matrix carrier. If `u = cZ+d` is the denominator unit and `Im Z` is
invertible, then
`-log ‖det(Im(g • Z))‖ = -log ‖det(Im Z)‖ + 2 log ‖det(cZ+d)‖`.

The only noncommutative step is supplied by
`Sp2.im_mobius_eq`; the existing native matrix log-determinant congruence
theorem supplies the scalar log-volume identity. -/
theorem negLogDet_opIm_mobius {n : ℕ}
    (g : Sp2 (Mat n)) (Z : Mat n) (u : (Mat n)ˣ)
    (hu : Sp2.j g Z = u)
    (hIm : (opIm Z).det ≠ 0) :
    negLogDet (opIm (Sp2.mobius g Z u)) =
      negLogDet (opIm Z) + 2 * Real.log ‖(Sp2.j g Z).det‖ := by
  have hUdet : (u : Mat n).det ≠ 0 := by
    exact (Matrix.isUnit_iff_isUnit_det (u : Mat n)).mp u.isUnit |>.ne_zero
  let V : Mat n := (↑u⁻¹ : Mat n)
  have hinvdet : V.det = ((u : Mat n).det)⁻¹ := by
    dsimp [V]
    simp
  have hInvdet : V.det ≠ 0 := by
    rw [hinvdet]
    exact inv_ne_zero hUdet
  have hVunit : IsUnit V := by
    apply (Matrix.isUnit_iff_isUnit_det V).2
    exact isUnit_iff_ne_zero.mpr hInvdet
  have hCunit : IsUnit (star V) :=
    (Matrix.isUnit_conjTranspose V).2 hVunit
  have hBunit : IsUnit (opIm Z) := by
    apply (Matrix.isUnit_iff_isUnit_det (opIm Z)).2
    exact isUnit_iff_ne_zero.mpr hIm
  have hnormInv : ‖(star V).det‖ = ‖(Sp2.j g Z).det‖⁻¹ := by
    have hstar : (star V).det = star V.det := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.det_conjTranspose V
    calc
      ‖(star V).det‖ = ‖star V.det‖ := by rw [hstar]
      _ = ‖V.det‖ := Complex.norm_conj _
      _ = ‖(u : Mat n).det‖⁻¹ := by rw [hinvdet, norm_inv]
      _ = ‖(Sp2.j g Z).det‖⁻¹ := by rw [hu]
  have hImLaw := im_mobius_eq g Z u hu
  calc
    negLogDet (opIm (Sp2.mobius g Z u)) = negLogDet (star V * opIm Z * V) := by
      rw [hImLaw]
    _ = negLogDet (opIm Z) - 2 * Real.log ‖(star V).det‖ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
        (negLogDet_congr (opIm Z) (star V) hBunit hCunit)
    _ = negLogDet (opIm Z) + 2 * Real.log ‖(Sp2.j g Z).det‖ := by
      rw [hnormInv, Real.log_inv]
      ring

/-- Invertibility of the imaginary-part matrix is preserved by a defined
`Sp₂` Möbius action. This follows from the exact adjoint-congruence law, not
from a positivity assumption. -/
theorem opIm_det_ne_zero_mobius {n : ℕ}
    (g : Sp2 (Mat n)) (Z : Mat n) (u : (Mat n)ˣ)
    (hu : Sp2.j g Z = u) (hIm : (opIm Z).det ≠ 0) :
    (opIm (Sp2.mobius g Z u)).det ≠ 0 := by
  have hUdet : (u : Mat n).det ≠ 0 := by
    exact (Matrix.isUnit_iff_isUnit_det (u : Mat n)).mp u.isUnit |>.ne_zero
  have hinvdet : ((↑u⁻¹ : Mat n).det) = ((u : Mat n).det)⁻¹ := by simp
  have hInvdet : ((↑u⁻¹ : Mat n).det) ≠ 0 := by
    rw [hinvdet]
    exact inv_ne_zero hUdet
  rw [im_mobius_eq g Z u hu]
  exact det_ne_zero_adjoint_congruence (↑u⁻¹ : Mat n) (opIm Z) hInvdet hIm

/-- The real logarithm of the determinant modulus turns the noncommutative
automorphy-factor product into an additive cocycle. The action and factors are
those of the native `Sp₂ (Matrix (Fin n) ℂ)` group. -/
theorem logDetAutomorphyCocycle_mul {n : ℕ}
    (g₁ g₂ : Sp2 (Mat n)) (Z : Mat n) (u₂ u₁ : (Mat n)ˣ)
    (hu₂ : Sp2.j g₂ Z = u₂)
    (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    Real.log ‖(Sp2.j (g₁ * g₂) Z).det‖ =
      Real.log ‖(Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det‖ +
        Real.log ‖(Sp2.j g₂ Z).det‖ := by
  have hcoc := Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  have hdet : (Sp2.j (g₁ * g₂) Z).det =
      (Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det * (Sp2.j g₂ Z).det := by
    calc
      (Sp2.j (g₁ * g₂) Z).det = ((↑(u₁ * u₂) : Mat n)).det :=
        congrArg (fun M : Mat n => M.det) hcoc
      _ = ((↑u₁ : Mat n) * (↑u₂ : Mat n)).det := by rw [Units.val_mul]
      _ = (↑u₁ : Mat n).det * (↑u₂ : Mat n).det := Matrix.det_mul _ _
      _ = (Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det * (Sp2.j g₂ Z).det := by
        rw [← hu₁, ← hu₂]
  have hu₁det : (u₁ : Mat n).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (u₁ : Mat n)).mp u₁.isUnit |>.ne_zero
  have hu₂det : (u₂ : Mat n).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (u₂ : Mat n)).mp u₂.isUnit |>.ne_zero
  have hfactor₁ : (Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det ≠ 0 := by
    rw [hu₁]
    exact hu₁det
  have hfactor₂ : (Sp2.j g₂ Z).det ≠ 0 := by
    rw [hu₂]
    exact hu₂det
  rw [hdet, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hfactor₁) (norm_ne_zero_iff.mpr hfactor₂)]

/-- The log-volume shift is an additive 1-cocycle for successive matrix-valued
`Sp₂` actions. This composes the proven determinant-log shift with the native
noncommutative Möbius composition law. -/
theorem negLogDet_opIm_mobius_cocycle {n : ℕ}
    (g₁ g₂ : Sp2 (Mat n)) (Z : Mat n) (u₂ u₁ : (Mat n)ˣ)
    (hu₂ : Sp2.j g₂ Z = u₂)
    (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁)
    (hIm : (opIm Z).det ≠ 0) :
    negLogDet (opIm (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂))) -
        negLogDet (opIm Z) =
      2 * Real.log ‖(Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det‖ +
        2 * Real.log ‖(Sp2.j g₂ Z).det‖ := by
  have hu₁₂ := Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  rw [negLogDet_opIm_mobius (g₁ * g₂) Z (u₁ * u₂) hu₁₂ hIm]
  rw [logDetAutomorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁]
  ring

/-- The potential shift itself obeys the additive action cocycle law. The
intermediate imaginary part is known to remain invertible by
`opIm_det_ne_zero_mobius`, so no second compatibility assumption is needed. -/
theorem negLogDet_action_cocycle {n : ℕ}
    (g₁ g₂ : Sp2 (Mat n)) (Z : Mat n) (u₂ u₁ : (Mat n)ˣ)
    (hu₂ : Sp2.j g₂ Z = u₂)
    (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁)
    (hIm : (opIm Z).det ≠ 0) :
    negLogDet (opIm (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂))) -
        negLogDet (opIm Z) =
      (negLogDet
          (opIm (Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁)) -
        negLogDet (opIm (Sp2.mobius g₂ Z u₂))) +
      (negLogDet (opIm (Sp2.mobius g₂ Z u₂)) -
        negLogDet (opIm Z)) := by
  have hIm₂ := opIm_det_ne_zero_mobius g₂ Z u₂ hu₂ hIm
  calc
    negLogDet (opIm (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂))) -
        negLogDet (opIm Z) =
      2 * Real.log ‖(Sp2.j g₁ (Sp2.mobius g₂ Z u₂)).det‖ +
        2 * Real.log ‖(Sp2.j g₂ Z).det‖ :=
      negLogDet_opIm_mobius_cocycle g₁ g₂ Z u₂ u₁ hu₂ hu₁ hIm
    _ =
      (negLogDet
          (opIm (Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁)) -
        negLogDet (opIm (Sp2.mobius g₂ Z u₂))) +
      (negLogDet (opIm (Sp2.mobius g₂ Z u₂)) -
        negLogDet (opIm Z)) := by
      rw [negLogDet_opIm_mobius g₁ (Sp2.mobius g₂ Z u₂) u₁ hu₁ hIm₂]
      rw [negLogDet_opIm_mobius g₂ Z u₂ hu₂ hIm]
      abel

#print axioms det_ne_zero_adjoint_congruence
#print axioms negLogDet_opIm_mobius
#print axioms logDetAutomorphyCocycle_mul
#print axioms negLogDet_opIm_mobius_cocycle
#print axioms negLogDet_action_cocycle

end InfoGeometry.Synthesis.OperatorModularLogDetCocycle
