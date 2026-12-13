/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ActualRiemannXiSchwarzBridge

/-!
# Schwarz symmetry and real-axis values of the native Riemann zeta function

The completed-zeta Schwarz law is reused from its concrete Mellin owner.
The Gamma factor then transfers that law to Mathlib's actual `riemannZeta`.
All equalities concern total Lean functions; they do not assign a finite
analytic value to the zeta pole at `1`. The final witness uses `1/4` and `3/4`,
so both factors are away from that pole and strictly inside the critical strip.
-/

noncomputable section

open Complex

namespace InfoGeometry.Arithmetic.RiemannZetaConjugation

open InfoGeometry.Arithmetic.ActualRiemannXiSchwarzBridge

/-- The real Gamma factor commutes with complex conjugation. -/
theorem gammaR_conj (s : ℂ) : Gammaℝ (star s) = star (Gammaℝ s) := by
  have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact (ne_of_gt Real.pi_pos).symm
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hpow : (Real.pi : ℂ) ^ (-star s / 2) =
      star ((Real.pi : ℂ) ^ (-s / 2)) := by
    simpa [htwo] using cpow_conj (Real.pi : ℂ) (-s / 2) harg
  have hgamma : Gamma (star s / 2) = star (Gamma (s / 2)) := by
    simpa [htwo] using Gamma_conj (s / 2)
  rw [Gammaℝ_def, Gammaℝ_def, hpow, hgamma]
  simp only [star_mul]
  ring

/-- Schwarz symmetry of Mathlib's actual Riemann zeta function. -/
theorem riemannZeta_conj (s : ℂ) : riemannZeta (star s) = star (riemannZeta s) := by
  by_cases hs : s = 0
  · subst s
    simp [riemannZeta_zero]
  have hs' : star s ≠ 0 := by simpa using hs
  rw [riemannZeta_def_of_ne_zero hs', riemannZeta_def_of_ne_zero hs,
    ActualRiemannXiSchwarzBridge.completedRiemannZeta_conj, gammaR_conj, star_div₀]

/-- Native zeta values at real arguments are fixed by conjugation. -/
theorem riemannZeta_ofReal_star (x : ℝ) :
    star (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
  simpa using (riemannZeta_conj (x : ℂ)).symm

/-- The actual reflected zeta product is real on the real axis.
For a meromorphic interpretation, exclude `x = 0` and `x = 1`. -/
theorem reflected_product_ofReal_star (x : ℝ) :
    star (riemannZeta (x : ℂ) * riemannZeta (1 - star (x : ℂ))) =
      riemannZeta (x : ℂ) * riemannZeta (1 - star (x : ℂ)) := by
  have hreal : (1 : ℂ) - star (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp
  rw [hreal, star_mul, riemannZeta_ofReal_star, riemannZeta_ofReal_star]
  exact mul_comm _ _

/-- A real reflected zeta product strictly inside the strip and off its middle line. -/
theorem quarter_real_product_off_critical_line :
    (riemannZeta (1 / 4 : ℂ) * riemannZeta (1 - star (1 / 4 : ℂ))).im = 0 ∧
      (0 : ℝ) < (1 / 4 : ℂ).re ∧ (1 / 4 : ℂ).re < 1 ∧
      (1 / 4 : ℂ).re ≠ 1 / 2 ∧
      (1 / 4 : ℂ) ≠ 1 ∧ (1 - star (1 / 4 : ℂ)) ≠ 1 := by
  have h := congrArg Complex.im (reflected_product_ofReal_star (1 / 4 : ℝ))
  norm_num at h ⊢
  linarith

end InfoGeometry.Arithmetic.RiemannZetaConjugation
