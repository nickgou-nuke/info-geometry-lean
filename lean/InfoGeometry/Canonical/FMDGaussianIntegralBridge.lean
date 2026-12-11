/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
import InfoGeometry.Physics.FMDGaussianMeasureMoments
import InfoGeometry.Physics.FMDGaussianEnvelopeBridge
import InfoGeometry.Physics.FMDGaussianL2Overlap
set_option autoImplicit false

/-!
# Concrete Gaussian integral for the FMD Fisher score

This module connects the FMD Gaussian log-gradient norm in the canonical
Madelung bridge to an actual normalized product Gaussian measure. The result
specializes the bridge's moment-conditional calculation by proving its moment
from Mathlib's Gaussian distribution; it does not assert that a many-body FMD
state is this product measure.
-/

noncomputable section

namespace InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

open InfoGeometry.Physics.NuclearFMDGaussianCoordinates
open MeasureTheory ProbabilityTheory
open scoped NNReal

local notation "Position" => (Fin 3 → ℝ)

/-- Integrating the canonical FMD log-gradient norm against the concrete
three-coordinate Gaussian law gives the exact Fisher information `6/a_eff`.
This is the actual probability integral behind the second-moment conditional
theorem `fmdGaussian_3d_fisher_info`. -/
theorem integral_fmdGaussianLogGradNormSq (a : ℂ) (ha : 0 < a.re)
    (rₖ : Fin 3 → ℝ) :
    ∫ x, fmdGaussianLogGradNormSq a x rₖ
      ∂fmdGaussianMeasure a rₖ ha = 6 / fmdEffWidth a := by
  have hpoint (x : Fin 3 → ℝ) :
      fmdGaussianLogGradNormSq a x rₖ = fmdGaussianScoreSq a rₖ x := by
    rw [fmdGaussianScoreSq_eq a rₖ x ha]
    simp [fmdGaussianLogGradNormSq, fmdEffWidth, effectiveWidth,
      spatialDistanceSq]
  simp_rw [hpoint]
  rw [integral_fmdGaussian_score_sq a rₖ ha]
  rfl

/-- Integrating the spatial score of the actual squared-modulus FMD packet
against its normalized Gaussian envelope gives the exact Fisher information.
This composes the complex packet derivative with the concrete Gaussian moment
calculation; the momentum-dependent amplitude drops out of the score. -/
theorem integral_fmdPacketLogIntensityScoreSq (a : ℂ) (ha : 0 < a.re)
    (rₖ kₖ : Fin 3 → ℝ) :
    ∫ x, (∑ i : Fin 3,
      (deriv (fun t : ℝ =>
        2 * (fmdComplexExponent a (Function.update x i t) rₖ kₖ).re) (x i)) ^ 2)
      ∂fmdGaussianMeasure a rₖ ha = 6 / fmdEffWidth a := by
  simp_rw [fmdPacketLogIntensityScoreSq_eq_fmdGaussianLogGradNormSq a ha]
  exact integral_fmdGaussianLogGradNormSq a ha rₖ

/-- The pointwise current of the actual normalized packet, divided by its
strictly positive density, has Gaussian expectation equal to its plane-wave
momentum. This connects the wavefunction derivative in the L² packet owner to
the concrete product-Gaussian moment law; it is a one-packet result. -/
theorem integral_fmdGaussianWavefunction_current_velocity_eq_planeWave
    (ℏ m : ℝ) (a : ℂ) (ha : 0 < a.re) (r k : Position) (i : Fin 3) :
    ∫ x : Position, (ℏ / m) *
      ((star (fmdGaussianWavefunction a r k ha x) *
        deriv (fun t : ℝ =>
          fmdGaussianWavefunction a r k ha (Function.update x i t)) (x i)).im /
        fmdGaussianProductPDF a r x ha)
      ∂fmdGaussianMeasure a r ha = (ℏ / m) * k i := by
  have hpdf (x : Position) : 0 < fmdGaussianProductPDF a r x ha := by
    unfold fmdGaussianProductPDF
    apply Finset.prod_pos
    intro j hj
    have hv : (⟨effectiveWidth a / 2,
        le_of_lt (by positivity [effectiveWidth_pos a ha])⟩ : ℝ≥0) ≠ 0 := by
      apply ne_of_gt
      change 0 < effectiveWidth a / 2
      positivity [effectiveWidth_pos a ha]
    exact gaussianPDFReal_pos _ _ _ hv
  have hpoint (x : Position) :
      (ℏ / m) *
        ((star (fmdGaussianWavefunction a r k ha x) *
          deriv (fun t : ℝ =>
            fmdGaussianWavefunction a r k ha (Function.update x i t)) (x i)).im /
          fmdGaussianProductPDF a r x ha) =
        fmdGaussianVelocity ℏ m a x r k i := by
    have hcur := fmdGaussianWavefunction_current_density a ha r k x i
    have hden : 0 < a.re ^ 2 + a.im ^ 2 := by positivity
    rw [hcur]
    unfold fmdGaussianVelocity
    field_simp [ne_of_gt (hpdf x), ne_of_gt hden]
  calc
    ∫ x : Position, (ℏ / m) *
        ((star (fmdGaussianWavefunction a r k ha x) *
          deriv (fun t : ℝ =>
            fmdGaussianWavefunction a r k ha (Function.update x i t)) (x i)).im /
          fmdGaussianProductPDF a r x ha)
        ∂fmdGaussianMeasure a r ha
      = ∫ x : Position, fmdGaussianVelocity ℏ m a x r k i
          ∂fmdGaussianMeasure a r ha := by
            apply integral_congr_ae
            filter_upwards with x
            exact hpoint x
    _ = (ℏ / m) * k i :=
      integral_fmdGaussianVelocity_eq_planeWave ℏ m a r k ha i

end InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
