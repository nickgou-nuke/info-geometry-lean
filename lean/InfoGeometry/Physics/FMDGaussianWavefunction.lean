/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.FMDGaussianEnvelopeBridge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

/-!
# Normalized one-packet FMD wavefunction

This owner turns the existing complex FMD exponent and its exact normalized
Gaussian intensity into an actual `Position → ℂ` wavefunction. It proves its
pointwise density and unit `L²` norm with respect to Lebesgue volume. This is a
one-packet, three-coordinate result; it does not yet define
the Slater determinant overlap or derive the many-body Pauli current.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

local notation "Position" => (Fin 3 → ℝ)

open MeasureTheory
open ProbabilityTheory
open scoped BigOperators NNReal
open InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

/-- Positive real amplitude which converts the actual complex packet
intensity into the normalized product-Gaussian density. -/
def fmdGaussianWaveNormalization (a : ℂ) (r k : Position)
    (ha : 0 < a.re) : ℝ :=
  Real.sqrt (fmdGaussianProductPDF a r r ha /
    Real.exp (2 * (fmdComplexExponent a r r k).re))

/-- The normalized complex FMD packet on real three-dimensional position
space. Its phase is the imaginary part of the existing FMD exponent; its
amplitude uses the unique positive scalar fixed by unit probability mass. -/
def fmdGaussianWavefunction (a : ℂ) (r k : Position)
    (ha : 0 < a.re) (x : Position) : ℂ :=
  (fmdGaussianWaveNormalization a r k ha : ℂ) *
    Complex.exp (fmdComplexExponent a x r k)

private theorem fmdGaussianProductPDF_nonneg (a : ℂ) (r x : Position)
    (ha : 0 < a.re) : 0 ≤ fmdGaussianProductPDF a r x ha := by
  unfold fmdGaussianProductPDF
  apply Finset.prod_nonneg
  intro i hi
  exact gaussianPDFReal_nonneg _ _ _

/-- The normalization amplitude is strictly positive. -/
theorem fmdGaussianWaveNormalization_pos (a : ℂ) (r k : Position)
    (ha : 0 < a.re) : 0 < fmdGaussianWaveNormalization a r k ha := by
  unfold fmdGaussianWaveNormalization
  apply Real.sqrt_pos.2
  apply div_pos
  · unfold fmdGaussianProductPDF
    have hv : (⟨effectiveWidth a / 2,
        le_of_lt (by positivity [effectiveWidth_pos a ha])⟩ : ℝ≥0) ≠ 0 := by
      apply ne_of_gt
      change 0 < effectiveWidth a / 2
      positivity [effectiveWidth_pos a ha]
    apply Finset.prod_pos
    intro i hi
    exact gaussianPDFReal_pos _ _ _ hv
  · exact Real.exp_pos _

/-- The unnormalized product Gaussian PDF integrates to unit mass; this is
the finite-product Fubini identity applied to the three normalized
one-dimensional Gaussian densities. -/
theorem integral_fmdGaussianProductPDF (a : ℂ) (r : Position)
    (ha : 0 < a.re) :
    ∫ x : Position, fmdGaussianProductPDF a r x ha ∂(volume : Measure Position) = 1 := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change 0 < effectiveWidth a / 2
    positivity [effectiveWidth_pos a ha]
  rw [show (fun x : Position => fmdGaussianProductPDF a r x ha) =
      (fun x : Position => ∏ i : Fin 3, gaussianPDFReal (r i) v (x i)) by
        funext x
        simp [fmdGaussianProductPDF, v]]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_gaussianPDFReal_eq_one _ hv]
  simp

/-- The normalized wavefunction has exactly the product-Gaussian density at
every point. This is a pointwise identity of complex modulus, not an assumed
normalization condition. -/
theorem fmdGaussianWavefunction_norm_sq (a : ℂ) (r k : Position)
    (ha : 0 < a.re) (x : Position) :
    ‖fmdGaussianWavefunction a r k ha x‖ ^ 2 =
      fmdGaussianProductPDF a r x ha := by
  have hnorm : 0 < fmdGaussianWaveNormalization a r k ha :=
    fmdGaussianWaveNormalization_pos a r k ha
  have hratio :
      (fmdGaussianWaveNormalization a r k ha) ^ 2 =
        fmdGaussianProductPDF a r r ha /
          Real.exp (2 * (fmdComplexExponent a r r k).re) := by
    unfold fmdGaussianWaveNormalization
    have hpdf : 0 ≤ fmdGaussianProductPDF a r r ha :=
      fmdGaussianProductPDF_nonneg a r r ha
    rw [Real.sq_sqrt (div_nonneg hpdf (le_of_lt (Real.exp_pos _)))]
  rw [fmdGaussianWavefunction, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hnorm, Complex.norm_exp]
  rw [mul_pow, ← Real.exp_nat_mul]
  rw [hratio]
  have hnormalized := fmdComplexIntensity_normalized_eq_productGaussianPDF
    a ha x r k
  simpa [mul_comm] using hnormalized

/-- The complex packet has unit squared `L²` norm with respect to Lebesgue
volume on three-dimensional position space. -/
theorem fmdGaussianWavefunction_integral_norm_sq (a : ℂ) (r k : Position)
    (ha : 0 < a.re) :
    ∫ x : Position, ‖fmdGaussianWavefunction a r k ha x‖ ^ 2
      ∂(volume : Measure Position) = 1 := by
  simp_rw [fmdGaussianWavefunction_norm_sq a r k ha]
  rw [integral_fmdGaussianProductPDF a r ha]

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates

end noncomputable section
