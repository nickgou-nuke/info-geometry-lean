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

private theorem fmdGaussianProductPDF_center_translation (a : ℂ)
    (r δ : Position) (ha : 0 < a.re) :
    fmdGaussianProductPDF a (r + δ) (r + δ) ha =
      fmdGaussianProductPDF a r r ha := by
  unfold fmdGaussianProductPDF
  apply Finset.prod_congr rfl
  intro i hi
  simp [ProbabilityTheory.gaussianPDFReal, Pi.add_apply]

private theorem fmdComplexExponent_translation (a : ℂ)
    (x r δ k : Position) :
    fmdComplexExponent a (x + δ) (r + δ) k =
      fmdComplexExponent a x r k := by
  unfold fmdComplexExponent
  congr 1
  apply congrArg (fun z : ℂ => -z)
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexCentre, Pi.add_apply] <;> ring

private theorem fmdComplexExponent_center_translation (a : ℂ)
    (r δ k : Position) :
    fmdComplexExponent a (r + δ) (r + δ) k =
      fmdComplexExponent a r r k := by
  unfold fmdComplexExponent
  congr 1
  apply congrArg (fun z : ℂ => -z)
  apply Finset.sum_congr rfl
  intro i hi
  simp [complexCentre, Pi.add_apply] <;> ring

/-- Translating the packet centre does not change its positive normalization
amplitude. This is the scalar normalization compatibility needed to lift the
`moveGaussian` parameter update to the normalized wavefunction. -/
theorem fmdGaussianWaveNormalization_translation (a : ℂ)
    (r δ k : Position) (ha : 0 < a.re) :
    fmdGaussianWaveNormalization a (r + δ) k ha =
      fmdGaussianWaveNormalization a r k ha := by
  unfold fmdGaussianWaveNormalization
  rw [fmdGaussianProductPDF_center_translation a r δ ha,
    fmdComplexExponent_center_translation a r δ k]

/-- Exact pointwise covariance of the normalized FMD packet under spatial
translation: updating the packet centre by `δ` and the observation point by
the same vector leaves the wavefunction value unchanged. This is the
wavefunction-level realization of `moveGaussian` in `Gaussian.c`. -/
theorem fmdGaussianWavefunction_translation (a : ℂ)
    (r δ k x : Position) (ha : 0 < a.re) :
    fmdGaussianWavefunction a (r + δ) k ha (x + δ) =
      fmdGaussianWavefunction a r k ha x := by
  unfold fmdGaussianWavefunction
  rw [fmdGaussianWaveNormalization_translation a r δ k ha,
    fmdComplexExponent_translation a x r δ k]

/-- Momentum label after the FMD Galilean boost by velocity `v` and mass
`mass`. -/
def fmdGaussianBoostMomentum (mass : ℝ) (v p : Position) : Position :=
  fun i => p i + mass * v i

/-- Complex spinor multiplier used by `boostGaussian` in `Gaussian.c`, written
using the complex centre `b = r + I * a * p`. -/
def fmdGaussianBoostExponent (a : ℂ) (r p v : Position) (mass : ℝ) : ℂ :=
  ∑ i : Fin 3,
    (Complex.I * (mass : ℂ) * (v i : ℂ) * complexCentre a r p i -
      a * (mass : ℂ) ^ 2 * (v i : ℂ) ^ 2 / 2)

/-- Unnormalized spinor-valued FMD packet: each of the two spin components is
the Gaussian orbital multiplied by its corresponding complex spinor entry. -/
def fmdGaussianSpinorPacket (a : ℂ) (r p : Position) (chi : Fin 2 → ℂ)
    (ha : 0 < a.re) (x : Position) : Fin 2 → ℂ :=
  fun s => chi s * Complex.exp (fmdComplexExponent a x r p)

private theorem fmdGaussianExponent_boost_coordinate
    (a b x m v : ℂ) (ha : a ≠ 0) :
    -((x - (b + Complex.I * a * m * v)) ^ 2) / (2 * a) +
        (Complex.I * m * v * b - a * m ^ 2 * v ^ 2 / 2) =
      -((x - b) ^ 2) / (2 * a) + Complex.I * m * v * x := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  field_simp [ha, h2a]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The exponent change under the FMD momentum update cancels the
`boostGaussian` spinor multiplier, leaving the usual position-dependent
Galilean phase. This is the scalar algebra underlying the full spinor identity
below. -/
theorem fmdComplexExponent_boost_covariance (a : ℂ) (r p v x : Position)
    (mass : ℝ) (ha : 0 < a.re) :
    fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p) +
        fmdGaussianBoostExponent a r p v mass =
      fmdComplexExponent a x r p +
        Complex.I * (mass : ℂ) *
          (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ)) := by
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz] at ha
    simp at ha
  have hcenter (i : Fin 3) :
      complexCentre a r (fmdGaussianBoostMomentum mass v p) i =
        complexCentre a r p i + Complex.I * a * (mass * v i : ℂ) := by
    simp only [fmdGaussianBoostMomentum, complexCentre]
    push_cast
    ring
  have hnew :
      fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p) =
        ∑ i : Fin 3,
          -(((x i : ℂ) - complexCentre a r
            (fmdGaussianBoostMomentum mass v p) i) ^ 2) / (2 * a) := by
    simp [fmdComplexExponent, neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  have hold : fmdComplexExponent a x r p =
      ∑ i : Fin 3,
        -(((x i : ℂ) - complexCentre a r p i) ^ 2) / (2 * a) := by
    simp [fmdComplexExponent, neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  have hphase :
      Complex.I * (mass : ℂ) *
          (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ)) =
        ∑ i : Fin 3,
          Complex.I * (mass : ℂ) * (v i : ℂ) * (x i : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p) +
        fmdGaussianBoostExponent a r p v mass =
      ∑ i : Fin 3,
        (-(((x i : ℂ) - complexCentre a r
            (fmdGaussianBoostMomentum mass v p) i) ^ 2) / (2 * a) +
          (Complex.I * (mass : ℂ) * (v i : ℂ) * complexCentre a r p i -
            a * (mass : ℂ) ^ 2 * (v i : ℂ) ^ 2 / 2)) := by
      rw [hnew, fmdGaussianBoostExponent, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin 3,
        (-(((x i : ℂ) - complexCentre a r p i) ^ 2) / (2 * a) +
          Complex.I * (mass : ℂ) * (v i : ℂ) * (x i : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcoord := fmdGaussianExponent_boost_coordinate a
        (complexCentre a r p i) (x i : ℂ) (mass : ℂ) (v i : ℂ) ha0
      rw [hcenter i]
      push_cast
      convert hcoord using 1 <;> ring
    _ = fmdComplexExponent a x r p +
        Complex.I * (mass : ℂ) *
          (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ)) := by
      rw [hold, hphase, Finset.sum_add_distrib]

/-- Exact covariance of the unnormalized spinor packet under the FMD boost
implemented by `boostGaussian`: the complex spinor receives the source-code
multiplier, while the orbital receives the compensating phase
`exp (I * mass * v·x)`. The isospin label is unchanged by that C routine. -/
theorem fmdGaussianSpinorPacket_boost_covariance
    (a : ℂ) (r p v x : Position) (mass : ℝ)
    (chi : Fin 2 → ℂ) (ha : 0 < a.re) :
    fmdGaussianSpinorPacket a r (fmdGaussianBoostMomentum mass v p)
        (fun s => Complex.exp (fmdGaussianBoostExponent a r p v mass) * chi s)
        ha x =
      fun s => Complex.exp
          (Complex.I * (mass : ℂ) *
            (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ))) *
        fmdGaussianSpinorPacket a r p chi ha x s := by
  funext s
  unfold fmdGaussianSpinorPacket
  have hsum :
      fmdGaussianBoostExponent a r p v mass +
          fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p) =
        fmdComplexExponent a x r p +
          Complex.I * (mass : ℂ) *
            (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ)) := by
    calc
      _ = fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p) +
          fmdGaussianBoostExponent a r p v mass := add_comm _ _
      _ = _ := fmdComplexExponent_boost_covariance a r p v x mass ha
  calc
    (Complex.exp (fmdGaussianBoostExponent a r p v mass) * chi s) *
        Complex.exp (fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p)) =
      Complex.exp (fmdGaussianBoostExponent a r p v mass) *
        Complex.exp (fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p)) * chi s := by
      ring
    _ = chi s * Complex.exp
        (fmdGaussianBoostExponent a r p v mass +
          fmdComplexExponent a x r (fmdGaussianBoostMomentum mass v p)) := by
      rw [← Complex.exp_add]
      ring
    _ = chi s * Complex.exp
        (fmdComplexExponent a x r p +
          Complex.I * (mass : ℂ) *
            (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ))) := by rw [hsum]
    _ = Complex.exp
          (Complex.I * (mass : ℂ) *
            (∑ i : Fin 3, (v i : ℂ) * (x i : ℂ))) *
          (chi s * Complex.exp (fmdComplexExponent a x r p)) := by
      rw [Complex.exp_add]
      ring

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates

end noncomputable section
