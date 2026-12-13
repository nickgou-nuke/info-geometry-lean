/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
set_option autoImplicit false

/-!
# FMD packet modulus and the real Gaussian envelope

These pointwise identities connect the real Gaussian law used for Fisher
moments to the spatial dependence of the modulus squared of the complex FMD
packet. The momentum-dependent amplitude is retained explicitly; it cancels
only when the packet intensity is normalized.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

open ProbabilityTheory
open scoped NNReal
open InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

local notation "Position" => (Fin 3 → ℝ)

private theorem sum_update_fin3 (F : Fin 3 → ℝ → ℝ) (r : Position)
    (i : Fin 3) (t : ℝ) :
    (∑ j : Fin 3, F j (Function.update r i t j)) =
      (∑ j : Fin 3, F j (r j)) - F i (r i) + F i t := by
  fin_cases i <;> simp [Function.update, Fin.sum_univ_succ] <;> ring

/-- Differentiating the actual imaginary part of the three-coordinate FMD
exponent in one spatial coordinate gives the momentum plus centered chirp.
Thus the canonical velocity field is `ℏ / m` times this phase gradient. -/
theorem fmdComplexExponent_phase_hasDerivAt
    (a : ℂ) (ha : 0 < a.re) (r rₖ kₖ : Position) (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ => (fmdComplexExponent a (Function.update r i t) rₖ kₖ).im)
      (kₖ i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (r i - rₖ i)) (r i) := by
  let c : ℝ := a.im / (2 * (a.re ^ 2 + a.im ^ 2))
  have hform :
      (fun t : ℝ => (fmdComplexExponent a (Function.update r i t) rₖ kₖ).im) =
        fun t => (fmdComplexExponent a r rₖ kₖ).im +
          kₖ i * (t - r i) + c * (t - rₖ i) ^ 2 - c * (r i - rₖ i) ^ 2 := by
    funext t
    rw [fmdComplexExponent_im a ha, fmdComplexExponent_im a ha]
    have hlinSum := sum_update_fin3
      (fun j y => kₖ j * (y - rₖ j)) r i t
    have hquadSum := sum_update_fin3 (fun j y => (y - rₖ j) ^ 2) r i t
    rw [hlinSum, hquadSum]
    dsimp [c]
    ring
  have hlin : HasDerivAt (fun t : ℝ => t - r i) 1 (r i) :=
    (hasDerivAt_id (r i)).sub_const (r i)
  have hquad₀ := (hasDerivAt_id (r i)).sub_const (rₖ i)
  have hquad : HasDerivAt (fun t : ℝ => (t - rₖ i) ^ 2)
      (2 * (r i - rₖ i)) (r i) := by
    convert hquad₀.pow 2 using 1
    · funext t
      rfl
    · norm_num
  have hconstant : HasDerivAt
      (fun _ : ℝ => (fmdComplexExponent a r rₖ kₖ).im - c * (r i - rₖ i) ^ 2)
      0 (r i) := hasDerivAt_const _ _
  have hsum : HasDerivAt
      (fun t : ℝ => (fmdComplexExponent a r rₖ kₖ).im +
        kₖ i * (t - r i) + c * (t - rₖ i) ^ 2 - c * (r i - rₖ i) ^ 2)
      (kₖ i + c * (2 * (r i - rₖ i))) (r i) := by
    have hlin' := hlin.const_mul (kₖ i)
    have hquad' := hquad.const_mul c
    convert (hconstant.add (hlin'.add hquad')) using 1
    · ext t
      dsimp
      ring_nf
    · ring
  rw [hform]
  convert hsum using 1
  · dsimp [c]
    field_simp [show a.re ^ 2 + a.im ^ 2 ≠ 0 by positivity]

/-- The existing Galilean FMD velocity is `ℏ / m` times the derivative of
the actual complex packet phase in the corresponding spatial coordinate. -/
theorem fmdGaussianVelocity_eq_phase_derivative
    (ℏ m : ℝ) (a : ℂ) (ha : 0 < a.re)
    (r rₖ kₖ : Position) (i : Fin 3) :
    fmdGaussianVelocity ℏ m a r rₖ kₖ i =
      (ℏ / m) * deriv
        (fun t : ℝ => (fmdComplexExponent a (Function.update r i t) rₖ kₖ).im)
        (r i) := by
  rw [(fmdComplexExponent_phase_hasDerivAt a ha r rₖ kₖ i).deriv]
  rfl

/-- Differentiating the real part of the full complex FMD exponent gives the
centered Gaussian-envelope score. -/
theorem fmdComplexExponent_real_hasDerivAt
    (a : ℂ) (ha : 0 < a.re) (r rₖ kₖ : Position) (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ => (fmdComplexExponent a (Function.update r i t) rₖ kₖ).re)
      (-(r i - rₖ i) / fmdEffWidth a) (r i) := by
  let c : ℝ := -(1 / (2 * fmdEffWidth a))
  have hform :
      (fun t : ℝ => (fmdComplexExponent a (Function.update r i t) rₖ kₖ).re) =
        fun t => (fmdComplexExponent a r rₖ kₖ).re +
          c * (t - rₖ i) ^ 2 - c * (r i - rₖ i) ^ 2 := by
    funext t
    rw [fmdComplexExponent_re a ha, fmdComplexExponent_re a ha]
    have hquadSum := sum_update_fin3 (fun j y => (y - rₖ j) ^ 2) r i t
    rw [hquadSum]
    dsimp [c, fmdEffWidth]
    ring
  have hbase := (hasDerivAt_id (r i)).sub_const (rₖ i)
  have hquad : HasDerivAt (fun t : ℝ => (t - rₖ i) ^ 2)
      (2 * (r i - rₖ i)) (r i) := by
    convert hbase.pow 2 using 1
    · funext t
      rfl
    · norm_num
  have hconstant : HasDerivAt
      (fun _ : ℝ => (fmdComplexExponent a r rₖ kₖ).re - c * (r i - rₖ i) ^ 2)
      0 (r i) := hasDerivAt_const _ _
  have hderiv : HasDerivAt
      (fun t : ℝ => (fmdComplexExponent a r rₖ kₖ).re +
        c * (t - rₖ i) ^ 2 - c * (r i - rₖ i) ^ 2)
      (c * (2 * (r i - rₖ i))) (r i) := by
    convert hconstant.add (hquad.const_mul c) using 1
    · ext t
      dsimp
      ring_nf
    · ring
  rw [hform]
  convert hderiv using 1
  · dsimp [c]
    field_simp [(fmdEffWidth_pos ha).ne']

/-- The derivative of the actual complex FMD exponent along one spatial
coordinate, assembled from its independently proved real-envelope and
imaginary-phase derivatives. -/
theorem fmdComplexExponent_hasDerivAt_realCoordinate
    (a : ℂ) (ha : 0 < a.re) (r rₖ kₖ : Position) (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ => fmdComplexExponent a (Function.update r i t) rₖ kₖ)
      (-(r i - rₖ i) / fmdEffWidth a +
        Complex.I * (kₖ i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (r i - rₖ i)))
      (r i) := by
  have hre := fmdComplexExponent_real_hasDerivAt a ha r rₖ kₖ i
  have him := fmdComplexExponent_phase_hasDerivAt a ha r rₖ kₖ i
  have hreC : HasDerivAt
      (fun t : ℝ => ((fmdComplexExponent a (Function.update r i t) rₖ kₖ).re : ℂ))
      (-(r i - rₖ i) / fmdEffWidth a : ℂ) (r i) := by
    convert hre.ofReal_comp using 1 <;> push_cast <;> ring
  have himC : HasDerivAt
      (fun t : ℝ => ((fmdComplexExponent a (Function.update r i t) rₖ kₖ).im : ℂ))
      (kₖ i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (r i - rₖ i) : ℂ) (r i) :=
    by convert him.ofReal_comp using 1 <;> push_cast <;> ring
  have hsum := hreC.add (himC.const_mul Complex.I)
  have hfun : (fun t : ℝ => fmdComplexExponent a (Function.update r i t) rₖ kₖ) =
      (fun t =>
        ((fmdComplexExponent a (Function.update r i t) rₖ kₖ).re : ℂ) +
          Complex.I * (fmdComplexExponent a (Function.update r i t) rₖ kₖ).im) := by
    funext t
    calc
      fmdComplexExponent a (Function.update r i t) rₖ kₖ =
          ((fmdComplexExponent a (Function.update r i t) rₖ kₖ).re : ℂ) +
            ((fmdComplexExponent a (Function.update r i t) rₖ kₖ).im : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
      _ = _ := by ring
  rw [hfun]
  convert hsum using 1 <;> simp [mul_comm]

/-- The squared spatial score of the actual FMD packet intensity is exactly
the Gaussian Fisher score norm used by the concrete Gaussian integral owner. -/
theorem fmdPacketLogIntensityScoreSq_eq_fmdGaussianLogGradNormSq
    (a : ℂ) (ha : 0 < a.re) (r rₖ kₖ : Position) :
    (∑ i : Fin 3,
      (deriv (fun t : ℝ =>
        2 * (fmdComplexExponent a (Function.update r i t) rₖ kₖ).re) (r i)) ^ 2) =
      fmdGaussianLogGradNormSq a r rₖ := by
  have hcoord (i : Fin 3) :
      deriv (fun t : ℝ =>
        2 * (fmdComplexExponent a (Function.update r i t) rₖ kₖ).re) (r i) =
        -(2 * (r i - rₖ i) / fmdEffWidth a) := by
    have h := (fmdComplexExponent_real_hasDerivAt a ha r rₖ kₖ i).const_mul 2
    rw [h.deriv]
    ring
  have hw : fmdEffWidth a ≠ 0 := (fmdEffWidth_pos ha).ne'
  simp_rw [hcoord]
  unfold fmdGaussianLogGradNormSq
  calc
    (∑ i : Fin 3, (-(2 * (r i - rₖ i) / fmdEffWidth a)) ^ 2) =
        ∑ i : Fin 3, (4 / (fmdEffWidth a) ^ 2) * (r i - rₖ i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          field_simp [hw]
          ring
    _ = (4 / (fmdEffWidth a) ^ 2) *
        ∑ i : Fin 3, (r i - rₖ i) ^ 2 := by
          rw [← Finset.mul_sum]

/-- Squaring the modulus of one complex FMD packet removes its linear phase.
Its position dependence is exactly the effective-width Gaussian kernel times
the momentum-dependent constant amplitude. -/
theorem fmdPacketIntensity_factorization (a : ℂ) (x r p : ℝ) (ha : 0 < a.re) :
    Real.exp (2 * (gaussianExponentTerm a x r p).re) =
      Real.exp (-(x - r) ^ 2 / effectiveWidth a) *
        Real.exp (a.re * p ^ 2) := by
  rw [gaussianExponentTerm_re_eq_effectiveWidth a x r p ha]
  rw [← Real.exp_add]
  congr 1
  ring

/-- For a nondegenerate real Gaussian, multiplying the density by the inverse
spatial kernel removes its displacement dependence. -/
theorem gaussianPDFReal_centered_ratio (μ x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal μ v x * Real.exp ((x - μ) ^ 2 / (2 * (v : ℝ))) =
      gaussianPDFReal μ v μ := by
  rw [gaussianPDFReal_def]
  change (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) *
        Real.exp ((x - μ) ^ 2 / (2 * (v : ℝ))) =
    (√(2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(μ - μ) ^ 2 / (2 * (v : ℝ)))
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  have hcenter : (μ - μ : ℝ) = 0 := sub_self μ
  rw [hcenter, zero_pow (by decide : 2 ≠ 0)]
  simp
  ring

/-- For variance `a_eff / 2`, the Gaussian density has the same centered
spatial kernel as the squared modulus of the complex FMD packet. -/
theorem fmdGaussianPDF_centered_ratio (a : ℂ) (x r : ℝ) (ha : 0 < a.re) :
    gaussianPDFReal r
        ⟨effectiveWidth a / 2,
          le_of_lt (by positivity [effectiveWidth_pos a ha])⟩ x *
      Real.exp ((x - r) ^ 2 / effectiveWidth a) =
    gaussianPDFReal r
        ⟨effectiveWidth a / 2,
          le_of_lt (by positivity [effectiveWidth_pos a ha])⟩ r := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hvar : 2 * (v : ℝ) = effectiveWidth a := by
    change 2 * (effectiveWidth a / 2) = effectiveWidth a
    ring
  change gaussianPDFReal r v x *
      Real.exp ((x - r) ^ 2 / effectiveWidth a) = gaussianPDFReal r v r
  have hcore := gaussianPDFReal_centered_ratio r x v
  rw [hvar] at hcore
  exact hcore

/-- Product of the three coordinate Gaussian PDFs used by the product envelope
measure. -/
def fmdGaussianProductPDF (a : ℂ) (r x : Position) (ha : 0 < a.re) : ℝ :=
  ∏ i : Fin 3, gaussianPDFReal (r i)
    ⟨effectiveWidth a / 2,
      le_of_lt (by positivity [effectiveWidth_pos a ha])⟩ (x i)

/-- The product Gaussian PDF has exactly the centered spatial kernel of the
FMD packet: its value at `x`, multiplied by `exp(|x-r|²/a_eff)`, is its value
at the packet centre. -/
theorem fmdGaussianProductPDF_centered_ratio (a : ℂ) (x r : Position)
    (ha : 0 < a.re) :
    fmdGaussianProductPDF a r x ha *
      Real.exp (spatialDistanceSq r x / effectiveWidth a) =
    fmdGaussianProductPDF a r r ha := by
  have hexp : Real.exp (spatialDistanceSq r x / effectiveWidth a) =
      ∏ i : Fin 3, Real.exp ((x i - r i) ^ 2 / effectiveWidth a) := by
    rw [spatialDistanceSq, Finset.sum_div, Real.exp_sum]
  rw [fmdGaussianProductPDF, hexp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact fmdGaussianPDF_centered_ratio a (x i) (r i) ha

/-- Full three-coordinate FMD exponent: after taking the squared modulus, the
spatial dependence is the product Gaussian kernel. The remaining factor only
depends on the momentum label and therefore disappears in normalization. -/
theorem fmdComplexExponent_intensity_factorization (a : ℂ)
    (ha : 0 < a.re) (x rₖ kₖ : Position) :
    Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) =
      Real.exp (-(spatialDistanceSq rₖ x) / fmdEffWidth a) *
        Real.exp (a.re * ∑ i : Fin 3, kₖ i ^ 2) := by
  rw [fmdComplexExponent_re a ha x rₖ kₖ, ← Real.exp_add]
  congr 1
  simp only [fmdEffWidth, spatialDistanceSq]
  field_simp [ha.ne']

/-- The complex three-coordinate FMD packet intensity is proportional to the
product Gaussian PDF, with a proportionality factor independent of position.
The cross-multiplied statement is valid without dividing by either density. -/
theorem fmdComplexIntensity_proportional_to_productGaussianPDF
    (a : ℂ) (ha : 0 < a.re) (x rₖ kₖ : Position) :
    Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
        fmdGaussianProductPDF a rₖ rₖ ha =
      Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) *
        fmdGaussianProductPDF a rₖ x ha := by
  let d := spatialDistanceSq rₖ x / fmdEffWidth a
  have hI : Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) * Real.exp d =
      Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) := by
    have hx := fmdComplexExponent_intensity_factorization a ha x rₖ kₖ
    have hr := fmdComplexExponent_intensity_factorization a ha rₖ rₖ kₖ
    have hx' : Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) =
        Real.exp (-d) * Real.exp (a.re * ∑ i : Fin 3, kₖ i ^ 2) := by
      rw [hx]
      apply congrArg (· * Real.exp (a.re * ∑ i : Fin 3, kₖ i ^ 2))
      apply congrArg Real.exp
      dsimp [d]
      ring
    have hr' : Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) =
        Real.exp (a.re * ∑ i : Fin 3, kₖ i ^ 2) := by
      simpa [spatialDistanceSq] using hr
    have hkernel : Real.exp (-d) * Real.exp d = 1 := by
      rw [← Real.exp_add]
      simp [d]
    rw [hx', hr']
    calc
      (Real.exp (-d) * Real.exp (a.re * ∑ i, kₖ i ^ 2)) * Real.exp d
          = (Real.exp (-d) * Real.exp d) * Real.exp (a.re * ∑ i, kₖ i ^ 2) := by ring
      _ = Real.exp (a.re * ∑ i, kₖ i ^ 2) := by rw [hkernel, one_mul]
  have hPDF : fmdGaussianProductPDF a rₖ x ha * Real.exp d =
      fmdGaussianProductPDF a rₖ rₖ ha := by
    exact fmdGaussianProductPDF_centered_ratio a x rₖ ha
  calc
    Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
        fmdGaussianProductPDF a rₖ rₖ ha
        = Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
          (fmdGaussianProductPDF a rₖ x ha * Real.exp d) := by rw [← hPDF]
    _ = (Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) * Real.exp d) *
          fmdGaussianProductPDF a rₖ x ha := by ring
    _ = Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) *
          fmdGaussianProductPDF a rₖ x ha := by rw [hI]

/-- Exact normalized squared-modulus density of the three-coordinate FMD
packet. The position-independent normalization factor is determined by the
packet intensity at its center and the normalized product-Gaussian density
there; after this normalization the packet density is exactly the Gaussian
PDF, including its dependence on the effective width. -/
theorem fmdComplexIntensity_normalized_eq_productGaussianPDF
    (a : ℂ) (ha : 0 < a.re) (x rₖ kₖ : Position) :
    Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
        (fmdGaussianProductPDF a rₖ rₖ ha /
          Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re)) =
      fmdGaussianProductPDF a rₖ x ha := by
  have hprop := fmdComplexIntensity_proportional_to_productGaussianPDF a ha x rₖ kₖ
  have hcenter :
      Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) ≠ 0 :=
    Real.exp_ne_zero _
  calc
    Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
        (fmdGaussianProductPDF a rₖ rₖ ha /
          Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re)) =
        (Real.exp (2 * (fmdComplexExponent a x rₖ kₖ).re) *
          fmdGaussianProductPDF a rₖ rₖ ha) /
          Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) := by ring
    _ = (Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) *
          fmdGaussianProductPDF a rₖ x ha) /
          Real.exp (2 * (fmdComplexExponent a rₖ rₖ kₖ).re) := by
          rw [hprop]
    _ = fmdGaussianProductPDF a rₖ x ha := by
          field_simp [hcenter]

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates

end noncomputable section
