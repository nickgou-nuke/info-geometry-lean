/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinCircleConnectionIndex
import InfoGeometry.Canonical.ArithmeticKleinQuantizationDescent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
open InfoGeometry.Canonical.KleinCircleConnectionIndex
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Topology.KleinQuotientDeckInvariants
open scoped Interval
open StrictFactor

theorem continuous_prime_curvature (P : PrimeFamily) : Continuous P.curvature := by
  have hm (n : ℕ) : Continuous (P.moment n) :=
    continuous_iff_continuousAt.mpr (fun x => (P.moment_derivative n x).continuousAt)
  have he : Continuous P.mean := hm 1
  have hH : Continuous P.hessian := continuous_iff_continuousAt.mpr
    (fun x => (P.hessian_derivative x).continuousAt)
  have h3 : Continuous P.cumulant3 := continuous_iff_continuousAt.mpr
    (fun x => (P.cumulant3_derivative x).continuousAt)
  have h4 : Continuous P.cumulant4 := by
    unfold PrimeFamily.cumulant4
    fun_prop
  unfold PrimeFamily.curvature
  exact (h4.div hH (fun x => ne_of_gt (P.hessian_pos x))).sub
    ((h3.div hH (fun x => ne_of_gt (P.hessian_pos x))).pow 2)

/-- The unmodified arithmetic curvature integrates to its boundary flux,
without any assertion that this is a quantized period. -/
theorem raw_arithmetic_stokes (P Q : PrimeFamily) (lo hi width : ℝ) :
    (∫ y in (0:ℝ)..width, ∫ t in lo..hi,
      curvatureForm P Q (t,y) (1,0) (0,1)) = boundaryFlux P Q lo hi width := by
  simp only [curvature_form_comparison, mul_one, zero_mul, sub_zero]
  rw [intervalIntegral.integral_const]
  have hc : Continuous (berCurvature P Q) :=
    (continuous_prime_curvature P).sub (continuous_prime_curvature Q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ber_curvature P Q t) (hc.intervalIntegrable lo hi)]
  simp [boundaryFlux, smul_eq_mul]

def periodicCoordinate (t : ℝ) : ℝ := Real.sin (2*Real.pi*t)

def coordinateSlope (t : ℝ) : ℝ := 2*Real.pi*Real.cos (2*Real.pi*t)

theorem periodic_coordinate_deriv (t : ℝ) :
    HasDerivAt periodicCoordinate (coordinateSlope t) t := by
  unfold periodicCoordinate coordinateSlope
  convert ((hasDerivAt_id t).const_mul (2*Real.pi)).sin using 1 <;> simp [mul_comm]

theorem periodic_coordinate_shift (t : ℝ) (n : ℤ) :
    periodicCoordinate (t+(n : ℝ)) = periodicCoordinate t := by
  unfold periodicCoordinate
  rw [show 2*Real.pi*(t+(n : ℝ)) = 2*Real.pi*t+(n : ℝ)*(2*Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

theorem periodic_coordinate_odd (t : ℝ) :
    periodicCoordinate (-t) = -periodicCoordinate t := by
  unfold periodicCoordinate
  rw [mul_neg, Real.sin_neg]

/-- Odd, periodized arithmetic connection coefficient; this is a chosen
compactification, not a consequence of the raw prime potential. -/
def arithmeticModulation (P Q : PrimeFamily) (t : ℝ) : ℝ :=
  (berConnection P Q (periodicCoordinate t) -
    berConnection P Q (-periodicCoordinate t))/2

def modulationSlope (P Q : PrimeFamily) (t : ℝ) : ℝ :=
  (berCurvature P Q (periodicCoordinate t) +
    berCurvature P Q (-periodicCoordinate t))*coordinateSlope t/2

theorem modulation_deriv (P Q : PrimeFamily) (t : ℝ) :
    HasDerivAt (arithmeticModulation P Q) (modulationSlope P Q t) t := by
  have h₁ : HasDerivAt (fun x : ℝ => berConnection P Q (periodicCoordinate x))
      (berCurvature P Q (periodicCoordinate t) * coordinateSlope t) t :=
    (ber_curvature P Q (periodicCoordinate t)).comp t (periodic_coordinate_deriv t)
  have h_neg : HasDerivAt (fun y : ℝ => berConnection P Q (-y))
      (berCurvature P Q (-periodicCoordinate t) * (-1)) (periodicCoordinate t) :=
    (ber_curvature P Q (-periodicCoordinate t)).comp (periodicCoordinate t) (hasDerivAt_neg _)
  have h₂ : HasDerivAt (fun x : ℝ => berConnection P Q (-periodicCoordinate x))
      (berCurvature P Q (-periodicCoordinate t) * (-1) * coordinateSlope t) t :=
    h_neg.comp t (periodic_coordinate_deriv t)
  have hh : HasDerivAt (arithmeticModulation P Q)
      ((berCurvature P Q (periodicCoordinate t) * coordinateSlope t -
        berCurvature P Q (-periodicCoordinate t) * (-1) * coordinateSlope t) / 2) t :=
    (h₁.fun_sub h₂).div_const (2 : ℝ)
  exact hh.congr_deriv (by unfold modulationSlope; ring)

theorem modulation_continuous_slope (P Q : PrimeFamily) :
    Continuous (modulationSlope P Q) := by
  have hc : Continuous (berCurvature P Q) :=
    (continuous_prime_curvature P).sub (continuous_prime_curvature Q)
  have hs : Continuous periodicCoordinate := by unfold periodicCoordinate; fun_prop
  have hd : Continuous coordinateSlope := by unfold coordinateSlope; fun_prop
  unfold modulationSlope
  exact (((hc.comp hs).add (hc.comp hs.neg)).mul hd).div_const 2

theorem modulation_shift (P Q : PrimeFamily) (t : ℝ) (n : ℤ) :
    arithmeticModulation P Q (t+(n : ℝ)) = arithmeticModulation P Q t := by
  unfold arithmeticModulation
  rw [periodic_coordinate_shift]

theorem modulation_odd (P Q : PrimeFamily) (t : ℝ) :
    arithmeticModulation P Q (-t) = -arithmeticModulation P Q t := by
  unfold arithmeticModulation
  rw [periodic_coordinate_odd, neg_neg]
  ring

/-- Arithmetic curvature plus a separately chosen integral topological
background. Its cocycle is determined by the seam of the connection. -/
def primeProfile (P Q : PrimeFamily) (k : ℤ) : SeamProfile k where
  coeff := fun t => arithmeticModulation P Q t - (k : ℝ)*t
  slope := fun t => modulationSlope P Q t - (k : ℝ)
  deriv t := by
    convert (modulation_deriv P Q t).sub ((hasDerivAt_id t).const_mul (k : ℝ)) using 1
    · rfl
    · simp
  continuousSlope := (modulation_continuous_slope P Q).sub continuous_const
  affine g t := by
    rw [modulation_shift]
    have h : orientation g = 1 ∨ orientation g = -1 := by
      unfold orientation signZ
      split_ifs <;> simp
    rcases h with h | h
    · rw [h]; push_cast; simp; ring
    · rw [h]; push_cast; simp [modulation_odd]; ring

/-- The arithmetic part is a globally equivariant modulation of zero
total period; the integral label comes from the affine seam. -/
theorem arithmetic_zero_period (P Q : PrimeFamily) :
    (∫ t in (0:ℝ)..1, modulationSlope P Q t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => modulation_deriv P Q t)
    ((modulation_continuous_slope P Q).intervalIntegrable 0 1)]
  have h := modulation_shift P Q 0 1
  norm_num at h
  linarith

theorem arithmetic_chern_weil (P Q : PrimeFamily) (k : ℤ) :
    coverIntegral (primeProfile P Q k) = (2*k : ℤ) := by
  rw [cover_integral_eq, torusPeriod_eq]

theorem berezinian_integral_index (P Q : PrimeFamily) (k l : ℤ) :
    coverIntegral (primeProfile P Q k) - coverIntegral (primeProfile P Q l) =
      ((2*(k-l) : ℤ) : ℝ) := by
  rw [arithmetic_chern_weil, arithmetic_chern_weil]
  push_cast
  ring

/-- Two sectors with a common reference are combined into one graded
arithmetic profile; the reference cancels in the connection. -/
theorem reference_cancels (P Q R : PrimeFamily) (k l : ℤ) (t : ℝ) :
    (relativeProfile (primeProfile P R k) (primeProfile Q R l)).coeff t =
      (primeProfile P Q (k-l)).coeff t := by
  simp only [relativeProfile, primeProfile, arithmeticModulation, berConnection]
  push_cast
  ring

theorem graded_arithmetic_index (P Q R : PrimeFamily) (k l : ℤ) :
    coverIntegral (primeProfile P Q (k-l)) =
      coverIntegral (primeProfile P R k) - coverIntegral (primeProfile Q R l) := by
  rw [arithmetic_chern_weil, arithmetic_chern_weil, arithmetic_chern_weil]
  push_cast
  ring

theorem berezinian_pin_descent {X : Type*} [Nonempty X] [MulAction KleinGroup X]
    (P Q R : PrimeFamily) (k l : ℤ)
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂))) :
    (∃ f : KleinGroup → F₂, ∀ g h x,
      corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
      corrected (berFactor E O) f (g*h) x) ↔
      ∃ n : ℤ, coverIntegral (primeProfile P Q (k-l)) = 4*(n : ℝ) := by
  rw [graded_arithmetic_index P Q R k l]
  rw [ber_rephase_iff, canonical_defect, canonical_defect]
  exact (kleinClass_eq_iff _ _).symm.trans (pin_period_iff _ _)

end InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex
