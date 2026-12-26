/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BernoulliToddFormalSeries
import InfoGeometry.Canonical.ToddMaurerCartanCurvature
import InfoGeometry.Canonical.ArithmeticFamilyIndexDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ToddBerezinianFamilyIndex
open ModularExponentialTodd
open InfoGeometry.Canonical.KleinCircleConnectionIndex
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.ArithmeticFamilyIndexDescent
open InfoGeometry.Canonical.FiniteBerezinianFamilyCurvature
open InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex
open InfoGeometry.Canonical.KleinBerezinianCocycle
open CategoryTheory groupCohomology
open Matrix
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Difference of the two regularized spectral traces is an exact primitive.
This is not the Todd characteristic form of an as-yet unidentified vertical
tangent bundle. -/
def spectralTransgression (g : ℝ → ι → ℝ) (h : ℝ → κ → ℝ) (t : ℝ) : ℝ :=
  (spectralTodd (g t)-spectralBernoulli (g t)).trace -
    (spectralTodd (h t)-spectralBernoulli (h t)).trace

theorem spectral_transgression_eq (g : ℝ → ι → ℝ) (h : ℝ → κ → ℝ) (t : ℝ) :
    spectralTransgression g h t = (∑ i, g t i)-(∑ j, h t j) := by
  unfold spectralTransgression
  rw [spectral_todd_sub_bernoulli, spectral_todd_sub_bernoulli]
  simp [Matrix.trace_diagonal]

theorem spectral_transgression_derivative (g dg : ℝ → ι → ℝ) (h dh : ℝ → κ → ℝ)
    (hg : ∀ t i, HasDerivAt (fun s => g s i) (dg t i) t)
    (hh : ∀ t j, HasDerivAt (fun s => h s j) (dh t j) t) (t : ℝ) :
    HasDerivAt (spectralTransgression g h) ((∑ i, dg t i)-(∑ j, dh t j)) t := by
  have he : spectralTransgression g h = fun t => (∑ i, g t i)-(∑ j, h t j) :=
    funext (spectral_transgression_eq g h)
  rw [he]
  exact (HasDerivAt.fun_sum (fun i _ => hg t i)).sub
    (HasDerivAt.fun_sum (fun j _ => hh t j))

/-- A concrete class-preserving Todd/Bernoulli transgression in the existing
circle family model, with the necessary periodic endpoint obligation explicit. -/
def spectralToddTransgression {k : ℤ} (P : SeamProfile k)
    (g dg : ℝ → ι → ℝ) (h dh : ℝ → κ → ℝ)
    (hg : ∀ t i, HasDerivAt (fun s => g s i) (dg t i) t)
    (hh : ∀ t j, HasDerivAt (fun s => h s j) (dh t j) t)
    (cg : ∀ i, Continuous (fun t => dg t i))
    (ch : ∀ j, Continuous (fun t => dh t j))
    (ep : (∑ i, g 1 i)-(∑ j, h 1 j) = (∑ i, g 0 i)-(∑ j, h 0 j)) :
    PeriodTransgression P where
  density := fun t => P.slope t + ((∑ i, dg t i)-(∑ j, dh t j))
  transgression := spectralTransgression g h
  transgressionSlope := fun t => (∑ i, dg t i)-(∑ j, dh t j)
  deriv := spectral_transgression_derivative g dg h dh hg hh
  continuousSlope := (continuous_finsetSum _ (fun i _ => cg i)).sub
    (continuous_finsetSum _ (fun j _ => ch j))
  endpoints := by rw [spectral_transgression_eq,spectral_transgression_eq,ep]
  local_comparison := fun _ => rfl

theorem spectral_todd_index {k : ℤ} (P : SeamProfile k)
    (g dg : ℝ → ι → ℝ) (h dh : ℝ → κ → ℝ)
    (hg : ∀ t i, HasDerivAt (fun s => g s i) (dg t i) t)
    (hh : ∀ t j, HasDerivAt (fun s => h s j) (dh t j) t)
    (cg : ∀ i, Continuous (fun t => dg t i))
    (ch : ∀ j, Continuous (fun t => dh t j))
    (ep : (∑ i, g 1 i)-(∑ j, h 1 j) = (∑ i, g 0 i)-(∑ j, h 0 j)) :
    densityPeriod (spectralToddTransgression P g dg h dh hg hh cg ch ep)/2 = (k : ℝ) :=
  density_index (spectralToddTransgression P g dg h dh hg hh cg ch ep)

/-- In particular, actual periodic mode profiles provide the endpoint condition,
without any new analytic assumption. -/
def periodicToddTransgression {k : ℤ} (P : SeamProfile k)
    (a : ι → ℝ) (b : κ → ℝ) : PeriodTransgression P :=
  spectralToddTransgression P (fun t i => a i*periodicCoordinate t)
    (fun t i => a i*coordinateSlope t) (fun t j => b j*periodicCoordinate t)
    (fun t j => b j*coordinateSlope t)
    (fun t i => (periodic_coordinate_deriv t).const_mul (a i))
    (fun t j => (periodic_coordinate_deriv t).const_mul (b j))
    (fun i => continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    (fun j => continuous_const.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    (by
      have hh := periodic_coordinate_shift 0 1
      norm_num at hh
      simp only [hh])

theorem periodic_todd_index {k : ℤ} (P : SeamProfile k) (a : ι → ℝ) (b : κ → ℝ) :
    densityPeriod (periodicToddTransgression P a b) = coverIntegral P :=
  density_period_comparison _

theorem periodic_todd_pin_criterion {k : ℤ} (P : SeamProfile k) (a : ι → ℝ) (b : κ → ℝ) :
    H2π Coeff (nativePinSeam k) = 0 ↔
      ∃ z : ℤ, densityPeriod (periodicToddTransgression P a b) = 4*(z:ℝ) :=
  density_pin_criterion _

/-- Apply the exact transgression to the actual even/odd finite family profile. -/
theorem finite_family_todd_period (k : ι → ℤ) (l : κ → ℤ)
    (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j))
    (a : ι → ℝ) (b : κ → ℝ) :
    densityPeriod (periodicToddTransgression (indexProfile k l S T) a b) =
      (2*((∑ i, k i)-(∑ j, l j)) : ℤ) := by
  rw [periodic_todd_index, finite_family_index_period]

/-- The degree-two characteristic-product model is distinct from an exact
transgression. It contains the rank times first Todd coefficient. -/
def degreeTwoToddPeriod {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l)
    (rank : ℤ) : ℝ :=
  -2*(∫ t in (0:ℝ)..1, P.slope t + ((rank:ℝ)/2)*Q.slope t)

theorem degree_two_todd_period_formula {k l : ℤ} (P : SeamProfile k)
    (Q : SeamProfile l) (rank : ℤ) :
    degreeTwoToddPeriod P Q rank = 2*(k:ℝ)+(rank:ℝ)*(l:ℝ) := by
  unfold degreeTwoToddPeriod
  rw [intervalIntegral.integral_add (P.continuousSlope.intervalIntegrable 0 1)
      ((Q.continuousSlope.const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul]
  have hP := cover_integral_eq P
  have hQ := cover_integral_eq Q
  rw [torusPeriod_eq] at hP hQ
  unfold coverIntegral at hP hQ
  push_cast at hP hQ
  nlinarith [hP,hQ, congrArg (fun x : ℝ => (rank:ℝ)*x) hQ]

end InfoGeometry.Canonical.ToddBerezinianFamilyIndex
