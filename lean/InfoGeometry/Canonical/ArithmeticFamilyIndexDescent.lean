/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteBerezinianFamilyCurvature

noncomputable section
namespace InfoGeometry.Canonical.ArithmeticFamilyIndexDescent

open InfoGeometry.Canonical.KleinCircleConnectionIndex
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
open InfoGeometry.Canonical.FiniteBerezinianFamilyCurvature
open InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.ArithmeticModularFredholmFamily
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open CategoryTheory groupCohomology
open scoped BigOperators Interval
open StrictFactor

/-- A supplied local index density differs from the verified curvature
coefficient by an exact transgression with matching endpoints. This is
the analytic bridge obligation, not a purported proof of the elliptic
families local index theorem. -/
structure PeriodTransgression {k : ℤ} (P : SeamProfile k) where
  density : ℝ → ℝ
  transgression : ℝ → ℝ
  transgressionSlope : ℝ → ℝ
  deriv : ∀ t, HasDerivAt transgression (transgressionSlope t) t
  continuousSlope : Continuous transgressionSlope
  endpoints : transgression 1 = transgression 0
  local_comparison : ∀ t, density t = P.slope t + transgressionSlope t

def densityPeriod {k : ℤ} {P : SeamProfile k} (T : PeriodTransgression P) : ℝ :=
  -2*(∫ x in (0:ℝ)..1, T.density x)

theorem transgression_zero_period {k : ℤ} {P : SeamProfile k} (T : PeriodTransgression P) :
    (∫ x in (0:ℝ)..1, T.transgressionSlope x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => T.deriv t)
    (T.continuousSlope.intervalIntegrable 0 1), T.endpoints, sub_self]

theorem density_period_comparison {k : ℤ} {P : SeamProfile k} (T : PeriodTransgression P) :
    densityPeriod T = coverIntegral P := by
  unfold densityPeriod coverIntegral
  simp_rw [T.local_comparison]
  rw [intervalIntegral.integral_add (P.continuousSlope.intervalIntegrable 0 1)
    (T.continuousSlope.intervalIntegrable 0 1), transgression_zero_period T, add_zero]

theorem density_index {k : ℤ} {P : SeamProfile k} (T : PeriodTransgression P) :
    densityPeriod T / 2 = (k : ℝ) := by
  rw [density_period_comparison]
  exact normalized_index_eq P

/-- If an independently constructed geometric connection also satisfies
the transgression comparison, its integral class agrees with the model's. -/
theorem geometric_class_comparison {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l)
    (T : PeriodTransgression P) (h : T.density = Q.slope) :
    integralClass k = integralClass l := by
  apply (integral_index_faithful P Q).1
  have hi := density_period_comparison T
  unfold densityPeriod at hi
  rw [h] at hi
  exact hi.symm

theorem density_pin_criterion {k : ℤ} {P : SeamProfile k} (T : PeriodTransgression P) :
    H2π Coeff (nativePinSeam k) = 0 ↔
      ∃ z : ℤ, densityPeriod T = 4*(z:ℝ) := by
  rw [seam_pin_zero_iff, density_period_comparison, cover_integral_eq, torusPeriod_eq]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    ring
  · rintro ⟨z,hz⟩
    have hh : 2*k = 4*z := by exact_mod_cast hz
    omega

/-- Relative determinant/Pin anomaly cancellation under the stated
density comparison. This invokes the existing projective factor theorem. -/
theorem density_global_rephase {X : Type*} [Nonempty X] [MulAction KleinGroup X]
    {k l : ℤ} (P : SeamProfile (k-l)) (T : PeriodTransgression P)
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂))) :
    (∃ f : KleinGroup → F₂, ∀ g h x,
      corrected (berFactor E O) f g (h • x) * corrected (berFactor E O) f h x =
      corrected (berFactor E O) f (g*h) x) ↔
      ∃ z : ℤ, densityPeriod T = 4*(z:ℝ) := by
  rw [ber_rephase_iff, canonical_defect, canonical_defect, ← density_pin_criterion T,
    pin_seam_class, kleinClass_eq_zero_iff]
  push_cast
  exact sub_eq_zero.symm

/-- Supply atlas and real projective factors separately from the normalized
circle geometry. The returned bundle is the previous actual real
Berezinian ratio core, not a claim of a nonzero real-line Chern class. -/
def densityBerezinianCore {X ι : Type*} [TopologicalSpace X] [MulAction KleinGroup X]
    {k l : ℤ} (A : Atlas X ι) (P : SeamProfile (k-l)) (T : PeriodTransgression P)
    (E : ProjectiveFactor X (canonical (k : F₂)))
    (O : ProjectiveFactor X (canonical (l : F₂)))
    (hperiod : ∃ z : ℤ, densityPeriod T = 4*(z:ℝ))
    (hdeck : ∀ (f : KleinGroup → ℝ) i j,
      ContinuousOn (fun x => f (A.deck i j x)) (A.baseSet i ∩ A.baseSet j))
    (hE : ∀ i j, ContinuousOn (fun x => E.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j))
    (hO : ∀ i j, ContinuousOn (fun x => O.factor (A.deck i j x) (A.lift i x))
      (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (BaseQuot (X := X)) ℝ ι := by
  have hh := (density_pin_criterion T).2 hperiod
  rw [pin_seam_class, kleinClass_eq_zero_iff] at hh
  push_cast at hh
  apply A.globalBerezinianCore E O _ hdeck hE hO
  rw [canonical_defect, canonical_defect]
  exact sub_eq_zero.mp hh

end InfoGeometry.Canonical.ArithmeticFamilyIndexDescent
