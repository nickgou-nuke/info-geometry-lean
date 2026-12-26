/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ArithmeticModularWeilRealization
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.WeilPrimeDistribution

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter
open InfoGeometry.Canonical
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift
open KleinPinMultiplierComparison KleinBerezinianCocycle
open ArithmeticFunction KuboMoriBogoliubov
open scoped ArithmeticFunction BigOperators

/-- Compatibility with the existing signed prime-comb owner. -/
theorem prime_shift_matches_comb (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0)
    (f : ℝ → ℝ) :
    (primePowerShift p m (fun u => (f u : ℂ))).re =
      Λ (p^m) * WeilPrimeDistribution.primeKernel f (PrimeDiracMeasure.logLength (p^m)) := by
  rw [WeilPrimeDistribution.prime_power_half_density p m hp hm f]
  simp only [primePowerShift, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, zero_mul, sub_zero]
  ring_nf

variable {X n I : Type*} [MulAction KleinGroup X] [Fintype n] [DecidableEq n]
  [Fintype I]

/-- Lift the real, already descended operator probes to complex spectral
evaluation coordinates. This retains the real chiral geometry. -/
def complexFeature (F : PolarizedFamily X n) (q : StrictFactor.BaseQuot (X := X))
    (j : ℕ) : Matrix n n ℂ :=
  Matrix.of fun a b => (F.descendedFeature q j a b : ℂ)

def density (F : PolarizedFamily X n) (q : StrictFactor.BaseQuot (X := X))
    (hn : ∑ i, F.descendedDensity q i=1) : FaithfulDensityState n :=
  ⟨F.descendedDensity q, F.descended_density_positive q, hn⟩

def synthesis (F : PolarizedFamily X n) (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) : (I → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun v := ∑ i, v i • complexFeature F q (j i)
  map_add' v w := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

/-- The arithmetic transfer theorem uses strict positivity of a normalized
descended state but only transversality of the synthesis operator. The
line-bundle obstruction is deliberately not identified with this property. -/
theorem descended_arithmetic_realization {Test : Type*}
    (F : PolarizedFamily X n) (q : StrictFactor.BaseQuot (X := X))
    (hn : ∑ i, F.descendedDensity q i=1) (j : I → ℕ)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i)=criticalMirror (rho i))
    (hi : Function.Injective rho)
    (ht : SynthesisFaithfulnessCriterion.Transverse (synthesis F q j)
      (spectralReflection sigma))
    (eval : Test → I → ℂ) (he : Function.Surjective eval)
    (W : Test → ℝ)
    (hformula : ∀ g, W g =
      (hermitianBKM (density F q hn) (synthesis F q j (eval g))
        (synthesis F q j (spectralReflection sigma (eval g)))).re) :
    (∀ g, 0 ≤ W g) ↔ ∀ i, (rho i).re=1/2 :=
  finite_arithmetic_modular_weil_realization sigma hs rho hr hi
    (density F q hn) (synthesis F q j) ht eval he W hformula

end InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter
