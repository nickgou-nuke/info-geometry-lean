/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.VirtualSpectralMeasure
import InfoGeometry.Canonical.PeirceSpectralSurvival
import InfoGeometry.Canonical.FiniteWeilRegularizedBerezinian

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EquivariantPolarizedPositivity
open VirtualSpectralMeasure
open FaithfulModularDrazin PrimeGibbsModularGeometry ArithmeticLogarithmicDerivation
open scoped BigOperators

def reflect (w : Spectrum) : Spectrum := Finsupp.mapDomain (fun a : ℝ => -a) w

theorem reflect_apply (w : Spectrum) (a : ℝ) : reflect w a = w (-a) := by
  have hh := Finsupp.mapDomain_apply_of_injective (f := fun a : ℝ => -a)
    (fun x y h => neg_injective h) w (-a)
  simpa [reflect] using hh

theorem reflect_involutive (w : Spectrum) : reflect (reflect w) = w := by
  ext a
  rw [reflect_apply, reflect_apply, neg_neg]

theorem reflect_multiplicity {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    reflect (VirtualSpectralMeasure.multiplicity e) = VirtualSpectralMeasure.multiplicity (fun i => -e i) := by
  simp [reflect,VirtualSpectralMeasure.multiplicity,Finsupp.mapDomain_finsetSum]

theorem reflected_grading {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (o : κ → ℝ) :
    reflect (virtualSpectrum e o) = virtualSpectrum (fun i => -e i) (fun j => -o j) := by
  unfold virtualSpectrum
  change Finsupp.mapDomain (fun a : ℝ => -a) (VirtualSpectralMeasure.multiplicity e-VirtualSpectralMeasure.multiplicity o) = _
  rw [Finsupp.mapDomain_sub, ← reflect_multiplicity, ← reflect_multiplicity]
  rfl

/-- Fixed under simultaneous sign reversal of frequency and grading. -/
def orientationCompatible (w : Spectrum) : Prop := reflect w = -w

def positiveHalf (w : Spectrum) : Spectrum := w.filter (fun a => 0<a)

theorem orientation_zero (w : Spectrum) (h : orientationCompatible w) : w 0 = 0 := by
  have hh := congrArg (fun v : Spectrum => v 0) h
  change reflect w 0 = -w 0 at hh
  rw [reflect_apply, neg_zero] at hh
  omega

/-- The positive chamber determines the entire orientation-odd signed spectrum,
including the forced disappearance of the fixed frequency. -/
theorem orientation_reconstruction (w : Spectrum) (h : orientationCompatible w) :
    w = positiveHalf w-reflect (positiveHalf w) := by
  have antisym (a : ℝ) : w (-a) = -w a := by
    have hh := congrArg (fun v : Spectrum => v a) h
    change reflect w a = -w a at hh
    rwa [reflect_apply] at hh
  ext a
  change w a = positiveHalf w a-reflect (positiveHalf w) a
  rw [reflect_apply]
  simp only [positiveHalf,Finsupp.filter_apply]
  rcases lt_trichotomy a 0 with ha|ha|ha
  · rw [if_neg ha.not_gt, if_pos (neg_pos.mpr ha), antisym]
    simp
  · subst a
    simp [orientation_zero w h]
  · rw [if_pos ha, if_neg (neg_nonpos.mpr ha.le).not_gt, sub_zero]

/-- Every spectral quadratic test is positive precisely for a nonnegative
virtual measure. This is a finite measure criterion, not the Weil formula. -/
def squareTest (w : Spectrum) (f : ℝ → ℝ) : ℝ := pairing (fun x => (f x)^2) w

theorem square_test_iff (w : Spectrum) :
    (∀ f : ℝ → ℝ, 0 ≤ squareTest w f) ↔ ∀ a, 0 ≤ w a := by
  constructor
  · intro h a
    have hh := h (pointTest a)
    have he : (fun x => (pointTest a x)^2) = pointTest a := by
      funext x; by_cases h : x=a <;> simp [pointTest,h]
    unfold squareTest at hh
    rw [he,pairing_point] at hh
    exact_mod_cast hh
  · intro h f
    rw [squareTest,pairing_sum]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (by exact_mod_cast h a) (sq_nonneg _)

/-- Finite Fourier autocorrelation functional. Positivity of the measure
implies positivity for all finite real-time Fourier test amplitudes. -/
def fourierTest {ι : Type*} [Fintype ι] (t : ι → ℝ) (c : ι → ℂ) (x : ℝ) : ℝ :=
  ‖∑ j, c j * Complex.exp (Complex.I * (t j*x : ℝ))‖^2

theorem fourier_test_positive {ι : Type*} [Fintype ι] (w : Spectrum) (h : ∀ a, 0 ≤ w a)
    (t : ι → ℝ) (c : ι → ℂ) : 0 ≤ pairing (fourierTest t c) w := by
  rw [pairing_sum]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (by exact_mod_cast h a) (sq_nonneg _)

theorem nonzero_orientation_not_positive (w : Spectrum) (h : orientationCompatible w)
    (hn : w ≠ 0) : ¬ (∀ f, 0 ≤ squareTest w f) := by
  intro hp
  have hp' := (square_test_iff w).mp hp
  apply hn
  ext a
  have hh := congrArg (fun v : Spectrum => v a) h
  change reflect w a = -w a at hh
  rw [reflect_apply] at hh
  have h1 := hp' a
  have h2 := hp' (-a)
  change w a = 0
  omega

theorem reflect_pairing (w : Spectrum) (f : ℝ → ℝ) :
    pairing f (reflect w) = pairing (fun x => f (-x)) w := by
  change (Finsupp.mapDomain (fun x : ℝ => -x) w).sum (fun a m => (m:ℝ)*f a) =
    w.sum (fun a m => (m:ℝ)*f (-a))
  apply Finsupp.sum_mapDomain_index
  · intro; simp
  · intro; intro; intro; push_cast; ring

theorem even_observable_cancels (w : Spectrum) (h : orientationCompatible w)
    (f : ℝ → ℝ) (hf : ∀ a, f (-a)=f a) : pairing f w = 0 := by
  have hh := reflect_pairing w f
  change reflect w = -w at h
  rw [h,map_neg] at hh
  simp only [hf] at hh
  linarith

theorem odd_observable_survives (w : Spectrum) (h : orientationCompatible w)
    (f : ℝ → ℝ) (hf : ∀ a, f (-a) = -f a) :
    pairing f w = 2*pairing f (positiveHalf w) := by
  have he := congrArg (pairing f) (orientation_reconstruction w h)
  rw [map_sub, reflect_pairing] at he
  have hh : pairing (fun a => f (-a)) (positiveHalf w) =
      -pairing f (positiveHalf w) := by
    simp only [pairing_sum,hf,mul_neg,Finset.sum_neg_distrib]
  rw [hh] at he
  linarith

theorem todd_bernoulli_first_moment (w : Spectrum) :
    pairing ModularExponentialTodd.toddKernel w -
      pairing ModularExponentialTodd.bernoulliKernel w = pairing id w := by
  simp only [pairing_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, ModularExponentialTodd.todd_sub_bernoulli]
  rfl

theorem polarized_todd_first_moment (w : Spectrum) (h : orientationCompatible w) :
    pairing ModularExponentialTodd.toddKernel w -
      pairing ModularExponentialTodd.bernoulliKernel w = 2*pairing id (positiveHalf w) := by
  rw [todd_bernoulli_first_moment]
  exact odd_observable_survives w h id (fun _ => rfl)

/-- Exact prime-oscillator Bernoulli–Todd product at positive logarithmic energy. -/
theorem prime_todd_susceptibility (p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : 0<β) :
    ModularExponentialTodd.bernoulliKernel (β*Real.log (p:ℝ)) *
      ModularExponentialTodd.toddKernel (β*Real.log (p:ℝ)) =
    β^2*(Real.log (p:ℝ)^2*Real.exp (-(β*Real.log (p:ℝ))) /
      (1-Real.exp (-(β*Real.log (p:ℝ))))^2) := by
  let x := β*Real.log (p:ℝ)
  have hx : 0<x := mul_pos hβ (Real.log_pos (by exact_mod_cast hp.one_lt))
  have he : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  have hn : Real.exp x-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hx))
  change ModularExponentialTodd.bernoulliKernel x * ModularExponentialTodd.toddKernel x = _
  rw [ModularExponentialTodd.todd_exp_bernoulli, ModularExponentialTodd.bernoulliKernel_formula hx.ne',
    show β*Real.log (p:ℝ)=x from rfl, Real.exp_neg]
  field_simp [he,hn]
  dsimp [x]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gap_antisymmetric (p : ι → ℝ) (i j : ι) :
    gap p (j,i) = -gap p (i,j) := by simp [gap]

/-- Full relative spectrum symmetric under the swap of ordered modes. -/
theorem modular_spectral_reflection (p : ι → ℝ) :
    reflect (VirtualSpectralMeasure.multiplicity (gap p)) = VirtualSpectralMeasure.multiplicity (gap p) := by
  rw [reflect_multiplicity]
  have h : (fun i : Mode ι => -gap p i) = gap p ∘ Equiv.prodComm ι ι := by
    funext i
    exact (gap_antisymmetric p i.1 i.2).symm
  rw [h, multiplicity_permutation]

def polarizedModularSpectrum (p : ι → ℝ) : Spectrum :=
  positiveHalf (VirtualSpectralMeasure.multiplicity (gap p))-reflect (positiveHalf (VirtualSpectralMeasure.multiplicity (gap p)))

theorem polarized_modular_orientation (p : ι → ℝ) :
    orientationCompatible (polarizedModularSpectrum p) := by
  unfold orientationCompatible polarizedModularSpectrum
  ext a
  change reflect (_-_) a = -(_ - _) 
  simp only [reflect_apply,Finsupp.sub_apply,Finsupp.neg_apply,neg_neg]
  ring

theorem multiplicity_nonnegative (p : ι → ℝ) (a : ℝ) :
    0 ≤ VirtualSpectralMeasure.multiplicity (gap p) a := by
  simp only [VirtualSpectralMeasure.multiplicity,Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro i _
  simp [Finsupp.single_apply]
  split <;> omega

theorem positive_modular_chamber (p : ι → ℝ) (a : ℝ) :
    0 ≤ positiveHalf (polarizedModularSpectrum p) a := by
  unfold positiveHalf polarizedModularSpectrum
  rw [Finsupp.filter_apply]
  by_cases ha : 0<a
  · rw [if_pos ha, Finsupp.sub_apply,reflect_apply]
    simp only [positiveHalf,Finsupp.filter_apply, if_pos ha, if_neg (neg_nonpos.mpr ha.le).not_gt, sub_zero]
    exact multiplicity_nonnegative p a
  · simp [ha]

end InfoGeometry.Canonical.EquivariantPolarizedPositivity
