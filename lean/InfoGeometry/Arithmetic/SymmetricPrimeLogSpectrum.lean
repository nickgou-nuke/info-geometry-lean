/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Finite symmetric prime-log waves

This owner records only the finite algebraic part of the symmetric
`± log n` phase pairing.  It does not assert an infinite explicit formula,
convergence of a distribution, a spectral realization of zeta zeros, or RH.
The von Mangoldt weight is used directly, so prime powers are retained.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum

open scoped BigOperators

open Complex
open ArithmeticFunction

/-- Logarithmic frequency attached to a positive integer index. -/
def logFrequency (n : ℕ) : ℝ :=
  Real.log n

/-- The finite explicit-formula weight `Λ(n) / √n`. -/
def primeWeight (n : ℕ) : ℝ :=
  (Λ n : ℝ) / Real.sqrt n

/-- Opposite Fourier phases at frequencies `± y`. -/
def phasePair (t y : ℝ) : ℂ :=
  Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) +
    Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))

/-- The opposite phases form a real cosine standing wave. -/
theorem phasePair_eq_two_cos (t y : ℝ) :
    phasePair t y = ((2 * Real.cos (t * y) : ℝ) : ℂ) := by
  simpa [phasePair] using
    (Complex.two_cos (((t * y : ℝ) : ℂ))).symm

/-- The paired phase is even in spectral time. -/
theorem phasePair_neg_time (t y : ℝ) :
    phasePair (-t) y = phasePair t y := by
  calc
    phasePair (-t) y =
        ((2 * Real.cos ((-t) * y) : ℝ) : ℂ) :=
      phasePair_eq_two_cos (-t) y
    _ = ((2 * Real.cos (t * y) : ℝ) : ℂ) := by
      rw [show (-t) * y = -(t * y) by ring]
      rw [Real.cos_neg]
    _ = phasePair t y :=
      (phasePair_eq_two_cos t y).symm

/-- A finite symmetric prime-log packet. -/
def finitePrimeWave (S : Finset ℕ) (t : ℝ) : ℂ :=
  S.sum (fun n =>
    (primeWeight n : ℂ) *
      phasePair t (logFrequency n))

/-! ## Finite absorption readout -/

/-- The real cosine amplitude underlying a finite symmetric prime-log packet. -/
def finitePrimeWaveCosine (S : Finset ℕ) (t : ℝ) : ℝ :=
  S.sum (fun n =>
    primeWeight n * (2 * Real.cos (t * logFrequency n)))

/-! ### Finite-support cosine potential -/

/-- Finite prime-power cosine potential for an arbitrary finite support in
logarithmic frequency. The factor `1/2` removes the duplicated `± log n`
phase contribution in `finitePrimeWaveCosine`. -/
def finitePrimeWavePotentialOn (S : Finset ℕ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * finitePrimeWaveCosine S t

/-- The derivative of the finite-support prime-wave potential is an owned
finite sum of sine modes. This is a calculus identity for the defined finite
potential; it does not assert a Guinand--Weil formula or that this sum peaks
at zeta-zero heights. -/
theorem deriv_finitePrimeWavePotentialOn (S : Finset ℕ) (t : ℝ) :
    deriv (finitePrimeWavePotentialOn S) t =
      ∑ n ∈ S,
        primeWeight n * logFrequency n * Real.sin (t * logFrequency n) := by
  have hsum : HasDerivAt
      (fun y : ℝ =>
        ∑ n ∈ S,
          primeWeight n * (2 * Real.cos (y * logFrequency n)))
      (∑ n ∈ S,
        primeWeight n * (2 * (-Real.sin (t * logFrequency n) * logFrequency n))) t := by
    apply HasDerivAt.fun_sum
    intro n hn
    have hlin : HasDerivAt (fun y : ℝ => y * logFrequency n) (logFrequency n) t := by
      convert (hasDerivAt_id t).mul_const (logFrequency n) using 1
      ext y
      simp
      ring
    have hcos := (Real.hasDerivAt_cos (t * logFrequency n)).comp t hlin
    have hterm := hcos.const_mul (2 * primeWeight n)
    convert hterm using 1
    · ext y
      simp only [Function.comp_apply]
      ring
    · ring
  have hderiv := hsum.deriv
  change deriv (fun y : ℝ => -(1 / 2 : ℝ) *
    finitePrimeWaveCosine S y) t = _
  rw [show (fun y : ℝ => -(1 / 2 : ℝ) * finitePrimeWaveCosine S y) =
      fun y : ℝ => -(1 / 2 : ℝ) *
        (∑ n ∈ S, primeWeight n * (2 * Real.cos (y * logFrequency n))) by rfl]
  rw [show deriv (fun y : ℝ => -(1 / 2 : ℝ) *
      (∑ n ∈ S,
        primeWeight n * (2 * Real.cos (y * logFrequency n)))) t =
      -(1 / 2 : ℝ) * deriv (fun y : ℝ =>
        ∑ n ∈ S,
          primeWeight n * (2 * Real.cos (y * logFrequency n))) t by
        simp only [deriv_const_mul_field]]
  rw [hderiv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Finite prime-power cosine potential on the standard interval `[2, cutoff]`.
The arbitrary-support construction is `finitePrimeWavePotentialOn`. -/
def finitePrimeWavePotential (cutoff : ℕ) (t : ℝ) : ℝ :=
  finitePrimeWavePotentialOn (Finset.Icc 2 cutoff) t

/-- The standard cutoff derivative is the arbitrary finite-support theorem
specialized to `[2, cutoff]`. This theorem remains the stable interface used by
the dynamics layer. -/
theorem deriv_finitePrimeWavePotential (cutoff : ℕ) (t : ℝ) :
    deriv (finitePrimeWavePotential cutoff) t =
      ∑ n ∈ Finset.Icc 2 cutoff,
        primeWeight n * logFrequency n * Real.sin (t * logFrequency n) := by
  have hfn : finitePrimeWavePotential cutoff = finitePrimeWavePotentialOn (Finset.Icc 2 cutoff) :=
    rfl
  rw [hfn]
  exact deriv_finitePrimeWavePotentialOn (Finset.Icc 2 cutoff) t

/-- A finite spectral notch is an explicit zero of the finite wave amplitude. -/
def absorptionNotch (S : Finset ℕ) (t : ℝ) : Prop :=
  finitePrimeWave S t = 0

/-- The complex paired-wave readout is the cast of its real cosine amplitude. -/
theorem finitePrimeWave_eq_coe_cosine (S : Finset ℕ) (t : ℝ) :
    finitePrimeWave S t = (finitePrimeWaveCosine S t : ℂ) := by
  unfold finitePrimeWave finitePrimeWaveCosine
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [phasePair_eq_two_cos]
  simp

/-- A finite notch is equivalent to vanishing of the real cosine amplitude. -/
theorem absorptionNotch_iff_cosine_zero (S : Finset ℕ) (t : ℝ) :
    absorptionNotch S t ↔ finitePrimeWaveCosine S t = 0 := by
  unfold absorptionNotch
  rw [finitePrimeWave_eq_coe_cosine]
  norm_cast

/-- The real cosine amplitude is even in spectral time. -/
theorem finitePrimeWaveCosine_neg (S : Finset ℕ) (t : ℝ) :
    finitePrimeWaveCosine S (-t) = finitePrimeWaveCosine S t := by
  unfold finitePrimeWaveCosine
  apply Finset.sum_congr rfl
  intro n hn
  rw [show (-t) * logFrequency n = -(t * logFrequency n) by ring]
  rw [Real.cos_neg]

/-- Every finite prime-log packet is even in spectral time. -/
theorem finitePrimeWave_neg (S : Finset ℕ) (t : ℝ) :
    finitePrimeWave S (-t) = finitePrimeWave S t := by
  unfold finitePrimeWave
  apply Finset.sum_congr rfl
  intro n hn
  rw [phasePair_neg_time]

/-- Finite absorption notches are even under spectral-time reflection. -/
theorem absorptionNotch_neg (S : Finset ℕ) (t : ℝ) :
    absorptionNotch S (-t) ↔ absorptionNotch S t := by
  unfold absorptionNotch
  rw [finitePrimeWave_neg]

end InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum

end noncomputable section
