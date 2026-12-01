/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.SimplePoleReflection
import InfoGeometry.Arithmetic.ZetaCoordinateSymmetryBase
import InfoGeometry.Arithmetic.SarnakLocalCertification
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Reflected root pairs and their actual logarithmic derivatives

For an arbitrary complex parameter `ρ`, let `τ(s) = 1 - conj(s)` and
`Pρ(s) = (s - ρ) * (s - τ(ρ))`. The explicit rational coefficient

`(s - ρ)⁻¹ + (s - τ(ρ))⁻¹`

is reflection-antisymmetric for every `s`. This all-points identity uses the
native total inverse, including `0⁻¹ = 0`; it alone makes no assertion about
analytic behavior at a root. Away from the two roots the coefficient equals
Mathlib's actual `logDeriv Pρ = deriv Pρ / Pρ`.

When the roots are distinct, native analyticity and the computed derivative
give punctured-neighborhood coefficient `1` for `logDeriv Pρ` at each root.
The existing simple-pole owners then exclude continuous extensions. These
limits are also transported to the explicit rational coefficient. Thus
reflection antisymmetry is compatible with two nonremovable poles.

The parameter `ρ` is not assumed to be a zero of the Riemann xi function.
This owner proves no statement about xi zeros, contour integrals, surface
cohomology, or Euler characteristic.
-/

noncomputable section

namespace InfoGeometry.Analysis.ConjugateReflectionLogDeriv

open Filter
open scoped _root_.Topology
open InfoGeometry.Analysis.BipolarSimplePoleResidues
open InfoGeometry.Arithmetic.ZetaCoordinateSymmetry

/-- Pointwise form of the existing owner
`SarnakLocalCertification.critical_reflection_involutive`. -/
@[simp] theorem antiunitaryCriticalReflection_involutive (s : ℂ) :
    antiunitaryCriticalReflection (antiunitaryCriticalReflection s) = s :=
  InfoGeometry.Arithmetic.SarnakLocalCertification.critical_reflection_involutive s

/-- A point off the critical line is distinct from its reflected partner. -/
theorem ne_antiunitaryCriticalReflection_of_re_ne {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) :
    ρ ≠ antiunitaryCriticalReflection ρ := by
  intro h
  exact hρ ((SimplePoleReflection.conjugate_reflection_fixed_iff ρ).mp h.symm)

/-- A polynomial function with the two specified reflected roots. -/
def pairedPolynomial (ρ s : ℂ) : ℂ :=
  (s - ρ) * (s - antiunitaryCriticalReflection ρ)

/-- The rational logarithmic coefficient associated with the two roots. -/
def pairedZeroLogDeriv (ρ s : ℂ) : ℂ :=
  (s - ρ)⁻¹ + (s - antiunitaryCriticalReflection ρ)⁻¹

theorem pairedPolynomial_reflected_parameter (ρ s : ℂ) :
    pairedPolynomial (antiunitaryCriticalReflection ρ) s = pairedPolynomial ρ s := by
  simp [pairedPolynomial, mul_comm]

theorem pairedZeroLogDeriv_reflected_parameter (ρ s : ℂ) :
    pairedZeroLogDeriv (antiunitaryCriticalReflection ρ) s = pairedZeroLogDeriv ρ s := by
  simp [pairedZeroLogDeriv, add_comm]

/-- Reflection of the variable conjugates the paired polynomial's value. -/
theorem pairedPolynomial_reflection (ρ s : ℂ) :
    pairedPolynomial ρ (antiunitaryCriticalReflection s) =
      starRingEnd ℂ (pairedPolynomial ρ s) := by
  simp only [pairedPolynomial, antiunitaryCriticalReflection, Complex.star_def,
    map_mul, map_sub, map_one, Complex.conj_conj]
  ring

/-- An algebraic identity, including the totalized values at the roots.
Nonzero-denominator assumptions are needed for the analytic identification
below, but they are not needed for this identity. -/
theorem pairedZeroLogDeriv_reflection_antisymmetry (ρ s : ℂ) :
    pairedZeroLogDeriv ρ s +
      starRingEnd ℂ (pairedZeroLogDeriv ρ (antiunitaryCriticalReflection s)) = 0 := by
  simp only [pairedZeroLogDeriv, antiunitaryCriticalReflection, Complex.star_def,
    map_add, map_inv₀, map_sub, map_one, Complex.conj_conj]
  have hA : 1 - s - starRingEnd ℂ ρ =
      -(s - (1 - starRingEnd ℂ ρ)) := by ring
  have hB : 1 - s - (1 - ρ) = -(s - ρ) := by ring
  rw [hA, hB, inv_neg, inv_neg]
  ring

theorem pairedPolynomial_analyticAt (ρ s : ℂ) :
    AnalyticAt ℂ (pairedPolynomial ρ) s :=
  (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)

theorem pairedPolynomial_hasDerivAt (ρ s : ℂ) :
    HasDerivAt (pairedPolynomial ρ)
      ((s - antiunitaryCriticalReflection ρ) + (s - ρ)) s := by
  simpa [pairedPolynomial] using!
    ((hasDerivAt_id s).sub_const ρ).mul
      ((hasDerivAt_id s).sub_const (antiunitaryCriticalReflection ρ))

theorem pairedPolynomial_deriv (ρ s : ℂ) :
    deriv (pairedPolynomial ρ) s =
      (s - antiunitaryCriticalReflection ρ) + (s - ρ) :=
  (pairedPolynomial_hasDerivAt ρ s).deriv

/-- The actual native logarithmic derivative obeys the same scalar
reflection identity, including its totalized values at the roots. -/
theorem logDeriv_pairedPolynomial_reflection_antisymmetry (ρ s : ℂ) :
    logDeriv (pairedPolynomial ρ) s +
      starRingEnd ℂ (logDeriv (pairedPolynomial ρ) (antiunitaryCriticalReflection s)) = 0 := by
  simp only [logDeriv_apply, pairedPolynomial_deriv]
  simp only [pairedPolynomial, antiunitaryCriticalReflection, Complex.star_def, map_div₀, map_add,
    map_sub, map_mul, map_one, Complex.conj_conj]
  have hn : (1 - s - (1 - ρ)) + (1 - s - starRingEnd ℂ ρ) =
      -((s - (1 - starRingEnd ℂ ρ)) + (s - ρ)) := by ring
  have hd : (1 - s - starRingEnd ℂ ρ) * (1 - s - (1 - ρ)) =
      (s - ρ) * (s - (1 - starRingEnd ℂ ρ)) := by ring
  rw [hn, hd, neg_div]
  ring

/-- The explicit rational function is the native logarithmic derivative
where both linear factors are nonzero. This equality is not asserted at
the roots, where `logDeriv` also uses total division. -/
theorem logDeriv_pairedPolynomial {ρ s : ℂ}
    (h₁ : s ≠ ρ) (h₂ : s ≠ antiunitaryCriticalReflection ρ) :
    logDeriv (pairedPolynomial ρ) s = pairedZeroLogDeriv ρ s := by
  rw [logDeriv_apply, pairedPolynomial_deriv]
  unfold pairedPolynomial pairedZeroLogDeriv
  field_simp [sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂]

theorem pairedZeroLogDeriv_meromorphicAt (ρ s : ℂ) :
    MeromorphicAt (pairedZeroLogDeriv ρ) s := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => z - ρ) s :=
    analyticAt_id.sub analyticAt_const
  have h₂ : AnalyticAt ℂ (fun z : ℂ => z - antiunitaryCriticalReflection ρ) s :=
    analyticAt_id.sub analyticAt_const
  exact h₁.meromorphicAt.inv.add h₂.meromorphicAt.inv

theorem logDeriv_pairedPolynomial_meromorphicAt (ρ s : ℂ) :
    MeromorphicAt (logDeriv (pairedPolynomial ρ)) s :=
  (pairedPolynomial_analyticAt ρ s).meromorphicAt.logDeriv

/-- Removing the principal part at `ρ` leaves the analytic contribution
from the other, distinct root. -/
theorem pairedZeroLogDeriv_analytic_regularPart {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    AnalyticAt ℂ
      (fun s => pairedZeroLogDeriv ρ s - (s - ρ)⁻¹) ρ := by
  have h : AnalyticAt ℂ (fun s : ℂ => (s - antiunitaryCriticalReflection ρ)⁻¹) ρ :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ)
  convert h using 1
  funext s
  unfold pairedZeroLogDeriv
  ring

/-- This coefficient is computed by Mathlib from the polynomial's actual
simple zero and actual derivative. No residue is supplied as an assumption. -/
theorem logDeriv_pairedPolynomial_coefficient {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    HasSimplePoleCoefficientAt (logDeriv (pairedPolynomial ρ)) ρ 1 := by
  exact (pairedPolynomial_analyticAt ρ ρ).tendsto_mul_logDeriv_simple_zero
    (by simp [pairedPolynomial])
    (by simpa only [pairedPolynomial_deriv, sub_self, add_zero] using
      sub_ne_zero.mpr hρ)

/-- The reflected simple zero also has coefficient `+1`. -/
theorem logDeriv_pairedPolynomial_reflected_coefficient {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    HasSimplePoleCoefficientAt (logDeriv (pairedPolynomial ρ))
      (antiunitaryCriticalReflection ρ) 1 := by
  exact (pairedPolynomial_analyticAt ρ (antiunitaryCriticalReflection ρ)).tendsto_mul_logDeriv_simple_zero
    (by simp [pairedPolynomial])
    (by simpa only [pairedPolynomial_deriv, sub_self, zero_add] using
      sub_ne_zero.mpr hρ.symm)

/-- The analytic identification is valid on a punctured neighborhood of
the designated root once its reflected partner is distinct. -/
theorem logDeriv_pairedPolynomial_eventuallyEq {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    logDeriv (pairedPolynomial ρ) =ᶠ[𝓝[≠] ρ] pairedZeroLogDeriv ρ := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_ne_nhds hρ).filter_mono nhdsWithin_le_nhds] with s hs hst
  exact logDeriv_pairedPolynomial (by simpa using hs) hst

theorem pairedZeroLogDeriv_coefficient {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    HasSimplePoleCoefficientAt (pairedZeroLogDeriv ρ) ρ 1 := by
  apply (logDeriv_pairedPolynomial_coefficient hρ).congr'
  filter_upwards [logDeriv_pairedPolynomial_eventuallyEq hρ] with s hs
  exact congrArg (fun v : ℂ => (s - ρ) * v) hs

theorem pairedZeroLogDeriv_reflected_coefficient {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    HasSimplePoleCoefficientAt (pairedZeroLogDeriv ρ) (antiunitaryCriticalReflection ρ) 1 := by
  have hρ' : antiunitaryCriticalReflection ρ ≠
      antiunitaryCriticalReflection (antiunitaryCriticalReflection ρ) := by
    simpa only [antiunitaryCriticalReflection_involutive] using hρ.symm
  have heq : pairedZeroLogDeriv (antiunitaryCriticalReflection ρ) = pairedZeroLogDeriv ρ :=
    funext (pairedZeroLogDeriv_reflected_parameter ρ)
  simpa only [heq] using pairedZeroLogDeriv_coefficient hρ'

/-- Even changing the value assigned at the root cannot make the native
logarithmic derivative continuous there. -/
theorem logDeriv_pairedPolynomial_no_continuous_extension {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    ¬ ∃ g : ℂ → ℂ, ContinuousAt g ρ ∧
      logDeriv (pairedPolynomial ρ) =ᶠ[𝓝[≠] ρ] g :=
  SimplePoleReflection.nonzero_coefficient_no_continuous_extension
    (logDeriv_pairedPolynomial_coefficient hρ) one_ne_zero

theorem logDeriv_pairedPolynomial_reflected_no_continuous_extension {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    ¬ ∃ g : ℂ → ℂ, ContinuousAt g (antiunitaryCriticalReflection ρ) ∧
      logDeriv (pairedPolynomial ρ) =ᶠ[𝓝[≠] (antiunitaryCriticalReflection ρ)] g :=
  SimplePoleReflection.nonzero_coefficient_no_continuous_extension
    (logDeriv_pairedPolynomial_reflected_coefficient hρ) one_ne_zero

theorem pairedZeroLogDeriv_no_continuous_extension {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    ¬ ∃ g : ℂ → ℂ, ContinuousAt g ρ ∧
      pairedZeroLogDeriv ρ =ᶠ[𝓝[≠] ρ] g :=
  SimplePoleReflection.nonzero_coefficient_no_continuous_extension
    (pairedZeroLogDeriv_coefficient hρ) one_ne_zero

theorem pairedZeroLogDeriv_reflected_no_continuous_extension {ρ : ℂ}
    (hρ : ρ ≠ antiunitaryCriticalReflection ρ) :
    ¬ ∃ g : ℂ → ℂ, ContinuousAt g (antiunitaryCriticalReflection ρ) ∧
      pairedZeroLogDeriv ρ =ᶠ[𝓝[≠] (antiunitaryCriticalReflection ρ)] g :=
  SimplePoleReflection.nonzero_coefficient_no_continuous_extension
    (pairedZeroLogDeriv_reflected_coefficient hρ) one_ne_zero

end InfoGeometry.Analysis.ConjugateReflectionLogDeriv
