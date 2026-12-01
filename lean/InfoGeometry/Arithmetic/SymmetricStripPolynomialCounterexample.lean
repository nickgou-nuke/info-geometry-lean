/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ConjugateReflectionLogDeriv
import InfoGeometry.Arithmetic.ZetaSymmetryHeuristicComplement
import Mathlib.Analysis.Analytic.Polynomial

/-!
# An entire polynomial with both xi-type symmetries and an off-line strip zero

The native polynomial `quartetPolynomial ρ : Polynomial ℂ` has roots
`ρ`, `1 - conj ρ`, `conj ρ`, and `1 - ρ`. Its evaluation is entire, is
invariant under `s ↦ 1 - s`, commutes with conjugation, and has real values
on `Re(s) = 1/2`. The same function is centered-even in the existing
`ZetaSymmetryHeuristicComplement` owner.

For `ρ = 1/4 + I`, the root lies strictly inside the critical strip and off
its middle line. The derivative there is nonzero. Mathlib's actual
logarithmic derivative therefore has punctured-neighborhood coefficient
`1` and admits no continuous extension at that root.

This constructs a counterexample to the proposed implication from these
symmetries and critical-line reality to localization of strip zeros.
It constructs no zero of the Riemann xi function and asserts no conclusion
about the Riemann hypothesis. In particular, growth and Euler-product data
of xi are not properties supplied by this polynomial example.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.SymmetricStripPolynomialCounterexample

open Filter
open scoped _root_.Topology
open InfoGeometry.Analysis.ConjugateReflectionLogDeriv
open InfoGeometry.Analysis.BipolarSimplePoleResidues
open InfoGeometry.Arithmetic.ZetaCoordinateSymmetry
open InfoGeometry.Arithmetic.ZetaSymmetryHeuristicComplement

/-- A native polynomial with the full functional-equation/conjugation
quartet of an arbitrary complex parameter as roots. -/
def quartetPolynomial (ρ : ℂ) : Polynomial ℂ :=
  ((Polynomial.X - Polynomial.C ρ) *
    (Polynomial.X - Polynomial.C (antiunitaryCriticalReflection ρ))) *
  ((Polynomial.X - Polynomial.C (starRingEnd ℂ ρ)) *
    (Polynomial.X - Polynomial.C (antiunitaryCriticalReflection (starRingEnd ℂ ρ))))

/-- Evaluation identifies the native polynomial with the previously
analyzed product of two reflected-root polynomials. -/
theorem eval_quartetPolynomial (ρ s : ℂ) :
    (quartetPolynomial ρ).eval s =
      pairedPolynomial ρ s * pairedPolynomial (starRingEnd ℂ ρ) s := by
  simp only [quartetPolynomial, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, pairedPolynomial]

theorem quartetPolynomial_entire (ρ : ℂ) :
    AnalyticOnNhd ℂ (fun s => (quartetPolynomial ρ).eval s) Set.univ :=
  AnalyticOnNhd.eval_polynomial (quartetPolynomial ρ)

theorem quartetPolynomial_analyticAt (ρ s : ℂ) :
    AnalyticAt ℂ (fun z => (quartetPolynomial ρ).eval z) s :=
  quartetPolynomial_entire ρ s (Set.mem_univ s)

theorem quartetPolynomial_functional_symmetry (ρ s : ℂ) :
    (quartetPolynomial ρ).eval (1 - s) = (quartetPolynomial ρ).eval s := by
  simp only [eval_quartetPolynomial, pairedPolynomial,
    antiunitaryCriticalReflection, Complex.star_def, Complex.conj_conj]
  ring

theorem quartetPolynomial_conjugation_symmetry (ρ s : ℂ) :
    (quartetPolynomial ρ).eval (starRingEnd ℂ s) =
      starRingEnd ℂ ((quartetPolynomial ρ).eval s) := by
  simp only [eval_quartetPolynomial, pairedPolynomial,
    antiunitaryCriticalReflection, Complex.star_def, map_mul, map_sub,
    map_one, Complex.conj_conj]
  ring

/-- Reality on the critical line follows from the two symmetries. -/
theorem quartetPolynomial_criticalLine_reality (ρ s : ℂ) (hs : s.re = 1 / 2) :
    ((quartetPolynomial ρ).eval s).im = 0 := by
  have hfixed : 1 - starRingEnd ℂ s = s :=
    (InfoGeometry.Analysis.SimplePoleReflection.conjugate_reflection_fixed_iff s).mpr hs
  have hval : starRingEnd ℂ ((quartetPolynomial ρ).eval s) =
      (quartetPolynomial ρ).eval s := by
    calc
      _ = (quartetPolynomial ρ).eval (starRingEnd ℂ s) :=
        (quartetPolynomial_conjugation_symmetry ρ s).symm
      _ = (quartetPolynomial ρ).eval (1 - starRingEnd ℂ s) :=
        (quartetPolynomial_functional_symmetry ρ (starRingEnd ℂ s)).symm
      _ = (quartetPolynomial ρ).eval s := by rw [hfixed]
  have him := congrArg Complex.im hval
  simp only [Complex.conj_im] at him
  linarith

/-- The same example inhabits the repository's existing centered-even
function interface; there is no new localization assumption. -/
theorem quartetPolynomial_centered_even (ρ : ℂ) :
    EvenCentered (fun z => (quartetPolynomial ρ).eval (criticalCentered z)) := by
  intro z
  change (quartetPolynomial ρ).eval (criticalCentered (-z)) =
    (quartetPolynomial ρ).eval (criticalCentered z)
  rw [← one_sub_criticalCentered z]
  exact quartetPolynomial_functional_symmetry ρ (criticalCentered z)

@[simp] theorem eval_quartetPolynomial_at_root (ρ : ℂ) :
    (quartetPolynomial ρ).eval ρ = 0 := by
  simp [eval_quartetPolynomial, pairedPolynomial]

theorem quartetPolynomial_hasDerivAt (ρ s : ℂ) :
    HasDerivAt (fun z => (quartetPolynomial ρ).eval z)
      (((s - antiunitaryCriticalReflection ρ) + (s - ρ)) *
          pairedPolynomial (starRingEnd ℂ ρ) s +
        pairedPolynomial ρ s *
          ((s - antiunitaryCriticalReflection (starRingEnd ℂ ρ)) +
            (s - starRingEnd ℂ ρ))) s := by
  have heq : (fun z => (quartetPolynomial ρ).eval z) =
      pairedPolynomial ρ * pairedPolynomial (starRingEnd ℂ ρ) :=
    funext (eval_quartetPolynomial ρ)
  rw [heq]
  exact (pairedPolynomial_hasDerivAt ρ s).mul
    (pairedPolynomial_hasDerivAt (starRingEnd ℂ ρ) s)

/-- The derivative at the designated root is the product of its three
separations from the other members of the quartet. -/
theorem quartetPolynomial_deriv_at_root (ρ : ℂ) :
    deriv (fun z => (quartetPolynomial ρ).eval z) ρ =
      (ρ - antiunitaryCriticalReflection ρ) *
        (ρ - starRingEnd ℂ ρ) * (ρ - (1 - ρ)) := by
  rw [(quartetPolynomial_hasDerivAt ρ ρ).deriv]
  simp only [pairedPolynomial, sub_self, zero_mul, add_zero,
    antiunitaryCriticalReflection, Complex.star_def, Complex.conj_conj]
  ring

/-- Away from all four specified roots, the actual logarithmic derivative
is the sum of the two reflected-pair rational coefficients. -/
theorem logDeriv_quartetPolynomial {ρ s : ℂ}
    (h₁ : s ≠ ρ) (h₂ : s ≠ antiunitaryCriticalReflection ρ)
    (h₃ : s ≠ starRingEnd ℂ ρ)
    (h₄ : s ≠ antiunitaryCriticalReflection (starRingEnd ℂ ρ)) :
    logDeriv (fun z => (quartetPolynomial ρ).eval z) s =
      pairedZeroLogDeriv ρ s + pairedZeroLogDeriv (starRingEnd ℂ ρ) s := by
  have heq : (fun z => (quartetPolynomial ρ).eval z) =
      pairedPolynomial ρ * pairedPolynomial (starRingEnd ℂ ρ) :=
    funext (eval_quartetPolynomial ρ)
  have hp : pairedPolynomial ρ s ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  have hq : pairedPolynomial (starRingEnd ℂ ρ) s ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₄)
  rw [heq, logDeriv_mul s hp hq
    (pairedPolynomial_analyticAt ρ s).differentiableAt
    (pairedPolynomial_analyticAt (starRingEnd ℂ ρ) s).differentiableAt,
    logDeriv_pairedPolynomial h₁ h₂, logDeriv_pairedPolynomial h₃ h₄]

/-- The entire quartet's actual logarithmic derivative has reflection
antisymmetry on the complement of its four specified roots. -/
theorem logDeriv_quartetPolynomial_reflection_antisymmetry {ρ s : ℂ}
    (h₁ : s ≠ ρ) (h₂ : s ≠ antiunitaryCriticalReflection ρ)
    (h₃ : s ≠ starRingEnd ℂ ρ)
    (h₄ : s ≠ antiunitaryCriticalReflection (starRingEnd ℂ ρ)) :
    logDeriv (fun z => (quartetPolynomial ρ).eval z) s +
      starRingEnd ℂ (logDeriv (fun z => (quartetPolynomial ρ).eval z)
        (antiunitaryCriticalReflection s)) = 0 := by
  have ht₁ : antiunitaryCriticalReflection s ≠ ρ := by
    intro h
    exact h₂ (by simpa using congrArg antiunitaryCriticalReflection h)
  have ht₂ : antiunitaryCriticalReflection s ≠ antiunitaryCriticalReflection ρ := by
    intro h
    exact h₁ (by simpa using congrArg antiunitaryCriticalReflection h)
  have ht₃ : antiunitaryCriticalReflection s ≠ starRingEnd ℂ ρ := by
    intro h
    exact h₄ (by simpa using congrArg antiunitaryCriticalReflection h)
  have ht₄ : antiunitaryCriticalReflection s ≠
      antiunitaryCriticalReflection (starRingEnd ℂ ρ) := by
    intro h
    exact h₃ (by simpa using congrArg antiunitaryCriticalReflection h)
  rw [logDeriv_quartetPolynomial h₁ h₂ h₃ h₄,
    logDeriv_quartetPolynomial ht₁ ht₂ ht₃ ht₄, map_add]
  linear_combination pairedZeroLogDeriv_reflection_antisymmetry ρ s +
    pairedZeroLogDeriv_reflection_antisymmetry (starRingEnd ℂ ρ) s

/-- A concrete point strictly inside the strip and off its middle line. -/
def offLineRoot : ℂ := ((1 / 4 : ℝ) : ℂ) + Complex.I

/-- The exact native polynomial is the explicit real-coefficient quartic
`((s - 1/4)^2 + 1) * ((s - 3/4)^2 + 1)`. -/
theorem eval_quartetPolynomial_offLineRoot (s : ℂ) :
    (quartetPolynomial offLineRoot).eval s =
      ((s - (1 / 4 : ℂ)) ^ 2 + 1) * ((s - (3 / 4 : ℂ)) ^ 2 + 1) := by
  calc
    _ = ((s - (1 / 4 : ℂ)) ^ 2 - Complex.I ^ 2) *
        ((s - (3 / 4 : ℂ)) ^ 2 - Complex.I ^ 2) := by
      simp only [eval_quartetPolynomial, pairedPolynomial, offLineRoot,
        antiunitaryCriticalReflection, Complex.star_def, map_add,
        map_neg, neg_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem eval_quartetPolynomial_offLineRoot_zero :
    (quartetPolynomial offLineRoot).eval 0 = (425 / 256 : ℂ) := by
  rw [eval_quartetPolynomial_offLineRoot]
  norm_num

theorem offLineRoot_in_open_strip : 0 < offLineRoot.re ∧ offLineRoot.re < 1 := by
  norm_num [offLineRoot]

theorem offLineRoot_not_on_criticalLine : offLineRoot.re ≠ 1 / 2 := by
  norm_num [offLineRoot]

/-- The explicit quartet root is simple, not merely a zero of a degenerate
or identically vanishing function. -/
theorem quartetPolynomial_offLineRoot_deriv_ne_zero :
    deriv (fun z => (quartetPolynomial offLineRoot).eval z) offLineRoot ≠ 0 := by
  have ht : offLineRoot ≠ antiunitaryCriticalReflection offLineRoot :=
    ne_antiunitaryCriticalReflection_of_re_ne offLineRoot_not_on_criticalLine
  have hc : offLineRoot ≠ starRingEnd ℂ offLineRoot := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [offLineRoot] at hi
  have hf : offLineRoot ≠ 1 - offLineRoot := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [offLineRoot] at hr
  rw [quartetPolynomial_deriv_at_root]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hc))
    (sub_ne_zero.mpr hf)

/-- An actual punctured-neighborhood limit for the native logarithmic
derivative of the explicit entire polynomial. -/
theorem quartetPolynomial_logDeriv_offLine_coefficient :
    HasSimplePoleCoefficientAt
      (logDeriv (fun z => (quartetPolynomial offLineRoot).eval z)) offLineRoot 1 :=
  (quartetPolynomial_analyticAt offLineRoot offLineRoot).tendsto_mul_logDeriv_simple_zero
    (eval_quartetPolynomial_at_root offLineRoot) quartetPolynomial_offLineRoot_deriv_ne_zero

theorem quartetPolynomial_logDeriv_offLine_no_continuous_extension :
    ¬ ∃ g : ℂ → ℂ, ContinuousAt g offLineRoot ∧
      logDeriv (fun z => (quartetPolynomial offLineRoot).eval z) =ᶠ[𝓝[≠] offLineRoot] g :=
  InfoGeometry.Analysis.SimplePoleReflection.nonzero_coefficient_no_continuous_extension
    quartetPolynomial_logDeriv_offLine_coefficient one_ne_zero

/-- Even for a nonzero entire function, both symmetries and critical-line
reality do not suffice to localize zeros in the open strip. This is a
countermodel to that specific implication, not a statement about zeros of xi. -/
theorem symmetries_do_not_force_strip_zeros_on_criticalLine :
    ¬ (∀ F : ℂ → ℂ,
      (∃ s, F s ≠ 0) →
      (∀ s, AnalyticAt ℂ F s) →
      (∀ s, F (1 - s) = F s) →
      (∀ s, F (starRingEnd ℂ s) = starRingEnd ℂ (F s)) →
      (∀ s, s.re = 1 / 2 → (F s).im = 0) →
      ∀ ρ, 0 < ρ.re → ρ.re < 1 → F ρ = 0 → ρ.re = 1 / 2) := by
  intro h
  apply offLineRoot_not_on_criticalLine
  exact h (fun z => (quartetPolynomial offLineRoot).eval z)
    (by
      refine ⟨0, ?_⟩
      rw [eval_quartetPolynomial_offLineRoot_zero]
      norm_num)
    (quartetPolynomial_analyticAt offLineRoot)
    (quartetPolynomial_functional_symmetry offLineRoot)
    (quartetPolynomial_conjugation_symmetry offLineRoot)
    (quartetPolynomial_criticalLine_reality offLineRoot)
    offLineRoot offLineRoot_in_open_strip.1 offLineRoot_in_open_strip.2
    (eval_quartetPolynomial_at_root offLineRoot)

end InfoGeometry.Arithmetic.SymmetricStripPolynomialCounterexample
