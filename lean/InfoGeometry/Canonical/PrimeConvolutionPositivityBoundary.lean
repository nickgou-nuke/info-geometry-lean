/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeDiracMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeConvolutionPositivityBoundary
open MeasureTheory
open scoped ENNReal

/-- Finite real positive-definiteness of a translation-invariant test. -/
def PositiveDefiniteTest (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * f (x i - x j)

/-- A positive-definite test need not be pointwise nonnegative. -/
theorem cosine_positive_definite (ω : ℝ) :
    PositiveDefiniteTest (fun x => Real.cos (ω*x)) := by
  intro n x c
  have he : (∑ i, ∑ j, c i * c j * Real.cos (ω*(x i-x j))) =
      (∑ i, c i * Real.cos (ω*x i))^2 + (∑ i, c i * Real.sin (ω*x i))^2 := by
    simp_rw [mul_sub, Real.cos_sub, mul_add, Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  positivity

theorem positive_dirac_not_convolution_positive (a : ℝ) (ha : a ≠ 0) :
    ∃ f : ℝ → ℝ, PositiveDefiniteTest f ∧ (∫ x, f x ∂Measure.dirac a) < 0 := by
  refine ⟨fun x => Real.cos (Real.pi/a*x), cosine_positive_definite _, ?_⟩
  rw [integral_dirac]
  rw [div_mul_cancel₀ _ ha, Real.cos_pi]
  norm_num

/-- Even a single genuine prime atom can pair negatively with a
positive-definite convolution test. This is not a counterexample to RH. -/
theorem prime_atom_not_convolution_positive (p : ℕ) (hp : p.Prime) :
    ∃ f : ℝ → ℝ, PositiveDefiniteTest f ∧
      (∫ x, f x ∂(ENNReal.ofReal (Real.log (p : ℝ)) • Measure.dirac (Real.log (p : ℝ)))) < 0 := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨f,hf,hn⟩ := positive_dirac_not_convolution_positive _ hlog.ne'
  refine ⟨f,hf,?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hlog.le]
  exact mul_neg_of_pos_of_neg hlog hn

end InfoGeometry.Canonical.PrimeConvolutionPositivityBoundary
