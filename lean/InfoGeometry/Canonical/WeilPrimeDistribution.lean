/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeDiracMeasure

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.WeilPrimeDistribution
open MeasureTheory ArithmeticFunction PrimeDiracMeasure
open scoped ArithmeticFunction

/-- Symmetric prime contribution to the explicit formula, with the
critical-line half-density and the conventional minus sign below. -/
def primeKernel (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x/2) * (f x + f (-x))

def primeTerm (f : ℝ → ℝ) : ℝ :=
  -(∫ x, primeKernel f x ∂primeComb)

theorem kernel_reflection (f : ℝ → ℝ) (x : ℝ) :
    primeKernel (fun y => f (-y)) x = primeKernel f x := by
  simp [primeKernel, add_comm]

theorem prime_reflection (f : ℝ → ℝ) :
    primeTerm (fun y => f (-y)) = primeTerm f := by
  simp [primeTerm, kernel_reflection]

theorem kernel_vanishes (f : ℝ → ℝ) (R : ℝ)
    (hf : ∀ x, R < |x| → f x = 0)
    (N : ℕ) (hN : Real.exp R < (N : ℝ)) (n : ℕ) (hn : N ≤ n) :
    primeKernel f (logLength n) = 0 := by
  have hn' : 0 < (n : ℝ) := lt_trans (Real.exp_pos R) (lt_of_lt_of_le hN (by exact_mod_cast hn))
  have hl : R < logLength n := by
    unfold logLength
    rw [← Real.exp_lt_exp, Real.exp_log hn']
    exact lt_of_lt_of_le hN (by exact_mod_cast hn)
  have h : R < |logLength n| := lt_of_lt_of_le hl (le_abs_self _)
  have hneg : R < |-logLength n| := by simpa only [abs_neg] using h
  rw [primeKernel, hf (logLength n) h, hf (-logLength n) hneg, add_zero, mul_zero]

theorem prime_kernel_integrable (f : ℝ → ℝ) (R : ℝ)
    (hf : ∀ x, R < |x| → f x = 0) : Integrable (primeKernel f) primeComb := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp R)
  rw [comb_integrable_iff]
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  rw [kernel_vanishes f R hf N hN n (Nat.not_lt.mp (fun h => hn (Finset.mem_range.mpr h))),
    norm_zero, mul_zero]

/-- The actual prime part of the Weil test is a finite sum for a compactly
supported additive test. No assertion about the zero or gamma terms. -/
theorem prime_term_cutoff (f : ℝ → ℝ) (R : ℝ)
    (hf : ∀ x, R < |x| → f x = 0)
    (N : ℕ) (hN : Real.exp R < (N : ℝ)) :
    primeTerm f = -(∑ n ∈ Finset.range N, Λ n *
      (Real.exp (-logLength n/2) * (f (logLength n) + f (-logLength n)))) := by
  rw [primeTerm, comb_integral, tsum_eq_sum (s := Finset.range N)]
  · rfl
  · intro n hn
    rw [kernel_vanishes f R hf N hN n (Nat.not_lt.mp (fun h => hn (Finset.mem_range.mpr h))),
      mul_zero]

theorem prime_power_half_density (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (f : ℝ → ℝ) :
    Λ (p^m) * primeKernel f (logLength (p^m)) =
    Real.log (p : ℝ) * (Real.exp (-(m : ℝ)*Real.log (p : ℝ)/2) *
      (f ((m : ℝ)*Real.log (p : ℝ)) + f (-((m : ℝ)*Real.log (p : ℝ))))) := by
  obtain ⟨hl,hw⟩ := prime_power_length_atom p m hp hm
  rw [hl, hw, primeKernel, neg_mul]

end InfoGeometry.Canonical.WeilPrimeDistribution
