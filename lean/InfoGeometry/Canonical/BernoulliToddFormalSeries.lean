/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.NumberTheory.Bernoulli
import InfoGeometry.Canonical.ModularExponentialTodd

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.BernoulliToddFormalSeries
open PowerSeries
open scoped BigOperators

/-- Entire exponential divided difference as a formal rational series. -/
def exprelSeries : PowerSeries ℚ := PowerSeries.mk (fun n => (1 : ℚ)/(n+1).factorial)

def bernoulliSeries : PowerSeries ℚ := bernoulliPowerSeries ℚ
def toddSeries : PowerSeries ℚ := bernoulli'PowerSeries ℚ

theorem exprel_series_mul_X : exprelSeries * X = exp ℚ - 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_mul_X, coeff_zero_eq_constantCoeff]
  | succ n => simp [exprelSeries, coeff_succ_mul_X, coeff_one]

theorem bernoulli_series_inverse : bernoulliSeries * exprelSeries = 1 := by
  apply PowerSeries.mul_X_cancel
  rw [mul_assoc, exprel_series_mul_X, bernoulliSeries,
    bernoulliPowerSeries_mul_exp_sub_one, one_mul]

theorem todd_series_exp : toddSeries = exp ℚ * bernoulliSeries := by
  have hh : toddSeries * (exp ℚ - 1) = (exp ℚ * bernoulliSeries) * (exp ℚ - 1) := by
    rw [toddSeries, bernoulli'PowerSeries_mul_exp_sub_one, mul_assoc, bernoulliSeries,
      bernoulliPowerSeries_mul_exp_sub_one, mul_comm X]
  exact mul_right_cancel₀ (by
    intro h
    have hc := congrArg (coeff 1) h
    norm_num [coeff_one] at hc) hh

theorem todd_series_sub : toddSeries - bernoulliSeries = X := by
  rw [todd_series_exp, ← sub_one_mul, mul_comm, bernoulliSeries,
    bernoulliPowerSeries_mul_exp_sub_one]

theorem todd_constant : constantCoeff toddSeries = 1 := by
  simp [toddSeries, bernoulli'PowerSeries]
theorem todd_first : coeff 1 toddSeries = (1/2 : ℚ) := by
  norm_num [toddSeries, bernoulli'PowerSeries]
theorem todd_second : coeff 2 toddSeries = (1/12 : ℚ) := by
  norm_num [toddSeries, bernoulli'PowerSeries, bernoulli'_two, Nat.factorial]
theorem todd_third : coeff 3 toddSeries = 0 := by
  simp [toddSeries, bernoulli'PowerSeries, bernoulli'_three]
theorem todd_fourth : coeff 4 toddSeries = (-1/720 : ℚ) := by
  norm_num [toddSeries, bernoulli'PowerSeries, bernoulli'_four, Nat.factorial]

theorem bernoulli_first : coeff 1 bernoulliSeries = (-1/2 : ℚ) := by
  norm_num [bernoulliSeries, bernoulliPowerSeries]

/-- Degree-two (first formal coefficient) local product formula. -/
theorem degree_two_index_density (ch tangentTodd : PowerSeries ℚ)
    (ht : constantCoeff tangentTodd = 1) :
    coeff 1 (ch * tangentTodd) = coeff 1 ch + constantCoeff ch * coeff 1 tangentTodd := by
  rw [coeff_one_mul, ht, mul_one, mul_comm (coeff 1 tangentTodd)]

theorem degree_two_todd_density (ch : PowerSeries ℚ) :
    coeff 1 (ch*toddSeries) = coeff 1 ch + constantCoeff ch/2 := by
  rw [degree_two_index_density ch toddSeries todd_constant, todd_first]
  ring

/-- Two formal Chern roots; coefficient 2 has cohomological degree four. -/
theorem todd_two_roots_degree_four (a b : ℚ) :
    coeff 2 (rescale a toddSeries * rescale b toddSeries) =
      ((a+b)^2+a*b)/12 := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} from rfl]
  simp [Finset.sum_insert, Finset.sum_singleton]
  norm_num [coeff_rescale, todd_first, todd_second]
  simp only [todd_constant, coeff_zero_eq_constantCoeff]
  ring

/-- Degree four of ch(E)*Td(L), needed for fibre complex dimension one
before taking the degree-two component on the base. -/
theorem degree_four_line_todd_density (ch : PowerSeries ℚ) (a : ℚ) :
    coeff 2 (ch * rescale a toddSeries) =
      coeff 2 ch + (a/2)*coeff 1 ch+(a^2/12)*coeff 0 ch := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} from rfl]
  simp [Finset.sum_insert, Finset.sum_singleton]
  norm_num [coeff_rescale, todd_first, todd_second]
  simp only [todd_constant, coeff_zero_eq_constantCoeff]
  ring

section Nilpotent
variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Actual truncated evaluation, valid into a noncommutative algebra since
the polynomial coefficient image is central. -/
def nilEval (N : A) (k : ℕ) (f : PowerSeries ℚ) : A :=
  Polynomial.aeval N (PowerSeries.trunc k f)

theorem nilEval_sum (N : A) (k : ℕ) (f : PowerSeries ℚ) :
    nilEval N k f = ∑ n ∈ Finset.range k, algebraMap ℚ A (coeff n f)*N^n := by
  rw [nilEval, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]

theorem nilEval_poly (N : A) (k : ℕ) (hN : N^k=0) (p : Polynomial ℚ) :
    nilEval N k (p : PowerSeries ℚ) = Polynomial.aeval N p := by
  rw [nilEval_sum, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (hn := show p.natDegree < k+(p.natDegree+1) by omega),
    Finset.sum_range_add]
  simp [Polynomial.coeff_coe, pow_add, hN]

theorem nilEval_mul (N : A) (k : ℕ) (hN : N^k=0) (f g : PowerSeries ℚ) :
    nilEval N k (f*g) = nilEval N k f * nilEval N k g := by
  calc
    _ = nilEval N k ((PowerSeries.trunc k f : Polynomial ℚ) *
      PowerSeries.trunc k g : Polynomial ℚ) := by
        unfold nilEval
        rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]
    _ = _ := by rw [nilEval_poly N k hN, map_mul]; rfl

theorem nilEval_sub (N : A) (k : ℕ) (f g : PowerSeries ℚ) :
    nilEval N k (f-g) = nilEval N k f - nilEval N k g := by
  simp [nilEval, PowerSeries.trunc_sub]

theorem nilEval_one (N : A) (k : ℕ) (hN : N^k=0) :
    nilEval N k 1 = 1 := by
  simpa using nilEval_poly N k hN (1 : Polynomial ℚ)

theorem nilEval_X (N : A) (k : ℕ) (hN : N^k=0) :
    nilEval N k X = N := by
  simpa using nilEval_poly N k hN (Polynomial.X : Polynomial ℚ)

/-- All orders on a genuinely nilpotent sector, rather than a semisimple
zero-mode truncation. -/
theorem nilpotent_correspondence (N : A) (k : ℕ) (hN : N^k=0) :
    nilEval N k bernoulliSeries * nilEval N k exprelSeries = 1 ∧
    nilEval N k toddSeries = nilEval N k (exp ℚ) * nilEval N k bernoulliSeries ∧
    nilEval N k toddSeries - nilEval N k bernoulliSeries = N := by
  rw [← nilEval_mul N k hN, bernoulli_series_inverse, nilEval_one N k hN,
    ← nilEval_mul N k hN, ← todd_series_exp,
    ← nilEval_sub, todd_series_sub, nilEval_X N k hN]
  simp

/-- Actual nilpotent Drazin radical has finite all-order functional calculus. -/
theorem drazin_radical_todd (G : A)
    (D : DrazinPeirceSpectralResolvent.DrazinWitness G) :
    ∃ k : ℕ, (G*D.radical)^k=0 ∧
      nilEval (G*D.radical) k bernoulliSeries * nilEval (G*D.radical) k exprelSeries = 1 ∧
      nilEval (G*D.radical) k toddSeries - nilEval (G*D.radical) k bernoulliSeries = G*D.radical := by
  obtain ⟨k,hk⟩ := D.radical_operator_nilpotent
  obtain ⟨h1,_,h2⟩ := nilpotent_correspondence (G*D.radical) k hk
  exact ⟨k,hk,h1,h2⟩

end Nilpotent
end InfoGeometry.Canonical.BernoulliToddFormalSeries
