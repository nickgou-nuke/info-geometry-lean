/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeKleinCurvatureForms

noncomputable section
namespace InfoGeometry.Canonical.PrimePairCurvatureExamples

open InfoGeometry.Canonical.PrimeExponentialHessian

def pair (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    PrimeFamily where
  primes := {p,q}
  prime_mem n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact hp
    · exact hq
  distinct := ⟨p, by simp, q, by simp, hne⟩

variable (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)

local notation "P" => pair p q hp hq hne
local notation "a" => PrimeFamily.statistic p
local notation "b" => PrimeFamily.statistic q

theorem raw_pair (n : ℕ) (t : ℝ) :
    (P).raw n t = a^n * Real.exp (t*a) + b^n * Real.exp (t*b) := by
  simp [PrimeFamily.raw, pair, hne]

theorem pair_hessian (t : ℝ) :
    (P).hessian t = (a-b)^2 * Real.exp (t*a) * Real.exp (t*b) /
      (Real.exp (t*a) + Real.exp (t*b))^2 := by
  simp only [PrimeFamily.hessian, PrimeFamily.mean, PrimeFamily.moment, PrimeFamily.partition,
    raw_pair, pow_zero, pow_one, one_mul]
  have hz : Real.exp (t*a) + Real.exp (t*b) ≠ 0 := by positivity
  field_simp
  ring

theorem pair_hessian_even (t : ℝ) : (P).hessian (-t) = (P).hessian t := by
  rw [pair_hessian, pair_hessian]
  simp only [neg_mul, Real.exp_neg]
  have h1 : Real.exp (t*a) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp (t*b) ≠ 0 := Real.exp_ne_zero _
  have h3 : Real.exp (t*a) + Real.exp (t*b) ≠ 0 := by positivity
  have h4 : (Real.exp (t*a))⁻¹ + (Real.exp (t*b))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

theorem pair_logHessian (t : ℝ) :
    (P).logHessian t = Real.log ((a-b)^2) + t*(a+b) - 2*(P).potential t := by
  have hd : a ≠ b := (P).statistic_distinct (by simp [pair]) (by simp [pair]) hne
  have hn : (a-b)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hd)
  have hz : Real.exp (t*a) + Real.exp (t*b) ≠ 0 := by positivity
  rw [PrimeFamily.logHessian, pair_hessian, Real.log_div (by positivity) (pow_ne_zero _ hz),
    Real.log_mul (mul_ne_zero hn (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
    Real.log_mul hn (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  simp only [Real.log_pow]
  simp only [PrimeFamily.potential, PrimeFamily.partition, raw_pair, pow_zero, one_mul,
    Nat.cast_ofNat]
  ring

theorem pair_connection (t : ℝ) : (P).connection t = a+b-2*(P).mean t := by
  have hh := ((hasDerivAt_const t (Real.log ((a-b)^2))).add
      ((hasDerivAt_id t).mul_const (a+b))).sub
        (((P).potential_derivative t).const_mul 2)
  have h : HasDerivAt (P).logHessian (a+b-2*(P).mean t) t := by
    simpa using hh.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (pair_logHessian p q hp hq hne))
  exact ((P).log_hessian_derivative t).unique h

theorem pair_curvature (t : ℝ) : (P).curvature t = -2 * (P).hessian t := by
  have hh := ((hasDerivAt_const t (a+b)).sub (((P).mean_derivative t).const_mul 2))
  have h : HasDerivAt (P).connection (-2*(P).hessian t) t := by
    convert hh.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (pair_connection p q hp hq hne)) using 1
    ring
  exact ((P).connection_derivative t).unique h

theorem pair_curvature_even (t : ℝ) : (P).curvature (-t) = (P).curvature t := by
  rw [pair_curvature, pair_curvature, pair_hessian_even]

/-- At the reflection center the curvature is minus half the squared
log-prime gap. This is an exact arithmetic readout, not a numerical fit. -/
theorem pair_curvature_zero :
    (P).curvature 0 = -(a-b)^2/2 := by
  rw [pair_curvature, pair_hessian]
  simp
  ring

/-- Finite prime curvature is not automatically translation-periodic:
the two-prime Hessian strictly drops away from the reflection center. -/
theorem pair_hessian_lt_center (t : ℝ) (ht : t ≠ 0) :
    (P).hessian t < (P).hessian 0 := by
  rw [pair_hessian, pair_hessian]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hd : a ≠ b := (P).statistic_distinct (by simp [pair]) (by simp [pair]) hne
  have hgap : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd)
  have he : Real.exp (t*a) ≠ Real.exp (t*b) := by
    intro he
    exact hd (mul_left_cancel₀ ht (Real.exp_injective he))
  have hs : 0 < (Real.exp (t*a) - Real.exp (t*b))^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have hd' : 0 < (Real.exp (t*a) + Real.exp (t*b))^2 := by positivity
  apply (div_lt_div_iff₀ hd' (by norm_num : (0:ℝ) < (1+1)^2)).2
  have hineq : 4 * (Real.exp (t*a) * Real.exp (t*b)) <
      (Real.exp (t*a) + Real.exp (t*b))^2 := by nlinarith
  have hh := mul_lt_mul_of_pos_left hineq hgap
  nlinarith only [hh]

theorem pair_curvature_not_periodic (d : ℝ) (hd : d ≠ 0) :
    ¬ ∀ t, (P).curvature (t+d) = (P).curvature t := by
  intro h
  have hh := h 0
  rw [zero_add, pair_curvature, pair_curvature] at hh
  have hlt := pair_hessian_lt_center p q hp hq hne d hd
  linarith

end InfoGeometry.Canonical.PrimePairCurvatureExamples
