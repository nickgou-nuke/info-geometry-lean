/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

noncomputable section
namespace InfoGeometry.Canonical.PrimeExponentialHessian

open scoped BigOperators
open Set

/-- Finite cutoff of the prime exponential family, with a nondegeneracy witness. -/
structure PrimeFamily where
  primes : Finset ℕ
  prime_mem : ∀ p ∈ primes, Nat.Prime p
  distinct : ∃ p ∈ primes, ∃ q ∈ primes, p ≠ q

namespace PrimeFamily
variable (P : PrimeFamily)

def statistic (p : ℕ) : ℝ := Real.log p

def raw (n : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ P.primes, statistic p ^ n * Real.exp (t * statistic p)

def partition (t : ℝ) := P.raw 0 t

def potential (t : ℝ) := Real.log (P.partition t)

def moment (n : ℕ) (t : ℝ) := P.raw n t / P.partition t

def mean (t : ℝ) := P.moment 1 t

def hessian (t : ℝ) := P.moment 2 t - P.mean t ^ 2

def cumulant3 (t : ℝ) :=
  P.moment 3 t - 3 * P.mean t * P.moment 2 t + 2 * P.mean t ^ 3

def cumulant4 (t : ℝ) :=
  P.moment 4 t - 4 * P.mean t * P.moment 3 t - 3 * P.moment 2 t ^ 2 +
    12 * P.mean t ^ 2 * P.moment 2 t - 6 * P.mean t ^ 4

theorem nonempty : P.primes.Nonempty := by
  obtain ⟨p,hp,_,_,_⟩ := P.distinct
  exact ⟨p,hp⟩

theorem partition_pos (t : ℝ) : 0 < P.partition t := by
  simp only [partition, raw, pow_zero, one_mul]
  exact Finset.sum_pos (fun p _ => Real.exp_pos _) P.nonempty

theorem raw_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (P.raw n) (P.raw (n+1) t) t := by
  unfold raw
  apply HasDerivAt.fun_sum
  intro p hp
  have hh := (((hasDerivAt_id t).mul_const (statistic p)).exp).const_mul (statistic p ^ n)
  convert hh using 1
  · rfl
  change statistic p ^ (n + 1) * Real.exp (t * statistic p) =
    statistic p ^ n * (Real.exp (t * statistic p) * (1 * statistic p))
  rw [pow_succ]
  ring

theorem potential_derivative (t : ℝ) : HasDerivAt P.potential (P.mean t) t := by
  exact (P.raw_derivative 0 t).log (ne_of_gt (P.partition_pos t))

theorem moment_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (P.moment n) (P.moment (n+1) t - P.moment n t * P.mean t) t := by
  have h := (P.raw_derivative n t).div (P.raw_derivative 0 t) (ne_of_gt (P.partition_pos t))
  convert h using 1
  · rfl
  simp only [mean, moment, partition, Nat.zero_add]
  have hz : P.raw 0 t ≠ 0 := ne_of_gt (P.partition_pos t)
  field_simp

theorem mean_derivative (t : ℝ) : HasDerivAt P.mean (P.hessian t) t := by
  convert P.moment_derivative 1 t using 1
  · rfl
  simp only [hessian, mean]
  ring

theorem hessian_derivative (t : ℝ) : HasDerivAt P.hessian (P.cumulant3 t) t := by
  have hh := (P.moment_derivative 2 t).sub ((P.mean_derivative t).pow 2)
  convert hh using 1
  · rfl
  unfold cumulant3 hessian
  ring

theorem cumulant3_derivative (t : ℝ) : HasDerivAt P.cumulant3 (P.cumulant4 t) t := by
  have hh := ((P.moment_derivative 3 t).sub
      (((P.mean_derivative t).mul (P.moment_derivative 2 t)).const_mul 3)).add
        (((P.mean_derivative t).pow 3).const_mul 2)
  convert hh using 1
  · funext x
    change P.cumulant3 x = P.moment 3 x - 3 * (P.mean x * P.moment 2 x) +
      2 * P.mean x ^ 3
    unfold cumulant3
    ring
  unfold cumulant4 hessian
  ring

/-- The arithmetic Hessian is precisely a weighted variance. -/
theorem hessian_variance (t : ℝ) :
    P.hessian t =
      (∑ p ∈ P.primes, (statistic p - P.mean t)^2 * Real.exp (t * statistic p)) /
        P.partition t := by
  have hsum : (∑ p ∈ P.primes, (statistic p - P.mean t)^2 * Real.exp (t * statistic p)) =
      P.raw 2 t - 2 * P.mean t * P.raw 1 t + P.mean t ^ 2 * P.raw 0 t := by
    calc
      _ = ∑ p ∈ P.primes, (statistic p ^ 2 * Real.exp (t * statistic p) -
        (2 * P.mean t) * (statistic p ^ 1 * Real.exp (t * statistic p)) +
         P.mean t ^ 2 * (statistic p ^ 0 * Real.exp (t * statistic p))) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, raw, mul_assoc]
  rw [hsum]
  unfold hessian mean moment partition
  have hz : P.raw 0 t ≠ 0 := ne_of_gt (P.partition_pos t)
  field_simp
  ring

theorem statistic_distinct {p q : ℕ} (hp : p ∈ P.primes) (hq : q ∈ P.primes) (hne : p ≠ q) :
    statistic p ≠ statistic q := by
  intro he
  apply hne
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (P.prime_mem p hp).pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (P.prime_mem q hq).pos
  exact_mod_cast Real.log_injOn_pos hp0 hq0 he

theorem hessian_pos (t : ℝ) : 0 < P.hessian t := by
  rw [P.hessian_variance]
  apply div_pos _ (P.partition_pos t)
  apply Finset.sum_pos'
  · intro p _
    positivity
  · obtain ⟨p,hp,q,hq,hne⟩ := P.distinct
    have hl := P.statistic_distinct hp hq hne
    by_cases h : statistic p = P.mean t
    · refine ⟨q,hq,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)) (Real.exp_pos _)⟩
      intro hq'
      exact hl (h.trans hq'.symm)
    · exact ⟨p,hp,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (Real.exp_pos _)⟩

theorem mean_strictMono : StrictMono P.mean :=
  strictMono_of_deriv_pos (fun t => by rw [(P.mean_derivative t).deriv]; exact P.hessian_pos t)

theorem hessian_eq_deriv2 (t : ℝ) : deriv (deriv P.potential) t = P.hessian t := by
  have hh : deriv P.potential = P.mean := funext (fun x => (P.potential_derivative x).deriv)
  rw [hh, (P.mean_derivative t).deriv]

/-- The tangent-line inequality proves the actual Fenchel maximizer. -/
theorem tangent_support (t x : ℝ) :
    P.potential t + P.mean t * (x-t) ≤ P.potential x := by
  have hc : Continuous P.potential := continuous_iff_continuousAt.mpr
    (fun z => (P.potential_derivative z).continuousAt)
  have hd : Differentiable ℝ P.potential := fun z => (P.potential_derivative z).differentiableAt
  rcases lt_trichotomy t x with h | h | h
  · obtain ⟨z,hz,hder⟩ := exists_deriv_eq_slope P.potential h hc.continuousOn hd.differentiableOn
    rw [(P.potential_derivative z).deriv] at hder
    have hmono := (P.mean_strictMono hz.1).le
    rw [hder] at hmono
    have hineq := (le_div_iff₀ (sub_pos.mpr h)).mp hmono
    linarith
  · rw [h]; simp
  · obtain ⟨z,hz,hder⟩ := exists_deriv_eq_slope P.potential h hc.continuousOn hd.differentiableOn
    rw [(P.potential_derivative z).deriv] at hder
    have hmono := (P.mean_strictMono hz.2).le
    rw [hder] at hmono
    have hineq := (div_le_iff₀ (sub_pos.mpr h)).mp hmono
    nlinarith

/-- The Legendre value, parametrized by the natural coordinate. -/
def dualValue (t : ℝ) := t * P.mean t - P.potential t

theorem fenchel_maximum (t x : ℝ) :
    x * P.mean t - P.potential x ≤ P.dualValue t := by
  unfold dualValue
  have hh := P.tangent_support t x
  linarith

theorem dualValue_derivative (t : ℝ) :
    HasDerivAt P.dualValue (t * P.hessian t) t := by
  have hh := ((hasDerivAt_id t).mul (P.mean_derivative t)).sub (P.potential_derivative t)
  convert hh using 1
  · rfl
  change t * P.hessian t = 1 * P.mean t + t * P.hessian t - P.mean t
  ring

end PrimeFamily
end InfoGeometry.Canonical.PrimeExponentialHessian
