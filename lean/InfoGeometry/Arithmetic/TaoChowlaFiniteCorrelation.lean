/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Arithmetic.BostConnesSystem
import InfoGeometry.Arithmetic.TaoChowlaFiniteStage
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

/-!
# A finite weighted correlation bound for the Liouville function

This module isolates an elementary finite-stage estimate relevant to the
logarithmically averaged Chowla theorem.  It proves only boundedness by the
sum of the nonnegative weights.  It does not prove cancellation, a limit, or
the logarithmically averaged theorem of Tao (arXiv:1509.05422).
-/

namespace InfoGeometry.Arithmetic.TaoChowlaFiniteCorrelation

open scoped BigOperators
open InfoGeometry.Arithmetic.BostConnesSystem

noncomputable section

/-- Finite weighted sign correlations are bounded by their total weight. -/
theorem abs_weighted_sign_correlation_le_weight_sum
    {ι : Type*} [DecidableEq ι] (samples : Finset ι)
    (weight first second : ι → ℝ)
    (weight_nonneg : ∀ i ∈ samples, 0 ≤ weight i)
    (first_sq : ∀ i ∈ samples, first i ^ 2 = 1)
    (second_sq : ∀ i ∈ samples, second i ^ 2 = 1) :
    |∑ i ∈ samples, weight i * first i * second i| ≤
      ∑ i ∈ samples, weight i := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hfirst := first_sq i hi
  have hsecond := second_sq i hi
  have hproduct : (first i * second i) ^ 2 = 1 := by
    rw [mul_pow, hfirst, hsecond]
    norm_num
  have hproduct_bounds : -1 ≤ first i * second i ∧ first i * second i ≤ 1 := by
    constructor <;> nlinarith
  have habs_product : |first i * second i| ≤ 1 :=
    abs_le.mpr hproduct_bounds
  rw [show weight i * first i * second i = weight i * (first i * second i) by ring,
      abs_mul, abs_of_nonneg (weight_nonneg i hi)]
  calc
    weight i * |first i * second i| ≤ weight i * 1 :=
      mul_le_mul_of_nonneg_left habs_product (weight_nonneg i hi)
    _ = weight i := by ring

/-- Multiplication of both members of a consecutive Liouville pair by the
same prime preserves their product. This is the exact arithmetic identity
behind Tao's restriction to samples divisible by a small prime. -/
theorem liouville_prime_dilation_pair_identity
    (p n : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    liouville (p * n) * liouville (p * n + p) =
      liouville n * liouville (n + 1) := by
  have hfirst := liouville_prime_mul p n hp hn
  have hsecond := liouville_prime_mul p (n + 1) hp
    (Nat.succ_le_succ (Nat.zero_le n))
  have hindex : p * n + p = p * (n + 1) := by
    simp [Nat.mul_add]
  rw [hindex, hfirst, hsecond]
  ring

/-- The prime-dilation pair identity respects logarithmic weights with the
expected factor `1/p`. This states the samplewise form of Tao's divisibility
reduction before summing over primes and the logarithmic window. -/
theorem liouville_prime_dilation_weighted_pair_identity
    (p n : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    (1 / ((p * n : ℕ) : ℝ)) *
        (liouville (p * n) : ℝ) * (liouville (p * n + p) : ℝ) =
      (1 / (p : ℝ)) * (1 / (n : ℝ)) *
        (liouville n : ℝ) * (liouville (n + 1) : ℝ) := by
  have hpair := liouville_prime_dilation_pair_identity p n hp hn
  have hpairR :
      (liouville (p * n) : ℝ) * (liouville (p * n + p) : ℝ) =
        (liouville n : ℝ) * (liouville (n + 1) : ℝ) := by
    exact_mod_cast hpair
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpn : ((p * n : ℕ) : ℝ) = (p : ℝ) * (n : ℝ) := by norm_cast
  rw [hpn, mul_assoc, hpairR]
  field_simp [ne_of_gt hpR, ne_of_gt hnR] <;> ring

/-- Summing the samplewise dilation identity over any finite set of positive
indices factors out `1/p`. The Tao window and divisibility reindexing are
separate bookkeeping steps; this theorem proves the exact arithmetic core. -/
theorem liouville_prime_dilation_weighted_pair_sum_identity
    (p : ℕ) (hp : Nat.Prime p) (samples : Finset ℕ)
    (hsamples : ∀ n ∈ samples, 1 ≤ n) :
    (∑ n ∈ samples,
      (1 / ((p * n : ℕ) : ℝ)) *
        (liouville (p * n) : ℝ) * (liouville (p * n + p) : ℝ)) =
      (1 / (p : ℝ)) *
        ∑ n ∈ samples,
          (1 / (n : ℝ)) *
            (liouville n : ℝ) * (liouville (n + 1) : ℝ) := by
  calc
    _ = ∑ n ∈ samples,
        (1 / (p : ℝ)) * (1 / (n : ℝ)) *
          (liouville n : ℝ) * (liouville (n + 1) : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact liouville_prime_dilation_weighted_pair_identity p n hp
        (hsamples n hn)
    _ = (1 / (p : ℝ)) *
        ∑ n ∈ samples,
          (1 / (n : ℝ)) *
            (liouville n : ℝ) * (liouville (n + 1) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- Finite preimage of the logarithmic window under multiplication by `p`.
The enclosing range is the original cutoff; the filter records precisely
which dilated samples lie in the Tao window. -/
def primeDilationPreimageWindow (p : ℕ) (x : ℝ) (omega : ℝ → ℝ) :
    Finset ℕ :=
  (Finset.range (Nat.floor x + 1)).filter fun m =>
    p * m ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega

/-- A sample in the prime-dilation preimage satisfies the expected rescaled
lower endpoint `x/(p*ω(x)) < m`. This records exactly how the lower endpoint
changes under Tao's substitution `n=p*m`, while keeping `ω(x)` frozen at the
original cutoff. -/
theorem primeDilationPreimageWindow_lower_bound
    (p : ℕ) (hp : Nat.Prime p) (x : ℝ) (omega : ℝ → ℝ)
    (homega : 0 < omega x) (m : ℕ)
    (hm : m ∈ primeDilationPreimageWindow p x omega) :
    x / ((p : ℝ) * omega x) < (m : ℝ) := by
  have hmWindow := (Finset.mem_filter.mp hm).2
  have hlower := ((Finset.mem_filter.mp hmWindow).2).2
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hmulCast : ((p * m : ℕ) : ℝ) = (p : ℝ) * (m : ℝ) := by norm_cast
  rw [div_lt_iff₀ homega] at hlower
  rw [div_lt_iff₀ (mul_pos hpR homega)]
  calc
    x < ((p * m : ℕ) : ℝ) * omega x := hlower
    _ = (m : ℝ) * ((p : ℝ) * omega x) := by rw [hmulCast]; ring

/-- The prime-divisible part of the finite logarithmic Liouville correlation
is exactly `1/p` times the consecutive correlation on the preimage window.
This is Tao's divisibility reduction with the finite-window reindexing made
explicit; no asymptotic estimate is asserted. -/
theorem logWindow_prime_dilation_correlation_identity
    (p : ℕ) (hp : Nat.Prime p) (x : ℝ) (omega : ℝ → ℝ) :
    (∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega).filter (fun n => p ∣ n),
      (1 / (n : ℝ)) * (liouville n : ℝ) *
        (liouville (n + p) : ℝ)) =
      (1 / (p : ℝ)) *
        ∑ m ∈ primeDilationPreimageWindow p x omega,
          (1 / (m : ℝ)) * (liouville m : ℝ) *
            (liouville (m + 1) : ℝ) := by
  let window :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let preimage := primeDilationPreimageWindow p x omega
  have hdilation :
      (∑ m ∈ preimage,
        (1 / ((p * m : ℕ) : ℝ)) * (liouville (p * m) : ℝ) *
          (liouville (p * m + p) : ℝ)) =
        ∑ n ∈ window.filter (fun n => p ∣ n),
          (1 / (n : ℝ)) * (liouville n : ℝ) *
            (liouville (n + p) : ℝ) := by
    refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [preimage, primeDilationPreimageWindow,
        Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hmRange, hmWindow⟩
      refine Finset.mem_filter.mpr ⟨hmWindow, ?_⟩
      exact ⟨m, rfl⟩
    · intro m hm m' hm' hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    · intro n hn
      have hnWindow := (Finset.mem_filter.mp hn).1
      have hnDvd := (Finset.mem_filter.mp hn).2
      rcases hnDvd with ⟨m, hmEq⟩
      refine ⟨m, ?_, hmEq.symm⟩
      simp only [preimage, primeDilationPreimageWindow,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hnRange := (Finset.mem_filter.mp hnWindow).1
        have hnBound := Finset.mem_range.mp hnRange
        have hmulLower : m ≤ p * m := Nat.le_mul_of_pos_left _ hp.pos
        have hmn : m ≤ n := by rw [hmEq]; exact hmulLower
        exact lt_of_le_of_lt hmn hnBound
      · rw [← hmEq]
        exact hnWindow
    · intro m hm
      rfl
  have hpositive : ∀ m ∈ preimage, 1 ≤ m := by
    intro m hm
    have hmWindow := (Finset.mem_filter.mp hm).2
    have hmp := ((Finset.mem_filter.mp hmWindow).2).1
    have hmzero : m ≠ 0 := by
      intro hmzero
      subst m
      simp at hmp
    exact Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hmzero)
  rw [← hdilation]
  simpa [window, preimage] using
    liouville_prime_dilation_weighted_pair_sum_identity p hp preimage hpositive

/-- Exact first-step reduction of the logarithmic correlation at a prime
`p`: the `p`-divisible terms become a shorter consecutive correlation with
factor `1/p`, and all other terms remain as an explicit residual. -/
theorem logWindow_prime_divisibility_reduction
    (p : ℕ) (hp : Nat.Prime p) (x : ℝ) (omega : ℝ → ℝ) :
    (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
      (1 / (n : ℝ)) * (liouville n : ℝ) *
        (liouville (n + p) : ℝ)) =
      (1 / (p : ℝ)) *
        ∑ m ∈ primeDilationPreimageWindow p x omega,
          (1 / (m : ℝ)) * (liouville m : ℝ) *
            (liouville (m + 1) : ℝ) +
      ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega).filter (fun n => ¬ p ∣ n),
        (1 / (n : ℝ)) * (liouville n : ℝ) *
          (liouville (n + p) : ℝ) := by
  let window :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  calc
    (∑ n ∈ window,
        (1 / (n : ℝ)) * (liouville n : ℝ) *
          (liouville (n + p) : ℝ)) =
      (∑ n ∈ window.filter (fun n => p ∣ n),
          (1 / (n : ℝ)) * (liouville n : ℝ) *
            (liouville (n + p) : ℝ)) +
        ∑ n ∈ window.filter (fun n => ¬ p ∣ n),
          (1 / (n : ℝ)) * (liouville n : ℝ) *
            (liouville (n + p) : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := window) (p := fun n => p ∣ n)]
    _ = (1 / (p : ℝ)) *
        ∑ m ∈ primeDilationPreimageWindow p x omega,
          (1 / (m : ℝ)) * (liouville m : ℝ) *
            (liouville (m + 1) : ℝ) +
        ∑ n ∈ window.filter (fun n => ¬ p ∣ n),
          (1 / (n : ℝ)) * (liouville n : ℝ) *
            (liouville (n + p) : ℝ) := by
      rw [logWindow_prime_dilation_correlation_identity p hp x omega]

/-- The nondivisible residual in Tao's prime reduction is bounded by the
harmonic mass of its sample set. This is the elementary bound; cancellation
in the prime average requires additional input from the paper. -/
theorem abs_logWindow_nondisible_residual_le_harmonic
    (p : ℕ) (x : ℝ) (omega : ℝ → ℝ) :
    |∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega).filter (fun n => ¬ p ∣ n),
      (1 / (n : ℝ)) * (liouville n : ℝ) *
        (liouville (n + p) : ℝ)| ≤
      ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega).filter (fun n => ¬ p ∣ n),
        1 / (n : ℝ) := by
  apply abs_weighted_sign_correlation_le_weight_sum
    ((InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).filter (fun n => ¬ p ∣ n))
    (fun n => 1 / (n : ℝ)) (fun n => (liouville n : ℝ))
    (fun n => (liouville (n + p) : ℝ))
  · intro n hn
    have hnWindow := (Finset.mem_filter.mp hn).1
    have hnpos := ((Finset.mem_filter.mp hnWindow).2).1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    positivity
  · intro n hn
    rw [pow_two]; exact_mod_cast (liouville_sq n)
  · intro n hn
    rw [pow_two]; exact_mod_cast (liouville_sq (n + p))

/-- Absolute-value form of the exact prime reduction. It separates the
prime-dilated consecutive correlation from the explicitly bounded
nondivisible residual. -/
theorem abs_logWindow_prime_divisibility_reduction
    (p : ℕ) (hp : Nat.Prime p) (x : ℝ) (omega : ℝ → ℝ) :
    |∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
      (1 / (n : ℝ)) * (liouville n : ℝ) *
        (liouville (n + p) : ℝ)| ≤
      (1 / (p : ℝ)) *
          |∑ m ∈ primeDilationPreimageWindow p x omega,
            (1 / (m : ℝ)) * (liouville m : ℝ) *
              (liouville (m + 1) : ℝ)| +
        ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega).filter (fun n => ¬ p ∣ n),
          1 / (n : ℝ) := by
  rw [logWindow_prime_divisibility_reduction p hp x omega]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hcoef : 0 ≤ 1 / (p : ℝ) := one_div_nonneg.mpr hpR.le
  have hres := abs_logWindow_nondisible_residual_le_harmonic p x omega
  calc
    _ ≤
        |(1 / (p : ℝ)) *
            (∑ m ∈ primeDilationPreimageWindow p x omega,
              (1 / (m : ℝ)) * (liouville m : ℝ) *
                (liouville (m + 1) : ℝ))| +
          |∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
              x omega).filter (fun n => ¬ p ∣ n),
            (1 / (n : ℝ)) * (liouville n : ℝ) *
              (liouville (n + p) : ℝ)| := abs_add_le _ _
    _ = (1 / (p : ℝ)) *
          |∑ m ∈ primeDilationPreimageWindow p x omega,
            (1 / (m : ℝ)) * (liouville m : ℝ) *
              (liouville (m + 1) : ℝ)| +
        |∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega).filter (fun n => ¬ p ∣ n),
          (1 / (n : ℝ)) * (liouville n : ℝ) *
            (liouville (n + p) : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hcoef]
    _ ≤ (1 / (p : ℝ)) *
          |∑ m ∈ primeDilationPreimageWindow p x omega,
            (1 / (m : ℝ)) * (liouville m : ℝ) *
              (liouville (m + 1) : ℝ)| +
        ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega).filter (fun n => ¬ p ∣ n),
          1 / (n : ℝ) := by
      exact add_le_add (le_refl _) hres

/-- Full logarithmic correlation at shift `p` on Tao's finite window. -/
def logWindowLiouvilleShiftCorrelation
    (x : ℝ) (omega : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega,
    (1 / (n : ℝ)) * (liouville n : ℝ) * (liouville (n + p) : ℝ)

/-- Consecutive Liouville correlation on the preimage of Tao's window under
the prime dilation `m ↦ p*m`. -/
def logWindowPrimeDilationCorrelation
    (p : ℕ) (x : ℝ) (omega : ℝ → ℝ) : ℝ :=
  ∑ m ∈ primeDilationPreimageWindow p x omega,
    (1 / (m : ℝ)) * (liouville m : ℝ) * (liouville (m + 1) : ℝ)

/-- Contribution to the shift-`p` correlation from samples divisible by `p`.
This is the quantity Tao averages over primes before invoking the short
interval graph argument. -/
def logWindowPrimeDivisibleCorrelation
    (p : ℕ) (x : ℝ) (omega : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).filter (fun n => p ∣ n),
    (1 / (n : ℝ)) * (liouville n : ℝ) * (liouville (n + p) : ℝ)

/-- The nondivisible correlation residual left after restricting Tao's finite
window to multiples of `p`. -/
def logWindowNondivisibleCorrelationResidual
    (p : ℕ) (x : ℝ) (omega : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).filter (fun n => ¬ p ∣ n),
    (1 / (n : ℝ)) * (liouville n : ℝ) * (liouville (n + p) : ℝ)

/-- Tao's prime-divisibility reduction, expressed with named finite
correlation functionals. -/
theorem logWindowLiouvilleShiftCorrelation_eq_dilation_add_residual
    (p : ℕ) (hp : Nat.Prime p) (x : ℝ) (omega : ℝ → ℝ) :
    logWindowLiouvilleShiftCorrelation x omega p =
      (1 / (p : ℝ)) * logWindowPrimeDilationCorrelation p x omega +
        logWindowNondivisibleCorrelationResidual p x omega := by
  simpa [logWindowLiouvilleShiftCorrelation,
    logWindowPrimeDilationCorrelation,
    logWindowNondivisibleCorrelationResidual] using
    logWindow_prime_divisibility_reduction p hp x omega

/-- Prime averaging commutes with the exact divisibility reduction: the
weighted average of the `p`-divisible correlations equals the correspondingly
weighted average of consecutive correlations on their preimage windows. -/
theorem weightedPrimeAverage_divisibleCorrelation_eq_dilation
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, Nat.Prime p)
    (primeWeight : ℕ → ℝ)
    (x : ℝ) (omega : ℝ → ℝ) :
    (∑ p ∈ primes,
      primeWeight p * logWindowPrimeDivisibleCorrelation p x omega) =
      ∑ p ∈ primes,
        (primeWeight p / (p : ℝ)) *
          logWindowPrimeDilationCorrelation p x omega := by
  apply Finset.sum_congr rfl
  intro p hp
  have h := logWindow_prime_dilation_correlation_identity p
    (hprime p hp) x omega
  simp only [logWindowPrimeDivisibleCorrelation,
    logWindowPrimeDilationCorrelation]
  rw [h]
  ring

/-- Finite weighted prime average of the exact dilation reduction. The
remainder is retained as a separate sum; bounding it by a small quantity is a
later analytic step in Tao's proof. -/
theorem weightedPrimeAverage_dilation_decomposition
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, Nat.Prime p)
    (primeWeight : ℕ → ℝ) (x : ℝ) (omega : ℝ → ℝ) :
    (∑ p ∈ primes,
      primeWeight p * logWindowLiouvilleShiftCorrelation x omega p) =
      (∑ p ∈ primes,
        (primeWeight p / (p : ℝ)) *
          logWindowPrimeDilationCorrelation p x omega) +
      ∑ p ∈ primes,
        primeWeight p * logWindowNondivisibleCorrelationResidual p x omega := by
  calc
    _ = ∑ p ∈ primes,
        primeWeight p *
          ((1 / (p : ℝ)) * logWindowPrimeDilationCorrelation p x omega +
            logWindowNondivisibleCorrelationResidual p x omega) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [logWindowLiouvilleShiftCorrelation_eq_dilation_add_residual
        p (hprime p hp) x omega]
    _ = ∑ p ∈ primes,
        ((primeWeight p / (p : ℝ)) *
            logWindowPrimeDilationCorrelation p x omega +
          primeWeight p *
            logWindowNondivisibleCorrelationResidual p x omega) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
      field_simp [hpR]
      <;> ring
    _ = (∑ p ∈ primes,
          (primeWeight p / (p : ℝ)) *
            logWindowPrimeDilationCorrelation p x omega) +
        ∑ p ∈ primes,
          primeWeight p *
            logWindowNondivisibleCorrelationResidual p x omega := by
      rw [Finset.sum_add_distrib]


/--
The finite weighted two-point Liouville correlation for a nonnegative shift.
The inputs to `liouville` are natural numbers; in particular this is a finite
sum over the exact affine forms `n` and `n + shift`.
-/
def weightedLiouvilleCorrelation (samples : Finset ℕ+) (shift : ℕ)
    (weight : ℕ+ → ℝ) : ℝ :=
  ∑ n ∈ samples, weight n * (liouville n.val : ℝ) *
    (liouville (n.val + shift) : ℝ)

/--
The finite weighted Liouville correlation is bounded by the total weight.
This estimate has no asymptotic cancellation content.
-/
theorem abs_weightedLiouvilleCorrelation_le_weight_sum
    (samples : Finset ℕ+) (shift : ℕ) (weight : ℕ+ → ℝ)
    (weight_nonneg : ∀ n ∈ samples, 0 ≤ weight n) :
    |weightedLiouvilleCorrelation samples shift weight| ≤
      ∑ n ∈ samples, weight n := by
  apply abs_weighted_sign_correlation_le_weight_sum samples weight
    (fun n => (liouville n.val : ℝ))
    (fun n => (liouville (n.val + shift) : ℝ)) weight_nonneg
  · intro n hn
    have h : (liouville n.val : ℤ) ^ 2 = 1 := by
      nlinarith [liouville_sq n.val]
    exact_mod_cast h
  · intro n hn
    have h : (liouville (n.val + shift) : ℤ) ^ 2 = 1 := by
      nlinarith [liouville_sq (n.val + shift)]
    exact_mod_cast h

end

end InfoGeometry.Arithmetic.TaoChowlaFiniteCorrelation
