/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace PrimeDistributionalHessian

open MeasureTheory
open scoped BigOperators

/-- Hinge function `(x - a)₊ = max (x - a) 0`. -/
def hinge (a x : ℝ) : ℝ :=
  max (x - a) 0

theorem hinge_convexOn (a : ℝ) : ConvexOn ℝ Set.univ (hinge a) := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => x - a) :=
    (convexOn_id convex_univ).sub (concaveOn_const a convex_univ)
  have h2 : ConvexOn ℝ Set.univ (fun _ : ℝ => (0 : ℝ)) :=
    convexOn_const 0 convex_univ
  exact h1.sup h2

theorem hinge_hasDerivAt_of_gt {a x : ℝ} (hx : a < x) :
    HasDerivAt (hinge a) 1 x := by
  have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
  have hmem : ∀ᶠ t in nhds x, a < t := IsOpen.eventually_mem isOpen_Ioi hx
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  simp [hinge, max_eq_left (sub_pos.mpr ht).le]

theorem hinge_hasDerivAt_of_lt {a x : ℝ} (hx : x < a) :
    HasDerivAt (hinge a) 0 x := by
  have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hmem : ∀ᶠ t in nhds x, t < a := IsOpen.eventually_mem isOpen_Iio hx
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  simp [hinge, max_eq_right (sub_neg.mpr ht).le]

/-- Distributional second derivative of a single hinge `(x - a)₊` against a `C²` test
    function `φ` supported in `[0, B)` (`0 ≤ a ≤ B`, `φ B = 0`, `φ' B = 0`):
    `∫₀ᴮ (x - a)₊ φ''(x) dx = φ(a)`. -/
theorem integral_hinge_mul_secondDeriv {a B : ℝ} (ha0 : 0 ≤ a) (haB : a ≤ B)
    (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x ∈ Set.Icc a B, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a B, HasDerivAt φ' (φ'' x) x)
    (hcont'' : ContinuousOn φ'' (Set.Icc a B))
    (hB0 : φ B = 0) (hB1 : φ' B = 0) :
    (∫ x in (0 : ℝ)..B, hinge a x * φ'' x) = φ a := by
  have hsplit : (∫ x in (0 : ℝ)..B, hinge a x * φ'' x) =
      (∫ x in (0 : ℝ)..a, hinge a x * φ'' x) +
        (∫ x in a..B, hinge a x * φ'' x) := by
    have h0a : IntervalIntegrable (fun x => hinge a x * φ'' x) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0]
      have hzero : ∀ x ∈ Set.Ioc (0 : ℝ) a, hinge a x * φ'' x = 0 := fun x hx => by
        simp [hinge, max_eq_right (sub_nonpos.mpr hx.2)]
      exact (integrableOn_zero).congr_fun (fun x hx => (hzero x hx).symm) measurableSet_Ioc
    have haB_int : IntervalIntegrable (fun x => hinge a x * φ'' x) volume a B := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haB]
      have heq : ∀ x ∈ Set.Icc a B, hinge a x * φ'' x = (x - a) * φ'' x := fun x hx => by
        simp [hinge, max_eq_left (sub_nonneg.mpr hx.1)]
      have hc : ContinuousOn (fun x => hinge a x * φ'' x) (Set.Icc a B) :=
        ((continuousOn_id.sub continuousOn_const).mul hcont'').congr
          (fun x hx => heq x hx)
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (intervalIntegral.integral_add_adjacent_intervals h0a haB_int).symm
  have hleft : (∫ x in (0 : ℝ)..a, hinge a x * φ'' x) = 0 := by
    have hz : ∀ x ∈ Set.uIcc (0 : ℝ) a, hinge a x * φ'' x = 0 := fun x hx => by
      rw [Set.uIcc_of_le ha0] at hx
      simp [hinge, max_eq_right (sub_nonpos.mpr hx.2)]
    rw [intervalIntegral.integral_congr hz]
    simp
  have hright_eq : ∀ x ∈ Set.uIcc a B, hinge a x * φ'' x = (x - a) * φ'' x := fun x hx => by
    rw [Set.uIcc_of_le haB] at hx
    simp [hinge, max_eq_left (sub_nonneg.mpr hx.1)]
  rw [hsplit, hleft, zero_add, intervalIntegral.integral_congr hright_eq]
  -- Antiderivative of `(x - a) * φ'' x` on `[a, B]` is `(x - a) * φ' x - φ x`
  have hderiv : ∀ x ∈ Set.uIcc a B,
      HasDerivAt (fun t : ℝ => (t - a) * φ' t - φ t) ((x - a) * φ'' x) x := by
    intro x hx
    rw [Set.uIcc_of_le haB] at hx
    have ht1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id x).sub_const a
    have hmul := ht1.mul (hφ' x hx)
    have hsub := hmul.sub (hφ x hx)
    convert hsub using 1
    ring
  have hcont_r : ContinuousOn (fun x => (x - a) * φ'' x) (Set.uIcc a B) := by
    rw [Set.uIcc_of_le haB]
    exact (continuousOn_id.sub continuousOn_const).mul hcont''
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable]
  simp [hB0, hB1]

/-! ### 1. Unweighted Prime-Counting Staircase, Convex Primitive & Prime Measure -/

/-- Prime-counting staircase `π_N(x) = ∑_{p ≤ N, prime} 1_{p ≤ x}`. -/
def primeCountPi (N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1), if Nat.Prime p ∧ (p : ℝ) ≤ x then 1 else 0

/-- Convex prime primitive `F_N(x) = ∑_{p ≤ N, prime} (x - p)₊`. -/
def primeConvexPotential (N : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1), if Nat.Prime p then hinge (p : ℝ) x else 0

/-- Distributional Hessian pairing `⟨F_N'', φ⟩ = ∑_{p ≤ N, prime} φ(p)`. -/
def primeHessianPairing (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.range (N + 1), if Nat.Prime p then φ (p : ℝ) else 0

theorem primeConvexPotential_convexOn (N : ℕ) :
    ConvexOn ℝ Set.univ (primeConvexPotential N) := by
  unfold primeConvexPotential
  classical
  induction (Finset.range (N + 1)) using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      refine ConvexOn.add ?_ ih
      by_cases hprime : Nat.Prime p
      · simp only [hprime, ↓reduceIte]; exact hinge_convexOn (p : ℝ)
      · simp only [hprime, ↓reduceIte]; exact convexOn_const 0 convex_univ

theorem primeConvexPotential_hasDerivAt_between (N : ℕ) {x : ℝ}
    (hx : ∀ p ∈ Finset.range (N + 1), Nat.Prime p → x ≠ (p : ℝ)) :
    HasDerivAt (primeConvexPotential N) (primeCountPi N x) x := by
  unfold primeConvexPotential primeCountPi
  refine HasDerivAt.fun_sum fun p hp => ?_
  by_cases hprime : Nat.Prime p
  · simp only [hprime, true_and, ↓reduceIte]
    rcases lt_or_gt_of_ne (hx p hp hprime) with hlt | hgt
    · have hnot : ¬ (p : ℝ) ≤ x := not_le.mpr hlt
      simp only [hnot, ↓reduceIte]
      exact hinge_hasDerivAt_of_lt hlt
    · have hle : (p : ℝ) ≤ x := hgt.le
      simp only [hle, ↓reduceIte]
      exact hinge_hasDerivAt_of_gt hgt
  · simp only [hprime, false_and, ↓reduceIte]
    exact hasDerivAt_const x 0

theorem primeHessianPairing_nonneg (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ primeHessianPairing N φ := by
  unfold primeHessianPairing
  refine Finset.sum_nonneg fun p _ => ?_
  by_cases hp : Nat.Prime p
  · simp only [hp, ↓reduceIte]; exact hφ (p : ℝ)
  · simp only [hp, ↓reduceIte]; exact le_rfl

/-- **Distributional Hessian Theorem for `π(x)`**:
    For `φ` vanishing with `φ'` at `N + 1`, `∫₀^{N+1} F_N(x) φ''(x) dx = ∑_{p ≤ N, prime} φ(p)`. -/
theorem prime_distributional_hessian_ibp (N : ℕ) (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ' (φ'' x) x)
    (hcont'' : ContinuousOn φ'' (Set.Icc (0 : ℝ) ((N : ℝ) + 1)))
    (hB0 : φ ((N : ℝ) + 1) = 0) (hB1 : φ' ((N : ℝ) + 1) = 0) :
    (∫ x in (0 : ℝ)..((N : ℝ) + 1), primeConvexPotential N x * φ'' x) =
      primeHessianPairing N φ := by
  unfold primeConvexPotential primeHessianPairing
  simp_rw [Finset.sum_mul]
  have hint : ∀ p ∈ Finset.range (N + 1),
      IntervalIntegrable (fun x => (if Nat.Prime p then hinge (p : ℝ) x else 0) * φ'' x)
        volume 0 ((N : ℝ) + 1) := by
    intro p _
    by_cases hp : Nat.Prime p
    · simp only [hp, ↓reduceIte]
      have hhinge : Continuous (hinge (p : ℝ)) :=
        (continuous_id.sub continuous_const).max continuous_const
      exact ((hhinge.continuousOn).mul hcont'').intervalIntegrable_of_Icc (by positivity)
    · simp only [hp, ↓reduceIte, zero_mul]
      exact IntervalIntegrable.zero
  have hsum : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ Finset.range (N + 1)) →
      (∫ x in (0 : ℝ)..((N : ℝ) + 1),
        ∑ p ∈ s, (if Nat.Prime p then hinge (p : ℝ) x else 0) * φ'' x) =
      ∑ p ∈ s, ∫ x in (0 : ℝ)..((N : ℝ) + 1),
        (if Nat.Prime p then hinge (p : ℝ) x else 0) * φ'' x := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
        have h_eq : (fun x => ∑ p ∈ insert p s, (if Nat.Prime p then hinge (p : ℝ) x else 0) * φ'' x) =
            (fun x => (if Nat.Prime p then hinge (p : ℝ) x else 0) * φ'' x +
              ∑ q ∈ s, (if Nat.Prime q then hinge (q : ℝ) x else 0) * φ'' x) := by
          ext x; exact Finset.sum_insert hps
        have hi2 : IntervalIntegrable
            (fun x => ∑ q ∈ s, (if Nat.Prime q then hinge (q : ℝ) x else 0) * φ'' x)
            volume 0 ((N : ℝ) + 1) := by
          have hfun :
              (∑ q ∈ s, fun x => (if Nat.Prime q then hinge (q : ℝ) x else 0) * φ'' x) =
                fun x => ∑ q ∈ s, (if Nat.Prime q then hinge (q : ℝ) x else 0) * φ'' x := by
            ext x; simp
          have h1 := IntervalIntegrable.sum s fun q hq =>
            hint q (hs q (Finset.mem_insert_of_mem hq))
          rwa [← hfun]
        have hadd := intervalIntegral.integral_add
          (hint p (hs p (Finset.mem_insert_self p s))) hi2
        rw [h_eq, hadd, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)),
          Finset.sum_insert hps]
  rw [hsum (Finset.range (N + 1)) (fun _ h => h)]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hprime : Nat.Prime p
  · simp only [hprime, ↓reduceIte]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hpB : (p : ℝ) ≤ (N : ℝ) + 1 := by
      have hlt : p < N + 1 := Finset.mem_range.mp hp
      exact_mod_cast hlt.le
    have hsub : Set.Icc (p : ℝ) ((N : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) ((N : ℝ) + 1) :=
      Set.Icc_subset_Icc_left hp0
    exact integral_hinge_mul_secondDeriv hp0 hpB φ φ' φ''
      (fun x hx => hφ x (hsub hx))
      (fun x hx => hφ' x (hsub hx))
      (hcont''.mono hsub)
      hB0 hB1
  · simp only [hprime, ↓reduceIte, zero_mul, intervalIntegral.integral_zero]

/-! ### 2. Chebyshev–von Mangoldt Primitive, Hessian Measure & Mellin–Laplace Transform -/

/-- Weighted Chebyshev–von Mangoldt convex primitive `ℱ_N(x) = ∑_{1 ≤ n ≤ N} Λ(n) (x - n)₊`. -/
def chebyshevConvexPotential (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * hinge (n : ℝ) x

/-- Distributional Hessian pairing `⟨ℱ_N'', φ⟩ = ∑_{1 ≤ n ≤ N} Λ(n) φ(n)`. -/
def chebyshevHessianPairing (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * φ (n : ℝ)

/-- Complex Mellin–Laplace pairing `∫₀^∞ x^{-s} dℱ_N''(x) = ∑_{1 ≤ n ≤ N} Λ(n) n^{-s}`. -/
def chebyshevHessianMellin (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)

theorem chebyshevConvexPotential_convexOn (N : ℕ) :
    ConvexOn ℝ Set.univ (chebyshevConvexPotential N) := by
  unfold chebyshevConvexPotential
  classical
  induction (Finset.Icc 1 N) using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      exact ConvexOn.add ((hinge_convexOn (n : ℝ)).smul ArithmeticFunction.vonMangoldt_nonneg) ih

theorem chebyshevHessianPairing_nonneg (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ chebyshevHessianPairing N φ := by
  unfold chebyshevHessianPairing
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hφ (n : ℝ))

/-- **Distributional Hessian Theorem for `ψ(x)`**:
    `∫₀^{N+1} ℱ_N(x) φ''(x) dx = ∑_{1 ≤ n ≤ N} Λ(n) φ(n)`. -/
theorem chebyshev_distributional_hessian_ibp (N : ℕ) (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1), HasDerivAt φ' (φ'' x) x)
    (hcont' : ContinuousOn φ' (Set.Icc (0 : ℝ) ((N : ℝ) + 1)))
    (hcont'' : ContinuousOn φ'' (Set.Icc (0 : ℝ) ((N : ℝ) + 1)))
    (hB0 : φ ((N : ℝ) + 1) = 0) (hB1 : φ' ((N : ℝ) + 1) = 0) :
    (∫ x in (0 : ℝ)..((N : ℝ) + 1), chebyshevConvexPotential N x * φ'' x) =
      chebyshevHessianPairing N φ := by
  unfold chebyshevConvexPotential chebyshevHessianPairing
  simp_rw [Finset.sum_mul, mul_assoc]
  have hint : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun x => ArithmeticFunction.vonMangoldt n * (hinge (n : ℝ) x * φ'' x))
        volume 0 ((N : ℝ) + 1) := by
    intro n _
    have hhinge : Continuous (hinge (n : ℝ)) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuousOn_const.mul ((hhinge.continuousOn).mul hcont'')).intervalIntegrable_of_Icc
      (by positivity)
  have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, n ∈ Finset.Icc 1 N) →
      (∫ x in (0 : ℝ)..((N : ℝ) + 1),
        ∑ n ∈ s, ArithmeticFunction.vonMangoldt n * (hinge (n : ℝ) x * φ'' x)) =
      ∑ n ∈ s, ∫ x in (0 : ℝ)..((N : ℝ) + 1),
        ArithmeticFunction.vonMangoldt n * (hinge (n : ℝ) x * φ'' x) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hns ih =>
        have h_eq : (fun x => ∑ n ∈ insert n s,
              ArithmeticFunction.vonMangoldt n * (hinge (n : ℝ) x * φ'' x)) =
            (fun x => ArithmeticFunction.vonMangoldt n * (hinge (n : ℝ) x * φ'' x) +
              ∑ q ∈ s, ArithmeticFunction.vonMangoldt q * (hinge (q : ℝ) x * φ'' x)) := by
          ext x; exact Finset.sum_insert hns
        have hi2 : IntervalIntegrable
            (fun x => ∑ q ∈ s, ArithmeticFunction.vonMangoldt q * (hinge (q : ℝ) x * φ'' x))
            volume 0 ((N : ℝ) + 1) := by
          have hfun :
              (∑ q ∈ s, fun x => ArithmeticFunction.vonMangoldt q * (hinge (q : ℝ) x * φ'' x)) =
                fun x => ∑ q ∈ s, ArithmeticFunction.vonMangoldt q * (hinge (q : ℝ) x * φ'' x) := by
            ext x; simp
          have h1 := IntervalIntegrable.sum s fun q hq =>
            hint q (hs q (Finset.mem_insert_of_mem hq))
          rwa [← hfun]
        have hadd := intervalIntegral.integral_add
          (hint n (hs n (Finset.mem_insert_self n s))) hi2
        rw [h_eq, hadd, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)),
          Finset.sum_insert hns]
  rw [hsum (Finset.Icc 1 N) (fun _ h => h)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnB : (n : ℝ) ≤ (N : ℝ) + 1 := by
    have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hlt : n ≤ N + 1 := Nat.le_succ_of_le hle
    exact_mod_cast hlt
  have hsub : Set.Icc (n : ℝ) ((N : ℝ) + 1) ⊆ Set.Icc (0 : ℝ) ((N : ℝ) + 1) :=
    Set.Icc_subset_Icc_left hn0
  exact integral_hinge_mul_secondDeriv hn0 hnB φ φ' φ''
    (fun x hx => hφ x (hsub hx))
    (fun x hx => hφ' x (hsub hx))
    (hcont''.mono hsub)
    hB0 hB1

/-- Real-part Mellin–Laplace correspondence: pairing `ℱ_N''` with `x ↦ x^{-σ}` matches the
    Dirichlet partial sum `∑_{1 ≤ n ≤ N} Λ(n) n^{-σ}`. -/
theorem chebyshevHessian_mellin_real (N : ℕ) (σ : ℝ) :
    (chebyshevHessianMellin N (σ : ℂ)).re =
      chebyshevHessianPairing N (fun x => x ^ (-σ)) := by
  unfold chebyshevHessianMellin chebyshevHessianPairing
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1)
  have hcpow : ((n : ℂ) ^ (-(σ : ℂ))) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    have hnc : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le]
  rw [hcpow, ← Complex.ofReal_mul, Complex.ofReal_re]

end PrimeDistributionalHessian
