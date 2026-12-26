/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Modular.ModularBernoulliTodd

set_option autoImplicit false

namespace InfoGeometry.Canonical.PrimeDistributionalFunctionalAnalysis

open scoped BigOperators
open MeasureTheory

noncomputable section

/-! ## 1. Convex Staircase Primitives & Weak Dirac-Comb Second Derivative -/

/-- Hinge primitive `x ↦ max (x - a) 0`, whose weak second derivative is `δ_a`. -/
def hinge (a x : ℝ) : ℝ := max (x - a) 0

/-- Weighted convex staircase potential `ℱ(x) = ∑_{n=1}^N w(n) (x - n)₊`. -/
def staircasePotential (w : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, w n * hinge (n : ℝ) x

/-- Atomic Radon/Dirac-comb pairing `⟨∑_{n=1}^N w(n) δ_n, φ⟩ = ∑_{n=1}^N w(n) φ(n)`. -/
def diracCombPairing (w : ℕ → ℝ) (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, w n * φ (n : ℝ)

theorem diracCombPairing_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ diracCombPairing w N φ :=
  Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (hφ (n : ℝ))

theorem vonMangoldt_diracComb_nonneg (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ diracCombPairing (fun n => ArithmeticFunction.vonMangoldt n) N φ :=
  diracCombPairing_nonneg (fun _ => ArithmeticFunction.vonMangoldt_nonneg) N hφ

/-- Distributional second derivative of a single hinge `(x - a)₊` against `φ ∈ C²`
    vanishing with its derivative at the right endpoint `R > a`:
    `∫₀ᴿ (x - a)₊ φ''(x) dx = φ(a)`. -/
theorem hinge_weak_second_deriv {a R : ℝ} (ha : 0 ≤ a) (hR : a ≤ R)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.uIcc a R, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.uIcc a R, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.uIcc a R))
    (hR0 : φ R = 0) (hR1 : φ' R = 0) :
    (∫ x in (0 : ℝ)..R, hinge a x * φ'' x) = φ a := by
  have hzero : (∫ x in (0 : ℝ)..a, hinge a x * φ'' x) = 0 := by
    have heq : Set.EqOn (fun x => hinge a x * φ'' x) (fun _ => (0 : ℝ)) (Set.uIcc 0 a) := by
      intro x hx
      rw [Set.uIcc_of_le ha] at hx
      have hmax : max (x - a) 0 = 0 := max_eq_right (sub_nonpos.mpr hx.2)
      simp [hinge, hmax]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hlin : Set.EqOn (fun x => hinge a x * φ'' x) (fun x => (x - a) * φ'' x) (Set.uIcc a R) := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hmax : max (x - a) 0 = x - a := max_eq_left (sub_nonneg.mpr hx.1)
    simp [hinge, hmax]
  have hIBP :
      (∫ x in a..R, (x - a) * φ'' x) = φ a := by
    have hderiv : ∀ x ∈ Set.uIcc a R,
        HasDerivAt (fun y : ℝ => (y - a) * φ' y - φ y) ((x - a) * φ'' x) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id x).sub_const a
      have hmul := h1.mul (hφ' x hx)
      have hsub := hmul.sub (hφ x hx)
      convert hsub using 1
      ring
    have hint : IntervalIntegrable (fun x : ℝ => (x - a) * φ'' x) volume a R := by
      have hcont : ContinuousOn (fun x : ℝ => (x - a) * φ'' x) (Set.uIcc a R) :=
        (continuous_id.sub continuous_const).continuousOn.mul hφ''_cont
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hR0, hR1]
    ring
  have hint1 : IntervalIntegrable (fun x => hinge a x * φ'' x) volume 0 a := by
    have heq : Set.EqOn (fun _ => (0 : ℝ)) (fun x => hinge a x * φ'' x) (Set.uIcc 0 a) := by
      intro x hx
      rw [Set.uIcc_of_le ha] at hx
      simp [hinge, max_eq_right (sub_nonpos.mpr hx.2)]
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr (heq.mono Set.uIoc_subset_uIcc)
  have hint2 : IntervalIntegrable (fun x => hinge a x * φ'' x) volume a R := by
    have hcont : ContinuousOn (fun x => (x - a) * φ'' x) (Set.uIcc a R) :=
      (continuous_id.sub continuous_const).continuousOn.mul hφ''_cont
    exact hcont.intervalIntegrable.congr (hlin.symm.mono Set.uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero, zero_add,
      intervalIntegral.integral_congr hlin, hIBP]

/-- Weak second-derivative identity for the full staircase potential `ℱ_N`:
    `∫₀ᴿ ℱ_N(x) φ''(x) dx = ∑_{n=1}^N w(n) φ(n) = ⟨ℱ_N'', φ⟩`. -/
theorem staircasePotential_weak_second_deriv (w : ℕ → ℝ) (N : ℕ) {R : ℝ}
    (hRN : (N : ℝ) ≤ R) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.uIcc (0 : ℝ) R))
    (hR0 : φ R = 0) (hR1 : φ' R = 0) :
    (∫ x in (0 : ℝ)..R, staircasePotential w N x * φ'' x) = diracCombPairing w N φ := by
  have hsum : (fun x => staircasePotential w N x * φ'' x) =
      fun x => ∑ n ∈ Finset.Icc 1 N, w n * (hinge (n : ℝ) x * φ'' x) := by
    ext x
    unfold staircasePotential
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hint_term : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun x => w n * (hinge (n : ℝ) x * φ'' x)) volume 0 R := by
    intro n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnR : (n : ℝ) ≤ R := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hRN
    have hcont : ContinuousOn (fun x => hinge (n : ℝ) x * φ'' x) (Set.uIcc 0 R) :=
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn.mul hφ''_cont
    exact (hcont.intervalIntegrable).const_mul (w n)
  rw [hsum, intervalIntegral.integral_finsetSum hint_term]
  unfold diracCombPairing
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR : (n : ℝ) ≤ R := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hRN
  have hsub : Set.uIcc (n : ℝ) R ⊆ Set.uIcc (0 : ℝ) R := by
    rw [Set.uIcc_of_le hnR, Set.uIcc_of_le (le_trans hn0 hnR)]
    exact Set.Icc_subset_Icc_left hn0
  rw [intervalIntegral.integral_const_mul,
      hinge_weak_second_deriv hn0 hnR (fun x hx => hφ x (hsub hx))
        (fun x hx => hφ' x (hsub hx)) (hφ''_cont.mono hsub) hR0 hR1]

/-! ## 2. Log-Scale Dirac Comb & Mellin–Laplace Thermodynamic Moments -/

/-- Log-scale atomic pairing `∑_{n=1}^N Λ(n) ψ(log n)`. -/
def logPrimeCombPairing (N : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ψ (Real.log (n : ℝ))

/-- Pairing `μ_{Λ,N}` against the exponential test function `x ↦ e^{-β x}`
    yields the truncated logarithmic derivative `∑_{n=1}^N Λ(n) n^{-β}`. -/
theorem logPrimeComb_exp_eq_dirichlet (N : ℕ) (β : ℝ) :
    logPrimeCombPairing N (fun x => Real.exp (-β * x)) =
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-β) := by
  unfold logPrimeCombPairing
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1
  dsimp only
  rw [Real.rpow_def_of_pos hn_pos (-β), mul_comm (-β) (Real.log (n : ℝ))]

/-- Pairing `μ_{Λ,N}` against `x ↦ x e^{-β x}` yields the positive truncated
    Gibbs susceptibility `∑_{n=1}^N Λ(n) (log n) n^{-β} ≥ 0`. -/
theorem logPrimeComb_susceptibility_nonneg (N : ℕ) (β : ℝ) :
    0 ≤ logPrimeCombPairing N (fun x => x * Real.exp (-β * x)) := by
  unfold logPrimeCombPairing
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Real.log_nonneg hn1) (Real.exp_pos _).le)

/-! ## 3. Drazin Radical as Finite-Order `δ₀^{(j)}` Jet Pairing -/

/-- `k`-jet pairing at `0` evaluating a nilpotent radical `N` (`N^k = 0`) against
    a formal sequence `c : ℕ → ℚ`: `⟨∑_{j<k} (-1)^j c_j δ₀^{(j)}, N⟩ = ∑_{j<k} c_j N^j`. -/
def nilpotentJetPairing {A : Type*} [Ring A] [Algebra ℚ A]
    (c : ℕ → ℚ) (N : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, algebraMap ℚ A (c j) * N ^ j

/-- On the nilpotent Drazin radical `N^k = 0`, `nilpotentExprel` and `nilpotentBernoulli`
    are inverse `k`-jet pairings, and `nilpotentTodd - nilpotentBernoulli = N` (`k ≥ 2`). -/
theorem nilpotent_jet_drazin_correspondence {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 2 ≤ k) (hN : N ^ k = 0) :
    InfoGeometry.Modular.nilpotentBernoulli N k * InfoGeometry.Modular.nilpotentExprel N k = 1 ∧
      InfoGeometry.Modular.nilpotentExprel N k * InfoGeometry.Modular.nilpotentBernoulli N k = 1 ∧
      InfoGeometry.Modular.nilpotentTodd N k - InfoGeometry.Modular.nilpotentBernoulli N k = N :=
  ⟨InfoGeometry.Modular.nilpotentBernoulli_mul_exprel N (by omega) hN,
    InfoGeometry.Modular.nilpotentExprel_mul_bernoulli N (by omega) hN,
    InfoGeometry.Modular.nilpotentTodd_sub_bernoulli N hk⟩

/-! ## 4. Weil-Type Convolution Positivity on the Log-Prime Dirac Comb -/

/-- Finite-mode quadratic form `∑_{m,n ∈ Icc 1 N} w(m) w(n) ⟨f_m, f_n⟩`
    generalizing Weil convolution positivity `(f * f̃)(log m - log n)` on the prime comb. -/
theorem atomic_comb_gram_nonneg (w : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) :
    0 ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (w m * f m) * (w n * f n) := by
  have hsq :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (w m * f m) * (w n * f n)) =
        (∑ m ∈ Finset.Icc 1 N, w m * f m) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [hsq]
  exact sq_nonneg _

/-- Positive pairing of the von Mangoldt Dirac comb against any squared test function
    `|g(log n)|² ≥ 0`. -/
theorem vonMangoldt_comb_sq_nonneg (N : ℕ) (g : ℝ → ℝ) :
    0 ≤ logPrimeCombPairing N (fun x => (g x) ^ 2) := by
  unfold logPrimeCombPairing
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

end

end InfoGeometry.Canonical.PrimeDistributionalFunctionalAnalysis
