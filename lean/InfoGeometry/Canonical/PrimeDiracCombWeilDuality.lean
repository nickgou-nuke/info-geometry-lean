/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace InfoGeometry.Canonical.PrimeDiracCombWeilDuality

noncomputable section

/-! ## 1. Log-Prime Dirac Comb `μ_{Λ, N}` & Unconditional Pointwise-Square Positivity -/

/-- Finite von Mangoldt Dirac comb `<μ_{Λ, N}, φ> = ∑_{1 ≤ n ≤ N} Λ(n) φ(log n)` on log-scale. -/
def primeLogCombPairing (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))

/-- Pairing `μ_{Λ, N}` with `u ↦ e^{-β u}` recovers the truncated Dirichlet energy `-ζ'_N(β)/ζ_N(β)`. -/
theorem primeLogCombPairing_exp_neg (N : ℕ) (β : ℝ) :
    primeLogCombPairing N (fun u => Real.exp (-β * u)) =
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-β) := by
  unfold primeLogCombPairing
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega))
  have hexp : Real.exp (-β * Real.log (n : ℝ)) = (n : ℝ) ^ (-β) := by
    rw [Real.rpow_def_of_pos hn_pos (-β)]
    congr 1
    ring
  dsimp only
  rw [hexp]

/-- Bernstein / Gibbs pointwise-square positivity: because `Λ(n) ≥ 0`, `<μ_{Λ, N}, h²> ≥ 0`
    holds unconditionally for every real test function `h` (in particular Laplace sums). -/
theorem primeLogCombPairing_sq_nonneg (N : ℕ) (h : ℝ → ℝ) :
    0 ≤ primeLogCombPairing N (fun u => (h u) ^ 2) := by
  unfold primeLogCombPairing
  refine Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

/-! ## 2. Distributional Green's Identities: Hinge Hessian & Critical-Line Helmholtz Kernel -/

/-- Distributional identity `(d²/dx²)(x - a)₊ = δ_a`: integrating `(x - a)₊` against `φ''`
    on `[0, R]` (`0 ≤ a ≤ R`, `φ(R) = φ'(R) = 0`) extracts the point evaluation `φ(a)`. -/
theorem hinge_greens_second_deriv
    {φ φ' φ'' : ℝ → ℝ} {a R : ℝ}
    (ha0 : 0 ≤ a) (haR : a ≤ R)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : Continuous φ'')
    (hR0 : φ R = 0) (hR1 : φ' R = 0) :
    (∫ x in (0 : ℝ)..R, max (x - a) 0 * φ'' x) = φ a := by
  have hcont : Continuous (fun x : ℝ => max (x - a) 0 * φ'' x) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul hφ''_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a R)]
  have hleft : (∫ x in (0 : ℝ)..a, max (x - a) 0 * φ'' x) = 0 := by
    have hcongr :
        (∫ x in (0 : ℝ)..a, max (x - a) 0 * φ'' x) = ∫ _x in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ha0] at hx
      rw [max_eq_right (sub_nonpos.mpr hx.2), zero_mul]
    rw [hcongr]
    simp
  have hright : (∫ x in a..R, max (x - a) 0 * φ'' x) = φ a := by
    have hcongr :
        (∫ x in a..R, max (x - a) 0 * φ'' x) = ∫ x in a..R, (x - a) * φ'' x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le haR] at hx
      rw [max_eq_left (sub_nonneg.mpr hx.1)]
    rw [hcongr]
    have hFTC : ∀ x ∈ Set.uIcc a R,
        HasDerivAt (fun t : ℝ => (t - a) * φ' t - φ t) ((x - a) * φ'' x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => t - a) 1 x := by
        simpa using (hasDerivAt_id x).sub_const a
      exact ((hd1.mul (hφ' x)).fun_sub (hφ x)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ => (x - a) * φ'' x) MeasureTheory.volume a R :=
      ((continuous_id.sub continuous_const).mul hφ''_cont).intervalIntegrable a R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hint, hR0, hR1]
    ring
  rw [hleft, hright, zero_add]

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have hsum : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := funext fun x => Finset.sum_apply x s f
      rw [← hsum]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hcongr :
        (∫ x in a..b, ∑ j ∈ insert i s, f j x) =
          ∫ x in a..b, f i x + ∑ j ∈ s, f j x :=
      intervalIntegral.integral_congr fun x _ => Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add h1 h2,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Distributional Hessian identity `ℱ_N'' = ∑_{1 ≤ n ≤ N} Λ(n) δ_n` for the piecewise-linear
    Chebyshev potential `ℱ_N(x) = ∑_{1 ≤ n ≤ N} Λ(n) (x - n)₊`. -/
theorem mangoldt_potential_distributional_hessian
    (N : ℕ) {φ φ' φ'' : ℝ → ℝ} {R : ℝ}
    (hNR : (N : ℝ) ≤ R)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : Continuous φ'')
    (hR0 : φ R = 0) (hR1 : φ' R = 0) :
    (∫ x in (0 : ℝ)..R,
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0) *
          φ'' x) =
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * φ (n : ℝ) := by
  have hrew :
      (∫ x in (0 : ℝ)..R,
          (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0) *
            φ'' x) =
        ∫ x in (0 : ℝ)..R,
          ∑ n ∈ Finset.Icc 1 N,
            ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0 * φ'' x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  rw [hrew, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnR : (n : ℝ) ≤ R := le_trans (Nat.cast_le.mpr hn'.2) hNR
    rw [intervalIntegral.integral_const_mul,
        hinge_greens_second_deriv hn0 hnR hφ hφ' hφ''_cont hR0 hR1]
  · intro n _
    exact (continuous_const.mul
      (((continuous_id.sub continuous_const).max continuous_const).mul hφ''_cont)).intervalIntegrable
      0 R

/-- Critical-line smoothed Mangoldt kernel `κ̃(u - a) = e^{-(u - a)/2} (e^{u - a} - 1)₊ = 2 sinh((u - a)/2)₊`. -/
def criticalHelmholtzKernel (a u : ℝ) : ℝ :=
  Real.exp (-(u - a) / 2) * max (Real.exp (u - a) - 1) 0

/-- Self-adjoint Helmholtz Green's identity `((d²/du² - 1/4) κ̃_a, ψ) = ψ(a)`:
    shifting `S(e^u)` by `e^{-u/2}` converts `S` into the `(d²/du² - 1/4)⁻¹` potential of `μ̃_Λ`. -/
theorem criticalHelmholtzKernel_greens_identity
    {ψ ψ' ψ'' : ℝ → ℝ} {a U : ℝ}
    (ha0 : 0 ≤ a) (haU : a ≤ U)
    (hψ : ∀ u, HasDerivAt ψ (ψ' u) u)
    (hψ' : ∀ u, HasDerivAt ψ' (ψ'' u) u)
    (hψ_cont : Continuous ψ)
    (hψ''_cont : Continuous ψ'')
    (hU0 : ψ U = 0) (hU1 : ψ' U = 0) :
    (∫ u in (0 : ℝ)..U, criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) = ψ a := by
  have hker_cont : Continuous (criticalHelmholtzKernel a) := by
    unfold criticalHelmholtzKernel
    exact (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg.div_const 2)).mul
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub continuous_const).max
        continuous_const)
  have hcont : Continuous (fun u : ℝ => criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) :=
    hker_cont.mul (hψ''_cont.sub (continuous_const.mul hψ_cont))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a U)]
  have hleft :
      (∫ u in (0 : ℝ)..a, criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) = 0 := by
    have hcongr :
        (∫ u in (0 : ℝ)..a, criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) =
          ∫ _u in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha0] at hu
      have hexp_le : Real.exp (u - a) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_strictMono.monotone (sub_nonpos.mpr hu.2)
      unfold criticalHelmholtzKernel
      rw [max_eq_right (sub_nonpos.mpr hexp_le), mul_zero, zero_mul]
    rw [hcongr]
    simp
  have hright :
      (∫ u in a..U, criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) = ψ a := by
    let g : ℝ → ℝ := fun u => Real.exp ((u - a) / 2) - Real.exp (-(u - a) / 2)
    let g' : ℝ → ℝ := fun u => (Real.exp ((u - a) / 2) + Real.exp (-(u - a) / 2)) / 2
    have hcongr :
        (∫ u in a..U, criticalHelmholtzKernel a u * (ψ'' u - (1 / 4) * ψ u)) =
          ∫ u in a..U, g u * (ψ'' u - (1 / 4) * ψ u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le haU] at hu
      have hexp_ge : 1 ≤ Real.exp (u - a) := by
        simpa only [Real.exp_zero] using Real.exp_strictMono.monotone (sub_nonneg.mpr hu.1)
      unfold criticalHelmholtzKernel
      rw [max_eq_left (sub_nonneg.mpr hexp_ge)]
      dsimp only [g]
      have hadd : Real.exp (-(u - a) / 2) * Real.exp (u - a) = Real.exp ((u - a) / 2) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc
        Real.exp (-(u - a) / 2) * (Real.exp (u - a) - 1) * (ψ'' u - (1 / 4) * ψ u)
            = (Real.exp (-(u - a) / 2) * Real.exp (u - a) - Real.exp (-(u - a) / 2)) *
                (ψ'' u - (1 / 4) * ψ u) := by ring
        _ = (Real.exp ((u - a) / 2) - Real.exp (-(u - a) / 2)) * (ψ'' u - (1 / 4) * ψ u) := by
              rw [hadd]
    rw [hcongr]
    have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
      intro u
      have hp : HasDerivAt (fun t : ℝ => (t - a) / 2) (1 / 2) u :=
        ((hasDerivAt_id u).sub_const a).div_const 2
      have hm : HasDerivAt (fun t : ℝ => -(t - a) / 2) (-1 / 2) u :=
        (((hasDerivAt_id u).sub_const a).fun_neg.div_const 2).congr_deriv (by ring)
      have h1 : HasDerivAt (fun t : ℝ => Real.exp ((t - a) / 2))
          (Real.exp ((u - a) / 2) * (1 / 2)) u :=
        hp.exp
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t - a) / 2))
          (Real.exp (-(u - a) / 2) * (-1 / 2)) u :=
        hm.exp
      exact (h1.fun_sub h2).congr_deriv (by dsimp only [g']; ring)
    have hg'_deriv : ∀ u, HasDerivAt g' ((1 / 4) * g u) u := by
      intro u
      have hp : HasDerivAt (fun t : ℝ => (t - a) / 2) (1 / 2) u :=
        ((hasDerivAt_id u).sub_const a).div_const 2
      have hm : HasDerivAt (fun t : ℝ => -(t - a) / 2) (-1 / 2) u :=
        (((hasDerivAt_id u).sub_const a).fun_neg.div_const 2).congr_deriv (by ring)
      have h1 : HasDerivAt (fun t : ℝ => Real.exp ((t - a) / 2))
          (Real.exp ((u - a) / 2) * (1 / 2)) u :=
        hp.exp
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t - a) / 2))
          (Real.exp (-(u - a) / 2) * (-1 / 2)) u :=
        hm.exp
      exact ((h1.fun_add h2).div_const 2).congr_deriv (by dsimp only [g]; ring)
    have hWronskian : ∀ u ∈ Set.uIcc a U,
        HasDerivAt (fun t : ℝ => g t * ψ' t - g' t * ψ t)
          (g u * (ψ'' u - (1 / 4) * ψ u)) u := by
      intro u _
      exact (((hg_deriv u).mul (hψ' u)).fun_sub ((hg'_deriv u).mul (hψ u))).congr_deriv (by ring)
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 2)).sub
        (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg.div_const 2))
    have hint : IntervalIntegrable (fun u : ℝ => g u * (ψ'' u - (1 / 4) * ψ u))
        MeasureTheory.volume a U :=
      (hg_cont.mul (hψ''_cont.sub (continuous_const.mul hψ_cont))).intervalIntegrable a U
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hWronskian hint, hU0, hU1]
    have hga : g a = 0 := by
      dsimp only [g]
      rw [sub_self, zero_div, neg_zero, zero_div, sub_self]
    have hg'a : g' a = 1 := by
      dsimp only [g']
      rw [sub_self, zero_div, neg_zero, zero_div, Real.exp_zero]
      ring
    rw [hga, hg'a]
    ring
  rw [hleft, hright, zero_add]

/-! ## 3. Operator-Valued `δ₀^{(j)}` Jet Distribution on the Nilpotent Drazin Radical -/

/-- Pairing of the operator-valued point distribution `∑_{j < k} ((-1)^j / j!) N^j Q ⊗ δ₀^{(j)}`
    with a smooth function having `0`-jet `jet j = (-1)^j <δ₀^{(j)}, f> = f^{(j)}(0)`. -/
def diracRadicalJetPairing {A : Type*} [Ring A] [Algebra ℚ A]
    (N Q : A) (k : ℕ) (jet : ℕ → ℚ) : A :=
  (∑ j ∈ Finset.range k, algebraMap ℚ A (jet j / (j.factorial : ℚ)) * N ^ j) * Q

/-- Leibniz rule for `<δ₀^{(m)}, f · g>` in terms of `0`-jets `(f · g)^{(m)}(0)`. -/
def leibnizJetMul (f g : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * f i * g (m - i)

private lemma sum_triangle_jet {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (k : ℕ) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k - i), F i j) =
      ∑ m ∈ Finset.range k, ∑ i ∈ Finset.range (m + 1), F i (m - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun m => ∑ i ∈ Finset.range (m + 1), F i (m - i)) k, ← ih]
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (k + 1 - i), F i j) k]
    have hlast : (∑ j ∈ Finset.range (k + 1 - k), F k j) = F k (k - k) := by
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub, Finset.sum_range_one, Nat.sub_self]
    rw [hlast, Finset.sum_range_succ (fun i => F i (k - i)) k, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hsplit : k + 1 - i = (k - i) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]

/-- The `δ₀^{(j)}` radical jet pairing is an exact multiplicative homomorphism with respect to
    Leibniz jet multiplication on any nilpotent Drazin radical (`N^k = 0`, `Q² = Q`, `NQ = QN = N`). -/
theorem diracRadicalJetPairing_leibniz_hom
    {A : Type*} [Ring A] [Algebra ℚ A]
    {N Q : A} {k : ℕ} (hQ : Q * Q = Q) (hNQ : N * Q = N) (hQN : Q * N = N) (hNk : N ^ k = 0)
    (f g : ℕ → ℚ) :
    diracRadicalJetPairing N Q k (leibnizJetMul f g) =
      diracRadicalJetPairing N Q k f * diracRadicalJetPairing N Q k g := by
  unfold diracRadicalJetPairing
  have hcomm_QN : Commute Q N := show Q * N = N * Q by rw [hQN, hNQ]
  have hQ_comm_sum :
      Q * (∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) =
        (∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) * Q := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      Q * (algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j)
          = (Q * algebraMap ℚ A (g j / (j.factorial : ℚ))) * N ^ j := by rw [mul_assoc]
      _ = (algebraMap ℚ A (g j / (j.factorial : ℚ)) * Q) * N ^ j := by rw [Algebra.commutes]
      _ = algebraMap ℚ A (g j / (j.factorial : ℚ)) * (Q * N ^ j) := by rw [mul_assoc]
      _ = (algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) * Q := by
            rw [(hcomm_QN.pow_right j).eq, ← mul_assoc]
  have hQ_collapse :
      ((∑ i ∈ Finset.range k, algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) * Q) *
          ((∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) * Q) =
        ((∑ i ∈ Finset.range k, algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
          (∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j)) * Q := by
    calc
      ((∑ i ∈ Finset.range k, algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) * Q) *
          ((∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) * Q)
          = (∑ i ∈ Finset.range k, algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
              ((Q * ∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) *
                Q) := by simp only [mul_assoc]
      _ = (∑ i ∈ Finset.range k, algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
              ((∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) *
                (Q * Q)) := by rw [hQ_comm_sum]; simp only [mul_assoc]
      _ = _ := by rw [hQ]; simp only [mul_assoc]
  rw [hQ_collapse]
  congr 1
  rw [Finset.sum_mul]
  have houter :
      (∑ i ∈ Finset.range k,
          (algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
            ∑ j ∈ Finset.range k, algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j) =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k - i),
          algebraMap ℚ A ((f i / (i.factorial : ℚ)) * (g j / (j.factorial : ℚ))) * N ^ (i + j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hterm :
        (∑ j ∈ Finset.range k,
            (algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
              (algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j)) =
          ∑ j ∈ Finset.range k,
            algebraMap ℚ A ((f i / (i.factorial : ℚ)) * (g j / (j.factorial : ℚ))) *
              N ^ (i + j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (algebraMap ℚ A (f i / (i.factorial : ℚ)) * N ^ i) *
            (algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ j)
            = algebraMap ℚ A (f i / (i.factorial : ℚ)) *
                ((N ^ i * algebraMap ℚ A (g j / (j.factorial : ℚ))) * N ^ j) := by
                  simp only [mul_assoc]
        _ = algebraMap ℚ A (f i / (i.factorial : ℚ)) *
                ((algebraMap ℚ A (g j / (j.factorial : ℚ)) * N ^ i) * N ^ j) := by
                  rw [Algebra.commutes _ (N ^ i)]
        _ = (algebraMap ℚ A (f i / (i.factorial : ℚ)) *
                algebraMap ℚ A (g j / (j.factorial : ℚ))) * (N ^ i * N ^ j) := by
                  simp only [mul_assoc]
        _ = _ := by rw [← map_mul, ← pow_add]
    rw [hterm]
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le k i)) ?_).symm
    intro j _ hnot
    have hkj : k ≤ i + j := by
      have := Finset.mem_range.not.mp hnot
      omega
    have hpow0 : N ^ (i + j) = 0 := by
      rw [← Nat.add_sub_of_le hkj, pow_add, hNk, zero_mul]
    rw [hpow0, mul_zero]
  rw [houter, sum_triangle_jet
      (fun i j => algebraMap ℚ A ((f i / (i.factorial : ℚ)) * (g j / (j.factorial : ℚ))) *
        N ^ (i + j)) k]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hrat :
      leibnizJetMul f g m / (m.factorial : ℚ) =
        ∑ i ∈ Finset.range (m + 1),
          (f i / (i.factorial : ℚ)) * (g (m - i) / ((m - i).factorial : ℚ)) := by
    unfold leibnizJetMul
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hnat : ((m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ)) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
    have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : ((m - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply div_eq_of_eq_mul hfm
    rw [← hnat]
    calc
      (m.choose i : ℚ) * f i * g (m - i)
          = (m.choose i : ℚ) * ((f i / (i.factorial : ℚ)) * (i.factorial : ℚ)) *
              ((g (m - i) / ((m - i).factorial : ℚ)) * ((m - i).factorial : ℚ)) := by
                rw [div_mul_cancel₀ _ hfi, div_mul_cancel₀ _ hfj]
      _ = (f i / (i.factorial : ℚ)) * (g (m - i) / ((m - i).factorial : ℚ)) *
            ((m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ)) := by ring
  rw [hrat, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-! ## 4. Bochner–Weil Convolution-Square Spectral Positivity & Critical-Line Criterion -/

/-- Bilateral Laplace/Mellin transform `Φ_{f * f̃}(s) = Φ_f(s) · conj(Φ_f(1 - conj s))`
    of a convolution-square test function `(f * f̃)(u) = ∫ f(u + v) conj(f(v)) dv`. -/
def weilConvSquareSpectral (Φ : ℂ → ℂ) (s : ℂ) : ℂ :=
  Φ s * star (Φ (1 - star s))

/-- On the critical line `Re(s) = 1/2`, every convolution-square test transform is purely real
    and nonnegative: `Φ_{f * f̃}(1/2 + it) = |Φ_f(1/2 + it)|² ≥ 0`. -/
theorem weilConvSquareSpectral_criticalLine_nonneg (Φ : ℂ → ℂ) {s : ℂ} (hs : s.re = 1 / 2) :
    0 ≤ (weilConvSquareSpectral Φ s).re ∧ (weilConvSquareSpectral Φ s).im = 0 := by
  have hrefl : 1 - star s = s := by
    apply Complex.ext
    · simp; linarith
    · simp
  unfold weilConvSquareSpectral
  rw [hrefl]
  refine ⟨?_, ?_⟩
  · have hre : (Φ s * star (Φ s)).re = (Φ s).re ^ 2 + (Φ s).im ^ 2 := by simp; ring
    rw [hre]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · simp; ring

/-- Algebraic core of Weil's Positivity Criterion:
    a spectral point `ρ ∈ ℂ` satisfies `Re(Φ_{f * f̃}(ρ)) ≥ 0` across all linear spectral test
    factors `Φ(s) = s - c` if and only if `ρ` lies on the critical line `Re(ρ) = 1/2`. -/
theorem weilConvSquareSpectral_nonneg_iff_criticalLine (ρ : ℂ) :
    (∀ c : ℂ, 0 ≤ (weilConvSquareSpectral (fun s => s - c) ρ).re) ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have hmid := h ((1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ))
    unfold weilConvSquareSpectral at hmid
    have hval :
        ((ρ - ((1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ))) *
          star ((1 - star ρ) - ((1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ)))).re =
        -(ρ.re - 1 / 2) ^ 2 := by
      simp
      ring
    rw [hval] at hmid
    nlinarith [sq_nonneg (ρ.re - 1 / 2)]
  · intro hρ c
    exact (weilConvSquareSpectral_criticalLine_nonneg (fun s => s - c) hρ).1

end

end InfoGeometry.Canonical.PrimeDiracCombWeilDuality
