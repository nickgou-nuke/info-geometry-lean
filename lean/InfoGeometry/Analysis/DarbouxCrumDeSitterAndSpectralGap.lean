/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Darboux–Crum Factorization and Scalar Modular-Gap Witnesses

This module formalizes two scalar/pointwise fragments from the
Scattering–Krein–Modular dossier:

1. **Exact Darboux–Crum intertwining factorization (Section 9)**:
   For `A_N f = ∂f + N tanh τ · f`, `A_N^* f = -∂f + N tanh τ · f`, and the
   Pöschl–Teller differential expression
   `H_N f = -∂²f - N (N + 1) sech² τ · f`, we prove for differentiable `f` and `f'`:
   * `A_N^* (A_N f) τ = H_N f τ + N^2 f τ`
   * `A_N (A_N^* f) τ = H_{N-1} f τ + N^2 f τ`

2. **Scalar modular-multiplier separation (Section 6)**:
   For `modularUpsilon λ = ((1 - λ)/(1 + λ))^2` (`modularUpsilon (exp x) = tanh(x/2)^2`):
   * `λ₁(n) = exp(1/(n+1))` lies in `[1, e]` while the scalar values
     `modularUpsilon (λ₁ n)` approach `0`.
   * `λ₂(n) = exp(n+1)` has unbounded values while
     `modularUpsilon (λ₂ n) ≥ tanh(1/2)^2`.

The factorization theorem is pointwise and assumes differentiability of `f` and
`f'` at the evaluation point. It does not prove a scattering/reflection
coefficient result or relate `N` to a spacetime dimension. The modular witnesses
are sequences of real numbers; this module does not construct an operator `Δ`
on a Hilbert space or prove operator-spectrum or operator-norm statements.
-/

namespace InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap

/-! ### 1. Pointwise Pöschl–Teller differential-expression factorization -/

/-- First-order Darboux operator `A_N f = f' + N tanh · f`. -/
noncomputable def darbouxA (N : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv f τ + N * Real.tanh τ * f τ

/-- Formal adjoint Darboux operator `A_N^* f = -f' + N tanh · f`. -/
noncomputable def darbouxAStar (N : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -deriv f τ + N * Real.tanh τ * f τ

/-- Pöschl–Teller Schrödinger operator `H_N f = -f'' - N(N+1) sech² · f`. -/
noncomputable def poschlTellerH (N : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -deriv (deriv f) τ - N * (N + 1) * (Real.cosh τ)⁻¹ ^ 2 * f τ

theorem tanh_sq_eq_one_sub_cosh_inv_sq (τ : ℝ) :
    Real.tanh τ ^ 2 = 1 - (Real.cosh τ)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hsq : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
  field_simp [hc]
  linarith

theorem hasDerivAt_tanh_real (τ : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh τ)⁻¹ ^ 2) τ := by
  have hdiv : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh τ * Real.cosh τ - Real.sinh τ * Real.sinh τ) / Real.cosh τ ^ 2) τ :=
    (Real.hasDerivAt_sinh τ).div (Real.hasDerivAt_cosh τ) (Real.cosh_pos τ).ne'
  have hfun : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have hc : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hsq : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
  field_simp [hc]
  linarith

private theorem hasDerivAt_N_tanh_mul (N : ℝ) {f : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f τ) :
    HasDerivAt (fun t => N * Real.tanh t * f t)
      (N * (Real.cosh τ)⁻¹ ^ 2 * f τ + N * Real.tanh τ * deriv f τ) τ :=
  ((hasDerivAt_tanh_real τ).const_mul N).mul hf.hasDerivAt

/-- Exact Darboux factorization `A_N^* A_N f = (H_N + N^2) f`. -/
theorem darboux_factor_left (N : ℝ) {f : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f τ) (hf' : DifferentiableAt ℝ (deriv f) τ) :
    darbouxAStar N (darbouxA N f) τ = poschlTellerH N f τ + N ^ 2 * f τ := by
  have hd : HasDerivAt (darbouxA N f)
      (deriv (deriv f) τ + (N * (Real.cosh τ)⁻¹ ^ 2 * f τ + N * Real.tanh τ * deriv f τ)) τ :=
    hf'.hasDerivAt.add (hasDerivAt_N_tanh_mul N hf)
  dsimp [darbouxAStar, poschlTellerH]
  rw [hd.deriv]
  dsimp [darbouxA]
  have ht := tanh_sq_eq_one_sub_cosh_inv_sq τ
  have hcalc : -(deriv (deriv f) τ +
        (N * (Real.cosh τ)⁻¹ ^ 2 * f τ + N * Real.tanh τ * deriv f τ)) +
      N * Real.tanh τ * (deriv f τ + N * Real.tanh τ * f τ) =
      -deriv (deriv f) τ - N * (Real.cosh τ)⁻¹ ^ 2 * f τ +
        N ^ 2 * (Real.tanh τ ^ 2) * f τ := by ring
  rw [hcalc, ht]
  ring

/-- Exact Darboux partner factorization `A_N A_N^* f = (H_{N-1} + N^2) f`. -/
theorem darboux_factor_right (N : ℝ) {f : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f τ) (hf' : DifferentiableAt ℝ (deriv f) τ) :
    darbouxA N (darbouxAStar N f) τ = poschlTellerH (N - 1) f τ + N ^ 2 * f τ := by
  have hd : HasDerivAt (darbouxAStar N f)
      (-deriv (deriv f) τ + (N * (Real.cosh τ)⁻¹ ^ 2 * f τ + N * Real.tanh τ * deriv f τ)) τ :=
    hf'.hasDerivAt.neg.add (hasDerivAt_N_tanh_mul N hf)
  dsimp [darbouxA, poschlTellerH]
  rw [hd.deriv]
  dsimp [darbouxAStar]
  have ht := tanh_sq_eq_one_sub_cosh_inv_sq τ
  have hcalc : -deriv (deriv f) τ +
        (N * (Real.cosh τ)⁻¹ ^ 2 * f τ + N * Real.tanh τ * deriv f τ) +
      N * Real.tanh τ * (-deriv f τ + N * Real.tanh τ * f τ) =
      -deriv (deriv f) τ + N * (Real.cosh τ)⁻¹ ^ 2 * f τ +
        N ^ 2 * (Real.tanh τ ^ 2) * f τ := by ring
  rw [hcalc, ht]
  ring

/-! ### 2. Modular spectral-gap separation witnesses -/

/-- Spectral multiplier `((1 - λ)/(1 + λ))^2` corresponding to `Υ = (P + Q - 1)^2`
when `Δ` acts by eigenvalue `λ`. -/
noncomputable def modularUpsilon (lam : ℝ) : ℝ := ((1 - lam) / (1 + lam)) ^ 2

theorem modularUpsilon_exp (x : ℝ) :
    modularUpsilon (Real.exp x) = Real.tanh (x / 2) ^ 2 := by
  dsimp [modularUpsilon]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos (x / 2)
  have hexp_sq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_neg : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  have hden1 : 1 + Real.exp x ≠ 0 := by positivity
  have hden2 : (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 ≠ 0 := by positivity
  rw [hexp_neg]
  have hratio : ((Real.exp (x / 2) - (Real.exp (x / 2))⁻¹) / 2) /
      ((Real.exp (x / 2) + (Real.exp (x / 2))⁻¹) / 2) =
      (Real.exp x - 1) / (Real.exp x + 1) := by
    rw [← hexp_sq]
    field_simp [hexp_pos.ne']
  rw [hratio]
  have hsq : ((1 - Real.exp x) / (1 + Real.exp x)) ^ 2 =
      ((Real.exp x - 1) / (Real.exp x + 1)) ^ 2 := by
    field_simp [hden1]
    ring
  exact hsq

/-- Witness 1: `λ₁(n) = exp(1/(n+1))`. Bounded in `[1, e]` with bounded inverse,
yet `modularUpsilon (λ₁ n)` approaches `0` (no spectral gap at `1`). -/
noncomputable def lamBoundedNoGap (n : ℕ) : ℝ := Real.exp (1 / ((n : ℝ) + 1))

theorem lamBoundedNoGap_bounds (n : ℕ) :
    1 ≤ lamBoundedNoGap n ∧ lamBoundedNoGap n ≤ Real.exp 1 := by
  dsimp [lamBoundedNoGap]
  have hn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact ⟨Real.one_le_exp hn, Real.exp_le_exp.mpr hle⟩

theorem modularUpsilon_lamBoundedNoGap_tendsto_zero :
    ∀ ε > 0, ∃ n : ℕ, modularUpsilon (lamBoundedNoGap n) < ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨max m 1, ?_⟩
  set k : ℕ := max m 1
  set u : ℝ := 1 / ((k : ℝ) + 1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_right m 1
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_pos.le
  have hexp_inv : 1 - u ≤ Real.exp (-u) := by
    linarith [Real.add_one_le_exp (-u)]
  have h1u_pos : 0 < 1 - u := by linarith
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ h1u_pos hexp_inv
  have hnum : Real.exp u - 1 ≤ u / (1 - u) := by
    have h1 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp [h1u_pos.ne']
      ring
    linarith
  have hden : 2 ≤ Real.exp u + 1 := by linarith
  have hratio_nonneg : 0 ≤ (Real.exp u - 1) / (Real.exp u + 1) :=
    div_nonneg (sub_nonneg.mpr hexp_ge1) (by positivity)
  have hratio_le : (Real.exp u - 1) / (Real.exp u + 1) ≤ u := by
    calc
      (Real.exp u - 1) / (Real.exp u + 1)
          ≤ (u / (1 - u)) / 2 := by
            exact div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = u / (2 * (1 - u)) := by rw [div_div, mul_comm (1 - u) 2]
      _ ≤ u / 1 := by
            refine div_le_div_of_nonneg_left hu_pos.le (by norm_num) ?_
            linarith
      _ = u := div_one u
  have hsq : modularUpsilon (lamBoundedNoGap k) ≤ u ^ 2 := by
    dsimp [modularUpsilon, lamBoundedNoGap]
    have heq : ((1 - Real.exp u) / (1 + Real.exp u)) ^ 2 =
        ((Real.exp u - 1) / (Real.exp u + 1)) ^ 2 := by
      have hne : 1 + Real.exp u ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [heq]
    nlinarith [sq_nonneg (u - (Real.exp u - 1) / (Real.exp u + 1))]
  have hu_le_one : u ≤ 1 := by linarith
  have hu2_le_u : u ^ 2 ≤ u := by nlinarith
  have hu_lt_hm : u ≤ 1 / ((m : ℝ) + 1) := by
    dsimp [u]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hmk : m ≤ k := le_max_left m 1
    exact_mod_cast Nat.add_le_add_right hmk 1
  exact lt_of_le_of_lt (hsq.trans (hu2_le_u.trans hu_lt_hm)) hm

/-- Witness 2: `λ₂(n) = exp(n+1)`. Maintains uniform gap `Υ ≥ tanh(1/2)^2`,
while `λ₂(n)` is unbounded above. -/
noncomputable def lamGappedUnbounded (n : ℕ) : ℝ := Real.exp ((n : ℝ) + 1)

theorem modularUpsilon_lamGappedUnbounded_ge (n : ℕ) :
    Real.tanh (1 / 2) ^ 2 ≤ modularUpsilon (lamGappedUnbounded n) := by
  rw [← modularUpsilon_exp 1]
  dsimp [modularUpsilon, lamGappedUnbounded]
  set e₁ : ℝ := Real.exp 1
  set e₂ : ℝ := Real.exp ((n : ℝ) + 1)
  have he₁_ge : 1 ≤ e₁ := Real.one_le_exp (by norm_num)
  have he₁_le : e₁ ≤ e₂ := Real.exp_le_exp.mpr (by linarith)
  have hdiff : 0 ≤ (e₂ - 1) / (e₂ + 1) - (e₁ - 1) / (e₁ + 1) := by
    have h1 : 0 < e₁ + 1 := by linarith
    have h2 : 0 < e₂ + 1 := by linarith
    have hid : (e₂ - 1) / (e₂ + 1) - (e₁ - 1) / (e₁ + 1) =
        2 * (e₂ - e₁) / ((e₂ + 1) * (e₁ + 1)) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he₁_le)) (mul_pos h2 h1).le
  have hnonneg : 0 ≤ (e₁ - 1) / (e₁ + 1) := div_nonneg (sub_nonneg.mpr he₁_ge) (by linarith)
  have hle : (e₁ - 1) / (e₁ + 1) ≤ (e₂ - 1) / (e₂ + 1) := sub_nonneg.mp hdiff
  have heq1 : ((1 - e₁) / (1 + e₁)) ^ 2 = ((e₁ - 1) / (e₁ + 1)) ^ 2 := by
    have hne : 1 + e₁ ≠ 0 := by linarith
    field_simp [hne]; ring
  have heq2 : ((1 - e₂) / (1 + e₂)) ^ 2 = ((e₂ - 1) / (e₂ + 1)) ^ 2 := by
    rw [show 1 - e₂ = -(e₂ - 1) by ring, add_comm 1 e₂, neg_div, neg_sq]
  rw [heq1, heq2]
  nlinarith

theorem lamGappedUnbounded_unbounded : ∀ M : ℝ, ∃ n : ℕ, M < lamGappedUnbounded n := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  dsimp [lamGappedUnbounded]
  have hle := Real.add_one_le_exp ((n : ℝ) + 1)
  linarith

end InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap
