/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace InfoGeometry.Modular.ExprelDrazinTodd

noncomputable section

/-! ## 1. Real Analytic `exprel`, Duhamel Integral, Global Positivity, & Todd Function -/

/-- Analytic modular regularization `exprel(x) = (e^x - 1)/x` with removable value `1` at `0`. -/
def exprelReal (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

@[simp] theorem exprelReal_zero : exprelReal 0 = 1 := by simp [exprelReal]

/-- Fundamental algebraic identity `x * exprel(x) = e^x - 1`, valid across `x = 0`. -/
theorem mul_exprelReal (x : ℝ) : x * exprelReal x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprelReal, if_neg hx, mul_div_cancel₀ _ hx]

/-- Integral representation `exprel(x) = ∫₀¹ e^{t x} dt` via native Mathlib FTC. -/
theorem exprelReal_eq_integral (x : ℝ) :
    exprelReal x = ∫ t in (0 : ℝ)..1, Real.exp (t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp [exprelReal]
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * x) / x) (Real.exp (t * x)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s * x) (1 * x) t :=
        (hasDerivAt_id t).mul_const x
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * (1 * x)) t :=
        h1.exp
      have h3 := h2.div_const x
      have hcancel : (Real.exp (t * x) * (1 * x)) / x = Real.exp (t * x) := by
        rw [one_mul]
        exact mul_div_cancel_right₀ (Real.exp (t * x)) hx
      rwa [hcancel] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (t * x))
        MeasureTheory.volume 0 1 :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, exprelReal, if_neg hx]
    simp [sub_div]

/-- Strict positivity `exprel(x) > 0` across the entire real modular spectrum `ℝ`. -/
theorem exprelReal_pos (x : ℝ) : 0 < exprelReal x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hexp : Real.exp x < 1 := by
      simpa only [Real.exp_zero] using Real.exp_strictMono hx
    rw [exprelReal, if_neg (ne_of_lt hx)]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hexp) hx
  · simp
  · have hexp : 1 < Real.exp x := by
      simpa only [Real.exp_zero] using Real.exp_strictMono hx
    rw [exprelReal, if_neg (ne_of_gt hx)]
    exact div_pos (sub_pos.mpr hexp) hx

theorem exprelReal_neg (x : ℝ) : exprelReal (-x) = Real.exp (-x) * exprelReal x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [exprelReal, if_neg hnx, exprelReal, if_neg hx]
    have hmul : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hx]
    linarith [hmul]

/-- Inverse `dexp` / Bernoulli response `dexp⁻¹(x) = exprel(x)⁻¹` on `ℝ`. -/
def dexpInvReal (x : ℝ) : ℝ := (exprelReal x)⁻¹

/-- Real Todd characteristic function `Td(x) = e^x * exprel(x)⁻¹` on `ℝ`. -/
def toddReal (x : ℝ) : ℝ := Real.exp x * dexpInvReal x

@[simp] theorem dexpInvReal_zero : dexpInvReal 0 = 1 := by simp [dexpInvReal]
@[simp] theorem toddReal_zero : toddReal 0 = 1 := by simp [toddReal]

/-- Reflection law `Td(x) = dexp⁻¹(-x)` connecting left and right trivializations. -/
theorem toddReal_eq_dexpInvReal_neg (x : ℝ) : toddReal x = dexpInvReal (-x) := by
  unfold toddReal dexpInvReal
  rw [exprelReal_neg, mul_inv_rev, Real.exp_neg, inv_inv, mul_comm]

/-- Universal Todd–Bernoulli defect `Td(x) - exprel(x)⁻¹ = x` for all `x ∈ ℝ`. -/
theorem toddReal_sub_dexpInvReal (x : ℝ) : toddReal x - dexpInvReal x = x := by
  unfold toddReal dexpInvReal
  have hne : exprelReal x ≠ 0 := ne_of_gt (exprelReal_pos x)
  calc
    Real.exp x * (exprelReal x)⁻¹ - (exprelReal x)⁻¹
        = (Real.exp x - 1) * (exprelReal x)⁻¹ := by ring
    _ = (x * exprelReal x) * (exprelReal x)⁻¹ := by rw [← mul_exprelReal]
    _ = x := mul_inv_cancel_right₀ hne x

/-! ## 2. Noncommutative Certified Drazin (Index ≤ 1) `exprel`–`dexp⁻¹`–`Td` Algebra -/

/-- Certified index-≤-1 Drazin (group-inverse) modular datum in any associative ring `R`. -/
structure CertifiedModularDrazin (R : Type*) [Ring R] where
  G : R
  GD : R
  expG : R
  comm_GD : G * GD = GD * G
  drazin_G : G * GD * G = G
  drazin_GD : GD * G * GD = GD
  comm_exp : G * expG = expG * G
  comm_GD_exp : GD * expG = expG * GD
  exp_on_ker : expG * (1 - G * GD) = 1 - G * GD

namespace CertifiedModularDrazin

variable {R : Type*} [Ring R] (d : CertifiedModularDrazin R)

/-- Preserved zero-frequency Drazin projector `Q = I - G G^D`. -/
def kerProj : R := 1 - d.G * d.GD

/-- Exact Drazin form `exprel(G) = G^D (e^G - I) + Q`. -/
def drazinExprel : R := d.GD * (d.expG - 1) + d.kerProj

theorem kerProj_idempotent : d.kerProj * d.kerProj = d.kerProj := by
  unfold kerProj
  calc
    (1 - d.G * d.GD) * (1 - d.G * d.GD)
        = 1 - d.G * d.GD - d.G * d.GD + (d.G * d.GD * d.G) * d.GD := by noncomm_ring
    _ = 1 - d.G * d.GD := by rw [d.drazin_G]; noncomm_ring

theorem mul_kerProj_zero : d.G * d.kerProj = 0 := by
  unfold kerProj
  calc
    d.G * (1 - d.G * d.GD) = d.G - d.G * (d.G * d.GD) := by noncomm_ring
    _ = d.G - d.G * (d.GD * d.G) := by rw [d.comm_GD]
    _ = d.G - (d.G * d.GD * d.G) := by rw [mul_assoc]
    _ = 0 := by rw [d.drazin_G, sub_self]

theorem kerProj_mul_zero : d.kerProj * d.G = 0 := by
  unfold kerProj
  calc
    (1 - d.G * d.GD) * d.G = d.G - (d.G * d.GD * d.G) := by noncomm_ring
    _ = 0 := by rw [d.drazin_G, sub_self]

theorem gd_mul_kerProj_zero : d.GD * d.kerProj = 0 := by
  unfold kerProj
  calc
    d.GD * (1 - d.G * d.GD) = d.GD - (d.GD * d.G * d.GD) := by noncomm_ring
    _ = 0 := by rw [d.drazin_GD, sub_self]

theorem kerProj_mul_gd_zero : d.kerProj * d.GD = 0 := by
  unfold kerProj
  rw [d.comm_GD]
  calc
    (1 - d.GD * d.G) * d.GD = d.GD - (d.GD * d.G * d.GD) := by noncomm_ring
    _ = 0 := by rw [d.drazin_GD, sub_self]

lemma exp_sub_one_mul_kerProj : (d.expG - 1) * d.kerProj = 0 := by
  unfold kerProj
  calc
    (d.expG - 1) * (1 - d.G * d.GD)
        = d.expG * (1 - d.G * d.GD) - (1 - d.G * d.GD) := by noncomm_ring
    _ = 0 := by rw [d.exp_on_ker, sub_self]

/-- `drazinExprel` acts as the exact identity on the zero-frequency radical `Q`. -/
theorem drazinExprel_mul_kerProj : d.drazinExprel * d.kerProj = d.kerProj := by
  unfold drazinExprel
  calc
    (d.GD * (d.expG - 1) + d.kerProj) * d.kerProj
        = d.GD * ((d.expG - 1) * d.kerProj) + d.kerProj * d.kerProj := by noncomm_ring
    _ = d.kerProj := by
          rw [d.exp_sub_one_mul_kerProj, mul_zero, zero_add, d.kerProj_idempotent]

/-- Fundamental regularized generator equation `G * exprel(G) = e^G - I`. -/
theorem mul_drazinExprel : d.G * d.drazinExprel = d.expG - 1 := by
  unfold drazinExprel
  have hcommP : (d.G * d.GD) * d.expG = d.expG * (d.G * d.GD) := by
    calc
      (d.G * d.GD) * d.expG = d.G * (d.GD * d.expG) := by noncomm_ring
      _ = d.G * (d.expG * d.GD) := by rw [d.comm_GD_exp]
      _ = (d.G * d.expG) * d.GD := by noncomm_ring
      _ = (d.expG * d.G) * d.GD := by rw [d.comm_exp]
      _ = d.expG * (d.G * d.GD) := by noncomm_ring
  calc
    d.G * (d.GD * (d.expG - 1) + d.kerProj)
        = (d.G * d.GD) * (d.expG - 1) + d.G * d.kerProj := by noncomm_ring
    _ = (d.expG - 1) * (d.G * d.GD) := by
          rw [d.mul_kerProj_zero, add_zero, mul_sub, sub_mul, hcommP, mul_one, one_mul]
    _ = (d.expG - 1) - (d.expG - 1) * d.kerProj := by unfold kerProj; noncomm_ring
    _ = d.expG - 1 := by rw [d.exp_sub_one_mul_kerProj, sub_zero]

/-- Exact Drazin form of `exprel(G)⁻¹ = G W + Q` for an active-sector inverse `W = (e^G - I)^D`. -/
def drazinDexpInv (W : R) : R := d.G * W + d.kerProj

/-- Exact Drazin–Todd operator `Td(G) = e^G * exprel(G)⁻¹`. -/
def drazinTodd (W : R) : R := d.expG * d.drazinDexpInv W

/-- Certified two-sided inversion `exprel(G) * (G W + Q) = I` and `(G W + Q) * exprel(G) = I`. -/
theorem drazinExprel_mul_drazinDexpInv (W : R)
    (hWL : (d.expG - 1) * W = d.G * d.GD) :
    d.drazinExprel * d.drazinDexpInv W = 1 := by
  unfold drazinExprel drazinDexpInv
  have hcomm1 : (d.expG - 1) * d.G = d.G * (d.expG - 1) := by
    rw [sub_mul, mul_sub, d.comm_exp, one_mul, mul_one]
  calc
    (d.GD * (d.expG - 1) + d.kerProj) * (d.G * W + d.kerProj)
        = d.GD * ((d.expG - 1) * d.G) * W + d.GD * ((d.expG - 1) * d.kerProj) +
            (d.kerProj * d.G) * W + d.kerProj * d.kerProj := by noncomm_ring
    _ = (d.GD * d.G) * ((d.expG - 1) * W) + d.kerProj := by
          rw [hcomm1, d.exp_sub_one_mul_kerProj, d.kerProj_mul_zero, d.kerProj_idempotent]
          noncomm_ring
    _ = (d.G * d.GD * d.G) * d.GD + (1 - d.G * d.GD) := by
          rw [← d.comm_GD, hWL]; unfold kerProj; noncomm_ring
    _ = 1 := by rw [d.drazin_G]; noncomm_ring

theorem drazinDexpInv_mul_drazinExprel (W : R)
    (hWR : W * (d.expG - 1) = d.G * d.GD) (hWQ : W * d.kerProj = 0) :
    d.drazinDexpInv W * d.drazinExprel = 1 := by
  unfold drazinExprel drazinDexpInv
  have hcomm2 : d.GD * (d.expG - 1) = (d.expG - 1) * d.GD := by
    rw [mul_sub, sub_mul, d.comm_GD_exp, mul_one, one_mul]
  have hGGD : d.G * (d.G * d.GD) = d.G := by
    rw [d.comm_GD]
    calc
      d.G * (d.GD * d.G) = d.G * d.GD * d.G := by noncomm_ring
      _ = d.G := d.drazin_G
  calc
    (d.G * W + d.kerProj) * (d.GD * (d.expG - 1) + d.kerProj)
        = d.G * W * (d.GD * (d.expG - 1)) + d.G * (W * d.kerProj) +
            (d.kerProj * d.GD) * (d.expG - 1) + d.kerProj * d.kerProj := by noncomm_ring
    _ = d.G * (W * (d.expG - 1)) * d.GD + d.kerProj := by
          rw [hcomm2, hWQ, d.kerProj_mul_gd_zero, d.kerProj_idempotent]
          noncomm_ring
    _ = (d.G * (d.G * d.GD)) * d.GD + (1 - d.G * d.GD) := by
          rw [hWR]; unfold kerProj; noncomm_ring
    _ = 1 := by rw [hGGD]; noncomm_ring

/-- Drazin–Todd decomposition `Td(G) = e^G G W + Q` and algebraic defect `Td(G) - exprel(G)⁻¹ = G`. -/
theorem drazinTodd_eq_and_sub (W : R)
    (hWL : (d.expG - 1) * W = d.G * d.GD) :
    d.drazinTodd W = d.expG * d.G * W + d.kerProj ∧
      d.drazinTodd W - d.drazinDexpInv W = d.G := by
  refine ⟨?_, ?_⟩
  · unfold drazinTodd drazinDexpInv kerProj
    calc
      d.expG * (d.G * W + (1 - d.G * d.GD))
          = d.expG * d.G * W + d.expG * (1 - d.G * d.GD) := by noncomm_ring
      _ = d.expG * d.G * W + (1 - d.G * d.GD) := by rw [d.exp_on_ker]
  · unfold drazinTodd drazinDexpInv
    have hcomm1 : (d.expG - 1) * d.G = d.G * (d.expG - 1) := by
      rw [sub_mul, mul_sub, d.comm_exp, one_mul, mul_one]
    calc
      d.expG * (d.G * W + d.kerProj) - (d.G * W + d.kerProj)
          = ((d.expG - 1) * d.G) * W + (d.expG - 1) * d.kerProj := by noncomm_ring
      _ = d.G * ((d.expG - 1) * W) := by
            rw [hcomm1, d.exp_sub_one_mul_kerProj, add_zero]; noncomm_ring
      _ = d.G * (d.GD * d.G) := by rw [hWL, d.comm_GD]
      _ = d.G := by
            calc
              d.G * (d.GD * d.G) = d.G * d.GD * d.G := by noncomm_ring
              _ = d.G := d.drazin_G

end CertifiedModularDrazin

/-! ## 3. Kubo–Mori Logarithmic-Mean Susceptibility & Left/Right Entropy-Hessian Dualization -/

/-- Spectral Kubo–Mori logarithmic-mean kernel `K(p, q) = q * exprel(log p - log q)`. -/
def kuboMoriKernel (p q : ℝ) : ℝ :=
  q * exprelReal (Real.log p - Real.log q)

@[simp] theorem kuboMoriKernel_self (p : ℝ) : kuboMoriKernel p p = p := by
  simp [kuboMoriKernel]

theorem kuboMoriKernel_eq_logMean {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    kuboMoriKernel p q = (p - q) / (Real.log p - Real.log q) := by
  have hlog_ne : Real.log p - Real.log q ≠ 0 := by
    intro h
    exact hne (Real.log_injOn_pos hp hq (sub_eq_zero.mp h))
  unfold kuboMoriKernel
  rw [exprelReal, if_neg hlog_ne, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  field_simp [ne_of_gt hq, hlog_ne]

/-- Exact left/right entropy-Hessian dualization (valid everywhere on `(0, ∞)²`, including `p = q`):
    `K(p, q)⁻¹ = exprel(log p - log q)⁻¹ q⁻¹ = Td(log p - log q) p⁻¹`. -/
theorem kuboMoriKernel_inv_bernoulli_todd {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (kuboMoriKernel p q)⁻¹ = dexpInvReal (Real.log p - Real.log q) * q⁻¹ ∧
      dexpInvReal (Real.log p - Real.log q) * q⁻¹ =
        toddReal (Real.log p - Real.log q) * p⁻¹ := by
  refine ⟨?_, ?_⟩
  · unfold kuboMoriKernel dexpInvReal
    rw [mul_inv_rev]
  · unfold toddReal
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
    field_simp [ne_of_gt hp, ne_of_gt hq]

/-! ## 4. Formal Power Series Bridge to Native Mathlib `bernoulliPowerSeries` & Todd -/

/-- Formal `exprel` power series `∑_{n ≥ 0} X^n / (n + 1)!` in `A⟦X⟧`. -/
def exprelPowerSeries (A : Type*) [Field A] [CharZero A] : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.exp A)

/-- Formal Todd characteristic power series `Td(X) = X / (1 - e^{-X})`, realized natively
    by Mathlib's positive-`B₁` series `bernoulli'PowerSeries`. -/
def toddPowerSeries (A : Type*) [Field A] [CharZero A] : PowerSeries A :=
  bernoulli'PowerSeries A

lemma powerSeries_X_mul_cancel {R : Type*} [Semiring R] {φ ψ : PowerSeries R}
    (h : PowerSeries.X * φ = PowerSeries.X * ψ) : φ = ψ := by
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congr_arg (PowerSeries.coeff (n + 1)) h

theorem X_mul_exprelPowerSeries (A : Type*) [Field A] [CharZero A] :
    PowerSeries.X * exprelPowerSeries A = PowerSeries.exp A - 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, exprelPowerSeries, PowerSeries.coeff_mk,
        map_sub, PowerSeries.coeff_one]
    simp

/-- Formal inversion `dexp⁻¹(X) * exprel(X) = 1` in `A⟦X⟧`. -/
theorem bernoulliPowerSeries_mul_exprelPowerSeries (A : Type*) [Field A] [CharZero A] :
    bernoulliPowerSeries A * exprelPowerSeries A = 1 := by
  apply powerSeries_X_mul_cancel
  calc
    PowerSeries.X * (bernoulliPowerSeries A * exprelPowerSeries A)
        = bernoulliPowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by ring
    _ = bernoulliPowerSeries A * (PowerSeries.exp A - 1) := by rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * 1 := by rw [bernoulliPowerSeries_mul_exp_sub_one, mul_one]

/-- Formal Todd product `Td(X) * exprel(X) = exp(X)` in `A⟦X⟧`. -/
theorem toddPowerSeries_mul_exprelPowerSeries (A : Type*) [Field A] [CharZero A] :
    toddPowerSeries A * exprelPowerSeries A = PowerSeries.exp A := by
  apply powerSeries_X_mul_cancel
  calc
    PowerSeries.X * (toddPowerSeries A * exprelPowerSeries A)
        = bernoulli'PowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by
            unfold toddPowerSeries; ring
    _ = bernoulli'PowerSeries A * (PowerSeries.exp A - 1) := by rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * PowerSeries.exp A := bernoulli'PowerSeries_mul_exp_sub_one A

/-- §5 Boxed Power-Series Theorem: `Td(X) = exp(X) * exprel(X)⁻¹` and `Td(X) - exprel(X)⁻¹ = X`. -/
theorem toddPowerSeries_correspondence (A : Type*) [Field A] [CharZero A] :
    toddPowerSeries A = PowerSeries.exp A * bernoulliPowerSeries A ∧
      toddPowerSeries A - bernoulliPowerSeries A = PowerSeries.X := by
  have hinv := bernoulliPowerSeries_mul_exprelPowerSeries A
  have htodd := toddPowerSeries_mul_exprelPowerSeries A
  have h1 : toddPowerSeries A = PowerSeries.exp A * bernoulliPowerSeries A := by
    calc
      toddPowerSeries A
          = toddPowerSeries A * (bernoulliPowerSeries A * exprelPowerSeries A) := by
              rw [hinv, mul_one]
      _ = (toddPowerSeries A * exprelPowerSeries A) * bernoulliPowerSeries A := by ring
      _ = PowerSeries.exp A * bernoulliPowerSeries A := by rw [htodd]
  refine ⟨h1, ?_⟩
  calc
    toddPowerSeries A - bernoulliPowerSeries A
        = (PowerSeries.exp A - 1) * bernoulliPowerSeries A := by rw [h1]; ring
    _ = (PowerSeries.X * exprelPowerSeries A) * bernoulliPowerSeries A := by
          rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * (bernoulliPowerSeries A * exprelPowerSeries A) := by ring
    _ = PowerSeries.X := by rw [hinv, mul_one]

/-! ## 5. Arithmetic Bost–Connes Prime-Mode Realization of `dexp⁻¹` and `Td` -/

/-- On a prime mode `p > 1` at inverse temperature `β > 0`, `Td(β log p) / (β log p)`
    is the exact local Riemann zeta Euler factor `(1 - p^{-β})⁻¹`. -/
theorem toddReal_prime_eulerFactor {x β : ℝ} (hx : 1 < x) (hβ : 0 < β) :
    toddReal (β * Real.log x) / (β * Real.log x) = (1 - x ^ (-β))⁻¹ := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hg : 0 < β * Real.log x := mul_pos hβ (Real.log_pos hx)
  have hg_ne : β * Real.log x ≠ 0 := ne_of_gt hg
  have hexp_pos : 1 < Real.exp (β * Real.log x) := by
    simpa only [Real.exp_zero] using Real.exp_strictMono hg
  have hexp_sub_ne : Real.exp (β * Real.log x) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hexp_pos)
  have hrpow_neg : x ^ (-β) = Real.exp (-(β * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0 (-β)]
    congr 1; ring
  have hprod : Real.exp (β * Real.log x) * Real.exp (-(β * Real.log x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hone_sub_ne : 1 - Real.exp (-(β * Real.log x)) ≠ 0 := by
    intro h0
    have heq : Real.exp (-(β * Real.log x)) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, mul_one] at hprod
    exact hexp_sub_ne (sub_eq_zero.mpr hprod)
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  dsimp only [toddReal, dexpInvReal]
  unfold exprelReal
  simp only [hg_ne, neg_ne_zero.mpr hg_ne, ↓reduceIte, hrpow_neg]
  field_simp [hg_ne, hexp_sub_ne, hone_sub_ne, hlog_ne]
  have hdiff : Real.exp (β * Real.log x) * (1 - Real.exp (-(β * Real.log x))) =
      Real.exp (β * Real.log x) - 1 := by
    rw [mul_sub, mul_one, hprod]
  nlinarith [hdiff]

/-- Finite-register prime-Hamiltonian Todd determinant equals the truncated zeta Euler product. -/
theorem finset_prod_toddReal_prime_euler (P : Finset ℕ) (β : ℝ)
    (hP : ∀ p ∈ P, 1 < p) (hβ : 0 < β) :
    (∏ p ∈ P, toddReal (β * Real.log (p : ℝ)) / (β * Real.log (p : ℝ))) =
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-β))⁻¹ := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hP p hp
  exact toddReal_prime_eulerFactor hp1 hβ

end

end InfoGeometry.Modular.ExprelDrazinTodd
