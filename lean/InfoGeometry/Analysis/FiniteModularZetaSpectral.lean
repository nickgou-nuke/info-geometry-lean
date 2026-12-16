/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Modular Determinant Cancellation, Higher Spectral Zeta Moments, and Logit–Modular Legendre Duality

This module formalizes Archetype 3:

1. **Noncommutative Matrix Determinant Cancellation (`Matrix n n R`)**:
   - Under `D * Di = 1` and `D * B + B * D = 0`, `(1 - B).det = (1 + B).det`
     (`det_one_sub_eq_det_one_add`) and `((1 - B) * Ri).det = 1` (`modularRatio_det_one`).
   - Under `B ^ 2 + D ^ 2 = 1`, `(D ^ 2).det = (1 + B).det ^ 2` (`det_sq_antibalance_eq`),
     and over `ℝ` with `C = (2 : ℝ)⁻¹ • (1 + B)`, `(D ^ 2).det = (4 : ℝ) ^ Fintype.card n * (C.det) ^ 2`.
2. **Real Spectral Zeta Second Derivative & Reciprocal Pairing**:
   - `spectralZeta lam s := ∑ i, Real.exp (-s * Real.log (lam i))`
   - `hasDerivAt_spectralZeta` at arbitrary `s : ℝ`, first derivative at `0` (`-∑ i, Real.log (lam i)`),
     and second derivative at `0` (`hasDerivAt_spectralZeta_deriv_zero : HasDerivAt (deriv (spectralZeta lam)) (∑ i, (Real.log (lam i)) ^ 2) 0`,
     hence `spectralZeta_second_deriv_zero`).
   - Reciprocal pairing `Real.log x⁻¹ + Real.log x = 0` and `(Real.log x⁻¹)^2 + (Real.log x)^2 = 2 * (Real.log x)^2`.
3. **Exact Logit–Modular Legendre Duality**:
   For `b ∈ (-1, 1)`:
   - `logitEta b := (1 / 2) * Real.log ((1 + b) / (1 - b))`
   - `logitPhi b := ((1 + b) / 2) * Real.log ((1 + b) / 2) + ((1 - b) / 2) * Real.log ((1 - b) / 2)`
   - `modularBarrier η := Real.log (Real.cosh η) + Real.log 2`
   - Proves `Real.tanh (logitEta b) = b`, `HasDerivAt logitPhi (logitEta b) b`,
     `HasDerivAt modularBarrier (Real.tanh η) η`, `HasDerivAt logitEta (1 / (1 - b ^ 2)) b`,
     and exact Legendre transform `b * logitEta b - logitPhi b = modularBarrier (logitEta b)`.
-/

namespace InfoGeometry.Analysis.FiniteModularZetaSpectral

section MatrixDeterminantCancellation

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem det_one_sub_eq_det_one_add
    {B D Di : Matrix n n R}
    (hD : D * Di = 1) (hanti : D * B + B * D = 0) :
    (1 - B).det = (1 + B).det := by
  have hBD : D * B = -(B * D) := eq_neg_of_add_eq_zero_left hanti
  have hconj : D * (1 + B) * Di = 1 - B := by
    calc
      D * (1 + B) * Di = (D * 1 + D * B) * Di := by rw [mul_add, add_mul]
      _ = (D - B * D) * Di := by rw [mul_one, hBD, ← sub_eq_add_neg]
      _ = D * Di - B * (D * Di) := by rw [sub_mul, mul_assoc]
      _ = 1 - B := by rw [hD, mul_one]
  have hdetD : D.det * Di.det = 1 := by
    rw [← Matrix.det_mul, hD, Matrix.det_one]
  calc
    (1 - B).det = (D * (1 + B) * Di).det := by rw [hconj]
    _ = D.det * (1 + B).det * Di.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (D.det * Di.det) * (1 + B).det := by ring
    _ = (1 + B).det := by rw [hdetD, one_mul]

/-- **Modular determinant cancellation**: whenever `D` is invertible, anti-commutes with `B`,
and `Ri` is a right inverse of `1 + B`, the modular ratio `(1 - B) * (1 + B)⁻¹` has determinant `1`. -/
theorem modularRatio_det_one
    {B D Di Ri : Matrix n n R}
    (hD : D * Di = 1) (hanti : D * B + B * D = 0) (hRi : (1 + B) * Ri = 1) :
    ((1 - B) * Ri).det = 1 := by
  rw [Matrix.det_mul, det_one_sub_eq_det_one_add hD hanti, ← Matrix.det_mul, hRi, Matrix.det_one]

/-- When `B² + D² = 1` and `D` is invertible and anticommutes with `B`,
`(D²) .det = (1 + B).det ^ 2`. -/
theorem det_sq_antibalance_eq
    {B D Di : Matrix n n R}
    (hD : D * Di = 1) (hanti : D * B + B * D = 0) (hsum : B ^ 2 + D ^ 2 = 1) :
    (D ^ 2).det = (1 + B).det ^ 2 := by
  have hfac : D ^ 2 = (1 - B) * (1 + B) := by
    have hD2 : D ^ 2 = 1 - B ^ 2 := eq_sub_of_add_eq' hsum
    rw [hD2, sq]
    noncomm_ring
  rw [hfac, Matrix.det_mul, det_one_sub_eq_det_one_add hD hanti, sq]

theorem det_sq_cutting_real_factor
    {B D Di : Matrix n n ℝ}
    (hD : D * Di = 1) (hanti : D * B + B * D = 0) (hsum : B ^ 2 + D ^ 2 = 1) :
    (D ^ 2).det = (4 : ℝ) ^ Fintype.card n * (((2 : ℝ)⁻¹ • (1 + B)).det) ^ 2 := by
  rw [det_sq_antibalance_eq hD hanti hsum]
  have hdetC : ((2 : ℝ)⁻¹ • (1 + B)).det = ((2 : ℝ)⁻¹) ^ Fintype.card n * (1 + B).det := by
    rw [Matrix.det_smul]
  rw [hdetC, mul_pow, pow_right_comm]
  have hpow : (4 : ℝ) ^ Fintype.card n * ((2 : ℝ)⁻¹ ^ 2) ^ Fintype.card n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (1 + B).det ^ 2 = 1 * (1 + B).det ^ 2 := (one_mul _).symm
    _ = ((4 : ℝ) ^ Fintype.card n * ((2 : ℝ)⁻¹ ^ 2) ^ Fintype.card n) * (1 + B).det ^ 2 := by
          rw [hpow]
    _ = (4 : ℝ) ^ Fintype.card n * (((2 : ℝ)⁻¹ ^ 2) ^ Fintype.card n * (1 + B).det ^ 2) := by
          ring

end MatrixDeterminantCancellation

section SpectralZetaMoments

open Finset

noncomputable section

/-- Single spectral zeta mode `exp (-s * log λ)`. -/
def zetaMode (lam : ℝ) (s : ℝ) : ℝ :=
  Real.exp (-s * Real.log lam)

/-- Finite spectral zeta function `ζ_λ(s) = ∑ i, exp (-s * log (λ i))`. -/
def spectralZeta {ι : Type*} [Fintype ι] (lam : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, zetaMode (lam i) s

theorem hasDerivAt_zetaMode (lam s : ℝ) :
    HasDerivAt (zetaMode lam) ((-Real.log lam) * zetaMode lam s) s := by
  dsimp only [zetaMode]
  have hlin : HasDerivAt (fun t : ℝ => -t * Real.log lam) (-Real.log lam) s := by
    have h0 : HasDerivAt (fun t : ℝ => t * (-Real.log lam)) (-Real.log lam) s := by
      simpa using (hasDerivAt_id s).mul_const (-Real.log lam)
    convert h0 using 1
    ext t
    ring
  convert hlin.exp using 1
  · ext t; simp only [zetaMode, neg_mul]
  · ring

theorem hasDerivAt_spectralZeta {ι : Type*} [Fintype ι] (lam : ι → ℝ) (s : ℝ) :
    HasDerivAt (spectralZeta lam) (∑ i, (-Real.log (lam i)) * zetaMode (lam i) s) s := by
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hasDerivAt_zetaMode (lam i) s
  have hfun : spectralZeta lam = ∑ i, fun t => zetaMode (lam i) t := by
    ext t
    simp [spectralZeta]
  rw [hfun]
  exact hsum

theorem deriv_spectralZeta_eq {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    deriv (spectralZeta lam) = fun s => ∑ i, (-Real.log (lam i)) * zetaMode (lam i) s := by
  ext s
  exact (hasDerivAt_spectralZeta lam s).deriv

theorem hasDerivAt_spectralZeta_zero {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    HasDerivAt (spectralZeta lam) (-∑ i, Real.log (lam i)) 0 := by
  have h := hasDerivAt_spectralZeta lam 0
  have heval : (∑ i, (-Real.log (lam i)) * zetaMode (lam i) 0) = -∑ i, Real.log (lam i) := by
    simp [zetaMode, Finset.sum_neg_distrib]
  rwa [heval] at h

/-- Second derivative of the spectral zeta function at `s = 0` equals `∑ i, (log λ_i)²`. -/
theorem hasDerivAt_deriv_spectralZeta_zero {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    HasDerivAt (deriv (spectralZeta lam)) (∑ i, (Real.log (lam i)) ^ 2) 0 := by
  rw [deriv_spectralZeta_eq]
  have hterm : ∀ i : ι,
      HasDerivAt (fun t => (-Real.log (lam i)) * zetaMode (lam i) t)
        ((-Real.log (lam i)) * ((-Real.log (lam i)) * zetaMode (lam i) 0)) 0 :=
    fun i => (hasDerivAt_zetaMode (lam i) 0).const_mul (-Real.log (lam i))
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
  have heval : (∑ i, (-Real.log (lam i)) * ((-Real.log (lam i)) * zetaMode (lam i) 0)) =
      ∑ i, (Real.log (lam i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zetaMode, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_mul_neg, sq]
  have hfun : (fun s => ∑ i, (-Real.log (lam i)) * zetaMode (lam i) s) =
      (∑ i, fun t => (-Real.log (lam i)) * zetaMode (lam i) t) := by
    ext s
    simp
  rw [hfun, ← heval]
  exact hsum

theorem spectralZeta_second_deriv_zero {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    deriv (deriv (spectralZeta lam)) 0 = ∑ i, (Real.log (lam i)) ^ 2 :=
  (hasDerivAt_deriv_spectralZeta_zero lam).deriv

theorem reciprocal_pair_log_cancel (x : ℝ) :
    Real.log x⁻¹ + Real.log x = 0 := by
  rw [Real.log_inv]
  ring

theorem reciprocal_pair_log_sq_double (x : ℝ) :
    (Real.log x⁻¹) ^ 2 + (Real.log x) ^ 2 = 2 * (Real.log x) ^ 2 := by
  rw [Real.log_inv]
  ring

end

end SpectralZetaMoments

section LegendreDuality

noncomputable section

/-- Logit / modular coordinate `η(b) = (1/2) log ((1 + b) / (1 - b))` for `b ∈ (-1, 1)`. -/
def logitEta (b : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + b) / (1 - b))

/-- Binary logit entropy potential `Φ(b) = ((1+b)/2) log((1+b)/2) + ((1-b)/2) log((1-b)/2)`. -/
def logitPhi (b : ℝ) : ℝ :=
  ((1 + b) / 2) * Real.log ((1 + b) / 2) + ((1 - b) / 2) * Real.log ((1 - b) / 2)

/-- Modular barrier potential `Φ_mod(η) = log (cosh η) + log 2` (Legendre dual of `Φ`). -/
def modularBarrier (η : ℝ) : ℝ :=
  Real.log (Real.cosh η) + Real.log 2

theorem tanh_logitEta {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    Real.tanh (logitEta b) = b := by
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := by linarith
  have hdiv : 0 < (1 + b) / (1 - b) := div_pos hp hm
  have hexp : Real.exp (Real.log ((1 + b) / (1 - b))) = (1 + b) / (1 - b) :=
    Real.exp_log hdiv
  have hcosh_eq : Real.exp (logitEta b) ^ 2 = (1 + b) / (1 - b) := by
    dsimp only [logitEta]
    rw [← Real.exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ) * (1 / 2 * Real.log ((1 + b) / (1 - b))) = Real.log ((1 + b) / (1 - b)) by
      push_cast; ring]
    exact hexp
  have hexp_pos : 0 < Real.exp (logitEta b) := Real.exp_pos _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hmul :
      ((Real.exp (logitEta b) - (Real.exp (logitEta b))⁻¹) / 2) /
        ((Real.exp (logitEta b) + (Real.exp (logitEta b))⁻¹) / 2) =
      (Real.exp (logitEta b) ^ 2 - 1) / (Real.exp (logitEta b) ^ 2 + 1) := by
    field_simp [ne_of_gt hexp_pos]
  rw [hmul, hcosh_eq]
  field_simp [ne_of_gt hm]
  ring

theorem cosh_logitEta {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    Real.cosh (logitEta b) = 1 / Real.sqrt (1 - b ^ 2) := by
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := by linarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have hsq : (1 - Real.tanh (logitEta b) ^ 2) * Real.cosh (logitEta b) ^ 2 = 1 := by
    have hc : Real.cosh (logitEta b) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid : Real.cosh (logitEta b) ^ 2 - Real.sinh (logitEta b) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    field_simp [hc]
    linarith [hid]
  rw [tanh_logitEta hb1 hb2] at hsq
  have hc_pos : 0 < Real.cosh (logitEta b) := Real.cosh_pos _
  have hc_sq : Real.cosh (logitEta b) ^ 2 = 1 / (1 - b ^ 2) := by
    field_simp [ne_of_gt h1b2]
    linarith [hsq]
  calc
    Real.cosh (logitEta b) = Real.sqrt (Real.cosh (logitEta b) ^ 2) :=
      (Real.sqrt_sq (le_of_lt hc_pos)).symm
    _ = Real.sqrt (1 / (1 - b ^ 2)) := by rw [hc_sq]
    _ = 1 / Real.sqrt (1 - b ^ 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem hasDerivAt_logitPhi {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    HasDerivAt logitPhi (logitEta b) b := by
  have hp : 0 < (1 + b) / 2 := by linarith
  have hm : 0 < (1 - b) / 2 := by linarith
  have h1p : HasDerivAt (fun t : ℝ => 1 + t) 1 b := by
    convert (hasDerivAt_const b (1 : ℝ)).add (hasDerivAt_id b) using 1
    · ext t; simp
    · norm_num
  have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) b := by
    convert (hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b) using 1
    · ext t; simp
    · norm_num
  have hu1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) b := h1p.div_const 2
  have hu2 : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) b := h1m.div_const 2
  have hlog1 : HasDerivAt (fun t => Real.log ((1 + t) / 2)) ((1 / 2) / ((1 + b) / 2)) b :=
    hu1.log (ne_of_gt hp)
  have hlog2 : HasDerivAt (fun t => Real.log ((1 - t) / 2)) ((-1 / 2) / ((1 - b) / 2)) b :=
    hu2.log (ne_of_gt hm)
  have hmul1 := hu1.mul hlog1
  have hmul2 := hu2.mul hlog2
  have hadd := hmul1.add hmul2
  have hquot : ((1 + b) / 2) / ((1 - b) / 2) = (1 + b) / (1 - b) := by
    field_simp [ne_of_gt hm]
  have hc1 : (1 + b) / 2 * (1 / 2 / ((1 + b) / 2)) = 1 / 2 := mul_div_cancel₀ _ (ne_of_gt hp)
  have hc2 : (1 - b) / 2 * (-1 / 2 / ((1 - b) / 2)) = -1 / 2 := mul_div_cancel₀ _ (ne_of_gt hm)
  convert hadd using 1
  · ext t; simp [logitPhi]
  · rw [hc1, hc2]
    dsimp only [logitEta]
    rw [← hquot, Real.log_div (ne_of_gt hp) (ne_of_gt hm)]
    ring

theorem hasDerivAt_modularBarrier (η : ℝ) :
    HasDerivAt modularBarrier (Real.tanh η) η := by
  have hc : Real.cosh η ≠ 0 := ne_of_gt (Real.cosh_pos η)
  have hlog : HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.sinh η / Real.cosh η) η :=
    (Real.hasDerivAt_cosh η).log hc
  have hadd := hlog.add (hasDerivAt_const η (Real.log 2))
  convert hadd using 1
  · ext t; simp [modularBarrier]
  · rw [add_zero, Real.tanh_eq_sinh_div_cosh]

/-- **Exact Legendre duality**: `b * η(b) - Φ(b) = Φ_mod(η(b))` for all `b ∈ (-1, 1)`. -/
theorem legendre_duality_logit_modular {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    b * logitEta b - logitPhi b = modularBarrier (logitEta b) := by
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := by linarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  rw [modularBarrier, cosh_logitEta hb1 hb2, one_div, Real.log_inv, Real.log_sqrt (le_of_lt h1b2)]
  have h1b2_fac : 1 - b ^ 2 = (1 + b) * (1 - b) := by ring
  rw [h1b2_fac, Real.log_mul (ne_of_gt hp) (ne_of_gt hm)]
  dsimp only [logitEta, logitPhi]
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hm), Real.log_div (ne_of_gt hp) (by norm_num),
    Real.log_div (ne_of_gt hm) (by norm_num)]
  ring

theorem hasDerivAt_logitEta {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    HasDerivAt logitEta (1 / (1 - b ^ 2)) b := by
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := by linarith
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 b := by
    convert (hasDerivAt_const b (1 : ℝ)).add (hasDerivAt_id b) using 1
    · ext t; simp
    · norm_num
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) b := by
    convert (hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b) using 1
    · ext t; simp
    · norm_num
  have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - b) - (1 + b) * (-1)) / (1 - b) ^ 2) b := by
    convert hnum.div hden (ne_of_gt hm) using 1
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
      (((1 * (1 - b) - (1 + b) * (-1)) / (1 - b) ^ 2) / ((1 + b) / (1 - b))) b :=
    hdiv.log (ne_of_gt (div_pos hp hm))
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  have h1b2 : 1 - b ^ 2 ≠ 0 := by nlinarith
  convert hmul using 1
  · ext t; simp [logitEta]
  · field_simp [ne_of_gt hp, ne_of_gt hm, h1b2]
    ring

end

end LegendreDuality

end InfoGeometry.Analysis.FiniteModularZetaSpectral
