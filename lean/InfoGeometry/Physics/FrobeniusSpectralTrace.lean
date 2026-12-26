/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.ArithmeticLengthSpectrum

set_option autoImplicit false

noncomputable section

namespace FrobeniusSpectralTrace

open Matrix
open scoped BigOperators

/-- Local round-trip Frobenius operator `T_p(s) = exp(-s * log p) • ρ(Frob_p)`. -/
def roundTripOp {n : ℕ} (p : ℕ) (s : ℂ) (frob : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) • frob

private lemma scalar_exp_nat_mul_neg (m : ℕ) (s : ℂ) (l : ℝ) :
    (m : ℂ) * (-s * (l : ℂ)) = -s * ((m : ℂ) * (l : ℂ)) := by
  ring

theorem roundTripOp_pow {n : ℕ} (p m : ℕ) (s : ℂ) (frob : Matrix (Fin n) (Fin n) ℂ) :
    (roundTripOp p s frob) ^ m =
      Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p m : ℂ)) • (frob ^ m) := by
  unfold roundTripOp
  rw [smul_pow, ← Complex.exp_nat_mul]
  congr 2
  simp only [ArithmeticLengthSpectrum.primePowerLength, Nat.cast_one, one_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  exact scalar_exp_nat_mul_neg m s (Real.log p)

theorem trace_roundTripOp_pow {n : ℕ} (p m : ℕ) (s : ℂ) (frob : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((roundTripOp p s frob) ^ m) =
      Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p m : ℂ)) *
        Matrix.trace (frob ^ m) := by
  rw [roundTripOp_pow, Matrix.trace_smul, smul_eq_mul]

/-- Determinant of `I - T_p(s)` for a diagonalized Frobenius spectrum `λ : Fin n → ℂ`. -/
theorem det_one_sub_roundTripOp_diag {n : ℕ} (p : ℕ) (s : ℂ) (lam : Fin n → ℂ) :
    Matrix.det ((1 : Matrix (Fin n) (Fin n) ℂ) - roundTripOp p s (Matrix.diagonal lam)) =
      ∏ i : Fin n, (1 - Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i) := by
  have hmat : (1 : Matrix (Fin n) (Fin n) ℂ) - roundTripOp p s (Matrix.diagonal lam) =
      Matrix.diagonal (fun i =>
        1 - Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [roundTripOp]
    · simp [roundTripOp, hij]
  rw [hmat, Matrix.det_diagonal]

/-- Each spectral channel `(1 - z_i)` satisfies `-log(1 - z_i) = ∑_{m≥1} z_i^m / m` for `‖z_i‖ < 1`. -/
theorem hasSum_neg_log_one_sub_channel {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
  simpa using Complex.hasSum_taylorSeries_neg_log' hz

/-- **Prime-power echo expansion for diagonalized Frobenius operator**:
    Summing `-log(1 - λ_i e^{-s log p})` over `i : Fin n` equals the `tsum` of
    `Tr(T_p(s)^{m+1}) / (m + 1)`. -/
theorem sum_neg_log_euler_channels_eq_tsum_trace {n : ℕ} (p : ℕ) (s : ℂ) (lam : Fin n → ℂ)
    (hnorm : ∀ i : Fin n,
      ‖Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i‖ < 1) :
    (∑ i : Fin n, -Complex.log
      (1 - Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ)) * lam i)) =
      ∑' m : ℕ, Matrix.trace ((roundTripOp p s (Matrix.diagonal lam)) ^ (m + 1)) /
        ((m + 1 : ℕ) : ℂ) := by
  let q := Complex.exp (-s * (ArithmeticLengthSpectrum.primePowerLength p 1 : ℂ))
  have hchan : ∀ i : Fin n,
      HasSum (fun m : ℕ => (q * lam i) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
        (-Complex.log (1 - q * lam i)) := fun i => hasSum_neg_log_one_sub_channel (hnorm i)
  have hsum := hasSum_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hchan i)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun m => ?_
  have hpow : (roundTripOp p s (Matrix.diagonal lam)) ^ (m + 1) =
      Matrix.diagonal (fun i => (q * lam i) ^ (m + 1)) := by
    rw [roundTripOp_pow]
    ext i j
    by_cases hij : i = j
    · subst hij
      dsimp only [q]
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_pow, mul_pow, ← Complex.exp_nat_mul]
      congr 2
      unfold ArithmeticLengthSpectrum.primePowerLength
      push_cast
      ring
    · rw [Matrix.diagonal_pow]
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
  rw [hpow, Matrix.trace_diagonal, Finset.sum_div]

end FrobeniusSpectralTrace
