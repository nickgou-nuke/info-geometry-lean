/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace ArithmeticLengthSpectrum

open scoped BigOperators

/-- Prime-power logarithmic length `ℓ_{p,m} = m * log p`. -/
def primePowerLength (p m : ℕ) : ℝ :=
  (m : ℝ) * Real.log (p : ℝ)

@[simp]
theorem primePowerLength_zero (p : ℕ) : primePowerLength p 0 = 0 := by
  simp [primePowerLength]

@[simp]
theorem primePowerLength_one (p : ℕ) : primePowerLength p 1 = Real.log (p : ℝ) := by
  simp [primePowerLength]

theorem primePowerLength_add (p m₁ m₂ : ℕ) :
    primePowerLength p (m₁ + m₂) = primePowerLength p m₁ + primePowerLength p m₂ := by
  simp [primePowerLength, Nat.cast_add, add_mul]

theorem primePowerLength_mul (p m k : ℕ) :
    primePowerLength p (m * k) = (k : ℝ) * primePowerLength p m := by
  simp [primePowerLength, Nat.cast_mul]
  ring

theorem primePowerLength_pos {p m : ℕ} (hp : 1 < p) (hm : 0 < m) :
    0 < primePowerLength p m := by
  unfold primePowerLength
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  exact mul_pos hm' (Real.log_pos hp')

theorem exp_neg_mul_primePowerLength {p m : ℕ} (hp : 0 < p) (σ : ℝ) :
    Real.exp (-σ * primePowerLength p m) = (p : ℝ) ^ (-(σ * (m : ℝ))) := by
  unfold primePowerLength
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [Real.rpow_def_of_pos hp0]
  congr 1
  ring

/-- For a prime `p` and `m ≥ 1`, the von Mangoldt function equals the fundamental length `ℓ_{p,1}`. -/
theorem vonMangoldt_prime_pow_eq_length {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ArithmeticFunction.vonMangoldt (p ^ m) = primePowerLength p 1 := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, primePowerLength_one]

/-- Galois-weighted spectral trace contribution `Λ(p^m) * χ(p^m)`. -/
def galoisWeightedMoment (p m : ℕ) (χ : ℕ → ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt (p ^ m) : ℂ) * χ (p ^ m)

theorem galoisWeightedMoment_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (χ : ℕ → ℂ) :
    galoisWeightedMoment p m χ = (primePowerLength p 1 : ℂ) * χ (p ^ m) := by
  rw [galoisWeightedMoment, vonMangoldt_prime_pow_eq_length hp hm]

/-- Finite prime-power length-spectrum sum over `(p, m)` pairs. -/
def finiteLengthSpectrumSum (S : Finset (ℕ × ℕ)) (f : ℝ → ℂ) : ℂ :=
  ∑ pm ∈ S, f (primePowerLength pm.1 pm.2)

theorem finiteLengthSpectrumSum_singleton (p m : ℕ) (f : ℝ → ℂ) :
    finiteLengthSpectrumSum {(p, m)} f = f (primePowerLength p m) := by
  simp [finiteLengthSpectrumSum]

end ArithmeticLengthSpectrum
