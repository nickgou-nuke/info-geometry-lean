/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Operator436.QOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integer-valued derivations at the fiber q = 1

The target action of a polynomial is evaluation at one. The integer
codomain supplies the lower bound on every nonzero value of d(X).
The coprime family in the final theorem is chosen uniformly before d.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.FiberWronskian

open Polynomial QOperators

def LeibnizAtOne (d : ℤ[X] →+ ℤ) : Prop :=
  ∀ f g, d (f * g) = f.eval 1 * d g + g.eval 1 * d f

theorem map_one (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) : d 1 = 0 := by
  have h := hd 1 1
  simp only [mul_one, eval_one, one_mul] at h
  omega

theorem map_X_pow (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) (n : ℕ) :
    d (X ^ n) = (n : ℤ) * d X := by
  induction n with
  | zero => simp [map_one d hd]
  | succ n ih =>
    rw [pow_succ, hd, ih]
    simp only [eval_pow, eval_X, one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Twice the geometric-sum derivative avoids any division in the integers. -/
theorem twice_qInteger (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) (n : ℕ) :
    2 * d (qInteger n) = (n : ℤ) * ((n : ℤ) - 1) * d X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qInteger_succ, d.map_add, map_X_pow d hd]
    push_cast
    nlinarith

def wronskian (d : ℤ[X] →+ ℤ) (a b : ℕ) : ℤ :=
  (qInteger a).eval 1 * d (X ^ a * qInteger b) -
    (X ^ a * qInteger b).eval 1 * d (qInteger a)

theorem twice_wronskian (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) (a b : ℕ) :
    2 * wronskian d a b = (a : ℤ) * (b : ℤ) * (a + b : ℕ) * d X := by
  unfold wronskian
  rw [hd, map_X_pow d hd]
  simp only [eval_qInteger_one, eval_mul, eval_pow, eval_X, one_pow, one_mul]
  have ha := twice_qInteger d hd a
  have hb := twice_qInteger d hd b
  push_cast
  linear_combination (a : ℤ) * hb - (b : ℤ) * ha

/-- A nonzero Wronskian forces a nonzero integer tangent value. -/
theorem tangent_ne_zero (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) (a b : ℕ)
    (hw : wronskian d a b ≠ 0) : d X ≠ 0 := by
  intro hz
  have h := twice_wronskian d hd a b
  rw [hz, mul_zero] at h
  omega

/-- The integral lower bound holds before any asymptotic comparison. -/
theorem integral_lower_bound (d : ℤ[X] →+ ℤ) (hd : LeibnizAtOne d) (a b : ℕ)
    (hw : wronskian d a b ≠ 0) :
    (a : ℤ) * (b : ℤ) * (a + b : ℕ) ≤ 2 * |wronskian d a b| := by
  have he := congrArg abs (twice_wronskian d hd a b)
  have hdx : 1 ≤ |d X| := Int.one_le_abs (tangent_ne_zero d hd a b hw)
  have hab : (0 : ℤ) ≤ (a : ℤ) * b * (a + b : ℕ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hdx hab
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
    abs_of_nonneg (Int.natCast_nonneg a), abs_of_nonneg (Int.natCast_nonneg b),
    abs_of_nonneg (Int.natCast_nonneg (a + b))] at he
  nlinarith

/-- Formal differentiation followed by evaluation realizes a nonzero fiber derivation. -/
noncomputable def standard : ℤ[X] →+ ℤ :=
  (Polynomial.evalRingHom (1 : ℤ)).toAddMonoidHom.comp Polynomial.derivative.toAddMonoidHom

@[simp] theorem standard_apply (f : ℤ[X]) : standard f = f.derivative.eval 1 := rfl

theorem standard_leibniz : LeibnizAtOne standard := by
  intro f g
  simp only [standard_apply, derivative_mul, eval_add, eval_mul]
  ring

@[simp] theorem standard_X : standard X = 1 := by simp

/-- Positive inputs give an actual nonzero Wronskian for the standard derivation. -/
theorem standard_wronskian_ne_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    wronskian standard a b ≠ 0 := by
  have h := twice_wronskian standard standard_leibniz a b
  rw [standard_X, mul_one] at h
  have hp : (0 : ℤ) < (a : ℤ) * b * (a + b : ℕ) := by positivity
  intro hz
  rw [hz, mul_zero] at h
  omega

/-- For every positive K and exponent below one there is a positive coprime
pair that defeats the proposed upper bound for every allowed nonzero fiber. -/
theorem no_uniform_sublinear_bound (K ε : ℝ) (hK : 0 < K) (hε : ε < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ∀ d : ℤ[X] →+ ℤ, LeibnizAtOne d → wronskian d a b ≠ 0 →
        K * (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε <
          (|wronskian d a b| : ℤ) := by
  have he : 0 < 1 - ε := sub_pos.mpr hε
  have hk : 0 < 2 * K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K) ^ (1 - ε)⁻¹)
  let b := N + 1
  let c : ℝ := ((1 + b : ℕ) : ℝ)
  have hb : 0 < b := Nat.succ_pos N
  have hc : 0 < c := by dsimp [c]; positivity
  have hNc : (N : ℝ) < c := by dsimp [c, b]; push_cast; linarith
  have hgap : 2 * K < c ^ (1 - ε) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hk.le _)
      (lt_trans hN hNc) he
    simpa only [Real.rpow_inv_rpow hk.le he.ne'] using h
  have hprod : c ^ (1 - ε) * c ^ ε = c := by
    rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  refine ⟨1, b, by decide, hb, Nat.coprime_one_left b, ?_⟩
  intro d hd hw
  have hlo : (b : ℝ) * c ≤ 2 * ((|wronskian d 1 b| : ℤ) : ℝ) := by
    have hi : (b : ℤ) * ((1 + b : ℕ) : ℤ) ≤ 2 * |wronskian d 1 b| := by
      simpa only [Nat.cast_one, one_mul] using integral_lower_bound d hd 1 b hw
    have hc' : (b : ℝ) * ((1 + b : ℕ) : ℝ) ≤
        2 * ((|wronskian d 1 b| : ℤ) : ℝ) := by exact_mod_cast hi
    exact hc'
  have hbc : 0 < (b : ℝ) * c ^ ε := by positivity
  have hlt : 2 * K * (b : ℝ) * c ^ ε < (b : ℝ) * c := by
    calc
      2 * K * (b : ℝ) * c ^ ε = (2 * K) * ((b : ℝ) * c ^ ε) := by ring
      _ < c ^ (1 - ε) * ((b : ℝ) * c ^ ε) := mul_lt_mul_of_pos_right hgap hbc
      _ = (b : ℝ) * c := by rw [← mul_assoc, mul_comm _ (b : ℝ), mul_assoc, hprod]
  simp only [Nat.cast_one]
  change K * 1 * (b : ℝ) * c ^ ε < (|wronskian d 1 b| : ℤ)
  nlinarith

end InfoGeometry.Arithmetic.FiberWronskian
