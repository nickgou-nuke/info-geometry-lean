/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.QPowerLift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A height obstruction for twists preserving the fiber at one

Motivated by the Trunc, NV and Ar conditions in the public q-integer experiment
of chrisjlui27/absolute-shtuka-lean. We only constrain the additive observation
after specialization. Any twisted product rule with both twists fixing the
observation reduces to this rule. Integrality then forces growth, even when
the operator may vary with the triple. No truncation hypothesis is needed.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.QPowerLift

open Polynomial

/-- A product rule with values on the closed fiber. -/
def AtOne (d : ℤ[X] →+ ℤ) : Prop :=
  ∀ x y : ℤ[X], d (x * y) = x.eval 1 * d y + y.eval 1 * d x

/-- Restrict a twisted rule on a possibly larger ring along an integral
polynomial coordinate. Only the two specialized actions need to agree. -/
theorem twisted_at_one {A : Type*} [CommRing A]
    (j : ℤ[X] →+* A) (e : A →+* ℤ) (σ τ : A →+* A) (D : A →+ A)
    (hs : ∀ x, e (σ (j x)) = x.eval 1) (ht : ∀ x, e (τ (j x)) = x.eval 1)
    (hd : ∀ u v, D (u * v) = σ u * D v + τ v * D u) :
    AtOne (e.toAddMonoidHom.comp (D.comp j.toAddMonoidHom)) := by
  intro x y
  change e (D (j (x * y))) = _ * e (D (j y)) + _ * e (D (j x))
  rw [_root_.map_mul, hd, _root_.map_add, _root_.map_mul, _root_.map_mul, hs, ht]

/-- In particular, all power substitutions fix this observation. -/
theorem power_twist_at_one (m n : ℕ) (D : ℤ[X] →+ ℤ[X])
    (hd : ∀ u v, D (u * v) = expand ℤ m u * D v + expand ℤ n v * D u) :
    AtOne ((evalRingHom (1 : ℤ)).toAddMonoidHom.comp D) := by
  intro x y
  change (D (x * y)).eval 1 = _ * (D y).eval 1 + _ * (D x).eval 1
  rw [hd, eval_add, eval_mul, eval_mul, specialize_one, specialize_one]

variable {d : ℤ[X] →+ ℤ}

theorem power_response (h : AtOne d) (n : ℕ) :
    d (X ^ n) = (n : ℤ) * d X := by
  induction n with
  | zero =>
    have hz := h 1 1
    rw [one_mul, eval_one, one_mul] at hz
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, h, ih, eval_pow, eval_X, one_pow, Nat.cast_succ]
    ring

theorem qNumber_response (h : AtOne d) (n : ℕ) :
    2 * d (qNumber n) = (n : ℤ) * (n - 1) * d X := by
  induction n with
  | zero => simp [qNumber]
  | succ n ih =>
    have hs : qNumber (n + 1) = qNumber n + X ^ n := Finset.sum_range_succ _ _
    rw [hs, map_add, power_response h, mul_add, ih, Nat.cast_succ]
    ring

/-- The two terms in the additive q-integer identity are [a] and X^a[b]. -/
def response (d : ℤ[X] →+ ℤ) (a b : ℕ) : ℤ :=
  (qNumber a).eval 1 * d (X ^ a * qNumber b) - (X ^ a * qNumber b).eval 1 * d (qNumber a)

theorem response_identity (h : AtOne d) (a b : ℕ) :
    2 * response d a b = (a : ℤ) * b * (a + b) * d X := by
  rw [response, h, eval_mul, eval_pow, eval_X, one_pow, qNumber_one_eval, qNumber_one_eval,
    power_response h]
  linear_combination (a : ℤ) * qNumber_response h b - (b : ℤ) * qNumber_response h a

/-- Nonvanishing forces at least half the full product in absolute value. -/
theorem response_lower (h : AtOne d) {a b : ℕ} (hn : response d a b ≠ 0) :
    (a : ℤ) * b * (a + b) ≤ 2 * |response d a b| := by
  have hx : d X ≠ 0 := by
    intro hz
    have he := response_identity h a b
    rw [hz, mul_zero] at he
    exact hn ((mul_eq_zero.mp he).resolve_left (by decide))
  have hh := congrArg abs (response_identity h a b)
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), abs_mul,
    abs_of_nonneg (show 0 ≤ (a : ℤ) * b * (a + b) by positivity)] at hh
  rw [hh]
  exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hx)

/-- The proposed uniform archimedean estimate bounds the *entire* size
of the triple, independent of its radical. This rules out even choosing
a different integral fiber derivation for each large triple. -/
theorem height_barrier (h : AtOne d) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : response d a b ≠ 0) {K ε : ℝ}
    (hu : |(response d a b : ℝ)| ≤ K * a * b * ((a + b : ℕ) : ℝ) ^ ε) :
    ((a + b : ℕ) : ℝ) ^ (1 - ε) ≤ 2 * K := by
  have hl : (a : ℝ) * b * ((a + b : ℕ) : ℝ) ≤ 2 * |(response d a b : ℝ)| := by
    exact_mod_cast response_lower h hn
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hp : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
    push_cast
    exact add_pos ha_pos hb_pos
  rw [Real.rpow_sub hp, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hp ε)]
  apply (mul_le_mul_iff_right₀ (mul_pos ha_pos hb_pos)).mp
  exact hl.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring))

/-- Quantifier order matters. With any proposed constant and exponent
below one, a single coprime pair defeats *all* integral fiber derivations.
The observation may be chosen after the pair is known. -/
theorem no_uniform_response (K ε : ℝ) (he : ε < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ∀ δ : ℤ[X] →+ ℤ, AtOne δ → response δ a b ≠ 0 →
      K * a * b * ((a + b : ℕ) : ℝ) ^ ε < |(response δ a b : ℝ)| := by
  have hp := sub_pos.mpr he
  have hn : (0 : ℝ) ≤ max (2 * K) 0 := le_max_right _ _
  obtain ⟨n, hh⟩ := exists_nat_gt (max (2 * K) 0 ^ (1 - ε)⁻¹)
  have hbig : 2 * K < ((1 + (n + 1) : ℕ) : ℝ) ^ (1 - ε) := by
    have ht : max (2 * K) 0 ^ (1 - ε)⁻¹ < ((1 + (n + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hh' := Real.rpow_lt_rpow (Real.rpow_nonneg hn _) ht hp
    rw [Real.rpow_inv_rpow hn hp.ne'] at hh'
    exact (le_max_left _ _).trans_lt hh'
  refine ⟨1, n + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _, ?_⟩
  intro δ hδ hnv
  exact lt_of_not_ge fun hu =>
    (not_le.mpr hbig) (height_barrier hδ Nat.one_pos (Nat.succ_pos _) hnv hu)

end InfoGeometry.Arithmetic.QPowerLift
