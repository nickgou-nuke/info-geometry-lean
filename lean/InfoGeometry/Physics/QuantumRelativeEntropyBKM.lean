/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence

set_option autoImplicit false

noncomputable section

namespace QuantumRelativeEntropyBKM

open InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence
open scoped BigOperators

/-- Scalar Klein–Bregman divergence `a * (log a - log b) - (a - b)` for `a, b > 0`. -/
def kleinLogBregman (a b : ℝ) : ℝ :=
  a * (Real.log a - Real.log b) - (a - b)

/-- **Klein's Inequality**: `kleinLogBregman a b ≥ 0` for `a, b > 0`. -/
theorem kleinLogBregman_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ kleinLogBregman a b := by
  unfold kleinLogBregman
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have h1 : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  rw [h1] at hmul
  linarith

/-- `kleinLogBregman a b = 0 ↔ a = b` for `a, b > 0`. -/
theorem kleinLogBregman_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kleinLogBregman a b = 0 ↔ a = b := by
  constructor
  · intro h0
    unfold kleinLogBregman at h0
    have hlog : Real.log (b / a) = b / a - 1 := by
      have hle : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have hge : b / a - 1 ≤ Real.log (b / a) := by
        rw [Real.log_div hb.ne' ha.ne']
        have hmul : a * (b / a - 1) = b - a := by field_simp [ha.ne']
        nlinarith
      linarith
    have hba : b / a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne
      linarith
    exact ((div_eq_one_iff_eq ha.ne').mp hba).symm
  · intro hab
    subst hab
    simp [kleinLogBregman]

/-- **Bregman–Kubo–Mori Symmetrized Identity**:
    `kleinLogBregman a b + kleinLogBregman b a = (a - b) * (log a - log b) = (a - b)² / logMean a b`. -/
theorem jeffreys_bregman_eq_sq_div_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kleinLogBregman a b + kleinLogBregman b a = (a - b) ^ 2 / logMean a b := by
  unfold kleinLogBregman logMean
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hden : Real.log a - Real.log b ≠ 0 := by
      intro h0
      exact hab (Real.log_injOn_pos ha hb (sub_eq_zero.mp h0))
    field_simp [hden, hsub]
    ring

/-- First and second derivatives of `x ↦ kleinLogBregman x b` at `x > 0` (`x = b` gives `1 / b`). -/
theorem kleinLogBregman_hasDerivAt {x b : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => kleinLogBregman t b) (Real.log x - Real.log b) x := by
  have hd_log : HasDerivAt (fun t : ℝ => Real.log t - Real.log b) (x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').sub_const (Real.log b)
  have hd_mul := (hasDerivAt_id x).fun_mul hd_log
  have hd_sub := hd_mul.fun_sub ((hasDerivAt_id x).sub_const b)
  exact (hd_sub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    unfold kleinLogBregman; dsimp [id])).congr_deriv (by
    dsimp [id]; field_simp [hx.ne']; ring)

theorem kleinLogBregman_secondDeriv_at_diag {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => Real.log t - Real.log b) (b⁻¹) b :=
  (Real.hasDerivAt_log hb.ne').sub_const (Real.log b)

/-- Eigenbasis Umegaki quantum relative entropy `D(p ‖ q) = ∑ i, kleinLogBregman (p i) (q i)`. -/
def umegakiRelEntropy {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, kleinLogBregman (p i) (q i)

theorem umegakiRelEntropy_nonneg {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    0 ≤ umegakiRelEntropy p q :=
  Finset.sum_nonneg fun i _ => kleinLogBregman_nonneg (hp i) (hq i)

theorem umegakiRelEntropy_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    umegakiRelEntropy p q = 0 ↔ p = q := by
  constructor
  · intro h0
    ext i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => kleinLogBregman_nonneg (hp j) (hq j))).mp h0 i (Finset.mem_univ i)
    exact (kleinLogBregman_eq_zero_iff (hp i) (hq i)).mp hterm
  · intro hpq
    subst hpq
    simp [umegakiRelEntropy, kleinLogBregman]

end QuantumRelativeEntropyBKM
