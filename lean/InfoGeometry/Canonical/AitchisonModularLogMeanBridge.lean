/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularLogMeanKuboMoriDrazin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.AitchisonModularLogMeanBridge

open InfoGeometry.Canonical.ModularLogMeanKuboMoriDrazin

def clr {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (x i) - (∑ j : Fin n, Real.log (x j)) / (n : ℝ)

theorem clr_sum_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, clr hn x i = 0 := by
  unfold clr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

theorem clr_scale_invariant {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (i : Fin n) :
    clr hn (fun j => c * x j) i = clr hn x i := by
  unfold clr
  have hlog : ∀ j : Fin n, Real.log (c * x j) = Real.log c + Real.log (x j) :=
    fun j => Real.log_mul hc.ne' (hx j).ne'
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

theorem clr_diff_eq_log_ratio {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (i j : Fin n) :
    clr hn x i - clr hn x j = Real.log (x i / x j) := by
  unfold clr
  rw [Real.log_div (hx i).ne' (hx j).ne']
  ring

theorem logMean_eq_euclidean_div_aitchison_clr_diff {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) {i j : Fin n} (hne : x i ≠ x j) :
    logMean (x i) (x j) = (x i - x j) / (clr hn x i - clr hn x j) := by
  rw [clr_diff_eq_log_ratio hn x hx i j, Real.log_div (hx i).ne' (hx j).ne']
  exact logMean_eq_div_sub_log (hx i) (hx j) hne

def aitchisonDistSq {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (clr hn x i - clr hn y i) ^ 2

theorem aitchisonDistSq_nonneg {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    0 ≤ aitchisonDistSq hn x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem aitchisonDistSq_scale_invariant {n : ℕ} (hn : 0 < n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    aitchisonDistSq hn (fun i => c₁ * x i) (fun i => c₂ * y i) =
      aitchisonDistSq hn x y := by
  unfold aitchisonDistSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clr_scale_invariant hn hc₁ x hx i, clr_scale_invariant hn hc₂ y hy i]

def kleinLogBregman (a b : ℝ) : ℝ :=
  a * (Real.log a - Real.log b) - a + b

theorem jeffreys_bregman_eq_aitchison_pairing {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (i j : Fin n) :
    kleinLogBregman (x i) (x j) + kleinLogBregman (x j) (x i) =
      (x i - x j) * (clr hn x i - clr hn x j) := by
  unfold kleinLogBregman
  rw [clr_diff_eq_log_ratio hn x hx i j, Real.log_div (hx i).ne' (hx j).ne']
  ring

theorem jeffreys_bregman_eq_sq_div_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kleinLogBregman a b + kleinLogBregman b a = (a - b) ^ 2 / logMean a b := by
  by_cases hab : a = b
  · subst hab
    simp [kleinLogBregman]
  · rw [logMean_eq_div_sub_log ha hb hab]
    unfold kleinLogBregman
    have hlog : Real.log a - Real.log b ≠ 0 :=
      sub_ne_zero.mpr (fun h => hab (Real.log_injOn_pos ha hb h))
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp [hlog, hne]
    ring

end InfoGeometry.Canonical.AitchisonModularLogMeanBridge
