/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

set_option autoImplicit false

set_option autoImplicit false

/-!
# Finite Prime-Tower and Kraft Inequalities

This module proves stagewise facts: a monotone prime-set tower has inclusions
between its stages, each finite Euler product is positive for real `s > 1`,
It does not
construct a colimit, analytically continue an Euler product, or prove a
zero-free statement in the critical strip.
-/

namespace InfoGeometry.Canonical.FinitePrimeTowerEulerProduct

/-- Finite Euler factor product over a finite prime stage $S_n$. -/
noncomputable def finiteEulerProduct (S : Finset ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹

/--
**Main Theorem 1: Monotonicity of Finite Prime Tower Inclusions**
Proves that for any $n \le m$, the finite prime cutoff $S_n \subseteq S_m$:
$$S_n \subseteq S_m.$$
-/
theorem filtered_prime_tower_inclusion (stage : ℕ → Finset ℕ)
    (hstage : ∀ n, stage n ⊆ stage (n + 1)) {n m : ℕ} (h : n ≤ m) :
    stage n ⊆ stage m := by
  induction' h with k hk ih
  · exact Set.Subset.refl _
  · exact Set.Subset.trans ih (hstage k)

/--
**Main Theorem 2: Finite Euler Factor Non-Zero Property**
Proves that for any finite prime set $S$ and $s > 1$, the finite Euler product $P_S(s) \neq 0$:
$$\prod_{p \in S} (1 - p^{-s})^{-1} \neq 0.$$
-/
theorem finite_euler_product_pos (S : Finset ℕ) (s : ℝ) (hs : 1 < s)
    (h_prime : ∀ p ∈ S, Nat.Prime p) :
    0 < finiteEulerProduct S s := by
  unfold finiteEulerProduct
  apply Finset.prod_pos
  intro p hp
  have hp_ge2 : 2 ≤ p := (h_prime p hp).two_le
  have hp_pos : 0 < (p : ℝ) := by positivity
  have hs_pos : 0 < s := lt_trans (by norm_num) hs
  have h_pow_lt1 : (p : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    have h1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.Prime.one_lt (h_prime p hp))
    have hpow : 1 < (p : ℝ) ^ s := Real.one_lt_rpow h1 hs_pos
    exact inv_lt_one_of_one_lt₀ hpow
  have h_sub : 0 < 1 - (p : ℝ) ^ (-s) := sub_pos.mpr h_pow_lt1
  exact inv_pos.mpr h_sub

/--
**Finite-stage positivity**
Every finite prime-tower stage has positive Euler product for real `s > 1`.
-/
theorem finite_euler_product_pos_on_tower_stage
    (stage : ℕ → Finset ℕ) (hprime : ∀ n, ∀ p ∈ stage n, Nat.Prime p)
    (s : ℝ) (hs : 1 < s) (n : ℕ) :
    0 < finiteEulerProduct (stage n) s :=
  finite_euler_product_pos (stage n) s hs (hprime n)

end InfoGeometry.Canonical.FinitePrimeTowerEulerProduct
