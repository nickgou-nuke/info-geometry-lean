/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colimit-Level Spectral Gap: Necessary and Sufficient Stage Condition

Earlier tower theorems (`YangMillsRunningGapBridge.uniformGappedYMTower_all_stages_pos`)
take a uniform stage gap as a *hypothesis* and return it.  This module proves what
the colimit-level statement actually is, without assuming it.

Setting (purely order/metric, no operator-theory axioms): a colimit carrier `C` with a
squared norm `N` and a quadratic form `Q`, stage spaces `H k` with stage forms `q k`,
and stage maps `j k : H k → C` that preserve the norm and the form and jointly cover `C`
(every element of the colimit comes from some finite stage).

* `colimit_coercive_iff_stagewise` : the colimit form is coercive with constant `m`
  **iff** every stage form is coercive with the same constant `m`.  So a uniform stage
  gap is necessary *and* sufficient; it is not an extra assumption one may drop.
* `colimit_not_coercive_of_vanishing_stage_gaps` : if stage `k` has a nonzero vector with
  Rayleigh quotient at most `1/(k+1)`, the colimit has no positive coercivity constant.
  Positive gap at each finite stage therefore does not give a colimit gap.
* `exists_uniform_stage_gap_of_colimit_coercive` : a positive colimit gap forces a uniform
  positive stage gap.
* `constantTower` : a nonvacuous instance (all stages `ℝ`, `Q x = Δ x²`).

No continuum-QFT or Clay mass-gap claim is made: this is the exact finite-stage/colimit
transfer principle.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.ColimitGapDerivation

/-- A tower presented through its colimit carrier. -/
structure ColimitTower (H : ℕ → Type*) [∀ k, NormedAddCommGroup (H k)] (C : Type*) where
  N : C → ℝ
  Q : C → ℝ
  q : ∀ k, H k → ℝ
  j : ∀ k, H k → C
  norm_compat : ∀ k ψ, N (j k ψ) = ‖ψ‖ ^ 2
  form_compat : ∀ k ψ, Q (j k ψ) = q k ψ
  cover : ∀ x : C, ∃ k ψ, j k ψ = x

variable {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] {C : Type*}

/-- **Colimit coercivity is equivalent to uniform stagewise coercivity.** -/
theorem colimit_coercive_iff_stagewise (T : ColimitTower H C) (m : ℝ) :
    (∀ x : C, m * T.N x ≤ T.Q x) ↔ ∀ k (ψ : H k), m * ‖ψ‖ ^ 2 ≤ T.q k ψ := by
  constructor
  · intro h k ψ
    have := h (T.j k ψ)
    rwa [T.norm_compat, T.form_compat] at this
  · intro h x
    obtain ⟨k, ψ, rfl⟩ := T.cover x
    rw [T.norm_compat, T.form_compat]
    exact h k ψ

/-- A positive colimit gap forces a uniform positive stage gap. -/
theorem exists_uniform_stage_gap_of_colimit_coercive (T : ColimitTower H C) {m : ℝ}
    (hm : 0 < m) (h : ∀ x : C, m * T.N x ≤ T.Q x) :
    0 < m ∧ ∀ k (ψ : H k), m * ‖ψ‖ ^ 2 ≤ T.q k ψ :=
  ⟨hm, (colimit_coercive_iff_stagewise T m).mp h⟩

/-- **Obstruction.** If stage `k` contains a nonzero vector with Rayleigh quotient at most
`1 / (k + 1)`, then no positive constant makes the colimit form coercive, even though
each individual stage may have a strictly positive gap. -/
theorem colimit_not_coercive_of_vanishing_stage_gaps (T : ColimitTower H C)
    (hvan : ∀ k, ∃ ψ : H k, ψ ≠ 0 ∧ T.q k ψ ≤ (1 / ((k : ℝ) + 1)) * ‖ψ‖ ^ 2) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ x : C, m * T.N x ≤ T.Q x := by
  rintro ⟨m, hm, hcoer⟩
  have hstage := (colimit_coercive_iff_stagewise T m).mp hcoer
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
  obtain ⟨ψ, hψ, hq⟩ := hvan k
  have hnorm : 0 < ‖ψ‖ ^ 2 := by positivity
  have h1 : m * ‖ψ‖ ^ 2 ≤ (1 / ((k : ℝ) + 1)) * ‖ψ‖ ^ 2 := (hstage k ψ).trans hq
  have h2 : m ≤ 1 / ((k : ℝ) + 1) := le_of_mul_le_mul_right h1 hnorm
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3 : m * ((k : ℝ) + 1) ≤ 1 := (le_div_iff₀ hk1).mp h2
  have h4 : 1 < m * (k : ℝ) := (div_lt_iff₀' hm).mp hk
  nlinarith

/-- **Sufficiency with an explicit floor.** If every stage has gap at least `Δ > 0`
then so does the colimit, and conversely. -/
theorem colimit_gap_iff_uniform_stage_gap (T : ColimitTower H C) (Δ : ℝ) :
    (0 < Δ ∧ ∀ x : C, Δ * T.N x ≤ T.Q x) ↔
      (0 < Δ ∧ ∀ k (ψ : H k), Δ * ‖ψ‖ ^ 2 ≤ T.q k ψ) := by
  rw [colimit_coercive_iff_stagewise T Δ]

/-- Nonvacuous instance: constant tower with all stages `ℝ`, `Q x = Δ x²`. -/
def constantTower (Δ : ℝ) : ColimitTower (fun _ : ℕ => ℝ) ℝ where
  N x := x ^ 2
  Q x := Δ * x ^ 2
  q _ ψ := Δ * ψ ^ 2
  j _ ψ := ψ
  norm_compat _ ψ := by simp [Real.norm_eq_abs, sq_abs]
  form_compat _ ψ := rfl
  cover x := ⟨0, x, rfl⟩

instance : Inhabited (ColimitTower (fun _ : ℕ => ℝ) ℝ) := ⟨constantTower 1⟩

theorem constantTower_coercive (Δ : ℝ) :
    ∀ x : ℝ, Δ * (constantTower Δ).N x ≤ (constantTower Δ).Q x := by
  intro x
  simp [constantTower]

end InfoGeometry.Canonical.ColimitGapDerivation
