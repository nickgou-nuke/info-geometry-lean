/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteKappaActionBridge

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open scoped BigOperators

/-- In the finite evaluation model, the κ-corrected closed-chain action
vanishes exactly when every member of the zero-padded intrinsic range-chain
characteristic-root multiset has zero complex norm. This includes the
zero-dimensional case; algebraic multiplicities and prescribed padding are
retained by the multiset. -/
theorem finiteClosedChainKappaLagrangian_eq_zero_iff_padded_roots_norm_eq_zero
    (n : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (κ : ℝ)
    (hκ : 0 < κ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) (hη : η.IsHermitian) :
    finiteClosedChainKappaLagrangian n κ η E F = 0 ↔
      ∀ z ∈ finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E F,
        ‖z‖ = 0 := by
  by_cases hn : n = 0
  · subst n
    have hcard :
        (finiteEvaluationClosedChainPaddedSpectrum (2 * 0) η E F).card = 0 := by
      simpa using finiteEvaluationClosedChainPaddedSpectrum_card_two_mul η E F
    have hempty : finiteEvaluationClosedChainPaddedSpectrum (2 * 0) η E F = 0 :=
      Multiset.card_eq_zero.mp hcard
    constructor
    · intro _ z hz
      have hz' : z ∈ finiteEvaluationClosedChainPaddedSpectrum (2 * 0) η E F := by
        simpa using hz
      rw [hempty] at hz'
      simp at hz'
    · intro _
      have hrepr :=
        finiteClosedChainKappaLagrangian_eq_paddedRangeModuli 0 κ η E F hη
      rw [hrepr, hempty]
      simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let roots : Multiset ℂ :=
      finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E F
    let μ : Multiset ℝ := roots.map fun z : ℂ => ‖z‖
    have hrootsCard : roots.card = 2 * n := by
      dsimp [roots]
      exact finiteEvaluationClosedChainPaddedSpectrum_card_two_mul η E F
    have hμCard : μ.card = 2 * n := by
      simp [μ, hrootsCard]
    have hμpos : 0 < (μ.card : ℝ) := by
      rw [hμCard]
      exact Nat.cast_pos.mpr (by omega)
    have hden : 0 < 2 * (μ.card : ℝ) := by positivity
    have hcoeff : 0 ≤ 1 / (2 * (μ.card : ℝ)) := (div_nonneg (by norm_num) hden.le)
    have hpair_nonneg :
        0 ≤ Multiset.sum (μ.map fun r =>
          Multiset.sum (μ.map fun s => (r - s) ^ 2)) := by
      apply Multiset.sum_nonneg
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      apply Multiset.sum_nonneg
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨s, hs, rfl⟩
      exact sq_nonneg _
    have hvariance_nonneg :
        0 ≤ (1 / (2 * (μ.card : ℝ))) *
          Multiset.sum (μ.map fun r =>
            Multiset.sum (μ.map fun s => (r - s) ^ 2)) :=
      mul_nonneg hcoeff hpair_nonneg
    have hsum_nonneg : 0 ≤ Multiset.sum μ := by
      apply Multiset.sum_nonneg
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
      exact norm_nonneg z
    have hκterm_nonneg : 0 ≤ κ * (Multiset.sum μ) ^ 2 :=
      mul_nonneg hκ.le (sq_nonneg _)
    have hrepresentation :=
      finiteClosedChainKappaLagrangian_eq_paddedRangeModuli n κ η E F hη
    constructor
    · intro hzero
      have hsumZero : Multiset.sum μ = 0 := by
        have htotal :
            (1 / (2 * (μ.card : ℝ))) *
                Multiset.sum (μ.map fun r =>
                  Multiset.sum (μ.map fun s => (r - s) ^ 2)) +
              κ * (Multiset.sum μ) ^ 2 = 0 := by
          simpa [roots, μ] using hrepresentation.symm.trans hzero
        obtain ⟨_, hκsq⟩ :=
          (add_eq_zero_iff_of_nonneg hvariance_nonneg hκterm_nonneg).mp htotal
        have hsq : (Multiset.sum μ) ^ 2 = 0 :=
          (mul_eq_zero.mp hκsq).resolve_left hκ.ne'
        exact sq_eq_zero_iff.mp hsq
      have hμzero : ∀ r ∈ μ, r = 0 := by
        apply Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        · intro r hr
          rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
          exact norm_nonneg z
        · exact hsumZero
      intro z hz
      have hzμ : ‖z‖ ∈ μ := by
        change ‖z‖ ∈ roots.map (fun w : ℂ => ‖w‖)
        exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
      exact hμzero ‖z‖ hzμ
    · intro hrootsZero
      have hμzero : ∀ r ∈ μ, r = 0 := by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
        exact hrootsZero z hz
      have hsumZero : Multiset.sum μ = 0 := by
        apply Multiset.sum_eq_zero
        intro r hr
        exact hμzero r hr
      have hpairZero :
          Multiset.sum (μ.map fun r =>
            Multiset.sum (μ.map fun s => (r - s) ^ 2)) = 0 := by
        apply Multiset.sum_eq_zero
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        apply Multiset.sum_eq_zero
        intro y hy
        rcases Multiset.mem_map.mp hy with ⟨s, hs, rfl⟩
        rw [hμzero r hr, hμzero s hs]
        simp
      have hactionzero :
          finiteClosedChainKappaLagrangian n κ η E F = 0 := by
        calc
          finiteClosedChainKappaLagrangian n κ η E F =
              (1 / (2 * (μ.card : ℝ))) *
                Multiset.sum (μ.map fun r =>
                  Multiset.sum (μ.map fun s => (r - s) ^ 2)) +
                κ * (Multiset.sum μ) ^ 2 := by
                  simpa [roots, μ] using hrepresentation
          _ = 0 := by simp [hsumZero, hpairZero]
      exact hactionzero

end InfoGeometry.CausalFermion
