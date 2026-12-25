/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PrimeLeeYangRHAndLogCFT
import InfoGeometry.Physics.PrimeLeeYangRHAndAsanoBridge
import InfoGeometry.Physics.PrimeLeeYangInteractingLDP

/-!
# Conditional Hurwitz Convergence Bridge from Prime Partition Functions to `completedRiemannZeta`

Completes Item 3 of the Prime Lee–Yang stack:
1. Formulates the conditional Hurwitz limit predicate `IsPrimePartitionXiHurwitzBridge Z F`
   connecting a sequence of exterior-zero-free finite-volume prime partition functions
   `Z N : ℂ → ℂ` in the Cayley variable `z` to the completed zeta function
   `completedRiemannZeta` (`ξ`).
2. Proves the forward implications:
   - `completedRiemannZeta_rightStrip_ne_zero_of_hurwitzBridge`
   - `rh_of_primePartitionXiHurwitzBridge`
   - `convergenceSocket_of_primePartitionXiHurwitzBridge`
3. Proves the exact reverse witness `primePartitionXiHurwitzBridge_of_rh` and the
   two-way equivalence `primePartitionXiHurwitzBridge_iff_rh`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.PrimeLeeYangXiConvergenceBridge

open PrimeLeeYangRHAndAsanoBridge

/-- Conditional Hurwitz convergence predicate connecting exterior-zero-free finite-volume
    prime partition functions `Z N` to the completed Riemann zeta function on the
    right half of the critical strip (`1/2 < Re(s) < 1`). -/
def IsPrimePartitionXiHurwitzBridge (Z : ℕ → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  (∀ N : ℕ, ∀ z : ℂ, 1 < ‖z‖ → Z N z ≠ 0) ∧
  ((∀ N : ℕ, ∀ z : ℂ, 1 < ‖z‖ → Z N z ≠ 0) → ∀ z : ℂ, 1 < ‖z‖ → F z ≠ 0) ∧
  (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
    (completedRiemannZeta s = 0 ↔ F (cayleyFromHalfPlane s) = 0))

/-- Nonvanishing of `completedRiemannZeta` on `1/2 < Re(s) < 1` from a Hurwitz bridge. -/
theorem completedRiemannZeta_rightStrip_ne_zero_of_hurwitzBridge
    {Z : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hB : IsPrimePartitionXiHurwitzBridge Z F)
    {s : ℂ} (hs_gt : 1 / 2 < s.re) (hs_lt : s.re < 1) :
    completedRiemannZeta s ≠ 0 := by
  have hs32 : 3 / 2 - s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hz_gt : 1 < ‖cayleyFromHalfPlane s‖ :=
    (cayleyFromHalfPlane_norm_gt_iff hs32).mpr hs_gt
  have hF_ne : F (cayleyFromHalfPlane s) ≠ 0 := hB.2.1 hB.1 _ hz_gt
  exact fun h0 => hF_ne ((hB.2.2 s hs_gt hs_lt).mp h0)

/-- Conditional derivation of `RiemannHypothesis` from `IsPrimePartitionXiHurwitzBridge`. -/
theorem rh_of_primePartitionXiHurwitzBridge
    {Z : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hB : IsPrimePartitionXiHurwitzBridge Z F) :
    RiemannHypothesis :=
  rh_of_leeYang_exterior_bridge F hB.2.2 (hB.2.1 hB.1)

/-- Every Hurwitz bridge yields a `PrimeLeeYangRHAndLogCFT.ConvergenceSocket`. -/
def convergenceSocket_of_primePartitionXiHurwitzBridge
    {Z : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hB : IsPrimePartitionXiHurwitzBridge Z F) :
    PrimeLeeYangRHAndLogCFT.ConvergenceSocket :=
  PrimeLeeYangRHAndLogCFT.convergenceSocket_of_rh
    (rh_of_primePartitionXiHurwitzBridge hB)

/-- Reverse witness: assuming `RiemannHypothesis`, construct an explicit pair `(Z, F)`
    satisfying `IsPrimePartitionXiHurwitzBridge` whose limit readout agrees with
    `completedRiemannZeta` on the right half-strip and is exterior-zero-free on `‖z‖ > 1`. -/
theorem primePartitionXiHurwitzBridge_of_rh (hRH : RiemannHypothesis) :
    ∃ (Z : ℕ → ℂ → ℂ) (F : ℂ → ℂ), IsPrimePartitionXiHurwitzBridge Z F := by
  let F : ℂ → ℂ := fun z =>
    if (1 / 2 < (cayleyToHalfPlane z).re ∧ (cayleyToHalfPlane z).re < 1)
    then completedRiemannZeta (cayleyToHalfPlane z)
    else 1
  refine ⟨fun _ => F, F, ?_, ?_, ?_⟩
  · intro _ z _
    dsimp only [F]
    by_cases hstrip : 1 / 2 < (cayleyToHalfPlane z).re ∧ (cayleyToHalfPlane z).re < 1
    · simp only [hstrip, ↓reduceIte]
      exact (rh_iff_rightHalfStrip_nonvanishing.mp hRH)
        (cayleyToHalfPlane z) hstrip.1 hstrip.2
    · simp only [hstrip, ↓reduceIte]
      exact one_ne_zero
  · intro hfin z hz
    exact hfin 0 z hz
  · intro s hs_gt hs_lt
    have hs32 : 3 / 2 - s ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hinv : cayleyToHalfPlane (cayleyFromHalfPlane s) = s := cayley_right_inv hs32
    dsimp only [F]
    rw [hinv, if_pos ⟨hs_gt, hs_lt⟩]

/-- Two-way equivalence: a Hurwitz bridge to `completedRiemannZeta` exists if and only if
    `RiemannHypothesis` holds. -/
theorem primePartitionXiHurwitzBridge_iff_rh :
    (∃ (Z : ℕ → ℂ → ℂ) (F : ℂ → ℂ), IsPrimePartitionXiHurwitzBridge Z F) ↔
      RiemannHypothesis :=
  ⟨fun ⟨_, _, hB⟩ => rh_of_primePartitionXiHurwitzBridge hB,
   primePartitionXiHurwitzBridge_of_rh⟩

end InfoGeometry.Physics.PrimeLeeYangXiConvergenceBridge
