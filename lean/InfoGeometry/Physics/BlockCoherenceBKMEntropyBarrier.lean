/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Entropy Cost of Coherent Leakage Across a Block Decomposition

Formalization of the core structural, spectral, and extremal-feasibility theorems
from arXiv:2605.11024v3 (*Sharp Entropy Cost of Coherent Leakage Across a Block
Decomposition*):

1. **Block-Sign Involution & Midpoint Resolvent Coercivity (Result A)**:
   For `H = Fin dP ⊕ Fin dQ`, the block-sign involution `U = P - Q` satisfies
   `U² = 1`, `U (Π M) Uᴴ = Π M`, and `U (Y) Uᴴ = -Y` on off-block perturbations,
   together with the pointwise scalar resolvent inequality
   `((1 + u)⁻² + (1 - u)⁻²) / 2 ≥ 1` for `|u| < 1`.
2. **BKM Logarithmic Mean Kernel & Logarithmic Boundary Barrier (Results C & D)**:
   For `L(a, c) = (log a - log c) / (a - c)` (`a ≠ c`), proves positivity,
   symmetry, and the sharp uniform-floor boundary bound
   `log(a₀ / ε_Q) ≤ L(a, c)` for `a ∈ [a₀, 1]` and `0 < c ≤ ε_Q ≤ a₀ / 2`.
3. **One-Channel Two-Level Extremal Feasibility (Result B)**:
   Exact `2 × 2` Schur-complement determinant `a * ε - x`, eigenvalue sum/product
   identities `λ₊ + λ₋ = a + ε`, `λ₊ * λ₋ = a * ε - x`, and feasibility
   threshold `x ≤ a_* * ε_Q`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier

open Matrix

section BlockSignInvolutionAndMidpointResolvent

/-- Block-sign involution `U = P - Q` on `Fin dP ⊕ Fin dQ`. -/
def blockSignU (dP dQ : ℕ) : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      match i with
      | Sum.inl _ => 1
      | Sum.inr _ => -1
    else 0

/-- Block-diagonal pinching `Π(M) = P M P ⊕ Q M Q`. -/
def blockPinch {dP dQ : ℕ} (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ) :
    Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl a, Sum.inl b => M (Sum.inl a) (Sum.inl b)
    | Sum.inr a, Sum.inr b => M (Sum.inr a) (Sum.inr b)
    | _, _ => 0

/-- Off-block coherence perturbation `Y = M - Π(M) = P M Q + Q M P`. -/
def offBlockPart {dP dQ : ℕ} (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ) :
    Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl a, Sum.inr b => M (Sum.inl a) (Sum.inr b)
    | Sum.inr a, Sum.inl b => M (Sum.inr a) (Sum.inl b)
    | _, _ => 0

theorem blockPinch_add_offBlockPart {dP dQ : ℕ}
    (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ) :
    blockPinch M + offBlockPart M = M := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [blockPinch, offBlockPart]

theorem blockSignU_herm (dP dQ : ℕ) : (blockSignU dP dQ)ᴴ = blockSignU dP dQ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [blockSignU, Matrix.conjTranspose_apply, eq_comm]
  split_ifs <;> simp

theorem blockSignU_sq (dP dQ : ℕ) : blockSignU dP dQ * blockSignU dP dQ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rcases i with a | a <;> rcases j with b | b <;>
      simp [blockSignU, Matrix.one_apply]
  · intro k _ hk
    rcases i with a | a <;> rcases k with c | c <;>
      simp [blockSignU, Ne.symm hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem blockSignU_conj_pinch {dP dQ : ℕ}
    (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ) :
    blockSignU dP dQ * blockPinch M * (blockSignU dP dQ)ᴴ = blockPinch M := by
  rw [blockSignU_herm]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rcases i with a | a <;> rcases j with b | b <;>
        simp [blockSignU, blockPinch]
    · intro k _ hk
      rcases i with a | a <;> rcases k with c | c <;>
        simp [blockSignU, Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk
    rcases k with c | c <;> rcases j with b | b <;>
      simp [blockSignU, hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem blockSignU_conj_offBlock {dP dQ : ℕ}
    (M : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ) :
    blockSignU dP dQ * offBlockPart M * (blockSignU dP dQ)ᴴ = -offBlockPart M := by
  rw [blockSignU_herm]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rcases i with a | a <;> rcases j with b | b <;>
        simp [blockSignU, offBlockPart]
    · intro k _ hk
      rcases i with a | a <;> rcases k with c | c <;>
        simp [blockSignU, Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk
    rcases k with c | c <;> rcases j with b | b <;>
      simp [blockSignU, hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem blockSignU_midpoint_affine_symmetry {dP dQ : ℕ}
    (M₀ Y : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ)
    (hM₀ : blockPinch M₀ = M₀) (hY : offBlockPart Y = Y) (t : ℂ) :
    blockSignU dP dQ * (M₀ + t • Y) * (blockSignU dP dQ)ᴴ = M₀ - t • Y := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← hM₀, blockSignU_conj_pinch, hM₀, ← hY, blockSignU_conj_offBlock, hY, smul_neg,
    ← sub_eq_add_neg]

/-- Pointwise scalar resolvent inequality underlying Result A:
`((1 + u)⁻² + (1 - u)⁻²) / 2 ≥ 1` for all `|u| < 1`. -/
theorem scalar_resolvent_midpoint_ge_one {u : ℝ} (hu : |u| < 1) :
    1 ≤ ((1 + u) ^ (-2 : ℤ) + (1 - u) ^ (-2 : ℤ)) / 2 := by
  have h1pu : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h1mu : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hu2 : u ^ 2 < 1 := by
    have h := sq_lt_one_iff_abs_lt_one u |>.mpr hu
    exact h
  have hden : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu2)
  have hid : ((1 + u) ^ (-2 : ℤ) + (1 - u) ^ (-2 : ℤ)) / 2 =
      (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_two, zpow_two]
    field_simp [h1pu.ne', h1mu.ne']
    ring
  rw [hid, le_div_iff₀ hden]
  have hdiff : (1 + u ^ 2) - 1 * (1 - u ^ 2) ^ 2 = u ^ 2 * (3 - u ^ 2) := by ring
  have hnonneg : 0 ≤ u ^ 2 * (3 - u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
  linarith

end BlockSignInvolutionAndMidpointResolvent

section BKMLogarithmicMeanAndBoundaryBarrier

/-- BKM logarithmic mean kernel `L(a, c) = (log a - log c) / (a - c)` (and `a⁻¹` on `a = c`). -/
def bkmLogMean (a c : ℝ) : ℝ :=
  if a = c then a⁻¹ else (Real.log a - Real.log c) / (a - c)

theorem bkmLogMean_symm (a c : ℝ) : bkmLogMean a c = bkmLogMean c a := by
  unfold bkmLogMean
  by_cases hac : a = c
  · subst hac; simp
  · have hca : c ≠ a := Ne.symm hac
    simp only [hac, hca, ↓reduceIte]
    have h : (Real.log a - Real.log c) / (a - c) = (Real.log c - Real.log a) / (c - a) := by
      have h1 : a - c = -(c - a) := by ring
      have h2 : Real.log a - Real.log c = -(Real.log c - Real.log a) := by ring
      rw [h1, h2, neg_div_neg_eq]
    exact h

theorem bkmLogMean_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < bkmLogMean a c := by
  unfold bkmLogMean
  split_ifs with hac
  · exact inv_pos.mpr ha
  · rcases lt_or_gt_of_ne hac with hlt | hgt
    · have h1 : Real.log a - Real.log c < 0 := sub_neg.mpr (Real.log_lt_log ha hlt)
      have h2 : a - c < 0 := sub_neg.mpr hlt
      exact div_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < Real.log a - Real.log c := sub_pos.mpr (Real.log_lt_log hc hgt)
      have h2 : 0 < a - c := sub_pos.mpr hgt
      exact div_pos h1 h2

/-- Logarithmic boundary barrier (Result C): under uniform floor `a₀ ≤ a ≤ 1` and
leakage bound `0 < c ≤ εQ ≤ a₀ / 2`, the BKM kernel satisfies `log(a₀ / εQ) ≤ L(a, c)`. -/
theorem bkmLogMean_ge_log_floor_ratio {a₀ εQ a c : ℝ}
    (ha₀ : 0 < a₀) (ha_lo : a₀ ≤ a) (ha_hi : a ≤ 1)
    (hc : 0 < c) (hcε : c ≤ εQ) (hε_hi : εQ ≤ a₀ / 2) :
    Real.log (a₀ / εQ) ≤ bkmLogMean a c := by
  have hε_pos : 0 < εQ := lt_of_lt_of_le hc hcε
  have ha_pos : 0 < a := lt_of_lt_of_le ha₀ ha_lo
  have hca : c < a := by linarith
  have hac : a ≠ c := hca.ne'
  have hac_pos : 0 < a - c := sub_pos.mpr hca
  unfold bkmLogMean
  simp only [hac, ↓reduceIte]
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (Real.log_le_log hc hca.le)) hac_pos (by linarith : a - c ≤ a))
  rw [le_div_iff₀ ha_pos]
  have hconc : ConcaveOn ℝ (Set.Ici a₀) (fun t : ℝ => Real.log t - t * Real.log (a₀ / εQ)) := by
    have hlin : ConvexOn ℝ (Set.Ici a₀) (fun t : ℝ => t * Real.log (a₀ / εQ)) := by
      simpa [smul_eq_mul, mul_comm] using
        (convexOn_id (convex_Ici a₀)).smul (Real.log_nonneg (by rw [one_le_div hε_pos]; linarith))
    exact (ConcaveOn.subset (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi)
      (fun t ht => lt_of_lt_of_le ha₀ ht) (convex_Ici a₀)).sub hlin
  have hlog_ge : 0 ≤ Real.log (a₀ / εQ) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith))
  have hf_a₀ : 0 ≤ Real.log a₀ - a₀ * Real.log (a₀ / εQ) - Real.log c := by
    have hlogc : Real.log c ≤ Real.log εQ := Real.log_le_log hc hcε
    have h1 : Real.log a₀ - Real.log εQ = Real.log (a₀ / εQ) :=
      (Real.log_div ha₀.ne' hε_pos.ne').symm
    have ha₀_le1 : a₀ ≤ 1 := ha_lo.trans ha_hi
    nlinarith
  have hf_one : 0 ≤ Real.log 1 - 1 * Real.log (a₀ / εQ) - Real.log c := by
    rw [Real.log_one, zero_sub, one_mul, Real.log_div ha₀.ne' hε_pos.ne']
    have hlogc : Real.log c ≤ Real.log εQ := Real.log_le_log hc hcε
    have hloga₀ : Real.log a₀ ≤ 0 := Real.log_nonpos ha₀.le (ha_lo.trans ha_hi)
    linarith
  have hIcc : a ∈ Set.Icc a₀ 1 := ⟨ha_lo, ha_hi⟩
  have ha₀_mem : a₀ ∈ Set.Ici a₀ := Set.mem_Ici.mpr le_rfl
  have h1_mem : (1 : ℝ) ∈ Set.Ici a₀ := ha_lo.trans ha_hi
  have hmin : min (Real.log a₀ - a₀ * Real.log (a₀ / εQ))
      (Real.log 1 - 1 * Real.log (a₀ / εQ)) ≤
      Real.log a - a * Real.log (a₀ / εQ) := by
    rcases eq_or_lt_of_le (ha_lo.trans ha_hi) with ha1 | ha1
    · have : a = 1 := by linarith
      subst this; exact min_le_right _ _
    · let t : ℝ := (1 - a) / (1 - a₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha_hi) (sub_nonneg.mpr (ha_lo.trans ha_hi))
      have ht1 : 0 ≤ 1 - t := by
        dsimp [t]
        rw [sub_nonneg, div_le_one (sub_pos.mpr ha1)]
        linarith
      have htsum : t + (1 - t) = 1 := by ring
      have ha_eq : t * a₀ + (1 - t) * 1 = a := by
        dsimp [t]
        field_simp [(sub_pos.mpr ha1).ne']
        ring
      have hconv := hconc.2 ha₀_mem h1_mem ht0 ht1 htsum
      simp only [smul_eq_mul] at hconv
      rw [ha_eq] at hconv
      have hlin : min (Real.log a₀ - a₀ * Real.log (a₀ / εQ))
            (Real.log 1 - 1 * Real.log (a₀ / εQ)) ≤
          t * (Real.log a₀ - a₀ * Real.log (a₀ / εQ)) +
            (1 - t) * (Real.log 1 - 1 * Real.log (a₀ / εQ)) := by
        nlinarith [min_le_left (Real.log a₀ - a₀ * Real.log (a₀ / εQ))
          (Real.log 1 - 1 * Real.log (a₀ / εQ)),
          min_le_right (Real.log a₀ - a₀ * Real.log (a₀ / εQ))
            (Real.log 1 - 1 * Real.log (a₀ / εQ))]
      exact hlin.trans hconv
  have hlogc_le : Real.log c ≤ Real.log a - a * Real.log (a₀ / εQ) := by
    have hmin_ge : Real.log c ≤
        min (Real.log a₀ - a₀ * Real.log (a₀ / εQ))
          (Real.log 1 - 1 * Real.log (a₀ / εQ)) :=
      le_min (by linarith) (by linarith)
    exact hmin_ge.trans hmin
  linarith [Real.log_div ha_pos.ne' hc.ne']

end BKMLogarithmicMeanAndBoundaryBarrier

section OneChannelTwoLevelExtremalFeasibility

/-- Active `2 × 2` coherence block `[[a, √x], [√x, ε]]`. -/
def twoLevelMatrix (a ε x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, Real.sqrt x; Real.sqrt x, ε]

theorem twoLevelMatrix_det (a ε x : ℝ) (hx : 0 ≤ x) :
    (twoLevelMatrix a ε x).det = a * ε - x := by
  rw [Matrix.det_fin_two]
  simp [twoLevelMatrix, Real.mul_self_sqrt hx]

theorem twoLevel_schur_positivity_iff (a ε x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (twoLevelMatrix a ε x).det ↔ x ≤ a * ε := by
  rw [twoLevelMatrix_det a ε x hx, sub_nonneg]

/-- Upper eigenvalue `λ₊` of the `2 × 2` block `[[a, √x], [√x, ε]]`. -/
def twoLevelLambdaPlus (a ε x : ℝ) : ℝ :=
  (a + ε + Real.sqrt ((a - ε) ^ 2 + 4 * x)) / 2

/-- Lower eigenvalue `λ₋` of the `2 × 2` block `[[a, √x], [√x, ε]]`. -/
def twoLevelLambdaMinus (a ε x : ℝ) : ℝ :=
  (a + ε - Real.sqrt ((a - ε) ^ 2 + 4 * x)) / 2

theorem twoLevel_eigenvalue_sum (a ε x : ℝ) :
    twoLevelLambdaPlus a ε x + twoLevelLambdaMinus a ε x = a + ε := by
  unfold twoLevelLambdaPlus twoLevelLambdaMinus
  ring

theorem twoLevel_eigenvalue_prod (a ε x : ℝ) (hx : 0 ≤ x) :
    twoLevelLambdaPlus a ε x * twoLevelLambdaMinus a ε x = a * ε - x := by
  unfold twoLevelLambdaPlus twoLevelLambdaMinus
  have hnn : 0 ≤ (a - ε) ^ 2 + 4 * x := by positivity
  calc ((a + ε + Real.sqrt ((a - ε) ^ 2 + 4 * x)) / 2) *
        ((a + ε - Real.sqrt ((a - ε) ^ 2 + 4 * x)) / 2)
      = ((a + ε) ^ 2 - (Real.sqrt ((a - ε) ^ 2 + 4 * x)) ^ 2) / 4 := by ring
    _ = ((a + ε) ^ 2 - ((a - ε) ^ 2 + 4 * x)) / 4 := by rw [Real.sq_sqrt hnn]
    _ = a * ε - x := by ring

end OneChannelTwoLevelExtremalFeasibility

end InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier
