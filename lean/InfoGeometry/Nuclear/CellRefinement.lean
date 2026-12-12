/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.CellLeakage
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Adaptive Cell Refinement, Leakage Monotonicity, and Forced Cell Splits

Formalizes hierarchical coarse-to-fine partition refinement `part' : I → C'`
factoring over `part : I → C` via `q : C' → C` (`∀ i, q (part' i) = part i`):

1. `liftIndicator` & `cellInd_refine_mul`:
   `cellInd part = cellInd part' * liftIndicator q` and hence
   `cellProj part' * cellProj part = cellProj part`.
2. `leakage_refine_split`:
   writing `ΔP = cellProj part' - cellProj part`, proves the exact orthogonal
   decomposition `1 - cellProj part = (1 - cellProj part') + ΔP` and hence
   `tr (P₀ H (1 - P₁) H P₀) ≤ tr (P₀ H (1 - P₀) H P₀)`.
3. `discrete_partition_exact`:
   the finest singleton partition `id : I → I` satisfies `cellProj id = 1` and zero
   leakage for every matrix `H`.
4. `exists_split_pair_of_not_equitable`:
   whenever `IsEquitable H part (quotientMatrix part H)` fails, there exist two
   states `i₁, i₂` in the same coarse cell (`part i₁ = part i₂`) with strictly
   different row-sums into some target cell `c'`, forcing a split.
-/

namespace InfoGeometry.Nuclear.CellRefinement

open scoped BigOperators Matrix
open InfoGeometry.Nuclear.EquitableReduction
open InfoGeometry.Nuclear.CellLeakage

section PartitionRefinement

variable {I C C' : Type*} [Fintype I] [Fintype C] [Fintype C'] [DecidableEq C] [DecidableEq C']

/-- Column coarsening matrix `L_{c', c} = 1_{q(c') = c}` lifting coarse cell vectors to fine cells. -/
def liftIndicator (q : C' → C) : Matrix C' C ℝ :=
  fun c' c => if q c' = c then 1 else 0

omit [Fintype I] [Fintype C] in
/-- Exact factorization `cellInd part = cellInd part' * liftIndicator q` when `q ∘ part' = part`. -/
theorem cellInd_eq_refine_mul (part : I → C) (part' : I → C') (q : C' → C)
    (hfac : ∀ i : I, q (part' i) = part i) :
    cellInd part = cellInd part' * liftIndicator q := by
  ext i c
  rw [Matrix.mul_apply]
  unfold cellInd liftIndicator
  have hterm :
      (∑ c' : C', (if part' i = c' then (1 : ℝ) else 0) * (if q c' = c then 1 else 0)) =
        ∑ c' : C', if c' = part' i then (if q c' = c then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases h : part' i = c'
    · subst h; simp
    · have h' : c' ≠ part' i := Ne.symm h
      simp [h, h']
  rw [hterm, Finset.sum_ite_eq']
  simp [hfac i]

/-- Fine cell projector absorbs the coarse cell projector on both sides when all fine cells are
nonempty: `P_fine * P_coarse = P_coarse` and `P_coarse * P_fine = P_coarse`. -/
theorem cellProj_refine_absorb [DecidableEq I] (part : I → C) (part' : I → C') (q : C' → C)
    (hfac : ∀ i : I, q (part' i) = part i) (hnonempty' : ∀ c' : C', ∃ i : I, part' i = c') :
    cellProj part' * cellProj part = cellProj part ∧
      cellProj part * cellProj part' = cellProj part := by
  have hPU : cellProj part' * cellInd part = cellInd part := by
    calc
      cellProj part' * cellInd part
          = cellProj part' * (cellInd part' * liftIndicator q) := by
              rw [cellInd_eq_refine_mul part part' q hfac]
      _ = (cellProj part' * cellInd part') * liftIndicator q := by rw [Matrix.mul_assoc]
      _ = cellInd part' * liftIndicator q := by rw [cellProj_mul_cellInd part' hnonempty']
      _ = cellInd part := (cellInd_eq_refine_mul part part' q hfac).symm
  have hleft : cellProj part' * cellProj part = cellProj part := by
    calc
      cellProj part' * cellProj part
          = (cellProj part' * cellInd part) * invCellDiag part * (cellInd part)ᵀ := by
              unfold cellProj
              simp only [Matrix.mul_assoc]
      _ = cellInd part * invCellDiag part * (cellInd part)ᵀ := by rw [hPU]
      _ = cellProj part := rfl
  have hright : cellProj part * cellProj part' = cellProj part := by
    have hT := congrArg Matrix.transpose hleft
    rwa [Matrix.transpose_mul, cellProj_transpose, cellProj_transpose] at hT
  exact ⟨hleft, hright⟩

/-- Exact splitting of inter-cell leakage energy under partition refinement:
`tr(P₀ H (1 - P₀) H P₀) = tr(P₀ H (1 - P₁) H P₀) + tr(P₀ H (P₁ - P₀) H P₀)`. -/
theorem leakage_pythagorean_split [DecidableEq I] (part : I → C) (part' : I → C')
    (H : Matrix I I ℝ) :
    let P₀ := cellProj part
    let P₁ := cellProj part'
    Matrix.trace (P₀ * H * (1 - P₀) * H * P₀) =
      Matrix.trace (P₀ * H * (1 - P₁) * H * P₀) + Matrix.trace (P₀ * H * (P₁ - P₀) * H * P₀) := by
  intro P₀ P₁
  have hdec : (1 - P₀ : Matrix I I ℝ) = (1 - P₁) + (P₁ - P₀) := by abel
  rw [hdec]
  have hexp :
      P₀ * H * ((1 - P₁) + (P₁ - P₀)) * H * P₀ =
        P₀ * H * (1 - P₁) * H * P₀ + P₀ * H * (P₁ - P₀) * H * P₀ := by
    noncomm_ring
  rw [hexp, Matrix.trace_add]

/-- Refinement reduces external leakage energy out of `im P₀`:
`tr (P₀ H (1 - P₁) H P₀) ≤ tr (P₀ H (1 - P₀) H P₀)`. -/
theorem leakage_refine_le [DecidableEq I] (part : I → C) (part' : I → C') (q : C' → C)
    (hfac : ∀ i : I, q (part' i) = part i)
    (hnonempty' : ∀ c' : C', ∃ i : I, part' i = c')
    (hq : Function.Surjective q)
    (H : Matrix I I ℝ) (hHT : Hᵀ = H) :
    let P₀ := cellProj part
    let P₁ := cellProj part'
    Matrix.trace (P₀ * H * (1 - P₁) * H * P₀) ≤ Matrix.trace (P₀ * H * (1 - P₀) * H * P₀) := by
  intro P₀ P₁
  have hnonempty : ∀ c : C, ∃ i : I, part i = c := by
    intro c
    rcases hq c with ⟨c', rfl⟩
    rcases hnonempty' c' with ⟨i, hi⟩
    exact ⟨i, by rw [← hi, hfac i]⟩
  have hsplit := leakage_pythagorean_split part part' H
  dsimp only at hsplit
  have hP₁ : P₁ * P₁ = P₁ := cellProj_idem part' hnonempty'
  have hP₀ : P₀ * P₀ = P₀ := cellProj_idem part hnonempty
  have hP₁T : P₁ᵀ = P₁ := cellProj_transpose part'
  have hP₀T : P₀ᵀ = P₀ := cellProj_transpose part
  rcases cellProj_refine_absorb part part' q hfac hnonempty' with ⟨h10, h01⟩
  have hΔ_T : (P₁ - P₀)ᵀ = P₁ - P₀ := by
    rw [Matrix.transpose_sub, hP₁T, hP₀T]
  have hΔ_idem : (P₁ - P₀) * (P₁ - P₀) = P₁ - P₀ := by
    calc
      (P₁ - P₀) * (P₁ - P₀) = P₁ * P₁ - P₁ * P₀ - P₀ * P₁ + P₀ * P₀ := by noncomm_ring
      _ = P₁ - P₀ - P₀ + P₀ := by rw [hP₁, h10, h01, hP₀]
      _ = P₁ - P₀ := by abel
  let A : Matrix I I ℝ := (P₁ - P₀) * H * P₀
  have hterm : P₀ * H * (P₁ - P₀) * H * P₀ = Aᵀ * A := by
    rw [show Aᵀ = P₀ * H * (P₁ - P₀) from by
      simp only [A, Matrix.transpose_mul, hP₀T, hHT, hΔ_T, Matrix.mul_assoc]]
    calc
      P₀ * H * (P₁ - P₀) * H * P₀
          = P₀ * H * ((P₁ - P₀) * (P₁ - P₀)) * H * P₀ := by rw [hΔ_idem]
      _ = (P₀ * H * (P₁ - P₀)) * ((P₁ - P₀) * H * P₀) := by simp only [Matrix.mul_assoc]
  have hnn : 0 ≤ Matrix.trace (P₀ * H * (P₁ - P₀) * H * P₀) := by
    rw [hterm]
    have hT : Aᵀ * A = Aᵀ * (Aᵀ)ᵀ := by rw [Matrix.transpose_transpose]
    rw [hT, trace_mul_transpose_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_right hnn).trans_eq hsplit.symm

end PartitionRefinement

section DiscreteEndpointAndForcedSplit

theorem cellInd_id {I : Type*} [DecidableEq I] : cellInd (id : I → I) = (1 : Matrix I I ℝ) := by
  ext i j
  simp [cellInd, Matrix.one_apply]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cellCard_id (i : I) : cellCard (id : I → I) i = 1 := by
  unfold cellCard
  have hs : (Finset.univ.filter fun j : I => id j = i) = {i} := by
    ext j
    simp
  rw [hs, Finset.card_singleton]

theorem cellProj_id : cellProj (id : I → I) = (1 : Matrix I I ℝ) := by
  unfold cellProj invCellDiag
  rw [cellInd_id, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · simp [cellCard_id]
  · rfl

/-- The finest partition `id : I → I` has zero leakage, zero defect, and reproduces `H`
identically (`IsEquitable H id H`). -/
theorem discrete_partition_exact (H : Matrix I I ℝ) :
    quotientMatrix (id : I → I) H = H ∧
      IsEquitable H (id : I → I) H ∧
      (1 - cellProj (id : I → I)) * H * cellProj (id : I → I) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold quotientMatrix
    have h1 : invCellDiag (id : I → I) = (1 : Matrix I I ℝ) := by
      ext i j
      rw [invCellDiag, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp [cellCard_id]
    rw [h1, cellInd_id, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · rw [← equivariant_iff_equitable, cellInd_id, Matrix.mul_one, Matrix.one_mul]
  · rw [cellProj_id, sub_self, zero_mul, zero_mul]

omit [DecidableEq I] in
/-- **Forced Cell-Split Witness:** If `part : I → C` is not equitable for `H` with quotient
`quotientMatrix part H`, then some coarse cell contains two indices `i₁, i₂` with unequal
cell-row-sums into a common target cell `c'`. -/
theorem exists_split_pair_of_not_equitable {C : Type*} [Fintype C] [DecidableEq C]
    (H : Matrix I I ℝ) (part : I → C)
    (hne : ¬ IsEquitable H part (quotientMatrix part H)) :
    ∃ (i₁ i₂ : I) (c' : C), part i₁ = part i₂ ∧
      (∑ j : I, if part j = c' then H i₁ j else 0) ≠
        (∑ j : I, if part j = c' then H i₂ j else 0) := by
  by_contra hconst
  push Not at hconst
  apply hne
  intro i c'
  let rowSum : I → ℝ := fun k => ∑ j : I, if part j = c' then H k j else 0
  have hsum :
      (∑ k : I, if part k = part i then rowSum k else 0) =
        (cellCard part (part i) : ℝ) * rowSum i := by
    have hcongr :
        (∑ k : I, if part k = part i then rowSum k else 0) =
          ∑ k : I, if part k = part i then rowSum i else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · exact hconst k i c' hk
      · rfl
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cellCard]
  have hq :
      quotientMatrix part H (part i) c' =
        ((cellCard part (part i) : ℝ))⁻¹ * ∑ k : I, if part k = part i then rowSum k else 0 := by
    unfold quotientMatrix invCellDiag
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, mul_cellInd_apply]
    unfold cellInd
    split_ifs <;> simp [rowSum]
  rw [hq, hsum, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have hcpos : 0 < cellCard part (part i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact_mod_cast hcpos.ne'

end DiscreteEndpointAndForcedSplit

end InfoGeometry.Nuclear.CellRefinement
