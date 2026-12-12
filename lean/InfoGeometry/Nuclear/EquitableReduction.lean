/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Equitable Partition Reduction, Cell Projectors, and Quotient Spectral Lift

Formalizes exact coarse-graining of a finite operator `H : Matrix I I ℝ` along
a partition `part : I → C`:

1. `cellInd part` (`U_{ic} = 1_{part i = c}`) and `isEquitable`:
   proves `equivariant_iff_equitable`:
   `H * U = U * B ↔ ∀ i c', (∑ j with part j = c', H i j) = B (part i) c'`.
2. `pow_intertwine` & `eigenvector_lift`:
   under `H * U = U * B`, `H ^ k * U = U * B ^ k` for every `k : ℕ`, and any
   quotient eigenvector `B *ᵥ v = μ • v` lifts to a full eigenvector
   `H *ᵥ (U *ᵥ v) = μ • (U *ᵥ v)` (nonvanishing whenever `part` is surjective).
3. `cellProj`:
   the cell-averaging orthogonal projector `P_{ij} = ∑_c U_{ic} U_{jc} / |part⁻¹(c)|`
   satisfying `P * P = P`, `Pᵀ = P`, `P * U = U`, and `Uᵀ * P = Uᵀ` whenever all
   cells are nonempty.
-/

namespace InfoGeometry.Nuclear.EquitableReduction

open scoped BigOperators Matrix

section Intertwining

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

/-- Cell indicator / prolongation matrix `U_{ic} = 1` if `part i = c` else `0`. -/
def cellInd (part : I → C) : Matrix I C ℝ :=
  fun i c => if part i = c then 1 else 0

/-- Size `|part⁻¹(c)|` of cell `c`. -/
def cellCard (part : I → C) (c : C) : ℕ :=
  (Finset.univ.filter fun i : I => part i = c).card

/-- Equitability condition: the row sum of `H` from `i` into target cell `c'` depends only
on the source cell `part i` via `B (part i) c'`. -/
def IsEquitable (H : Matrix I I ℝ) (part : I → C) (B : Matrix C C ℝ) : Prop :=
  ∀ (i : I) (c' : C), (∑ j : I, if part j = c' then H i j else 0) = B (part i) c'

omit [Fintype I] in
theorem cellInd_mul_apply (part : I → C) (B : Matrix C C ℝ) (i : I) (c' : C) :
    (cellInd part * B) i c' = B (part i) c' := by
  rw [Matrix.mul_apply]
  unfold cellInd
  have hterm :
      (∑ c : C, (if part i = c then (1 : ℝ) else 0) * B c c') =
        ∑ c : C, if part i = c then B c c' else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [hterm]
  simp [Finset.sum_ite_eq]

omit [Fintype C] in
theorem mul_cellInd_apply (H : Matrix I I ℝ) (part : I → C) (i : I) (c' : C) :
    (H * cellInd part) i c' = ∑ j : I, if part j = c' then H i j else 0 := by
  rw [Matrix.mul_apply]
  unfold cellInd
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Equitable Intertwining Equivalence:** `H * U = U * B` iff `(part, B)` is equitable for `H`. -/
theorem equivariant_iff_equitable (H : Matrix I I ℝ) (part : I → C) (B : Matrix C C ℝ) :
    H * cellInd part = cellInd part * B ↔ IsEquitable H part B := by
  constructor
  · intro h i c'
    have hij := congrArg (fun M : Matrix I C ℝ => M i c') h
    rwa [mul_cellInd_apply, cellInd_mul_apply] at hij
  · intro heq
    ext i c'
    rw [mul_cellInd_apply, cellInd_mul_apply]
    exact heq i c'

/-- Polynomial intertwining by induction: `H * U = U * B` propagates to all powers `H^k * U = U * B^k`. -/
theorem pow_intertwine [DecidableEq I] {H : Matrix I I ℝ} {part : I → C} {B : Matrix C C ℝ}
    (hInt : H * cellInd part = cellInd part * B) :
    ∀ k : ℕ, H ^ k * cellInd part = cellInd part * B ^ k
  | 0 => by simp
  | k + 1 => by
      calc
        H ^ (k + 1) * cellInd part = (H ^ k * H) * cellInd part := by rw [pow_succ]
        _ = H ^ k * (H * cellInd part) := by rw [Matrix.mul_assoc]
        _ = H ^ k * (cellInd part * B) := by rw [hInt]
        _ = (H ^ k * cellInd part) * B := by rw [← Matrix.mul_assoc]
        _ = (cellInd part * B ^ k) * B := by rw [pow_intertwine hInt k]
        _ = cellInd part * B ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ]

omit [Fintype I] in
/-- Prolongation `U *ᵥ v` is injective whenever every cell is nonempty (`∀ c, 0 < cellCard part c`). -/
theorem cellInd_mulVec_inj (part : I → C) (hsurj : ∀ c : C, ∃ i : I, part i = c)
    {v₁ v₂ : C → ℝ} (hv : cellInd part *ᵥ v₁ = cellInd part *ᵥ v₂) :
    v₁ = v₂ := by
  ext c
  rcases hsurj c with ⟨i, hi⟩
  have hrow : (cellInd part *ᵥ v₁) i = (cellInd part *ᵥ v₂) i := congrFun hv i
  have hev : ∀ v : C → ℝ, (cellInd part *ᵥ v) i = v (part i) := by
    intro v
    simp [Matrix.mulVec, dotProduct, cellInd, Finset.sum_ite_eq]
  rw [hev v₁, hev v₂, hi] at hrow
  exact hrow

/-- **Quotient Eigenvector Lift:** Every eigenvector `B *ᵥ v = μ • v` of an equitable quotient
lifts to an exact eigenvector `H *ᵥ (U *ᵥ v) = μ • (U *ᵥ v)` of the full matrix `H`. -/
theorem eigenvector_lift {H : Matrix I I ℝ} {part : I → C} {B : Matrix C C ℝ}
    (hInt : H * cellInd part = cellInd part * B)
    {v : C → ℝ} {μ : ℝ} (heig : B *ᵥ v = μ • v) :
    H *ᵥ (cellInd part *ᵥ v) = μ • (cellInd part *ᵥ v) := by
  calc
    H *ᵥ (cellInd part *ᵥ v) = (H * cellInd part) *ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = (cellInd part * B) *ᵥ v := by rw [hInt]
    _ = cellInd part *ᵥ (B *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = cellInd part *ᵥ (μ • v) := by rw [heig]
    _ = μ • (cellInd part *ᵥ v) := by rw [Matrix.mulVec_smul]

end Intertwining

section CellProjector

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- Gram matrix `Uᵀ * U = diag(|part⁻¹(c)|)` of cell indicator columns. -/
theorem cellInd_transpose_mul_cellInd (part : I → C) :
    (cellInd part)ᵀ * cellInd part = Matrix.diagonal (fun c => (cellCard part c : ℝ)) := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [Matrix.transpose_apply, cellInd, ↓reduceIte, cellCard]
    have hsum :
        (∑ i : I, (if part i = c₁ then (1 : ℝ) else 0) * (if part i = c₁ then 1 else 0)) =
          ∑ i : I, if part i = c₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsum, Finset.sum_boole]
  · simp only [Matrix.transpose_apply, cellInd, hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2
    · exact (hc (h1.symm.trans h2)).elim
    · simp
    · simp
    · simp

/-- Inverse cell-size diagonal `D⁻¹`. -/
noncomputable def invCellDiag (part : I → C) : Matrix C C ℝ :=
  Matrix.diagonal fun c => ((cellCard part c : ℝ))⁻¹

/-- Orthogonal cell-averaging projector `P = U * D⁻¹ * Uᵀ`. -/
noncomputable def cellProj (part : I → C) : Matrix I I ℝ :=
  cellInd part * invCellDiag part * (cellInd part)ᵀ

omit [Fintype C] in
theorem cellCard_pos_of_nonempty (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c)
    (c : C) : 0 < (cellCard part c : ℝ) := by
  rcases hnonempty c with ⟨i, hi⟩
  have hpos : 0 < cellCard part c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact_mod_cast hpos

theorem cellProj_transpose (part : I → C) :
    (cellProj part)ᵀ = cellProj part := by
  unfold cellProj invCellDiag
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem cellProj_mul_cellInd (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c) :
    cellProj part * cellInd part = cellInd part := by
  have hdiag :
      invCellDiag part * ((cellInd part)ᵀ * cellInd part) = (1 : Matrix C C ℝ) := by
    rw [cellInd_transpose_mul_cellInd, invCellDiag, Matrix.diagonal_mul_diagonal]
    ext c₁ c₂
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hc
    · have hne : (cellCard part c₁ : ℝ) ≠ 0 := (cellCard_pos_of_nonempty part hnonempty c₁).ne'
      exact inv_mul_cancel₀ hne
    · rfl
  calc
    cellProj part * cellInd part
        = cellInd part * (invCellDiag part * ((cellInd part)ᵀ * cellInd part)) := by
            unfold cellProj
            simp only [Matrix.mul_assoc]
    _ = cellInd part * (1 : Matrix C C ℝ) := by rw [hdiag]
    _ = cellInd part := Matrix.mul_one _

theorem cellInd_transpose_mul_cellProj (part : I → C)
    (hnonempty : ∀ c : C, ∃ i : I, part i = c) :
    (cellInd part)ᵀ * cellProj part = (cellInd part)ᵀ := by
  have h := congrArg Matrix.transpose (cellProj_mul_cellInd part hnonempty)
  rwa [Matrix.transpose_mul, cellProj_transpose] at h

/-- `cellProj part` is idempotent whenever every cell in `C` is nonempty. -/
theorem cellProj_idem (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c) :
    cellProj part * cellProj part = cellProj part := by
  calc
    cellProj part * cellProj part
        = (cellProj part * cellInd part) * invCellDiag part * (cellInd part)ᵀ := by
            unfold cellProj
            simp only [Matrix.mul_assoc]
    _ = cellInd part * invCellDiag part * (cellInd part)ᵀ := by
          rw [cellProj_mul_cellInd part hnonempty]
    _ = cellProj part := rfl

/-- Exact quotient matrix `B_quot = D⁻¹ * Uᵀ * H * U` of cell averages. -/
noncomputable def quotientMatrix (part : I → C) (H : Matrix I I ℝ) : Matrix C C ℝ :=
  invCellDiag part * (cellInd part)ᵀ * H * cellInd part

theorem cellInd_mul_quotientMatrix (part : I → C) (H : Matrix I I ℝ) :
    cellInd part * quotientMatrix part H = cellProj part * H * cellInd part := by
  unfold quotientMatrix cellProj
  simp only [Matrix.mul_assoc]

end CellProjector

section MatrixNoncommWitness

/-- Explicit non-commutativity witness for finite real nuclear operators. -/
theorem exists_noncomm_equitableMatrix :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply] at h01

end MatrixNoncommWitness

end InfoGeometry.Nuclear.EquitableReduction
