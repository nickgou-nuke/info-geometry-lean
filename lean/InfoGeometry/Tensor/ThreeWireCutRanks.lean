/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Symmetric three-wire tensor and cut ranks

A concrete symmetric tensor with one distinguished basis label 0.
The chosen model is explicit because the intake does not give component
formulas. Cut rank means matrix rank of a flattening.
-/
namespace InfoGeometry.Tensor.ThreeWireCutRanks

open Matrix

def pairWire {d : ℕ} [NeZero d] (i j k : Fin d) : ℝ :=
  if (i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k) ∨ (k = 0 ∧ i = j) then 1 else 0

def ghzWire {d : ℕ} (i j k : Fin d) : ℝ :=
  if i = j ∧ j = k then 1 else 0

theorem pairWire_swap₁₂ {d : ℕ} [NeZero d] (i j k : Fin d) :
    pairWire i j k = pairWire j i k := by
  unfold pairWire
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)

theorem pairWire_swap₂₃ {d : ℕ} [NeZero d] (i j k : Fin d) :
    pairWire i j k = pairWire i k j := by
  unfold pairWire
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem pairWire_zero_slice {d : ℕ} [NeZero d] (i j : Fin d) :
    pairWire i 0 j = if i = j then 1 else 0 := by
  unfold pairWire
  congr 1
  refine propext ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rintro (⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
  · exact h1.trans h2
  · exact h2
  · exact h2.trans h1.symm

def firstFlatten {d : ℕ} [NeZero d] : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => pairWire i jk.1 jk.2

def ghzFlatten {d : ℕ} : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => ghzWire i jk.1 jk.2

theorem pairWire_identity_minor {d : ℕ} [NeZero d] :
    (firstFlatten (d := d)).submatrix id (fun i => (0, i)) = 1 := by
  ext i j
  simp [firstFlatten, Matrix.submatrix_apply, pairWire_zero_slice, Matrix.one_apply]

theorem pairWire_rank {d : ℕ} [NeZero d] : (firstFlatten (d := d)).rank = d := by
  have h := Matrix.rank_submatrix_le (firstFlatten (d := d)) id (fun i => (0, i))
  rw [pairWire_identity_minor, Matrix.rank_one, Fintype.card_fin] at h
  have h' := Matrix.rank_le_card_height (firstFlatten (d := d))
  rw [Fintype.card_fin] at h'
  exact le_antisymm h' h

theorem ghz_identity_minor {d : ℕ} :
    (ghzFlatten (d := d)).submatrix id (fun i => (i, i)) = 1 := by
  ext i j
  simp [ghzFlatten, ghzWire, Matrix.submatrix_apply, Matrix.one_apply]

theorem ghz_rank {d : ℕ} : (ghzFlatten (d := d)).rank = d := by
  have h := Matrix.rank_submatrix_le (ghzFlatten (d := d)) id (fun i => (i, i))
  rw [ghz_identity_minor, Matrix.rank_one, Fintype.card_fin] at h
  have h' := Matrix.rank_le_card_height (ghzFlatten (d := d))
  rw [Fintype.card_fin] at h'
  exact le_antisymm h' h

def secondFlatten {d : ℕ} [NeZero d] : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => pairWire jk.1 i jk.2

def thirdFlatten {d : ℕ} [NeZero d] : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => pairWire jk.1 jk.2 i

theorem secondFlatten_eq {d : ℕ} [NeZero d] :
    secondFlatten (d := d) = firstFlatten := by
  ext i jk
  exact pairWire_swap₁₂ _ _ _

theorem thirdFlatten_eq {d : ℕ} [NeZero d] :
    thirdFlatten (d := d) = firstFlatten := by
  ext i jk
  change pairWire jk.1 jk.2 i = pairWire i jk.1 jk.2
  rw [pairWire_swap₂₃, pairWire_swap₁₂]

theorem all_cut_ranks {d : ℕ} [NeZero d] :
    (firstFlatten (d := d)).rank = d ∧ (secondFlatten (d := d)).rank = d ∧
      (thirdFlatten (d := d)).rank = d := by
  rw [secondFlatten_eq, thirdFlatten_eq]
  exact ⟨pairWire_rank, pairWire_rank, pairWire_rank⟩

def ghzSecondFlatten {d : ℕ} : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => ghzWire jk.1 i jk.2

def ghzThirdFlatten {d : ℕ} : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => ghzWire jk.1 jk.2 i

theorem ghz_all_cut_ranks {d : ℕ} :
    (ghzFlatten (d := d)).rank = d ∧ (ghzSecondFlatten (d := d)).rank = d ∧
      (ghzThirdFlatten (d := d)).rank = d := by
  have h₂ : ghzSecondFlatten (d := d) = ghzFlatten := by
    ext i jk
    unfold ghzSecondFlatten ghzFlatten ghzWire
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2⟩
  have h₃ : ghzThirdFlatten (d := d) = ghzFlatten := by
    ext i jk
    unfold ghzThirdFlatten ghzFlatten ghzWire
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h1.trans h2).symm, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, (h1.trans h2).symm⟩
  rw [h₂, h₃]
  exact ⟨ghz_rank, ghz_rank, ghz_rank⟩

end InfoGeometry.Tensor.ThreeWireCutRanks
