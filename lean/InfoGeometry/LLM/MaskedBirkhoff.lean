/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AlignmentPolytope
import InfoGeometry.LLM.EdgeMask

/-!
# Which restricted Birkhoff polytopes are described by edge masks?

The face obtained by setting the forbidden entries to zero is precisely the
convex hull of all perfect matchings in the mask. Apply the hard-candidate
criterion to decide when that face equals a supplied alignment hull.
-/

namespace InfoGeometry.BalancedAttention

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bistochastic tables supported inside the selected edges. -/
def maskedBirkhoff (edge : n → n → Prop) : Set (Matrix n n ℝ) :=
  {P | P ∈ doublyStochastic ℝ n ∧ ∀ i j, ¬ edge i j → P i j = 0}

/-- A positive weight cannot be hidden on a forbidden edge by other
permutations with nonnegative weights. -/
theorem positive_weight_supported (edge : n → n → Prop)
    {P : Matrix n n ℝ} (hP : P ∈ maskedBirkhoff edge) (w : Equiv.Perm n → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (he : ∑ σ, w σ • σ.permMatrix ℝ = P)
    {σ : Equiv.Perm n} (hs : 0 < w σ) (i : n) : edge i (σ i) := by
  by_contra hbad
  have hz := hP.2 i (σ i) hbad
  have hn (τ : Equiv.Perm n) : 0 ≤ (w τ • τ.permMatrix ℝ) i (σ i) := by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw τ) (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
  have hle : (w σ • σ.permMatrix ℝ) i (σ i) ≤ P i (σ i) := by
    rw [← he, Matrix.sum_apply]
    exact Finset.single_le_sum (fun τ _ => hn τ) (Finset.mem_univ σ)
  have hdiag : σ.permMatrix ℝ i (σ i) = 1 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [hz, Matrix.smul_apply, hdiag, smul_eq_mul, mul_one] at hle
  exact hs.not_ge hle

/-- Masked Birkhoff–von Neumann, including masks with no perfect matching. -/
theorem maskedBirkhoff_eq_alignmentHull (edge : n → n → Prop) :
    maskedBirkhoff edge = alignmentHull {σ : Equiv.Perm n | ∀ i, edge i (σ i)} := by
  classical
  let A := {σ : Equiv.Perm n | ∀ i, edge i (σ i)}
  refine Set.Subset.antisymm ?_ ?_
  · intro P hP
    obtain ⟨w, hw, hs, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP.1
    let s := Finset.univ.filter (fun σ => 0 < w σ)
    have hout (σ : Equiv.Perm n) (hσ : σ ∉ s) : w σ = 0 :=
      le_antisymm (le_of_not_gt fun hp =>
        hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hp⟩)) (hw σ)
    have hsum : ∑ σ ∈ s, w σ = 1 := by
      refine Eq.trans ?_ hs
      exact Finset.sum_subset (Finset.subset_univ s) (fun σ _ h => hout σ h)
    have hcomb : ∑ σ ∈ s, w σ • σ.permMatrix ℝ = P := by
      refine Eq.trans ?_ he
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro σ _ h
      rw [hout σ h, zero_smul]
    rw [← hcomb]
    refine (convex_convexHull ℝ _).sum_mem (fun σ _ => hw σ) hsum ?_
    intro σ hσ
    exact (permMatrix_mem_alignmentHull_iff A σ).mpr
      (positive_weight_supported edge hP w hw he (Finset.mem_filter.mp hσ).2)
  · intro P hP
    refine ⟨alignmentHull_subset_doublyStochastic A hP, ?_⟩
    intro i j hij
    have hc : Convex ℝ {X : Matrix n n ℝ | X i j = 0} := by
      intro X hX Y hY a b _ _ _
      change X i j = 0 at hX
      change Y i j = 0 at hY
      change (a • X + b • Y) i j = 0
      simp only [Matrix.add_apply, Matrix.smul_apply, hX, hY, smul_zero, add_zero]
    refine convexHull_min ?_ hc hP
    rintro _ ⟨σ, hσ, rfl⟩
    have hne : σ i ≠ j := fun he => hij (he ▸ hσ i)
    change σ.permMatrix ℝ i j = 0
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, hne, Ne.symm hne]

/-- Hard and convex exactness give the same test, even for the empty hull. -/
theorem alignmentHull_eq_masked_iff (A : Set (Equiv.Perm n)) (edge : n → n → Prop) :
    alignmentHull A = maskedBirkhoff edge ↔
      EdgeMask.exactOn (fun σ : Equiv.Perm n => fun i => σ i) (fun σ => σ ∈ A) edge := by
  rw [maskedBirkhoff_eq_alignmentHull]
  constructor
  · intro h σ
    change σ ∈ A ↔ ∀ i, edge i (σ i)
    rw [← permMatrix_mem_alignmentHull_iff A σ, h]
    exact permMatrix_mem_alignmentHull_iff _ σ
  · intro h
    exact congrArg alignmentHull (Set.ext h)

/-- A global grammar restriction is mask-expressible exactly when it
contains every permutation made entirely from its allowed edges. -/
theorem exists_mask_iff_recombination (A : Set (Equiv.Perm n)) :
    (∃ edge, alignmentHull A = maskedBirkhoff edge) ↔
      ∀ σ : Equiv.Perm n, (∀ i, ∃ τ ∈ A, τ i = σ i) → σ ∈ A := by
  simp only [alignmentHull_eq_masked_iff]
  exact EdgeMask.exists_exact_iff (fun σ : Equiv.Perm n => fun i => σ i) (fun σ => σ ∈ A)

end InfoGeometry.BalancedAttention
