/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.AttentionPolarizedSinkhornBridge
set_option autoImplicit false

/-!
# Positive support under matrix composition

The positive support of a nonnegative matrix is a relation, not generally an
order.  This file records the exact composition law: a two-edge path through a
positive intermediate matrix entry gives a positive entry of the matrix
product.  It does not assert transitivity of the support of a single matrix.
-/

namespace InfoGeometry.Canonical.Attention

/-- Positive entry support relation of a real square matrix. -/
def positiveSupport {α : Type*} (M : Matrix α α ℝ) (i j : α) : Prop :=
  0 < M i j

section PositiveSupportComposition

variable {α : Type*} [Fintype α]

/-- A composable pair of positive-support edges gives an edge in the support
of the product, provided both matrices have nonnegative entries. -/
theorem positiveSupport_mul_of_intermediate
    (M N : Matrix α α ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (hN : ∀ i j, 0 ≤ N i j)
    {i j : α}
    (hpath : ∃ k, positiveSupport M i k ∧ positiveSupport N k j) :
    positiveSupport (M * N) i j := by
  rcases hpath with ⟨k, hik, hkj⟩
  change 0 < (M * N) i j
  rw [Matrix.mul_apply]
  have hterm : 0 < M i k * N k j := mul_pos hik hkj
  have hle : M i k * N k j ≤ ∑ l : α, M i l * N l j := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun l => M i l * N l j)
      (fun l _ => mul_nonneg (hM i l) (hN l j))
      (Finset.mem_univ k)
  exact lt_of_lt_of_le hterm hle

/-- Every positive entry of a doubly stochastic matrix occurs in a permutation
matrix with positive coefficient in its Birkhoff decomposition. This is the
precise finite-stage support statement behind the cycle obstruction: the
positive edge is carried by an actual permutation summand, rather than being
mistaken for a strict causal edge. -/
theorem doublyStochastic_positive_entry_in_positive_permutation_summand
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n))
    {i j : Fin n} (hij : 0 < M i j) :
    ∃ (w : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)),
      (∀ ρ, 0 ≤ w ρ) ∧ 0 < w σ ∧ 0 < σ.permMatrix ℝ i j := by
  obtain ⟨w, hw, hweight, hdecomp⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic (M := M) hM
  have hentry : M i j = ∑ σ, w σ * σ.permMatrix ℝ i j := by
    rw [← hdecomp]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, mul_ite]
  have hterms : ∀ σ : Equiv.Perm (Fin n),
      0 ≤ w σ * σ.permMatrix ℝ i j := by
    intro σ
    apply mul_nonneg (hw σ)
    by_cases hσ : σ i = j
    · simp [Equiv.Perm.permMatrix, hσ]
    · simp [Equiv.Perm.permMatrix, hσ]
  have hex : ∃ σ : Equiv.Perm (Fin n), 0 < w σ * σ.permMatrix ℝ i j := by
    have hsum : 0 < ∑ σ : Equiv.Perm (Fin n), w σ * σ.permMatrix ℝ i j := by
      rw [← hentry]
      exact hij
    rcases (Finset.sum_pos_iff_of_nonneg (fun σ _ => hterms σ)).mp hsum with
      ⟨σ, _hσmem, hσ⟩
    exact ⟨σ, hσ⟩
  obtain ⟨σ, hσ⟩ := hex
  have hperm_nonneg : 0 ≤ σ.permMatrix ℝ i j := by
    by_cases h : σ i = j <;> simp [Equiv.Perm.permMatrix, h]
  have hwpos : 0 < w σ := by
    by_contra h
    have hwle : w σ ≤ 0 := le_of_not_gt h
    have hwzero : w σ = 0 := le_antisymm hwle (hw σ)
    rw [hwzero, zero_mul] at hσ
    exact (lt_irrefl 0 hσ)
  have hpermpos : 0 < σ.permMatrix ℝ i j := by
    by_contra h
    have hpermle : σ.permMatrix ℝ i j ≤ 0 := le_of_not_gt h
    have hpermzero : σ.permMatrix ℝ i j = 0 := le_antisymm hpermle hperm_nonneg
    rw [hpermzero, mul_zero] at hσ
    exact (lt_irrefl 0 hσ)
  exact ⟨w, σ, hw, hwpos, hpermpos⟩

/-- Every edge of the support of a finite doubly stochastic matrix has a
return path in the same support.  The edge occurs in a positive Birkhoff
summand; following that summand's permutation cycle supplies the return path.
Thus positive support is symmetric after taking transitive closure, even
though the one-step support relation need not itself be symmetric. -/
theorem doublyStochastic_positive_entry_has_support_return_path
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ doublyStochastic ℝ (Fin n))
    {i j : Fin n} (hij : 0 < M i j) :
    Relation.ReflTransGen (positiveSupport M) j i := by
  obtain ⟨w, hw, _hweight, hdecomp⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic (M := M) hM
  have hentry_ij : M i j = ∑ ρ : Equiv.Perm (Fin n),
      w ρ * ρ.permMatrix ℝ i j := by
    rw [← hdecomp]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, mul_ite]
  have hterms_ij : ∀ ρ : Equiv.Perm (Fin n),
      0 ≤ w ρ * ρ.permMatrix ℝ i j := by
    intro ρ
    apply mul_nonneg (hw ρ)
    by_cases hρ : ρ i = j <;>
      simp [Equiv.Perm.permMatrix, hρ]
  have hex : ∃ ρ : Equiv.Perm (Fin n), 0 < w ρ * ρ.permMatrix ℝ i j := by
    have hsum : 0 < ∑ ρ : Equiv.Perm (Fin n), w ρ * ρ.permMatrix ℝ i j := by
      rw [← hentry_ij]
      exact hij
    rcases (Finset.sum_pos_iff_of_nonneg (fun ρ _ => hterms_ij ρ)).mp hsum with
      ⟨ρ, _hρmem, hρ⟩
    exact ⟨ρ, hρ⟩
  obtain ⟨σ, hσ⟩ := hex
  have hσij : σ i = j := by
    by_contra hneq
    have hzero : σ.permMatrix ℝ i j = 0 := by
      simp [Equiv.Perm.permMatrix, hneq]
    rw [hzero, mul_zero] at hσ
    exact (lt_irrefl 0 hσ)
  have hwσ : 0 < w σ := by
    by_contra h
    have hle : w σ ≤ 0 := le_of_not_gt h
    have hz : w σ = 0 := le_antisymm hle (hw σ)
    rw [hz, zero_mul] at hσ
    exact (lt_irrefl 0 hσ)
  have hedge (a : Fin n) : positiveSupport M a (σ a) := by
    change 0 < M a (σ a)
    have hentry : M a (σ a) = ∑ ρ : Equiv.Perm (Fin n),
        w ρ * ρ.permMatrix ℝ a (σ a) := by
      rw [← hdecomp]
      simp [Matrix.sum_apply, Equiv.Perm.permMatrix, mul_ite]
    have hterms : ∀ ρ : Equiv.Perm (Fin n),
        0 ≤ w ρ * ρ.permMatrix ℝ a (σ a) := by
      intro ρ
      apply mul_nonneg (hw ρ)
      by_cases hρ : ρ a = σ a <;>
        simp [Equiv.Perm.permMatrix, hρ]
    have hterm : 0 < w σ * σ.permMatrix ℝ a (σ a) := by
      have hmatrix : σ.permMatrix ℝ a (σ a) = 1 := by
        simp [Equiv.Perm.permMatrix]
      rw [hmatrix, mul_one]
      exact hwσ
    have hle : w σ * σ.permMatrix ℝ a (σ a) ≤
        ∑ ρ : Equiv.Perm (Fin n), w ρ * ρ.permMatrix ℝ a (σ a) :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun ρ : Equiv.Perm (Fin n) => w ρ * ρ.permMatrix ℝ a (σ a))
        (fun ρ _ => hterms ρ) (Finset.mem_univ σ)
    rw [hentry]
    exact lt_of_lt_of_le hterm hle
  have hcycle : ∃ m : ℕ, 0 < m ∧ σ ^ m = 1 := by
    exact ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩
  obtain ⟨m, hm, hpow⟩ := hcycle
  have hreturn : (σ ^ m) i = i := by rw [hpow]; rfl
  have hpathAux : ∀ k : ℕ,
      Relation.ReflTransGen (positiveSupport M) (σ i) ((σ ^ (k + 1)) i) := by
    intro k
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (positiveSupport M) (σ i) (σ i))
    | succ k ih =>
        have hnext : (σ ^ (k + 1 + 1)) i = σ ((σ ^ (k + 1)) i) := by
          rw [pow_succ']
          rfl
        rw [hnext]
        exact Relation.ReflTransGen.tail ih (hedge ((σ ^ (k + 1)) i))
  have hm' : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hpath : Relation.ReflTransGen (positiveSupport M) (σ i) i := by
    have h := hpathAux (m - 1)
    rw [hm', hreturn] at h
    exact h
  simpa [hσij] using hpath

end PositiveSupportComposition

end InfoGeometry.Canonical.Attention
