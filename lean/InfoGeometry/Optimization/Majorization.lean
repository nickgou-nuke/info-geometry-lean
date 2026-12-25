/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# Finite real majorization and doubly stochastic matrices

For each cardinality, comparing the largest subset sums is equivalent
to saying that every subset sum on the left is bounded by some subset
sum of the same size on the right. This formulation needs no order on
the index type. Entries can have either sign.

The reverse implication of the matrix characterization uses Mathlib's
Birkhoff decomposition. The forward implication first controls every
linear functional by a value on the permutation orbit and then separates
a point from the closed convex hull of this finite orbit.
-/

namespace InfoGeometry.Optimization

open Finset Matrix

variable {n : Type*} [Fintype n]

/-- Finite majorization by equality of totals and comparison of top sums. -/
def majorized (x y : n → ℝ) : Prop :=
  (∑ i, x i) = ∑ i, y i ∧
  ∀ s : Finset n, ∃ t : Finset n, t.card = s.card ∧ (∑ i ∈ s, x i) ≤ ∑ i ∈ t, y i

/-- Sum a signed function over successively smaller upper level sets of
the cost. Each layer contributes its cost increment times a nonnegative sum. -/
private theorem upper_sum_bound (c z : n → ℝ)
    (hz : ∀ s : Finset n, (∀ i ∈ s, ∀ j ∉ s, c j < c i) → 0 ≤ ∑ i ∈ s, z i)
    (s : Finset n) :
    ∀ a : ℝ, (∀ i ∈ s, a ≤ c i) → (∀ i ∈ s, ∀ j ∉ s, c j < c i) →
      a * (∑ i ∈ s, z i) ≤ ∑ i ∈ s, c i * z i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha hs
    rcases eq_empty_or_nonempty s with rfl | hne
    · simp
    obtain ⟨p, hp, hmin⟩ := exists_min_image s c hne
    let t := s.filter fun i => c p < c i
    have hsub : t ⊂ s := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (lt_irrefl (c p)) (mem_filter.mp (h hp)).2
    have htop : ∀ i ∈ t, ∀ j ∉ t, c j < c i := by
      intro i hi j hj
      obtain ⟨hi', hpi⟩ := mem_filter.mp hi
      by_cases hjs : j ∈ s
      · have hjp : c j ≤ c p := le_of_not_gt fun h => hj (mem_filter.mpr ⟨hjs, h⟩)
        exact hjp.trans_lt hpi
      · exact hs i hi' j hjs
    have hrest := ih t hsub (c p) (fun i hi => (mem_filter.mp hi).2.le) htop
    have hzero : (∑ i ∈ t, (c i * z i - c p * z i)) =
        ∑ i ∈ s, (c i * z i - c p * z i) := by
      refine sum_subset hsub.1 ?_
      intro i hi hit
      have hle : c i ≤ c p := le_of_not_gt fun h => hit (mem_filter.mpr ⟨hi, h⟩)
      rw [hle.antisymm (hmin i hi), sub_self]
    calc
      _ ≤ c p * (∑ i ∈ s, z i) := mul_le_mul_of_nonneg_right (ha p hp) (hz s hs)
      _ ≤ _ := by
        rw [← sub_nonneg, Finset.mul_sum, ← sum_sub_distrib, ← hzero,
          sum_sub_distrib, ← Finset.mul_sum]
        exact sub_nonneg.mpr hrest

variable [DecidableEq n]

/-- A maximizer cannot contain a strictly inverted pair. -/
private theorem ordered_permutation (c y : n → ℝ) :
    ∃ σ : Equiv.Perm n, ∀ i j, c i < c j → y (σ i) ≤ y (σ j) := by
  obtain ⟨σ, _, hσ⟩ := exists_max_image univ
    (fun τ : Equiv.Perm n => ∑ i, c i * y (τ i)) univ_nonempty
  refine ⟨σ, fun i j hij => ?_⟩
  by_contra! hji
  have hne : i ≠ j := fun h => hij.ne (congrArg c h)
  let τ := (Equiv.swap i j).trans σ
  have hlt : (∑ k ∈ ({i, j} : Finset n), c k * y (σ k)) <
      ∑ k ∈ ({i, j} : Finset n), c k * y (τ k) := by
    simp only [sum_pair hne, τ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact mul_add_mul_lt_mul_add_mul hij hji
  apply (hσ τ (mem_univ _)).not_gt
  rw [← sum_add_sum_compl ({i, j} : Finset n), ← sum_add_sum_compl ({i, j} : Finset n)]
  refine add_lt_add_of_lt_of_le hlt (le_of_eq (sum_congr rfl ?_))
  intro k hk
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  rw [show τ k = σ k by rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hk'.1 hk'.2]]

/-- Compare the two differences of equal-size sets using a bijection. -/
private theorem top_sum (y : n → ℝ) (s t : Finset n) (hcard : t.card = s.card)
    (h : ∀ i ∈ s, ∀ j ∉ s, y j ≤ y i) :
    (∑ j ∈ t, y j) ≤ ∑ i ∈ s, y i := by
  let e := Finset.equivOfCardEq (card_sdiff_comm hcard)
  rw [← sub_nonneg, ← sum_sdiff_sub_sum_sdiff, sub_nonneg, ← sum_coe_sort (t \ s),
    ← sum_coe_sort (s \ t), ← e.sum_comp (fun i : ↥(s \ t) => y i)]
  exact sum_le_sum fun j _ => h _ (mem_sdiff.mp (e j).property).1 _ (mem_sdiff.mp j.property).2

/-- Every linear score on a majorized vector is bounded by a score
on a single permutation of the dominating vector. -/
theorem majorized.exists_perm_sum_mul_ge {x y : n → ℝ} (h : majorized x y) (c : n → ℝ) :
    ∃ σ : Equiv.Perm n, (∑ i, c i * x i) ≤ ∑ i, c i * y (σ i) := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · exact ⟨1, by simp⟩
  obtain ⟨σ, hσ⟩ := ordered_permutation c y
  refine ⟨σ, ?_⟩
  let z := fun i => y (σ i) - x i
  have hz : ∀ s : Finset n, (∀ i ∈ s, ∀ j ∉ s, c j < c i) → 0 ≤ ∑ i ∈ s, z i := by
    intro s hs
    obtain ⟨t, ht, hle⟩ := h.2 s
    have hy : (∑ j ∈ t, y j) ≤ ∑ i ∈ s.map σ.toEmbedding, y i := by
      refine top_sum y _ _ (by rw [card_map, ht]) ?_
      intro i hi j hj
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
      have hj' : σ.symm j ∉ s := fun hmem =>
        hj (mem_map.mpr ⟨σ.symm j, hmem, σ.apply_symm_apply j⟩)
      simpa only [Equiv.apply_symm_apply, Equiv.toEmbedding_apply] using
        hσ _ _ (hs k hk _ hj')
    rw [sum_map] at hy
    dsimp only [z]
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hle.trans hy)
  obtain ⟨p, _, hmin⟩ := exists_min_image univ c univ_nonempty
  have hbound := upper_sum_bound c z hz univ (c p) hmin
    (fun _ _ j hj => (hj (mem_univ j)).elim)
  have hz0 : ∑ i, z i = 0 := by
    dsimp [z]
    rw [sum_sub_distrib, Equiv.sum_comp σ y, h.1, sub_self]
  rw [hz0, mul_zero] at hbound
  simpa only [z, mul_sub, sum_sub_distrib, sub_nonneg] using hbound

/-- A continuous linear functional on a finite coordinate space is a
weighted sum of its coordinates. -/
private theorem dual_expansion (f : StrongDual ℝ (n → ℝ)) (z : n → ℝ) :
    f z = ∑ i, f (Pi.single i 1) * z i := by
  calc
    _ = f (∑ i, Pi.single i (z i)) := congrArg f (Finset.univ_sum_single z).symm
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl ?_
      intro i _
      have he : (Pi.single i (z i) : n → ℝ) = z i • (Pi.single i 1 : n → ℝ) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [he, map_smul, smul_eq_mul, mul_comm]

/-- The permutahedron contains every vector majorized by its generator. -/
theorem majorized.mem_convexHull {x y : n → ℝ} (h : majorized x y) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm n => y ∘ σ) := by
  by_contra hx
  obtain ⟨f, _, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    ((Set.finite_range _).isClosed_convexHull ℝ) hx
  obtain ⟨σ, hσ⟩ := h.exists_perm_sum_mul_ge (fun i => f (Pi.single i 1))
  have hlt := (hf (y ∘ σ) (subset_convexHull _ _ ⟨σ, rfl⟩)).trans hfx
  rw [dual_expansion f (y ∘ σ), dual_expansion f x] at hlt
  exact hσ.not_gt hlt

theorem majorized_of_mem_doublyStochastic {M : Matrix n n ℝ}
    (hM : M ∈ doublyStochastic ℝ n) (y : n → ℝ) : majorized (M *ᵥ y) y := by
  refine ⟨sum_mulVec_of_mem_doublyStochastic hM, fun s => ?_⟩
  obtain ⟨w, hw, hsum, hcomb⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  obtain ⟨σ, _, hmax⟩ := exists_max_image univ
    (fun τ : Equiv.Perm n => ∑ i ∈ s, y (τ i)) univ_nonempty
  refine ⟨s.map σ.toEmbedding, card_map _, ?_⟩
  rw [sum_map, ← hcomb, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.permMatrix_mulVec, Finset.sum_apply, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul, Equiv.toEmbedding_apply]
  rw [Finset.sum_comm]
  calc
    _ = ∑ τ, w τ * (∑ i ∈ s, y (τ i)) := by simp only [Finset.mul_sum]
    _ ≤ ∑ τ, w τ * (∑ i ∈ s, y (σ i)) :=
      sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hmax τ (mem_univ _)) (hw τ)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Hardy–Littlewood–Pólya for arbitrary finite families of real numbers. -/
theorem majorized_iff_exists_doublyStochastic (x y : n → ℝ) :
    majorized x y ↔ ∃ M ∈ doublyStochastic ℝ n, M *ᵥ y = x := by
  constructor
  · intro h
    have hconv : Convex ℝ {z | ∃ M ∈ doublyStochastic ℝ n, M *ᵥ y = z} := by
      rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩ a b ha hb hab
      refine ⟨a • M + b • N, convex_doublyStochastic hM hN ha hb hab, ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    refine convexHull_min ?_ hconv h.mem_convexHull
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, Matrix.permMatrix_mulVec σ⟩
  · rintro ⟨M, hM, rfl⟩
    exact majorized_of_mem_doublyStochastic hM y

end InfoGeometry.Optimization
