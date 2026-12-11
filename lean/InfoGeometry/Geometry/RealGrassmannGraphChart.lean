/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Order
import InfoGeometry.Geometry.RealGrassmannTangent

set_option autoImplicit false

/-!
# Rational graph chart algebra for real projector Grassmannians

This owner ports the block graph coordinates used by the upstream smooth
Grassmann construction, using the repository's pinned Mathlib.  It establishes
the rational graph-projector map and its symmetric-idempotent/trace properties.
The chart's open-set homeomorphism, smoothness, and the global rank-`r`
manifold atlas are separate declarations and are not inferred from these
algebraic lemmas.
-/

noncomputable section

namespace InfoGeometry.Geometry.RealGrassmannGraphChart

open Matrix
open scoped ContDiff
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

local notation "BlockMatrix[" r "," k "]" => Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ
local notation "GraphCoordinate[" r "," k "]" => Matrix (Fin k) (Fin r) ℝ

local instance blockMatrixTopologicalSpace {r k : ℕ} : TopologicalSpace BlockMatrix[r,k] :=
  Pi.topologicalSpace

private def blockProjectorSet (r k : ℕ) : Set (BlockMatrix[r,k]) :=
  {Y | Y.IsSymm ∧ Y * Y = Y ∧ Y.trace = (r : ℝ)}

/-- The same block carrier expressed with the repository's fixed-rank
projector definition. -/
def blockGrassmannProjectorSet (r k : ℕ) : Set (BlockMatrix[r,k]) :=
  {Y | Y.IsSymm ∧ Y * Y = Y ∧ Y.rank = r}

private lemma eigenvalue_zero_or_one_of_symm_idempotent {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) (i : n) :
    (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 0 ∨
      (isHermitian_iff_isSymm.mpr hSymm).eigenvalues i = 1 := by
  let hHerm := isHermitian_iff_isSymm.mpr hSymm
  let v := hHerm.eigenvectorBasis i
  have hv : P *ᵥ v.ofLp = hHerm.eigenvalues i • v.ofLp :=
    hHerm.mulVec_eigenvectorBasis i
  have hv2 : (P * P) *ᵥ v.ofLp =
      (hHerm.eigenvalues i * hHerm.eigenvalues i) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [hIdem, hv] at hv2
  have hv_ne : v.ofLp ≠ 0 := by
    intro hzero
    have hnorm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    rw [(WithLp.ofLp_eq_zero 2).mp hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨j, hj⟩ : ∃ j : n, v.ofLp j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  have heq := congrFun hv2 j
  simp only [Pi.smul_apply, smul_eq_mul] at heq
  have hmul : (hHerm.eigenvalues i * (hHerm.eigenvalues i - 1)) * v.ofLp j = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hj) with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr (sub_eq_zero.mp hone)

private lemma rank_eq_trace_of_symm_idempotent {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hSymm : P.IsSymm) (hIdem : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  let hHerm := isHermitian_iff_isSymm.mpr hSymm
  let S := Finset.univ.filter (fun i : n => hHerm.eigenvalues i = 1)
  have heig : ∀ i : n, hHerm.eigenvalues i ≠ 0 ↔ hHerm.eigenvalues i = 1 := by
    intro i
    rcases eigenvalue_zero_or_one_of_symm_idempotent hSymm hIdem i with hzero | hone
    · simp [hzero]
    · simp [hone]
  have hrank : P.rank = S.card := by
    rw [hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1
    ext i
    simp [S, heig i]
  have htrace : P.trace = (S.card : ℝ) := by
    rw [hHerm.trace_eq_sum_eigenvalues, ← Finset.sum_boole]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rcases eigenvalue_zero_or_one_of_symm_idempotent hSymm hIdem i with hzero | hone
    · simp [hzero]
    · simp [hone]
  rw [hrank, htrace]

/-- For real symmetric idempotents, trace `r` is exactly the fixed-rank `r`
condition. Thus the rational graph slice is a chart of the rank-constrained
projector carrier, not merely a trace-level surrogate. -/
theorem mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet {r k : ℕ}
    {Y : BlockMatrix[r,k]} :
    Y ∈ blockProjectorSet r k ↔ Y ∈ blockGrassmannProjectorSet r k := by
  constructor
  · rintro ⟨hSymm, hIdem, htrace⟩
    refine ⟨hSymm, hIdem, ?_⟩
    have hrt := rank_eq_trace_of_symm_idempotent hSymm hIdem
    exact_mod_cast hrt.trans htrace
  · rintro ⟨hSymm, hIdem, hrank⟩
    refine ⟨hSymm, hIdem, ?_⟩
    rw [← rank_eq_trace_of_symm_idempotent hSymm hIdem, hrank]

/-- Every real symmetric idempotent of rank `r` is orthogonally conjugate to
the standard coordinate projector. This supplies the covering step needed
to pass from the standard block graph slice to all fixed-rank projectors. -/
theorem exists_orthogonal_conjugation_standard_projector {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      P = U * InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector n r * Uᵀ := by
  let hHerm := isHermitian_iff_isSymm.mpr hP.1
  let S : Finset (Fin n) := Finset.univ.filter (fun i => hHerm.eigenvalues i = 1)
  have hS_card : S.card = r := by
    have htrace : P.trace = (S.card : ℝ) := by
      have heq : ∀ i : Fin n, hHerm.eigenvalues i = 0 ∨ hHerm.eigenvalues i = 1 :=
        fun i => eigenvalue_zero_or_one_of_symm_idempotent hP.1 hP.2.1 i
      rw [hHerm.trace_eq_sum_eigenvalues, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases heq i with h0 | h1
      · simp [h0]
      · simp [h1]
    have hrank := rank_eq_trace_of_symm_idempotent hP.1 hP.2.1
    rw [hP.2.2, htrace] at hrank
    exact_mod_cast hrank.symm
  have hr : r ≤ n := by
    rw [← hS_card]
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)
  have hT_card : T.card = r := by
    have hset : T = Finset.univ.image (Fin.castLE hr) := by
      ext i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [hset, Finset.card_image_of_injective _ (Fin.castLE_injective hr),
      Finset.card_univ, Fintype.card_fin]
  let e₁ := (T.equivFinOfCardEq hT_card).trans (S.equivFinOfCardEq hS_card).symm
  let e₂ := (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm).trans
    ((Tᶜ.equivFinOfCardEq (by simp [Finset.card_compl, hT_card, hS_card])).trans
      ((Sᶜ.equivFinOfCardEq rfl).symm.trans
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)))
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans
      ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S)))
  have hσ_mem : ∀ j : Fin n, σ j ∈ S ↔ (j : ℕ) < r := by
    intro j
    by_cases hj : j ∈ T
    · rw [show σ j = (e₁ ⟨j, hj⟩).1 by simp [σ, Equiv.sumCompl_symm_apply_of_pos hj]]
      exact iff_of_true (e₁ ⟨j, hj⟩).2 (by simpa [T] using hj)
    · rw [show σ j = (e₂ ⟨j, hj⟩).1 by simp [σ, Equiv.sumCompl_symm_apply_of_neg hj]]
      exact iff_of_false (e₂ ⟨j, hj⟩).2 (by simpa [T] using hj)
  let V : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hVVt : V * Vᵀ = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.property
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => V i (σ j)
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (Matrix.ext fun i₁ i₂ => by
      simpa [U, Matrix.mul_apply, Matrix.one_apply] using
        (Equiv.sum_comp σ fun k => V i₁ k * V i₂ k).trans
          (congr_fun (congr_fun hVVt i₁) i₂))
  have hspec : P = V * Matrix.diagonal hHerm.eigenvalues * Vᵀ := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hHerm.spectral_theorem
  refine ⟨U, hU_orth, ?_⟩
  rw [hspec, InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector]
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, U, Matrix.of_apply]
  rw [← Equiv.sum_comp σ fun k => V i₁ k * hHerm.eigenvalues k * V i₂ k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eigenvalue_zero_or_one_of_symm_idempotent hP.1 hP.2.1 (σ j) with h0 | h1
  · have hnot : ¬ (j : ℕ) < r := fun hj => by
      have hm := (hσ_mem j).2 hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      linarith
    simp [h0, hnot]
  · simp [h1, (hσ_mem j).1 (by simp [S, h1])]

/-- `I + BᵀB` is invertible over `ℝ`.  The proof reduces a kernel vector to
the sum of two sums of squares. -/
private lemma isUnit_one_add_transpose_mul_self {r k : ℕ} (B : GraphCoordinate[r,k]) :
    IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hv : ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  set v := x - y
  have hdot : dotProduct v (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B) *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have h1 : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h2 : 0 ≤ dotProduct (B *ᵥ v) (B *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((B *ᵥ v) i)
  have hv0 : dotProduct v v = 0 := by linarith
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin r)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).mp hv0
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))

private lemma isSymm_inv_one_add_transpose_mul_self {r k : ℕ}
    (B : GraphCoordinate[r,k]) :
    (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹).IsSymm := by
  have hsymm : ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).IsSymm := by
    rw [IsSymm, transpose_add, transpose_one, transpose_mul, transpose_transpose]
  rw [IsSymm, transpose_nonsing_inv, hsymm.eq]

private lemma trace_fromBlocks_eq {r k : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin r) ℝ) (D : Matrix (Fin k) (Fin k) ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- The orthogonal projector onto the graph of `B`, in the standard block
decomposition `Fin r ⊕ Fin k`. -/
noncomputable def graphProjector {r k : ℕ} (B : GraphCoordinate[r,k]) : BlockMatrix[r,k] :=
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ)

/-- Every rational graph point is symmetric, idempotent, and has trace `r`.
In particular it lies in the standard block slice of the projector
Grassmannian. -/
theorem graphProjector_mem_blockProjectorSet {r k : ℕ} (B : GraphCoordinate[r,k]) :
    graphProjector B ∈ blockProjectorSet r k := by
  set A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  have hu : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
  have hAs : A.IsSymm := isSymm_inv_one_add_transpose_mul_self B
  have hmulA : A * (1 + Bᵀ * B) = 1 := nonsing_inv_mul _ hu
  have hABA : A * A + (A * Bᵀ) * (B * A) = A := by
    calc
      A * A + (A * Bᵀ) * (B * A) = (A * (1 + Bᵀ * B)) * A := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hmulA, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ))ᵀ =
      fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ)
    rw [fromBlocks_transpose, hAs.eq]
    congr 1
    · rw [transpose_mul, hAs.eq]
    · rw [transpose_mul, transpose_transpose, hAs.eq]
    · rw [transpose_mul, transpose_mul, transpose_transpose, hAs.eq, Matrix.mul_assoc]
  · rw [graphProjector, fromBlocks_multiply]
    have h12 : A * (A * Bᵀ) + (A * Bᵀ) * (B * A * Bᵀ) = A * Bᵀ := by
      calc
        A * (A * Bᵀ) + (A * Bᵀ) * (B * A * Bᵀ) =
            (A * A + (A * Bᵀ) * (B * A)) * Bᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = A * Bᵀ := by rw [hABA]
    have h21 : (B * A) * A + (B * A * Bᵀ) * (B * A) = B * A := by
      calc
        (B * A) * A + (B * A * Bᵀ) * (B * A) =
            B * (A * A + (A * Bᵀ) * (B * A)) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = B * A := by rw [hABA]
    have h22 : (B * A) * (A * Bᵀ) +
        (B * A * Bᵀ) * (B * A * Bᵀ) = B * A * Bᵀ := by
      calc
        (B * A) * (A * Bᵀ) + (B * A * Bᵀ) * (B * A * Bᵀ) =
            B * (A * A + (A * Bᵀ) * (B * A)) * Bᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = B * A * Bᵀ := by rw [hABA]
    rw [hABA, h12, h21, h22]
  · rw [graphProjector, trace_fromBlocks_eq]
    have htr : (B * A * Bᵀ).trace = (A * (Bᵀ * B)).trace := by
      rw [Matrix.mul_assoc B A Bᵀ, trace_mul_comm B (A * Bᵀ), Matrix.mul_assoc]
    change A.trace + (B * A * Bᵀ).trace = (r : ℝ)
    rw [htr, ← trace_add, ← Matrix.mul_one A,
      Matrix.mul_assoc A (1 : Matrix (Fin r) (Fin r) ℝ) (Bᵀ * B), Matrix.one_mul,
      ← Matrix.mul_add, hmulA, trace_one, Fintype.card_fin]

/-- A symmetric idempotent real matrix with zero trace is zero. This uses the
sum-of-squares identity on each diagonal entry and does not assume a matrix
inner-product instance. -/
private lemma symm_idempotent_eq_zero_of_trace_zero {k : ℕ}
    {D : Matrix (Fin k) (Fin k) ℝ} (hDs : D.IsSymm)
    (hDidem : D * D = D) (hDtr : D.trace = 0) : D = 0 := by
  have hdiag_nonneg : ∀ i : Fin k, 0 ≤ D i i := by
    intro i
    have hrow : D i i = ∑ j : Fin k, (D i j) ^ 2 := by
      calc
        D i i = (D * D) i i := by rw [hDidem]
        _ = ∑ j : Fin k, D i j * D j i := by rw [Matrix.mul_apply]
        _ = ∑ j : Fin k, (D i j) ^ 2 := by
          exact Finset.sum_congr rfl fun j _ => by
            have hentry : D j i = D i j := by
              have h := congrFun (congrFun hDs.eq j) i
              simpa only [Matrix.transpose_apply] using h.symm
            rw [hentry, pow_two]
    rw [hrow]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (D i j)
  have hdiag_zero : ∀ i : Fin k, D i i = 0 := by
    have hsum : ∑ i : Fin k, D i i = 0 := hDtr
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hdiag_nonneg i)).mp hsum
    exact fun i => hterms i (Finset.mem_univ i)
  ext i j
  have hrow_zero : ∑ l : Fin k, (D i l) ^ 2 = 0 := by
    calc
      ∑ l : Fin k, (D i l) ^ 2 = D i i := by
        symm
        calc
          D i i = (D * D) i i := by rw [hDidem]
          _ = ∑ l : Fin k, D i l * D l i := by rw [Matrix.mul_apply]
          _ = ∑ l : Fin k, (D i l) ^ 2 := by
            exact Finset.sum_congr rfl fun l _ => by
              have hentry : D l i = D i l := by
                have h := congrFun (congrFun hDs.eq l) i
                simpa only [Matrix.transpose_apply] using h.symm
              rw [hentry, pow_two]
      _ = 0 := hdiag_zero i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => sq_nonneg (D i l))).mp hrow_zero j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hterm

/-- Every symmetric idempotent of trace `r` whose leading block is invertible
is exactly the rational projector onto the graph determined by its lower-left
block. -/
theorem eq_graphProjector_of_mem_blockProjectorSet {r k : ℕ}
    {Y : BlockMatrix[r,k]} (hY : Y ∈ blockProjectorSet r k)
    (hu : IsUnit Y.toBlocks₁₁) :
    Y = graphProjector (Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹) := by
  rcases hY with ⟨hYs, hYidem, hYtr⟩
  set Y₁₁ := Y.toBlocks₁₁
  set Y₁₂ := Y.toBlocks₁₂
  set Y₂₁ := Y.toBlocks₂₁
  set Y₂₂ := Y.toBlocks₂₂
  have hY_eq : fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ = Y := fromBlocks_toBlocks Y
  have hdet : IsUnit Y₁₁.det := (isUnit_iff_isUnit_det _).mp hu
  set B : GraphCoordinate[r,k] := Y₂₁ * Y₁₁⁻¹
  have hY₂₁ : Y₂₁ = B * Y₁₁ := by
    simp only [B, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have htr_eq : fromBlocks Y₁₁ᵀ Y₂₁ᵀ Y₁₂ᵀ Y₂₂ᵀ =
      fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := by
    rw [← fromBlocks_transpose, hY_eq, hYs.eq]
  have hY₁₁_symm : Y₁₁.IsSymm := (fromBlocks_inj.mp htr_eq).1
  have hY₁₂ : Y₁₂ = Y₁₁ * Bᵀ := by
    have h12 : Y₂₁ᵀ = Y₁₂ := (fromBlocks_inj.mp htr_eq).2.1
    rw [← h12, hY₂₁, transpose_mul, hY₁₁_symm.eq]
  have hY₂₂_symm : Y₂₂.IsSymm := (fromBlocks_inj.mp htr_eq).2.2.2
  have hsq : fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ * fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
      fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ := by rw [hY_eq, hYidem]
  rw [fromBlocks_multiply] at hsq
  obtain ⟨hsq11, -, hsq21, hsq22⟩ := fromBlocks_inj.mp hsq
  have hY₁₁_eq : Y₁₁ = (1 + Bᵀ * B)⁻¹ := by
    have h1 : Y₁₁ * (1 + Bᵀ * B) * Y₁₁ = Y₁₁ := by
      calc
        Y₁₁ * (1 + Bᵀ * B) * Y₁₁ =
            Y₁₁ * Y₁₁ + (Y₁₁ * Bᵀ) * (B * Y₁₁) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = Y₁₁ := by rw [← hY₁₂, ← hY₂₁, hsq11]
    have h2 : (1 + Bᵀ * B) * Y₁₁ = 1 := by
      calc
        (1 + Bᵀ * B) * Y₁₁ = Y₁₁⁻¹ * (Y₁₁ * (1 + Bᵀ * B) * Y₁₁) := by
          simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = 1 := by rw [h1, nonsing_inv_mul _ hdet]
    have hub : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
    calc
      Y₁₁ = (1 + Bᵀ * B)⁻¹ * ((1 + Bᵀ * B) * Y₁₁) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hub, Matrix.one_mul]
      _ = (1 + Bᵀ * B)⁻¹ := by rw [h2, Matrix.mul_one]
  set A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  have hG_mem := graphProjector_mem_blockProjectorSet B
  have hG_sq := hG_mem.2.1
  rw [graphProjector, fromBlocks_multiply] at hG_sq
  obtain ⟨-, -, hG21, hG22⟩ := fromBlocks_inj.mp hG_sq
  set D : Matrix (Fin k) (Fin k) ℝ := Y₂₂ - B * A * Bᵀ
  have hDB : D * B = 0 := by
    have hsub21 : D * (B * A) = 0 := by
      have halg : D * (B * A) =
          (Y₂₁ * Y₁₁ + Y₂₂ * Y₂₁) - ((B * A) * A + (B * A * Bᵀ) * (B * A)) := by
        rw [hY₂₁, hY₁₁_eq]
        ext i j
        simp [D, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply]
      rw [halg, hsq21, hG21, hY₂₁, hY₁₁_eq, sub_self]
    have huA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (hY₁₁_eq ▸ hu)
    calc
      D * B = D * (B * A) * A⁻¹ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ huA, Matrix.mul_one]
      _ = 0 := by rw [hsub21, Matrix.zero_mul]
  have hBA_symm : (B * A * Bᵀ).IsSymm := by
    have hAs : A.IsSymm := isSymm_inv_one_add_transpose_mul_self B
    rw [Matrix.IsSymm, Matrix.mul_assoc, transpose_mul, transpose_mul,
      hAs.eq, transpose_transpose, ← Matrix.mul_assoc]
  have hDs : D.IsSymm := hY₂₂_symm.sub hBA_symm
  have hBtD : Bᵀ * D = 0 := by
    rw [← hDs.eq, ← transpose_mul, hDB, transpose_zero]
  have hDD : D * D = D := by
    have hY₂₂_split : Y₂₂ = B * A * Bᵀ + D := by simp [D]
    have h1 : (B * A * Bᵀ) * D = 0 := by rw [Matrix.mul_assoc, hBtD, Matrix.mul_zero]
    have h2 : D * (B * A * Bᵀ) = 0 := by
      calc
        D * (B * A * Bᵀ) = (D * B) * (A * Bᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hDB, Matrix.zero_mul]
    have h3 : Y₂₁ * Y₁₂ + Y₂₂ * Y₂₂ = B * A * Bᵀ + D * D := by
      rw [hY₂₁, hY₁₂, hY₁₁_eq, hY₂₂_split, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_mul, h1, h2, add_zero, zero_add, ← add_assoc]
      have hG22' : (B * A) * (A * Bᵀ) +
          (B * A * Bᵀ) * (B * A * Bᵀ) = B * A * Bᵀ := by
        simpa [A, Matrix.mul_assoc] using hG22
      rw [hG22']
    calc
      D * D = (B * A * Bᵀ + D * D) - B * A * Bᵀ :=
        (add_sub_cancel_left (B * A * Bᵀ) (D * D)).symm
      _ = Y₂₂ - B * A * Bᵀ := by rw [← h3, hsq22]
      _ = D := rfl
  have hD_tr : D.trace = 0 := by
    have htrG := hG_mem.2.2
    rw [graphProjector, trace_fromBlocks_eq] at htrG
    have htrY : Y₁₁.trace + Y₂₂.trace = (r : ℝ) := by
      rw [← trace_fromBlocks_eq Y₁₁ Y₁₂ Y₂₁ Y₂₂, hY_eq, hYtr]
    rw [hY₁₁_eq] at htrY
    simp only [D, trace_sub]
    linarith
  have hD_zero : D = 0 := symm_idempotent_eq_zero_of_trace_zero hDs hDD hD_tr
  have hY₂₂ : Y₂₂ = B * A * Bᵀ := sub_eq_zero.mp hD_zero
  rw [← hY_eq, hY₁₁_eq, hY₁₂, hY₂₁, hY₂₂]
  simp only [hY₁₁_eq, graphProjector, A]

/-- Projector points in the graph chart: symmetric idempotents of trace `r`
whose upper-left block is invertible. -/
def blockProjectorChartSlice (r k : ℕ) :=
  {Y : BlockMatrix[r,k] // Y ∈ blockProjectorSet r k ∧ IsUnit Y.toBlocks₁₁}

/-- The graph-projector formula parametrizes the entire fixed-rank projector
slice with invertible upper-left block, with an explicit inverse read from its
lower-left block. -/
noncomputable def graphProjectorSliceEquiv (r k : ℕ) :
    GraphCoordinate[r,k] ≃ blockProjectorChartSlice r k where
  toFun B := by
    refine ⟨graphProjector B, graphProjector_mem_blockProjectorSet B, ?_⟩
    have hC : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
    have hA : IsUnit (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹).det :=
      Matrix.isUnit_nonsing_inv_det _ hC
    simpa [graphProjector] using (isUnit_iff_isUnit_det _).2 hA
  invFun Y := Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹
  left_inv B := by
    dsimp [graphProjector]
    have hC : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
    have hA : IsUnit (((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹).det :=
      Matrix.isUnit_nonsing_inv_det _ hC
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.mul_one]
  right_inv Y := by
    apply Subtype.ext
    exact (eq_graphProjector_of_mem_blockProjectorSet Y.2.1 Y.2.2).symm

/-- The fixed-rank version of the block chart slice. -/
def blockGrassmannProjectorChartSlice (r k : ℕ) :=
  {Y : BlockMatrix[r,k] // Y ∈ blockGrassmannProjectorSet r k ∧ IsUnit Y.toBlocks₁₁}

local instance blockGrassmannProjectorChartSliceTopologicalSpace (r k : ℕ) :
    TopologicalSpace (blockGrassmannProjectorChartSlice r k) :=
  instTopologicalSpaceSubtype

/-- The rational graph projector parametrizes the entire fixed-rank chart
slice, with inverse recovered from its lower-left block. -/
noncomputable def graphProjectorFixedRankSliceEquiv (r k : ℕ) :
    GraphCoordinate[r,k] ≃ blockGrassmannProjectorChartSlice r k where
  toFun B :=
    ⟨graphProjector B,
      ⟨(mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mp
          (graphProjector_mem_blockProjectorSet B),
        (graphProjectorSliceEquiv r k B).property.2⟩⟩
  invFun Y := Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹
  left_inv B := (graphProjectorSliceEquiv r k).left_inv B
  right_inv Y := by
    apply Subtype.ext
    exact (eq_graphProjector_of_mem_blockProjectorSet
      ((mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mpr Y.2.1) Y.2.2).symm

/-! ### Algebraic tangent coordinates at the standard block projector -/

/-- The standard rank-`r` projector in the split coordinates `Fin r ⊕ Fin k`. -/
def standardBlockProjector (r k : ℕ) : BlockMatrix[r,k] := fromBlocks 1 0 0 0

/-- Reindex an `n × n` matrix by an orthogonal change of basis and the split
`Fin r ⊕ Fin (n-r)` coordinates. -/
noncomputable def orthogonalBlockEquiv {n r : ℕ} (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] BlockMatrix[r,n - r] := by
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  exact LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => Matrix.submatrix (Uᵀ * X * U) σ σ
      invFun := fun Y => U * Matrix.submatrix Y σ.symm σ.symm * Uᵀ
      left_inv := fun X => by
        simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt,
          Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y => by
        dsimp only
        have hmid : Uᵀ * (U * Matrix.submatrix Y σ.symm σ.symm * Uᵀ) * U =
            Matrix.submatrix Y σ.symm σ.symm := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU,
            Matrix.one_mul, Matrix.mul_one]
        rw [hmid]
        simp [Matrix.submatrix_submatrix]
      map_add' := fun X₁ X₂ => by
        ext i j
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        ext i j
        simp }

/-- Orthogonal block coordinates preserve the fixed-rank projector condition. -/
theorem orthogonalBlockEquiv_mem_projectorSet_iff {n r : ℕ} (hr : r ≤ n)
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r ↔
      orthogonalBlockEquiv hr hU X ∈ blockGrassmannProjectorSet r (n - r) := by
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  let L := orthogonalBlockEquiv hr hU
  have hL_apply : ∀ Z, L Z = Matrix.submatrix (Uᵀ * Z * U) σ σ := fun _ => rfl
  have hL_mul : ∀ A B, L (A * B) = L A * L B := by
    intro A B
    have hmid : Uᵀ * (A * B) * U = (Uᵀ * A * U) * (Uᵀ * B * U) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul]
    rw [hL_apply, hL_apply, hL_apply, hmid]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp σ fun m =>
      (Uᵀ * A * U) (σ i) m * (Uᵀ * B * U) m (σ j)).symm
  have hL_transpose : ∀ A, (L A)ᵀ = L Aᵀ := by
    intro A
    rw [hL_apply, hL_apply]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_assoc]
    have h1 : (Uᵀ * (A * U)) (σ j) (σ i) = ((Uᵀ * (A * U))ᵀ) (σ i) (σ j) := rfl
    rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hL_trace : ∀ A, (L A).trace = A.trace := by
    intro A
    rw [hL_apply]
    have h1 : (Matrix.submatrix (Uᵀ * A * U) σ σ).trace = (Uᵀ * A * U).trace :=
      Equiv.sum_comp σ fun m => (Uᵀ * A * U) m m
    rw [h1, Matrix.trace_mul_comm (Uᵀ * A), ← Matrix.mul_assoc U Uᵀ A,
      hUUt, Matrix.one_mul]
  constructor
  · rintro ⟨hSymm, hIdem, hRank⟩
    have hLSymm : (L X).IsSymm := by rw [IsSymm, hL_transpose, hSymm.eq]
    have hLIdem : L X * L X = L X := by rw [← hL_mul, hIdem]
    have hLTrace : (L X).trace = (r : ℝ) := by
      rw [hL_trace, ← rank_eq_trace_of_symm_idempotent hSymm hIdem, hRank]
    exact (mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mp
      ⟨hLSymm, hLIdem, hLTrace⟩
  · intro hY
    have hY' := (mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mpr hY
    rcases hY' with ⟨hLSymm, hLIdem, hLRank⟩
    have hXSymm : X.IsSymm := by
      rw [IsSymm]
      apply L.injective
      calc
        L Xᵀ = (L X)ᵀ := (hL_transpose X).symm
        _ = L X := hLSymm.eq
    have hXIdem : X * X = X := by apply L.injective; rw [hL_mul, hLIdem]
    have hXTrace : X.trace = (r : ℝ) := by
      calc X.trace = (L X).trace := (hL_trace X).symm
        _ = (r : ℝ) := hLRank
    refine ⟨hXSymm, hXIdem, ?_⟩
    exact_mod_cast (rank_eq_trace_of_symm_idempotent hXSymm hXIdem).trans hXTrace

/-- The orthogonal block coordinates send a conjugate of the standard
projector to the standard split block projector. -/
theorem orthogonalBlockEquiv_conjugate_standard {n r : ℕ} (hr : r ≤ n)
    {U P : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hP : P = U *
      InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector n r * Uᵀ) :
    orthogonalBlockEquiv hr hU P = standardBlockProjector r (n - r) := by
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hmid : Uᵀ * P * U =
      InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector n r := by
    rw [hP]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU,
      Matrix.one_mul, Matrix.mul_one]
  change Matrix.submatrix (Uᵀ * P * U) σ σ = fromBlocks 1 0 0 0
  rw [hmid]
  ext (i | i) (j | j)
  · simp [σ, InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector,
      finSumFinEquiv_apply_left, Fin.ext_iff, Matrix.one_apply, Matrix.diagonal_apply]
  · have hne : (i : ℕ) ≠ r + (j : ℕ) := by omega
    simp [σ, InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, hne]
  · have hne : r + (i : ℕ) ≠ (j : ℕ) := by omega
    simp [σ, InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, hne]
  · have hlt : ¬ r + (i : ℕ) < r := by omega
    simp [σ, InfoGeometry.Geometry.RealGrassmannTangent.standardGrassmannProjector,
      finSumFinEquiv_apply_right, Fin.ext_iff, hlt, Matrix.diagonal_apply]

/-- The symmetric off-diagonal tangent matrix encoded by a rectangular graph
coordinate. -/
def blockTangentMatrix {r k : ℕ} (B : GraphCoordinate[r,k]) : BlockMatrix[r,k] :=
  fromBlocks 0 Bᵀ B 0

theorem blockTangentMatrix_mem {r k : ℕ} (B : GraphCoordinate[r,k]) :
    blockTangentMatrix B ∈
      InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
        (standardBlockProjector r k) := by
  refine ⟨?_, ?_⟩
  · change (fromBlocks 0 Bᵀ B 0)ᵀ = fromBlocks 0 Bᵀ B 0
    rw [fromBlocks_transpose]
    simp
  · have hleft : standardBlockProjector r k * blockTangentMatrix B =
        fromBlocks 0 Bᵀ 0 0 := by
      rw [standardBlockProjector, blockTangentMatrix, fromBlocks_multiply]
      simp
    have hright : blockTangentMatrix B * standardBlockProjector r k =
        fromBlocks 0 0 B 0 := by
      rw [standardBlockProjector, blockTangentMatrix, fromBlocks_multiply]
      simp
    rw [hleft, hright]
    change fromBlocks 0 Bᵀ 0 0 + fromBlocks 0 0 B 0 = fromBlocks 0 Bᵀ B 0
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [fromBlocks, Matrix.add_apply]

/-- Every algebraic Grassmann tangent at the standard split projector is a
unique symmetric off-diagonal block, and therefore has a rectangular graph
coordinate. -/
theorem eq_blockTangentMatrix_of_mem {r k : ℕ} {H : BlockMatrix[r,k]}
    (hH : H ∈ InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
      (standardBlockProjector r k)) :
    H = blockTangentMatrix H.toBlocks₂₁ := by
  rcases hH with ⟨hHs, hHt⟩
  have hblock : fromBlocks (H.toBlocks₁₁ + H.toBlocks₁₁) H.toBlocks₁₂
      H.toBlocks₂₁ 0 = fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁
      H.toBlocks₂₂ := by
    change standardBlockProjector r k * H + H * standardBlockProjector r k = H at hHt
    rw [standardBlockProjector, ← fromBlocks_toBlocks H,
      fromBlocks_multiply, fromBlocks_multiply] at hHt
    simpa [fromBlocks_add] using hHt
  rcases fromBlocks_inj.mp hblock with ⟨h11, _, _, h22⟩
  have hz11 : H.toBlocks₁₁ = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M i j) h11
    have hij' : H.toBlocks₁₁ i j + H.toBlocks₁₁ i j = H.toBlocks₁₁ i j := by simpa using hij
    calc
      H.toBlocks₁₁ i j = (H.toBlocks₁₁ i j + H.toBlocks₁₁ i j) - H.toBlocks₁₁ i j := by ring
      _ = H.toBlocks₁₁ i j - H.toBlocks₁₁ i j := by rw [hij']
      _ = 0 := sub_self _
  have hz22 : H.toBlocks₂₂ = 0 := h22.symm
  have hsymBlocks : fromBlocks H.toBlocks₁₁ᵀ H.toBlocks₂₁ᵀ
      H.toBlocks₁₂ᵀ H.toBlocks₂₂ᵀ =
      fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ := by
    rw [← fromBlocks_transpose, fromBlocks_toBlocks, hHs.eq]
  have h12 : H.toBlocks₁₂ = H.toBlocks₂₁ᵀ := (fromBlocks_inj.mp hsymBlocks).2.1.symm
  rw [← fromBlocks_toBlocks H, hz11, hz22, h12]
  rfl

/-- Linear equivalence between the tangent submodule at the standard projector
and the rectangular `k × r` graph-coordinate space. This is the algebraic
coordinate model; it does not identify a manifold `TangentSpace`. -/
noncomputable def standardTangentCoordinateEquiv (r k : ℕ) :
    ↥(InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
      (standardBlockProjector r k)) ≃ₗ[ℝ] GraphCoordinate[r,k] where
  toFun H := H.1.toBlocks₂₁
  invFun B := ⟨blockTangentMatrix B, blockTangentMatrix_mem B⟩
  left_inv H := by
    apply Subtype.ext
    exact (eq_blockTangentMatrix_of_mem H.2).symm
  right_inv B := by
    simp [blockTangentMatrix]
  map_add' H J := rfl
  map_smul' c H := rfl

/-- Continuous linear form of the standard-point tangent-coordinate
equivalence. This is a CLE for the algebraic tangent submodule; an intrinsic
manifold tangent-space CLE still requires the global charted-space structure. -/
noncomputable def standardTangentCLE (r k : ℕ) :
    ↥(InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
      (standardBlockProjector r k)) ≃L[ℝ] GraphCoordinate[r,k] :=
  (standardTangentCoordinateEquiv r k).toContinuousLinearEquiv

@[simp] theorem standardTangentCLE_apply (r k : ℕ)
    (H : ↥(InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
      (standardBlockProjector r k))) :
    standardTangentCLE r k H = H.1.toBlocks₂₁ := rfl

/-- The algebraic standard tangent has Grassmann dimension `r * k`. -/
theorem finrank_standardTangent (r k : ℕ) :
    Module.finrank ℝ
      ↥(InfoGeometry.Geometry.RealGrassmannTangent.tangentSubspace
        (standardBlockProjector r k)) = r * k := by
  rw [(standardTangentCoordinateEquiv r k).finrank_eq]
  rw [Module.finrank_matrix]
  simp [Fintype.card_fin]
  ring

/-- Three residual block coordinates transverse to the graph-projector slice. -/
local notation "BlockResidual[" r "," k "]" =>
  Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ

/-- The source of the rational block chart: matrices whose upper-left block is
invertible. -/
def blockGraphChartSource (r k : ℕ) : Set (BlockMatrix[r,k]) :=
  {Y | IsUnit Y.toBlocks₁₁}

/-- The target of the rational block chart: coordinates for which the
reconstructed upper-left block is invertible. -/
def blockGraphChartTarget (r k : ℕ) :
    Set (GraphCoordinate[r,k] × BlockResidual[r,k]) :=
  {p | IsUnit ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)}

private lemma isOpen_isUnit_matrix {m : ℕ} :
    IsOpen {M : Matrix (Fin m) (Fin m) ℝ | IsUnit M} := by
  have hdet : {M : Matrix (Fin m) (Fin m) ℝ | IsUnit M} = {M | M.det ≠ 0} := by
    ext M
    simp [isUnit_iff_isUnit_det]
  rw [hdet]
  exact isOpen_ne.preimage (continuous_id.matrix_det)

private noncomputable def mulCLMGen (l m p : Type*)
    [Fintype l] [Fintype m] [Fintype p] :
    Matrix l m ℝ →L[ℝ] Matrix m p ℝ →L[ℝ] Matrix l p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun B => A * B
          map_add' := fun B₁ B₂ => Matrix.mul_add A B₁ B₂
          map_smul' := fun c B => Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ => by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A => by ext B i j; simp [Matrix.smul_mul] }

private lemma mulCLMGen_apply {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix m p ℝ) : mulCLMGen l m p A B = A * B := rfl

private noncomputable def transposeCLMGen (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma contDiff_matrix_mul {E l m p : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype l] [Fintype m] [Fintype p] {k : ℕ∞ω}
    {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => f x * g x) :=
  (mulCLMGen l m p).isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

private lemma contDiff_matrix_transpose {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {f : E → Matrix m n ℝ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x => (f x)ᵀ) :=
  (transposeCLMGen m n).contDiff.comp hf

private lemma contDiffAt_matrix_inv {E m : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] [DecidableEq m] {k : ℕ∞ω}
    {f : E → Matrix m m ℝ} {x : E} (hf : ContDiffAt ℝ k f x)
    (hu : IsUnit (f x)) : ContDiffAt ℝ k (fun y => (f y)⁻¹) x := by
  have hInv := (contDiffAt_ringInverse ℝ hu.unit).comp x hf
  have hfun : (fun y => (f y)⁻¹) = Ring.inverse ∘ f := by
    funext y
    exact Matrix.nonsing_inv_eq_ringInverse (A := f y)
  rw [hfun]
  exact hInv

private noncomputable def fromBlocksCLM (r k : ℕ) :
    (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin k) ℝ ×
      Matrix (Fin k) (Fin r) ℝ × Matrix (Fin k) (Fin k) ℝ) →L[ℝ] BlockMatrix[r,k] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => fromBlocks p.1 p.2.1 p.2.2.1 p.2.2.2
      map_add' := fun p q => by simp [fromBlocks_add]
      map_smul' := fun c p => by simp [fromBlocks_smul] }

private noncomputable def toBlocks11CLM (r k : ℕ) :
    BlockMatrix[r,k] →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₁₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def toBlocks12CLM (r k : ℕ) :
    BlockMatrix[r,k] →L[ℝ] Matrix (Fin r) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def toBlocks21CLM (r k : ℕ) :
    BlockMatrix[r,k] →L[ℝ] Matrix (Fin k) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def toBlocks22CLM (r k : ℕ) :
    BlockMatrix[r,k] →L[ℝ] Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toBlocks₂₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] private theorem toBlocks11CLM_apply {r k : ℕ} (X : BlockMatrix[r,k]) :
    toBlocks11CLM r k X = X.toBlocks₁₁ := rfl

@[simp] private theorem toBlocks12CLM_apply {r k : ℕ} (X : BlockMatrix[r,k]) :
    toBlocks12CLM r k X = X.toBlocks₁₂ := rfl

@[simp] private theorem toBlocks22CLM_apply {r k : ℕ} (X : BlockMatrix[r,k]) :
    toBlocks22CLM r k X = X.toBlocks₂₂ := rfl

private lemma contDiffAt_matrix_mul {E l m p : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype l] [Fintype m] [Fintype p]
    {f : E → Matrix l m ℝ} {g : E → Matrix m p ℝ} {x : E}
    (hf : ContDiffAt ℝ ⊤ f x) (hg : ContDiffAt ℝ ⊤ g x) :
    ContDiffAt ℝ ⊤ (fun y => f y * g y) x :=
  (mulCLMGen l m p).isBoundedBilinearMap.contDiff.contDiffAt.comp x
    (hf.prodMk hg)

private lemma contDiff_inv_one_add_gram (r k : ℕ) :
    ContDiff ℝ ⊤ (fun B : GraphCoordinate[r,k] =>
      ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro B
  have hgram : ContDiff ℝ ⊤
      (fun X : GraphCoordinate[r,k] => (1 : Matrix (Fin r) (Fin r) ℝ) + Xᵀ * X) :=
    contDiff_const.add
      (contDiff_matrix_mul (contDiff_matrix_transpose contDiff_id) contDiff_id)
  exact contDiffAt_matrix_inv hgram.contDiffAt
    (isUnit_one_add_transpose_mul_self B)

/-- The rational graph-projector parametrization is infinitely differentiable. -/
theorem contDiff_graphProjector (r k : ℕ) :
    ContDiff ℝ ⊤ (graphProjector (r := r) (k := k)) := by
  have hB : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] => x) := contDiff_id
  have hBt : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] => xᵀ) :=
    contDiff_matrix_transpose hB
  have hA : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] =>
      ((1 : Matrix (Fin r) (Fin r) ℝ) + xᵀ * x)⁻¹) := contDiff_inv_one_add_gram r k
  have hABt : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] =>
      ((1 : Matrix (Fin r) (Fin r) ℝ) + xᵀ * x)⁻¹ * xᵀ) :=
    contDiff_matrix_mul hA hBt
  have hBA : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] =>
      x * ((1 : Matrix (Fin r) (Fin r) ℝ) + xᵀ * x)⁻¹) :=
    contDiff_matrix_mul hB hA
  have hBABt : ContDiff ℝ ⊤ (fun x : GraphCoordinate[r,k] =>
      (x * ((1 : Matrix (Fin r) (Fin r) ℝ) + xᵀ * x)⁻¹) * xᵀ) :=
    contDiff_matrix_mul hBA hBt
  have hblocks := (fromBlocksCLM r k).contDiff.comp
    (hA.prodMk (hABt.prodMk (hBA.prodMk hBABt)))
  change ContDiff ℝ ⊤ (fun x => fromBlocks
    ((1 + xᵀ * x)⁻¹) ((1 + xᵀ * x)⁻¹ * xᵀ)
    (x * (1 + xᵀ * x)⁻¹) (x * (1 + xᵀ * x)⁻¹ * xᵀ))
  exact hblocks


/-- Rational block-graph coordinate map, defined where the leading block is invertible. -/
noncomputable def blockGraphChartFun {r k : ℕ} (Y : BlockMatrix[r,k]) :
    GraphCoordinate[r,k] × BlockResidual[r,k] := by
  let B : GraphCoordinate[r,k] := Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  exact (B, (Y.toBlocks₁₁ - A, Y.toBlocks₁₂ - A * Bᵀ,
    Y.toBlocks₂₂ - B * A * Bᵀ))

/-- The forward rational coordinate map is smooth on the set where its leading
block is invertible. -/
theorem contDiffOn_blockGraphChartFun (r k : ℕ) :
    ContDiffOn ℝ ⊤ (blockGraphChartFun (r := r) (k := k))
      (blockGraphChartSource r k) := by
  intro Y hY
  have h11inv : ContDiffAt ℝ ⊤ (fun Z : BlockMatrix[r,k] => Z.toBlocks₁₁⁻¹) Y :=
    contDiffAt_matrix_inv (toBlocks11CLM r k).contDiff.contDiffAt hY
  have hB : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] => Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) Y :=
    contDiffAt_matrix_mul (toBlocks21CLM r k).contDiff.contDiffAt h11inv
  have hA : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] =>
        ((1 : Matrix (Fin r) (Fin r) ℝ) +
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹) Y :=
    (contDiff_inv_one_add_gram r k).contDiffAt.comp Y hB
  have hBt : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] => (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    (transposeCLMGen (Fin k) (Fin r)).contDiff.contDiffAt.comp Y hB
  have hABt : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] =>
        ((1 : Matrix (Fin r) (Fin r) ℝ) +
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    contDiffAt_matrix_mul hA hBt
  have hBA : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] =>
        (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) *
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹) Y :=
    contDiffAt_matrix_mul hB hA
  have hBABt : ContDiffAt ℝ ⊤
      (fun Z : BlockMatrix[r,k] =>
        (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) *
          ((1 : Matrix (Fin r) (Fin r) ℝ) +
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
          (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ) Y :=
    contDiffAt_matrix_mul hBA hBt
  have htot := hB.prodMk
    (((toBlocks11CLM r k).contDiff.contDiffAt.sub hA).prodMk
      (((toBlocks12CLM r k).contDiff.contDiffAt.sub hABt).prodMk
        ((toBlocks22CLM r k).contDiff.contDiffAt.sub hBABt)))
  have hfun : blockGraphChartFun (r := r) (k := k) = fun Z =>
      (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹,
        (Z.toBlocks₁₁ - ((1 : Matrix (Fin r) (Fin r) ℝ) +
            (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹,
          Z.toBlocks₁₂ - ((1 : Matrix (Fin r) (Fin r) ℝ) +
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
                (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ,
          Z.toBlocks₂₂ - (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹) *
              ((1 : Matrix (Fin r) (Fin r) ℝ) +
                (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
                  (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ)) := by
    funext Z
    rfl
  rw [hfun]
  have heq : (fun Z : BlockMatrix[r,k] =>
      (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹,
        (toBlocks11CLM r k Z -
            (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹,
          toBlocks12CLM r k Z -
            (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ,
          toBlocks22CLM r k Z -
            Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹ *
              (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
                (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ))) =
      (fun Z => (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹,
        (Z.toBlocks₁₁ -
            (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹,
          Z.toBlocks₁₂ -
            (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ,
          Z.toBlocks₂₂ -
            Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹ *
              (1 + (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ *
                (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹))⁻¹ *
              (Z.toBlocks₂₁ * Z.toBlocks₁₁⁻¹)ᵀ))) := by
    funext Z
    simp
  rw [← heq]
  exact htot.contDiffWithinAt

/-- Inverse rational block-graph coordinate map. -/
noncomputable def blockGraphChartInv {r k : ℕ} (p : GraphCoordinate[r,k] × BlockResidual[r,k]) :
    BlockMatrix[r,k] := by
  let B := p.1
  let A : Matrix (Fin r) (Fin r) ℝ := (1 + Bᵀ * B)⁻¹
  let M₁₁ := A + p.2.1
  exact fromBlocks M₁₁ (A * Bᵀ + p.2.2.1) (B * M₁₁) (B * A * Bᵀ + p.2.2.2)

/-- The inverse rational coordinate map is smooth on its entire ambient
coordinate space. -/
theorem contDiff_blockGraphChartInv (r k : ℕ) :
    ContDiff ℝ ⊤ (blockGraphChartInv (r := r) (k := k)) := by
  have hB : ContDiff ℝ ⊤
      (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => p.1) := contDiff_fst
  have hBt : ContDiff ℝ ⊤
      (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => p.1ᵀ) :=
    contDiff_matrix_transpose hB
  have hA : ContDiff ℝ ⊤ (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] =>
      ((1 : Matrix (Fin r) (Fin r) ℝ) + p.1ᵀ * p.1)⁻¹) :=
    (contDiff_inv_one_add_gram r k).comp hB
  have hR11 : ContDiff ℝ ⊤
      (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hR12 : ContDiff ℝ ⊤
      (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hR22 : ContDiff ℝ ⊤
      (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hM11 := hA.add hR11
  have hM12 := (contDiff_matrix_mul hA hBt).add hR12
  have hM21 := contDiff_matrix_mul hB hM11
  have hM22 := (contDiff_matrix_mul (contDiff_matrix_mul hB hA) hBt).add hR22
  have hblocks := (fromBlocksCLM r k).contDiff.comp
    (hM11.prodMk (hM12.prodMk (hM21.prodMk hM22)))
  change ContDiff ℝ ⊤ (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] => fromBlocks
    ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)
    ((1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1)
    (p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1))
    (p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2))
  exact hblocks

/-- On matrices with invertible upper-left block, the rational block coordinate
maps are mutual inverses. -/
theorem blockGraphChartInv_leftInverse {r k : ℕ} {Y : BlockMatrix[r,k]}
    (hY : IsUnit Y.toBlocks₁₁) :
    blockGraphChartInv (blockGraphChartFun Y) = Y := by
  have hdet : IsUnit Y.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).mp hY
  simp only [blockGraphChartFun, blockGraphChartInv]
  simp only [add_sub_cancel, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  exact fromBlocks_toBlocks Y

/-- In the reciprocal open chart domain, the inverse coordinate composition is
the identity. -/
theorem blockGraphChartFun_rightInverse {r k : ℕ}
    (p : GraphCoordinate[r,k] × BlockResidual[r,k])
    (hp : IsUnit ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)) :
    blockGraphChartFun (blockGraphChartInv p) = p := by
  have hdet : IsUnit (((1 + p.1ᵀ * p.1)⁻¹ + p.2.1).det) :=
    (isUnit_iff_isUnit_det _).mp hp
  have hB : p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1) *
      ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)⁻¹ = p.1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  dsimp only [blockGraphChartFun, blockGraphChartInv]
  have h11 : (fromBlocks ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)
      ((1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1)
      (p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1))
      (p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2)).toBlocks₁₁ =
      (1 + p.1ᵀ * p.1)⁻¹ + p.2.1 := rfl
  have h12 : (fromBlocks ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)
      ((1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1)
      (p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1))
      (p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2)).toBlocks₁₂ =
      (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1 := rfl
  have h21 : (fromBlocks ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)
      ((1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1)
      (p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1))
      (p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2)).toBlocks₂₁ =
      p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1) := rfl
  have h22 : (fromBlocks ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1)
      ((1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.1)
      (p.1 * ((1 + p.1ᵀ * p.1)⁻¹ + p.2.1))
      (p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2)).toBlocks₂₂ =
      p.1 * (1 + p.1ᵀ * p.1)⁻¹ * p.1ᵀ + p.2.2.2 := rfl
  rw [h11, h12, h21, h22, hB]
  simp only [add_sub_cancel_left]

/-- The rational coordinates identify the graph-projector slice with zero
residual coordinates. This is the algebraic slice equation used by the local
Grassmann charts. -/
theorem blockGraphChartFun_graphProjector {r k : ℕ} (B : GraphCoordinate[r,k]) :
    blockGraphChartFun (graphProjector B) = (B, (0, 0, 0)) := by
  have hA : IsUnit ((1 : Matrix (Fin r) (Fin r) ℝ) + Bᵀ * B)⁻¹ :=
    (isUnit_iff_isUnit_det _).2 <| Matrix.isUnit_nonsing_inv_det _ <|
      (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self B)
  have hp : IsUnit ((1 + Bᵀ * B)⁻¹ + (0 : Matrix (Fin r) (Fin r) ℝ)) := by
    simpa using hA
  have hgraph : graphProjector B = blockGraphChartInv (B, (0, 0, 0)) := by
    simp [graphProjector, blockGraphChartInv]
  rw [hgraph]
  exact blockGraphChartFun_rightInverse (B, (0, 0, 0)) hp

/-- A point has zero residual coordinates exactly when it is the graph
projector associated to its graph coordinate. The invertible leading block is
the precise hypothesis needed to recover the point from its coordinates. -/
theorem blockGraphChartFun_eq_graphProjector_iff {r k : ℕ}
    {Y : BlockMatrix[r,k]} (hY : IsUnit Y.toBlocks₁₁) (B : GraphCoordinate[r,k]) :
    blockGraphChartFun Y = (B, (0, 0, 0)) ↔ Y = graphProjector B := by
  constructor
  · intro h
    calc
      Y = blockGraphChartInv (blockGraphChartFun Y) :=
        (blockGraphChartInv_leftInverse hY).symm
      _ = blockGraphChartInv (B, (0, 0, 0)) := by rw [h]
      _ = graphProjector B := by
        simp [blockGraphChartInv, graphProjector]
  · intro h
    rw [h]
    exact blockGraphChartFun_graphProjector B

/-- Inside the invertible-leading-block chart, the symmetric idempotent
trace-`r` condition is exactly the zero-residual slice. -/
theorem mem_blockProjectorSet_iff_chart_residual_eq_zero {r k : ℕ}
    {Y : BlockMatrix[r,k]} (hY : IsUnit Y.toBlocks₁₁) :
    Y ∈ blockProjectorSet r k ↔
      ∃ B : GraphCoordinate[r,k], blockGraphChartFun Y = (B, (0, 0, 0)) := by
  constructor
  · intro hmem
    let B : GraphCoordinate[r,k] := Y.toBlocks₂₁ * Y.toBlocks₁₁⁻¹
    refine ⟨B, ?_⟩
    have hgraph := eq_graphProjector_of_mem_blockProjectorSet hmem hY
    rw [hgraph]
    exact blockGraphChartFun_graphProjector B
  · rintro ⟨B, hcoords⟩
    have hgraph := (blockGraphChartFun_eq_graphProjector_iff hY B).mp hcoords
    rw [hgraph]
    exact graphProjector_mem_blockProjectorSet B

/-- The rational block formulas give an actual equivalence between their
algebraic domains. This is the set-level chart equivalence; it does not assert
that the domains are open or that the maps are continuous. -/
noncomputable def blockGraphChartEquiv (r k : ℕ) :
    blockGraphChartSource r k ≃ blockGraphChartTarget r k where
  toFun Y :=
    ⟨blockGraphChartFun Y.1, by
      change IsUnit ((1 + (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹)ᵀ *
        (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹))⁻¹ +
          (Y.1.toBlocks₁₁ -
            (1 + (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹)ᵀ *
              (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹))⁻¹))
      have heq :
          (1 + (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹)ᵀ *
            (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹))⁻¹ +
            (Y.1.toBlocks₁₁ -
              (1 + (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹)ᵀ *
                (Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹))⁻¹) = Y.1.toBlocks₁₁ := by
        abel
      rw [heq]
      exact Y.2⟩
  invFun p :=
    ⟨blockGraphChartInv p.1, by
      have h := p.2
      change IsUnit ((1 + p.1.1ᵀ * p.1.1)⁻¹ + p.1.2.1) at h
      change IsUnit (blockGraphChartInv p.1).toBlocks₁₁
      simpa [blockGraphChartInv, Matrix.toBlocks_fromBlocks₁₁] using h⟩
  left_inv Y := by
    apply Subtype.ext
    exact blockGraphChartInv_leftInverse Y.2
  right_inv p := by
    apply Subtype.ext
    exact blockGraphChartFun_rightInverse p.1 p.2

@[simp] theorem blockGraphChartEquiv_apply {r k : ℕ}
    (Y : blockGraphChartSource r k) :
    (blockGraphChartEquiv r k Y).1 = blockGraphChartFun Y.1 := rfl

@[simp] theorem blockGraphChartEquiv_symm_apply {r k : ℕ}
    (p : blockGraphChartTarget r k) :
    ((blockGraphChartEquiv r k).symm p).1 = blockGraphChartInv p.1 := rfl

/-- Ambient-space partial equivalence underlying the rational graph chart.
Its source and target are exactly the determinant-open candidates used by the
chart construction. Topological openness and smoothness are provided only by
separate theorems when established. -/
noncomputable def blockGraphChartPartialEquiv (r k : ℕ) :
    PartialEquiv (BlockMatrix[r,k]) (GraphCoordinate[r,k] × BlockResidual[r,k]) where
  toFun := blockGraphChartFun
  invFun := blockGraphChartInv
  source := blockGraphChartSource r k
  target := blockGraphChartTarget r k
  map_source' := by
    intro Y hY
    exact (blockGraphChartEquiv r k ⟨Y, hY⟩).property
  map_target' := by
    intro p hp
    exact (blockGraphChartEquiv r k).symm ⟨p, hp⟩ |>.property
  left_inv' := by
    intro Y hY
    exact blockGraphChartInv_leftInverse hY
  right_inv' := by
    intro p hp
    exact blockGraphChartFun_rightInverse p hp

/-- The rational block chart is an open partial homeomorphism of ambient
matrix spaces. Its restriction to the projector locus is the zero-residual
slice characterized above; this declaration itself is only the ambient chart. -/
noncomputable def blockGraphChartOpenPartialHomeomorph (r k : ℕ) :
    OpenPartialHomeomorph (BlockMatrix[r,k])
      (GraphCoordinate[r,k] × BlockResidual[r,k]) where
  toFun := blockGraphChartFun
  invFun := blockGraphChartInv
  source := blockGraphChartSource r k
  target := blockGraphChartTarget r k
  map_source' := by
    intro Y hY
    exact (blockGraphChartEquiv r k ⟨Y, hY⟩).property
  map_target' := by
    intro p hp
    exact (blockGraphChartEquiv r k).symm ⟨p, hp⟩ |>.property
  left_inv' := by
    intro Y hY
    exact blockGraphChartInv_leftInverse hY
  right_inv' := by
    intro p hp
    exact blockGraphChartFun_rightInverse p hp
  open_source := isOpen_isUnit_matrix.preimage (toBlocks11CLM r k).continuous
  open_target := by
    have hA : ContDiff ℝ ⊤
        (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] =>
          ((1 : Matrix (Fin r) (Fin r) ℝ) + p.1ᵀ * p.1)⁻¹) :=
      (contDiff_inv_one_add_gram r k).comp contDiff_fst
    have hblock : ContDiff ℝ ⊤
        (fun p : GraphCoordinate[r,k] × BlockResidual[r,k] =>
          ((1 : Matrix (Fin r) (Fin r) ℝ) + p.1ᵀ * p.1)⁻¹ + p.2.1) :=
      hA.add (contDiff_fst.comp contDiff_snd)
    exact isOpen_isUnit_matrix.preimage hblock.continuous
  continuousOn_toFun := (contDiffOn_blockGraphChartFun r k).continuousOn
  continuousOn_invFun := (contDiff_blockGraphChartInv r k).continuous.continuousOn

/-- The fixed-rank graph slice is homeomorphic to its rectangular graph
coordinates, with the subspace topology inherited from the ambient block
matrix space. This supplies the topological local model at the standard split
projector. -/
noncomputable def graphProjectorFixedRankSliceHomeomorph (r k : ℕ) :
    GraphCoordinate[r,k] ≃ₜ blockGrassmannProjectorChartSlice r k where
  toEquiv := graphProjectorFixedRankSliceEquiv r k
  continuous_toFun := by
    exact (contDiff_graphProjector r k).continuous.subtype_mk fun B =>
      (graphProjectorFixedRankSliceEquiv r k B).property
  continuous_invFun := by
    have hcont : Continuous
        (fun Y : blockGrassmannProjectorChartSlice r k =>
          blockGraphChartFun Y.1) :=
      (blockGraphChartOpenPartialHomeomorph r k).continuousOn_toFun.comp_continuous
        continuous_subtype_val (fun Y => Y.2.2)
    have hfst : Continuous
        (fun Y : blockGrassmannProjectorChartSlice r k =>
          (blockGraphChartFun Y.1).1) := continuous_fst.comp hcont
    convert hfst using 1
    funext Y
    rfl

@[simp] theorem graphProjectorFixedRankSliceHomeomorph_apply {r k : ℕ}
    (B : GraphCoordinate[r,k]) :
    (graphProjectorFixedRankSliceHomeomorph r k B).1 =
      (graphProjectorFixedRankSliceEquiv r k B).1 := rfl

@[simp] theorem graphProjectorFixedRankSliceHomeomorph_symm_apply {r k : ℕ}
    (Y : blockGrassmannProjectorChartSlice r k) :
    (graphProjectorFixedRankSliceHomeomorph r k).symm Y =
      Y.1.toBlocks₂₁ * Y.1.toBlocks₁₁⁻¹ := rfl

/-- The graph patch around an orthogonal frame, as a subset of the full
fixed-rank projector carrier. -/
def orthogonalGraphProjectorPatch {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r ∧
    IsUnit (orthogonalBlockEquiv hr hU P).toBlocks₁₁}

/-- Graph coordinates parametrize exactly the projector points whose leading
block is invertible in the chosen orthogonal frame. -/
noncomputable def orthogonalGraphProjectorPatchEquiv {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    GraphCoordinate[r,n - r] ≃
      ↥(orthogonalGraphProjectorPatch hr U hU) where
  toFun B := by
    let L := orthogonalBlockEquiv hr hU
    have hblock : graphProjector B ∈ blockGrassmannProjectorSet r (n - r) :=
      (mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mp
        (graphProjector_mem_blockProjectorSet B)
    have hmem : L.symm (graphProjector B) ∈
        InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r := by
      apply (orthogonalBlockEquiv_mem_projectorSet_iff hr hU _).2
      change L (L.symm (graphProjector B)) ∈ blockGrassmannProjectorSet r (n - r)
      rw [L.apply_symm_apply]
      exact hblock
    have hunit : IsUnit (L (L.symm (graphProjector B))).toBlocks₁₁ := by
      rw [L.apply_symm_apply]
      exact (graphProjectorSliceEquiv r (n - r) B).property.2
    exact ⟨L.symm (graphProjector B), hmem, hunit⟩
  invFun P :=
    (blockGraphChartFun (orthogonalBlockEquiv hr hU P.1)).1
  left_inv B := by
    let L := orthogonalBlockEquiv hr hU
    change (blockGraphChartFun (L (L.symm (graphProjector B)))).1 = B
    rw [L.apply_symm_apply, blockGraphChartFun_graphProjector]
  right_inv P := by
    apply Subtype.ext
    let L := orthogonalBlockEquiv hr hU
    let Y := L P.1
    have hYfixed : Y ∈ blockGrassmannProjectorSet r (n - r) := by
      exact (orthogonalBlockEquiv_mem_projectorSet_iff hr hU P.1).mp P.2.1
    have hYtrace : Y ∈ blockProjectorSet r (n - r) :=
      (mem_blockProjectorSet_iff_mem_blockGrassmannProjectorSet).mpr hYfixed
    have hcoords :=
      (mem_blockProjectorSet_iff_chart_residual_eq_zero P.2.2).mp hYtrace
    rcases hcoords with ⟨B, hB⟩
    have hYgraph : Y = graphProjector B :=
      (blockGraphChartFun_eq_graphProjector_iff P.2.2 B).mp hB
    have hBfst : (blockGraphChartFun Y).1 = B := congrArg Prod.fst hB
    change L.symm (graphProjector (blockGraphChartFun Y).1) = P.1
    calc
      L.symm (graphProjector (blockGraphChartFun Y).1) = L.symm Y := by
        rw [hBfst, ← hYgraph]
      _ = P.1 := L.symm_apply_apply P.1

/-- The conjugated graph patch is homeomorphic to its rectangular coordinate
space. Its topology is the subspace topology from the full fixed-rank carrier. -/
noncomputable def orthogonalGraphProjectorPatchHomeomorph {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    GraphCoordinate[r,n - r] ≃ₜ ↥(orthogonalGraphProjectorPatch hr U hU) where
  toEquiv := orthogonalGraphProjectorPatchEquiv hr U hU
  continuous_toFun := by
    have hcont : Continuous fun B : GraphCoordinate[r,n - r] =>
        (orthogonalBlockEquiv hr hU).symm (graphProjector B) :=
      (orthogonalBlockEquiv hr hU).symm.continuous.comp
        (contDiff_graphProjector r (n - r)).continuous
    exact hcont.subtype_mk fun B => (orthogonalGraphProjectorPatchEquiv hr U hU B).property
  continuous_invFun := by
    have hcoords : Continuous fun P : ↥(orthogonalGraphProjectorPatch hr U hU) =>
        orthogonalBlockEquiv hr hU P.1 :=
      (orthogonalBlockEquiv hr hU).continuous.comp continuous_subtype_val
    have hchart : Continuous fun P : ↥(orthogonalGraphProjectorPatch hr U hU) =>
        blockGraphChartFun (orthogonalBlockEquiv hr hU P.1) :=
      (contDiffOn_blockGraphChartFun r (n - r)).continuousOn.comp_continuous
        hcoords (fun P => P.2.2)
    exact continuous_fst.comp hchart

/-- The source of a graph chart in a chosen orthogonal frame. -/
def orthogonalGraphProjectorChartSource {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Set (↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r)) :=
  {P | IsUnit (orthogonalBlockEquiv hr hU P.1).toBlocks₁₁}

/-- A genuine open partial homeomorphism from a fixed-rank projector carrier
to rectangular graph coordinates. Its source is determinant-open in the
chosen orthogonal frame. -/
noncomputable def orthogonalGraphProjectorChart {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    OpenPartialHomeomorph
      (↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r))
      (GraphCoordinate[r,n - r]) where
  toFun P := (blockGraphChartFun (orthogonalBlockEquiv hr hU P.1)).1
  invFun B :=
    ⟨(orthogonalGraphProjectorPatchEquiv hr U hU B).1,
      (orthogonalGraphProjectorPatchEquiv hr U hU B).2.1⟩
  source := orthogonalGraphProjectorChartSource hr U hU
  target := Set.univ
  map_source' := by
    intro P hP
    exact Set.mem_univ _
  map_target' := by
    intro B hB
    exact (orthogonalGraphProjectorPatchEquiv hr U hU B).2.2
  left_inv' := by
    intro P hP
    apply Subtype.ext
    change ((orthogonalGraphProjectorPatchEquiv hr U hU).1
      ((blockGraphChartFun (orthogonalBlockEquiv hr hU P.1)).1)).1 = P.1
    let q : ↥(orthogonalGraphProjectorPatch hr U hU) :=
      ⟨P.1, ⟨P.2, hP⟩⟩
    exact congrArg Subtype.val <|
      (orthogonalGraphProjectorPatchEquiv hr U hU).apply_symm_apply q
  right_inv' := by
    intro B hB
    exact (orthogonalGraphProjectorPatchEquiv hr U hU).symm_apply_apply B
  open_source := by
    apply (isOpen_isUnit_matrix (m := r)).preimage
    exact (toBlocks11CLM r (n - r)).continuous.comp
      ((orthogonalBlockEquiv hr hU).continuous.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hcoords : Continuous fun P :
        ↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) =>
          orthogonalBlockEquiv hr hU P.1 :=
      (orthogonalBlockEquiv hr hU).continuous.comp continuous_subtype_val
    have hmap : Set.MapsTo
        (fun P : ↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) =>
          orthogonalBlockEquiv hr hU P.1)
        (orthogonalGraphProjectorChartSource hr U hU) (blockGraphChartSource r (n - r)) := by
      intro P hP
      change IsUnit (orthogonalBlockEquiv hr hU P.1).toBlocks₁₁ at hP
      exact hP
    have hchart : ContinuousOn
        (fun P : ↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) =>
          blockGraphChartFun (orthogonalBlockEquiv hr hU P.1))
        (orthogonalGraphProjectorChartSource hr U hU) :=
      (contDiffOn_blockGraphChartFun r (n - r)).continuousOn.comp hcoords.continuousOn hmap
    exact continuous_fst.comp_continuousOn hchart
  continuousOn_invFun := by
    have hraw : Continuous fun B : GraphCoordinate[r,n - r] =>
        (orthogonalGraphProjectorPatchHomeomorph hr U hU B).1 :=
      continuous_subtype_val.comp
        (orthogonalGraphProjectorPatchHomeomorph hr U hU).continuous_toFun
    apply Continuous.continuousOn
    apply Continuous.subtype_mk hraw

/-- Every fixed-rank projector belongs to one of the orthogonal graph patches.
This is the atlas-covering statement: diagonalize the projector, then use the
standard graph chart in that orthogonal frame. -/
theorem exists_orthogonal_graph_patch_of_projector {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) :
    ∃ (hr : r ≤ n) (U : Matrix (Fin n) (Fin n) ℝ)
      (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ),
      P ∈ orthogonalGraphProjectorPatch hr U hU := by
  obtain ⟨U, hU, hconj⟩ := exists_orthogonal_conjugation_standard_projector hP
  have hr : r ≤ n := by
    have hS_card : (Finset.univ.filter (fun i : Fin n =>
        (isHermitian_iff_isSymm.mpr hP.1).eigenvalues i = 1)).card = r := by
      have htrace : P.trace = ((Finset.univ.filter (fun i : Fin n =>
          (isHermitian_iff_isSymm.mpr hP.1).eigenvalues i = 1)).card : ℝ) := by
        have heig : ∀ i : Fin n,
            (isHermitian_iff_isSymm.mpr hP.1).eigenvalues i = 0 ∨
              (isHermitian_iff_isSymm.mpr hP.1).eigenvalues i = 1 :=
          fun i => eigenvalue_zero_or_one_of_symm_idempotent hP.1 hP.2.1 i
        rw [(isHermitian_iff_isSymm.mpr hP.1).trace_eq_sum_eigenvalues,
          ← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases heig i with h0 | h1
        · simp [h0]
        · simp [h1]
      have hrank := rank_eq_trace_of_symm_idempotent hP.1 hP.2.1
      rw [hP.2.2, htrace] at hrank
      exact_mod_cast hrank.symm
    rw [← hS_card]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin n =>
        (isHermitian_iff_isSymm.mpr hP.1).eigenvalues i = 1)
  refine ⟨hr, U, hU, ?_⟩
  refine ⟨hP, ?_⟩
  rw [orthogonalBlockEquiv_conjugate_standard hr hU hconj]
  rw [standardBlockProjector]
  exact isUnit_one

/-- For a fixed admissible rank proof, every projector is covered by one of
the orthogonal graph patches. -/
theorem exists_frame_covering_projector {n r : ℕ} (hr : r ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ),
      P ∈ orthogonalGraphProjectorPatch hr U hU := by
  obtain ⟨hr', U, hU, hcover⟩ := exists_orthogonal_graph_patch_of_projector hP
  have hrEq : hr' = hr := Subsingleton.elim _ _
  subst hr'
  exact ⟨U, hU, hcover⟩

/-- Choose a graph frame covering each point, using the proved orthogonal
diagonalization theorem. -/
noncomputable def orthogonalGraphFrame {n r : ℕ} (hr : r ≤ n)
    (P : ↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r)) :
    Σ U : Matrix (Fin n) (Fin n) ℝ,
      {hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ //
        P.1 ∈ orthogonalGraphProjectorPatch hr U hU} := by
  classical
  let hex := exists_frame_covering_projector hr P.2
  let U := Classical.choose hex
  have hrest := Classical.choose_spec hex
  let hU := Classical.choose hrest
  have hcover := Classical.choose_spec hrest
  exact ⟨U, ⟨hU, hcover⟩⟩

/-- A charted-space structure on the fixed-rank projector carrier, using the
explicit rank bound as a parameter. Each point is assigned an orthogonal
frame whose graph patch contains it; the frame-dependent chart is an open
partial homeomorphism by `orthogonalGraphProjectorChart`. -/
@[instance_reducible] noncomputable def grassmannProjectorChartedSpace
    {n r : ℕ} (hr : r ≤ n) :
    ChartedSpace (GraphCoordinate[r,n - r])
      (↥(InfoGeometry.Geometry.RealGrassmannTangent.grassmannProjectorSet n r)) where
  atlas := {e | ∃ (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ),
    e = orthogonalGraphProjectorChart hr U hU}
  chartAt P :=
    orthogonalGraphProjectorChart hr (orthogonalGraphFrame hr P).1
      (orthogonalGraphFrame hr P).2.1
  mem_chart_source P := by
    change IsUnit (orthogonalBlockEquiv hr
      (orthogonalGraphFrame hr P).2.1 P.1).toBlocks₁₁
    have hcover := (orthogonalGraphFrame hr P).2.2
    exact hcover.2
  chart_mem_atlas P :=
    ⟨(orthogonalGraphFrame hr P).1, (orthogonalGraphFrame hr P).2.1, rfl⟩

end InfoGeometry.Geometry.RealGrassmannGraphChart
