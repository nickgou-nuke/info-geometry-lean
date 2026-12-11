/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Canonical.OrthogonalGroup55
import InfoGeometry.Canonical.Orthogonal55Components
import InfoGeometry.Canonical.O55OrthogonalLieCarrier
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.Cl55WittOrthogonalNative
import InfoGeometry.Orthogonal.O55RealWittForm

/-!
# Metric Unification, Witt Frame, and Four-Component `O(5, 5)` Structure

This module unifies the three `(5, 5)` carriers used across the repository:
- `Clifford55.V55 := (Fin 5 → ℝ) × (Fin 5 → ℝ)` with `Q55`,
- `SplitIndex → ℝ` (`Fin 5 ⊕ Fin 5 → ℝ`) with `O55SymmetricBlockGrading.splitMetric`,
- `Fin 10 → ℝ` with `O55Form` and `O55Representation.OrthogonalGroup55`.

It also constructs the explicit orthonormal ↔ Witt/null change-of-basis matrices,
bridges `O55SymmetricBlockGrading.IsO55Lie` to `O55Real.IsRealSplitOrthogonal`,
constructs the group equivalence `Clifford55.orthogonalGroup55 ≃* OrthogonalGroup55`,
and establishes the four-component decomposition `(detPlus55, detMinus55) : O(5, 5) →* ℤˣ × ℤˣ`
with surjectivity onto `V_4`, `det = detPlus55 * detMinus55`, and `SO0_55` of index `4`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.Orthogonal55FourComponents

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Clifford.Clifford55

/-! ## 1. Metric and Carrier Equivalences -/

/-- Linear equivalence from `Clifford55.V55` to `SplitIndex → ℝ`. -/
def v55EquivSplitVec : V55 ≃ₗ[ℝ] (SplitIndex → ℝ) where
  toFun v := Sum.elim v.1 v.2
  invFun w := (w ∘ Sum.inl, w ∘ Sum.inr)
  left_inv v := by
    ext i <;> rfl
  right_inv w := by
    ext s
    rcases s with i | i <;> rfl
  map_add' u v := by
    ext s
    rcases s with i | i <;> rfl
  map_smul' c v := by
    ext s
    rcases s with i | i <;> rfl

@[simp] theorem v55EquivSplitVec_inl (v : V55) (i : Fin 5) :
    v55EquivSplitVec v (.inl i) = v.1 i := rfl

@[simp] theorem v55EquivSplitVec_inr (v : V55) (i : Fin 5) :
    v55EquivSplitVec v (.inr i) = v.2 i := rfl

@[simp] theorem v55EquivSplitVec_symm_fst (w : SplitIndex → ℝ) (i : Fin 5) :
    (v55EquivSplitVec.symm w).1 i = w (.inl i) := rfl

@[simp] theorem v55EquivSplitVec_symm_snd (w : SplitIndex → ℝ) (i : Fin 5) :
    (v55EquivSplitVec.symm w).2 i = w (.inr i) := rfl

/-- Linear equivalence from `SplitIndex → ℝ` to `Fin 10 → ℝ` via `finSumFinEquiv`. -/
def splitVecEquivFin10 : (SplitIndex → ℝ) ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun w := w ∘ (@finSumFinEquiv 5 5).symm
  invFun x := x ∘ (@finSumFinEquiv 5 5)
  left_inv w := by
    ext s
    simp
  right_inv x := by
    ext i
    simp
  map_add' u v := by
    ext i
    rfl
  map_smul' c v := by
    ext i
    rfl

@[simp] theorem splitVecEquivFin10_apply (w : SplitIndex → ℝ) (i : Fin 10) :
    splitVecEquivFin10 w i = w ((@finSumFinEquiv 5 5).symm i) := rfl

@[simp] theorem splitVecEquivFin10_symm_apply (x : Fin 10 → ℝ) (s : SplitIndex) :
    splitVecEquivFin10.symm x s = x ((@finSumFinEquiv 5 5) s) := rfl

/-- Linear equivalence from `Clifford55.V55` to `Fin 10 → ℝ`. -/
def v55EquivFin10 : V55 ≃ₗ[ℝ] (Fin 10 → ℝ) :=
  v55EquivSplitVec.trans splitVecEquivFin10

@[simp] theorem v55EquivFin10_apply (v : V55) (s : SplitIndex) :
    v55EquivFin10 v ((@finSumFinEquiv 5 5) s) = v55EquivSplitVec v s := by
  simp [v55EquivFin10]

/-- Algebra equivalence `Mat55 ≃ₐ[ℝ] O55Matrix` induced by `finSumFinEquiv`. -/
def mat55EquivO55Matrix : Mat55 ≃ₐ[ℝ] O55Matrix :=
  Matrix.reindexAlgEquiv ℝ ℝ (@finSumFinEquiv 5 5)

@[simp] theorem mat55EquivO55Matrix_apply (A : Mat55) (i j : Fin 10) :
    mat55EquivO55Matrix A i j =
      A ((@finSumFinEquiv 5 5).symm i) ((@finSumFinEquiv 5 5).symm j) := rfl

@[simp] theorem mat55EquivO55Matrix_symm_apply (M : O55Matrix) (s t : SplitIndex) :
    mat55EquivO55Matrix.symm M s t =
      M ((@finSumFinEquiv 5 5) s) ((@finSumFinEquiv 5 5) t) := rfl

theorem mat55EquivO55Matrix_transpose (A : Mat55) :
    mat55EquivO55Matrix Aᵀ = (mat55EquivO55Matrix A)ᵀ := by
  ext i j
  rfl

theorem mat55EquivO55Matrix_symm_transpose (M : O55Matrix) :
    mat55EquivO55Matrix.symm Mᵀ = (mat55EquivO55Matrix.symm M)ᵀ := by
  ext s t
  rfl

theorem mat55EquivO55Matrix_symm_O55Form :
    mat55EquivO55Matrix.symm (O55Form (𝕜 := ℝ)) = splitMetric := by
  ext s t
  rcases s with i | i <;> rcases t with j | j
  · have hlt : ((@finSumFinEquiv 5 5 (Sum.inl i) : Fin 10) : ℕ) < 5 := by
      fin_cases i <;> decide
    simp only [mat55EquivO55Matrix_symm_apply, O55Form, Matrix.diagonal_apply, splitMetric,
      Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hlt, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : @finSumFinEquiv 5 5 (Sum.inl i) ≠ @finSumFinEquiv 5 5 (Sum.inl j) :=
        (@finSumFinEquiv 5 5).injective.ne (by simp [hij])
      simp [hij, hne]
  · have hne : @finSumFinEquiv 5 5 (Sum.inl i) ≠ @finSumFinEquiv 5 5 (Sum.inr j) :=
      (@finSumFinEquiv 5 5).injective.ne (by simp)
    simp [mat55EquivO55Matrix_symm_apply, O55Form, splitMetric, hne]
  · have hne : @finSumFinEquiv 5 5 (Sum.inr i) ≠ @finSumFinEquiv 5 5 (Sum.inl j) :=
      (@finSumFinEquiv 5 5).injective.ne (by simp)
    simp [mat55EquivO55Matrix_symm_apply, O55Form, splitMetric, hne]
  · have hnot : ¬ ((@finSumFinEquiv 5 5 (Sum.inr i) : Fin 10) : ℕ) < 5 := by
      fin_cases i <;> decide
    simp only [mat55EquivO55Matrix_symm_apply, O55Form, Matrix.diagonal_apply, splitMetric,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, hnot, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : @finSumFinEquiv 5 5 (Sum.inr i) ≠ @finSumFinEquiv 5 5 (Sum.inr j) :=
        (@finSumFinEquiv 5 5).injective.ne (by simp [hij])
      simp [hij, hne]

theorem mat55EquivO55Matrix_splitMetric :
    mat55EquivO55Matrix splitMetric = O55Form := by
  apply mat55EquivO55Matrix.symm.injective
  rw [mat55EquivO55Matrix.symm_apply_apply, mat55EquivO55Matrix_symm_O55Form]

theorem splitMetric_mulVec_inl (w : SplitIndex → ℝ) (i : Fin 5) :
    (splitMetric *ᵥ w) (.inl i) = w (.inl i) := by
  simp [splitMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem splitMetric_mulVec_inr (w : SplitIndex → ℝ) (i : Fin 5) :
    (splitMetric *ᵥ w) (.inr i) = -w (.inr i) := by
  simp [splitMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem splitVec_bilinear_eq_sum (u v : SplitIndex → ℝ) :
    u ⬝ᵥ (splitMetric *ᵥ v) =
      (∑ i : Fin 5, u (.inl i) * v (.inl i)) - (∑ i : Fin 5, u (.inr i) * v (.inr i)) := by
  simp [dotProduct, Fintype.sum_sum_type, splitMetric_mulVec_inl, splitMetric_mulVec_inr,
    mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem splitVec_bilinear_eq_half_polar (u v : V55) :
    (v55EquivSplitVec u) ⬝ᵥ (splitMetric *ᵥ v55EquivSplitVec v) =
      (1 / 2 : ℝ) * QuadraticMap.polar (⇑Q55) u v := by
  rw [splitVec_bilinear_eq_sum]
  simp only [v55EquivSplitVec_inl, v55EquivSplitVec_inr, QuadraticMap.polar, Q55_apply,
    Pi.add_apply, Prod.fst_add, Prod.snd_add, add_sq, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin 5, 2 * u.1 x * v.1 x = 2 * ∑ x : Fin 5, u.1 x * v.1 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x : Fin 5, 2 * u.2 x * v.2 x = 2 * ∑ x : Fin 5, u.2 x * v.2 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

theorem splitVec_quadratic_eq_Q55 (v : V55) :
    (v55EquivSplitVec v) ⬝ᵥ (splitMetric *ᵥ v55EquivSplitVec v) = Q55 v := by
  rw [splitVec_bilinear_eq_sum]
  simp [Q55_apply, sq]

theorem mat55EquivO55Matrix_mulVec (A : Mat55) (w : SplitIndex → ℝ) :
    mat55EquivO55Matrix A *ᵥ splitVecEquivFin10 w = splitVecEquivFin10 (A *ᵥ w) := by
  ext i
  simp only [mat55EquivO55Matrix, splitVecEquivFin10, Matrix.mulVec, dotProduct,
    Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    LinearEquiv.coe_mk]
  exact (Equiv.sum_comp (@finSumFinEquiv 5 5).symm
    (fun s => A ((@finSumFinEquiv 5 5).symm i) s * w s)).symm

theorem splitVecEquivFin10_dotProduct (u v : SplitIndex → ℝ) :
    splitVecEquivFin10 u ⬝ᵥ splitVecEquivFin10 v = u ⬝ᵥ v := by
  simp only [dotProduct, splitVecEquivFin10, LinearEquiv.coe_mk]
  exact (Equiv.sum_comp (@finSumFinEquiv 5 5).symm (fun s => u s * v s)).symm

theorem fin10_bilinear_eq_splitVec (u v : SplitIndex → ℝ) :
    splitVecEquivFin10 u ⬝ᵥ (O55Form *ᵥ splitVecEquivFin10 v) = u ⬝ᵥ (splitMetric *ᵥ v) := by
  rw [← mat55EquivO55Matrix_splitMetric, mat55EquivO55Matrix_mulVec, splitVecEquivFin10_dotProduct]

theorem fin10_quadratic_eq_splitVec (w : SplitIndex → ℝ) :
    splitVecEquivFin10 w ⬝ᵥ (O55Form *ᵥ splitVecEquivFin10 w) = w ⬝ᵥ (splitMetric *ᵥ w) :=
  fin10_bilinear_eq_splitVec w w

theorem fin10_quadratic_eq_Q55 (v : V55) :
    v55EquivFin10 v ⬝ᵥ (O55Form *ᵥ v55EquivFin10 v) = Q55 v := by
  change splitVecEquivFin10 (v55EquivSplitVec v) ⬝ᵥ
      (O55Form *ᵥ splitVecEquivFin10 (v55EquivSplitVec v)) = Q55 v
  rw [fin10_quadratic_eq_splitVec, splitVec_quadratic_eq_Q55]

/-! ## 2. Orthonormal ↔ Witt/Null Frames and Lie-Algebra Transport -/

/-- Positive Witt/null basis vector `n_i = e_i + f_i` in `V55`. -/
def wittPlusV55 (i : Fin 5) : V55 := n_pair i

/-- Negative Witt/null basis vector `n̄_i = (1 / 2) • (e_i - f_i)` in `V55`. -/
def wittMinusV55 (i : Fin 5) : V55 := (1 / 2 : ℝ) • nbar_pair i

theorem wittPlusV55_null (i : Fin 5) : Q55 (wittPlusV55 i) = 0 :=
  n_pair_null i

theorem wittMinusV55_null (i : Fin 5) : Q55 (wittMinusV55 i) = 0 := by
  rw [wittMinusV55, QuadraticMap.map_smul, nbar_pair_null]
  simp

theorem witt_bilinear_pairing (i j : Fin 5) :
    (v55EquivSplitVec (wittPlusV55 i)) ⬝ᵥ (splitMetric *ᵥ v55EquivSplitVec (wittMinusV55 j)) =
      if i = j then 1 else 0 := by
  rw [splitVec_bilinear_eq_sum]
  have hp1 : ∀ k : Fin 5, v55EquivSplitVec (wittPlusV55 i) (.inl k) =
      if k = i then (1 : ℝ) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [wittPlusV55, n_pair, e_pos, f_neg]
    · simp [wittPlusV55, n_pair, e_pos, f_neg, hk]
  have hp2 : ∀ k : Fin 5, v55EquivSplitVec (wittPlusV55 i) (.inr k) =
      if k = i then (1 : ℝ) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [wittPlusV55, n_pair, e_pos, f_neg]
    · simp [wittPlusV55, n_pair, e_pos, f_neg, hk]
  have hm1 : ∀ k : Fin 5, v55EquivSplitVec (wittMinusV55 j) (.inl k) =
      if k = j then (1 / 2 : ℝ) else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [wittMinusV55, nbar_pair, e_pos, f_neg]
    · simp [wittMinusV55, nbar_pair, e_pos, f_neg, hk]
  have hm2 : ∀ k : Fin 5, v55EquivSplitVec (wittMinusV55 j) (.inr k) =
      if k = j then -(1 / 2 : ℝ) else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [wittMinusV55, nbar_pair, e_pos, f_neg]
    · simp [wittMinusV55, nbar_pair, e_pos, f_neg, hk]
  simp_rw [hp1, hp2, hm1, hm2]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp),
    Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; norm_num
  · simp [hij]

theorem witt_polar_pairing (i j : Fin 5) :
    QuadraticMap.polar (⇑Q55) (wittPlusV55 i) (wittMinusV55 j) = if i = j then 2 else 0 := by
  have h := splitVec_bilinear_eq_half_polar (wittPlusV55 i) (wittMinusV55 j)
  rw [witt_bilinear_pairing] at h
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte] at h ⊢
    linarith
  · simp only [hij, ↓reduceIte] at h ⊢
    linarith

/-- Split Witt metric `[[0, I₅], [I₅, 0]]` on `SplitIndex → ℝ`. -/
def wittMetric : Mat55 := Matrix.fromBlocks 0 1 1 0

theorem wittMetric_sq : wittMetric * wittMetric = (1 : Mat55) := by
  rw [wittMetric, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Change-of-basis matrix from the Witt frame to the orthonormal frame (`splitMetric`). -/
def wittToOrthonormalMat : Mat55 :=
  Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) ((1 / 2 : ℝ) • 1) 1 (-(1 / 2 : ℝ) • 1)

/-- Change-of-basis matrix from the orthonormal frame (`splitMetric`) to the Witt frame. -/
def orthonormalToWittMat : Mat55 :=
  Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) ((1 / 2 : ℝ) • 1) 1 (-1)

theorem wittToOrthonormalMat_mul_orthonormalToWittMat :
    wittToOrthonormalMat * orthonormalToWittMat = (1 : Mat55) := by
  rw [wittToOrthonormalMat, orthonormalToWittMat, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num

theorem orthonormalToWittMat_mul_wittToOrthonormalMat :
    orthonormalToWittMat * wittToOrthonormalMat = (1 : Mat55) := by
  rw [orthonormalToWittMat, wittToOrthonormalMat, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num

theorem wittToOrthonormalMat_metric :
    wittToOrthonormalMatᵀ * splitMetric * wittToOrthonormalMat = wittMetric := by
  rw [wittToOrthonormalMat, splitMetric, wittMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num

theorem orthonormalToWittMat_metric :
    orthonormalToWittMatᵀ * wittMetric * orthonormalToWittMat = splitMetric := by
  rw [orthonormalToWittMat, wittMetric, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num

theorem wittToOrthonormalMat_mulVec_inl (i : Fin 5) :
    wittToOrthonormalMat *ᵥ (fun s : SplitIndex => if s = .inl i then (1 : ℝ) else 0) =
      v55EquivSplitVec (wittPlusV55 i) := by
  ext s
  rcases s with j | j <;>
    simp [wittToOrthonormalMat, wittPlusV55, n_pair, e_pos, f_neg, Matrix.mulVec, dotProduct,
      Matrix.fromBlocks, Matrix.one_apply]

theorem wittToOrthonormalMat_mulVec_inr (i : Fin 5) :
    wittToOrthonormalMat *ᵥ (fun s : SplitIndex => if s = .inr i then (1 : ℝ) else 0) =
      v55EquivSplitVec (wittMinusV55 i) := by
  ext s
  rcases s with j | j <;>
    simp [wittToOrthonormalMat, wittMinusV55, nbar_pair, e_pos, f_neg, Matrix.mulVec, dotProduct,
      Matrix.fromBlocks, Matrix.one_apply]

/-- Index equivalence between `SplitIndex := Fin 5 ⊕ Fin 5` and `O55Witt.Index := Fin 2 × Fin 5`. -/
def splitIndexEquivWittIndex : SplitIndex ≃ InfoGeometry.Orthogonal.O55Witt.Index where
  toFun s := match s with
    | .inl i => (0, i)
    | .inr i => (1, i)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv s := by rcases s with i | i <;> rfl
  right_inv p := by
    rcases p with ⟨a, i⟩
    fin_cases a <;> rfl

/-- Algebra equivalence from `Mat55` to `O55Real.RealMat10` via orthonormal ↔ Witt conjugation. -/
def mat55ToRealWittMat : Mat55 ≃ₐ[ℝ] InfoGeometry.Orthogonal.O55Real.RealMat10 where
  toFun X := Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex
    (orthonormalToWittMat * X * wittToOrthonormalMat)
  invFun Y := wittToOrthonormalMat *
    (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y *
    orthonormalToWittMat
  left_inv X := by
    simp only [AlgEquiv.symm_apply_apply]
    calc
      wittToOrthonormalMat * (orthonormalToWittMat * X * wittToOrthonormalMat) *
          orthonormalToWittMat =
        (wittToOrthonormalMat * orthonormalToWittMat) * X *
          (wittToOrthonormalMat * orthonormalToWittMat) := by noncomm_ring
      _ = X := by rw [wittToOrthonormalMat_mul_orthonormalToWittMat]; simp
  right_inv Y := by
    dsimp only
    have hmul :
        orthonormalToWittMat *
            (wittToOrthonormalMat *
              (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y *
              orthonormalToWittMat) *
            wittToOrthonormalMat =
          (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y := by
      calc
        orthonormalToWittMat *
            (wittToOrthonormalMat *
              (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y *
              orthonormalToWittMat) *
            wittToOrthonormalMat =
          (orthonormalToWittMat * wittToOrthonormalMat) *
            (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y *
            (orthonormalToWittMat * wittToOrthonormalMat) := by noncomm_ring
        _ = (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).symm Y := by
          rw [orthonormalToWittMat_mul_wittToOrthonormalMat]; simp
    rw [hmul, AlgEquiv.apply_symm_apply]
  map_mul' X Y := by
    rw [← map_mul (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex)]
    congr 1
    calc
      orthonormalToWittMat * (X * Y) * wittToOrthonormalMat =
        orthonormalToWittMat * X * 1 * Y * wittToOrthonormalMat := by simp [mul_assoc]
      _ = orthonormalToWittMat * X * (wittToOrthonormalMat * orthonormalToWittMat) * Y *
            wittToOrthonormalMat := by
        rw [wittToOrthonormalMat_mul_orthonormalToWittMat]
      _ = (orthonormalToWittMat * X * wittToOrthonormalMat) *
            (orthonormalToWittMat * Y * wittToOrthonormalMat) := by noncomm_ring
  map_add' X Y := by
    rw [← map_add (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex)]
    congr 1
    noncomm_ring
  commutes' r := by
    have hsm : orthonormalToWittMat * algebraMap ℝ Mat55 r * wittToOrthonormalMat =
        algebraMap ℝ Mat55 r := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        orthonormalToWittMat_mul_wittToOrthonormalMat]
    rw [hsm]
    exact (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivWittIndex).commutes r

theorem reindex_wittMetric_eq_flip (A : Mat55) (p q : InfoGeometry.Orthogonal.O55Witt.Index) :
    (Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
        (wittMetric * A)) p q =
      (Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex A)
        (InfoGeometry.Orthogonal.O55Witt.flipIndex p) q := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hflip : splitIndexEquivWittIndex.symm (InfoGeometry.Orthogonal.O55Witt.flipIndex p) =
      Sum.swap (splitIndexEquivWittIndex.symm p) := by
    rcases p with ⟨a, i⟩
    fin_cases a <;> rfl
  rw [hflip]
  rcases splitIndexEquivWittIndex.symm p with i | i <;>
    simp [wittMetric, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

theorem reindex_wittMetric_mul_transpose_mul_wittMetric (A : Mat55)
    (p q : InfoGeometry.Orthogonal.O55Witt.Index) :
    Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
        (wittMetric * Aᵀ * wittMetric) p q =
      InfoGeometry.Orthogonal.O55Real.realWittAdjoint
        (Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex A) p q := by
  have h1 :
      Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
          (wittMetric * Aᵀ * wittMetric) p q =
        Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
          (wittMetric * (Aᵀ * wittMetric)) p q := by
    rw [mul_assoc]
  rw [h1, reindex_wittMetric_eq_flip (Aᵀ * wittMetric) p q]
  have hwm : wittMetricᵀ = wittMetric := by
    ext s t
    rcases s with i | i <;> rcases t with j | j <;>
      simp [wittMetric, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  have h2 : (Aᵀ * wittMetric)ᵀ = wittMetric * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hwm]
  change (Aᵀ * wittMetric)
      (splitIndexEquivWittIndex.symm (InfoGeometry.Orthogonal.O55Witt.flipIndex p))
      (splitIndexEquivWittIndex.symm q) =
    InfoGeometry.Orthogonal.O55Real.realWittAdjoint
      (Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex A) p q
  have h3 : (Aᵀ * wittMetric)
      (splitIndexEquivWittIndex.symm (InfoGeometry.Orthogonal.O55Witt.flipIndex p))
      (splitIndexEquivWittIndex.symm q) =
      (wittMetric * A) (splitIndexEquivWittIndex.symm q)
        (splitIndexEquivWittIndex.symm (InfoGeometry.Orthogonal.O55Witt.flipIndex p)) := by
    rw [← h2]
    rfl
  rw [h3]
  have h4 := reindex_wittMetric_eq_flip A q (InfoGeometry.Orthogonal.O55Witt.flipIndex p)
  simpa [Matrix.reindex_apply, InfoGeometry.Orthogonal.O55Real.realWittAdjoint] using h4

/-- Lie-algebra bridge: `IsO55Lie` on `Mat55` corresponds iff to `IsRealSplitOrthogonal` on
`O55Real.RealMat10` under the orthonormal ↔ Witt change of basis. -/
theorem isO55Lie_iff_isRealSplitOrthogonal (X : Mat55) :
    IsO55Lie X ↔ InfoGeometry.Orthogonal.O55Real.IsRealSplitOrthogonal (mat55ToRealWittMat X) := by
  let W : Mat55 := orthonormalToWittMat * X * wittToOrthonormalMat
  have hW_iff : IsO55Lie X ↔ Wᵀ * wittMetric + wittMetric * W = 0 := by
    have hX_eq : X = wittToOrthonormalMat * W * orthonormalToWittMat := by
      dsimp [W]
      calc
        X = 1 * X * 1 := by simp
        _ = (wittToOrthonormalMat * orthonormalToWittMat) * X *
              (wittToOrthonormalMat * orthonormalToWittMat) := by
          rw [wittToOrthonormalMat_mul_orthonormalToWittMat]
        _ = wittToOrthonormalMat * (orthonormalToWittMat * X * wittToOrthonormalMat) *
              orthonormalToWittMat := by noncomm_ring
    constructor
    · intro hX
      have h1 : wittToOrthonormalMatᵀ * (Xᵀ * splitMetric + splitMetric * X) *
          wittToOrthonormalMat = 0 := by
        rw [hX]; simp
      have hW_trans : Wᵀ = wittToOrthonormalMatᵀ * Xᵀ * orthonormalToWittMatᵀ := by
        dsimp [W]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc]
      calc
        Wᵀ * wittMetric + wittMetric * W =
          (wittToOrthonormalMatᵀ * Xᵀ * orthonormalToWittMatᵀ) *
            (wittToOrthonormalMatᵀ * splitMetric * wittToOrthonormalMat) +
          (wittToOrthonormalMatᵀ * splitMetric * wittToOrthonormalMat) *
            (orthonormalToWittMat * X * wittToOrthonormalMat) := by
              rw [hW_trans, ← wittToOrthonormalMat_metric]
        _ = wittToOrthonormalMatᵀ * Xᵀ *
              ((wittToOrthonormalMat * orthonormalToWittMat)ᵀ * splitMetric) *
              wittToOrthonormalMat +
            wittToOrthonormalMatᵀ * splitMetric *
              (wittToOrthonormalMat * orthonormalToWittMat) * X *
              wittToOrthonormalMat := by
              rw [Matrix.transpose_mul]
              noncomm_ring
        _ = wittToOrthonormalMatᵀ * (Xᵀ * splitMetric + splitMetric * X) *
              wittToOrthonormalMat := by
              rw [wittToOrthonormalMat_mul_orthonormalToWittMat, Matrix.transpose_one]
              noncomm_ring
        _ = 0 := h1
    · intro hW
      have h1 : orthonormalToWittMatᵀ * (Wᵀ * wittMetric + wittMetric * W) *
          orthonormalToWittMat = 0 := by
        rw [hW]; simp
      have hX_trans : Xᵀ = orthonormalToWittMatᵀ * Wᵀ * wittToOrthonormalMatᵀ := by
        rw [hX_eq, Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc]
      have hWT : wittToOrthonormalMatᵀ * orthonormalToWittMatᵀ = 1 := by
        rw [← Matrix.transpose_mul, orthonormalToWittMat_mul_wittToOrthonormalMat,
          Matrix.transpose_one]
      have hOW : orthonormalToWittMat * wittToOrthonormalMat = 1 :=
        orthonormalToWittMat_mul_wittToOrthonormalMat
      have hA : Xᵀ * splitMetric =
          orthonormalToWittMatᵀ * (Wᵀ * wittMetric) * orthonormalToWittMat := by
        rw [hX_trans, ← orthonormalToWittMat_metric]
        calc
          orthonormalToWittMatᵀ * Wᵀ * wittToOrthonormalMatᵀ *
              (orthonormalToWittMatᵀ * wittMetric * orthonormalToWittMat) =
            orthonormalToWittMatᵀ * Wᵀ * (wittToOrthonormalMatᵀ * orthonormalToWittMatᵀ) *
              wittMetric * orthonormalToWittMat := by simp only [mul_assoc]
          _ = orthonormalToWittMatᵀ * (Wᵀ * wittMetric) * orthonormalToWittMat := by
            rw [hWT, mul_one]
            simp only [mul_assoc]
      have hB : splitMetric * X =
          orthonormalToWittMatᵀ * (wittMetric * W) * orthonormalToWittMat := by
        conv_lhs => rw [hX_eq, ← orthonormalToWittMat_metric]
        calc
          orthonormalToWittMatᵀ * wittMetric * orthonormalToWittMat *
              (wittToOrthonormalMat * W * orthonormalToWittMat) =
            orthonormalToWittMatᵀ * wittMetric * (orthonormalToWittMat * wittToOrthonormalMat) *
              W * orthonormalToWittMat := by simp only [mul_assoc]
          _ = orthonormalToWittMatᵀ * (wittMetric * W) * orthonormalToWittMat := by
            rw [hOW, mul_one]
            simp only [mul_assoc]
      calc
        Xᵀ * splitMetric + splitMetric * X =
          orthonormalToWittMatᵀ * (Wᵀ * wittMetric) * orthonormalToWittMat +
            orthonormalToWittMatᵀ * (wittMetric * W) * orthonormalToWittMat := by rw [hA, hB]
        _ = orthonormalToWittMatᵀ * (Wᵀ * wittMetric + wittMetric * W) *
              orthonormalToWittMat := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = 0 := h1
  rw [hW_iff]
  have hmul : Wᵀ * wittMetric + wittMetric * W = 0 ↔
      wittMetric * Wᵀ * wittMetric + W = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun M : Mat55 => wittMetric * M) h
      simp only [mul_add, mul_zero] at h1
      rw [← mul_assoc wittMetric wittMetric W, wittMetric_sq, one_mul, ← mul_assoc] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun M : Mat55 => wittMetric * M) h
      simp only [mul_add, mul_zero] at h1
      rw [← mul_assoc wittMetric (wittMetric * Wᵀ) wittMetric,
        ← mul_assoc wittMetric wittMetric Wᵀ, wittMetric_sq, one_mul] at h1
      exact h1
  rw [hmul]
  have hsum_entry : ∀ p q : InfoGeometry.Orthogonal.O55Witt.Index,
      Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
          (wittMetric * Wᵀ * wittMetric + W) p q =
        InfoGeometry.Orthogonal.O55Real.realWittAdjoint (mat55ToRealWittMat X) p q +
          mat55ToRealWittMat X p q := by
    intro p q
    have hadd : Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
        (wittMetric * Wᵀ * wittMetric + W) p q =
      Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
        (wittMetric * Wᵀ * wittMetric) p q +
      Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex W p q := rfl
    rw [hadd, reindex_wittMetric_mul_transpose_mul_wittMetric]
    rfl
  constructor
  · intro h
    ext p q
    have hpq := congrArg (fun M : Mat55 =>
      Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex M p q) h
    rw [hsum_entry] at hpq
    have hzero : Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex (0 : Mat55) p q = 0 :=
      rfl
    rw [hzero] at hpq
    exact eq_neg_of_add_eq_zero_left hpq
  · intro h
    have hre : Matrix.reindex splitIndexEquivWittIndex splitIndexEquivWittIndex
        (wittMetric * Wᵀ * wittMetric + W) = 0 := by
      ext p q
      rw [hsum_entry]
      change InfoGeometry.Orthogonal.O55Real.realWittAdjoint (mat55ToRealWittMat X) p q +
          mat55ToRealWittMat X p q = 0
      rw [show InfoGeometry.Orthogonal.O55Real.realWittAdjoint (mat55ToRealWittMat X) =
          -(mat55ToRealWittMat X) from h]
      simp
    have hback := congrArg
      (Matrix.reindex splitIndexEquivWittIndex.symm splitIndexEquivWittIndex.symm) hre
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using hback

/-! ## 3. Group Equivalence `Clifford55.orthogonalGroup55 ≃* OrthogonalGroup55` -/

/-- Convert `g : GL10` into `Mat55` via `mat55EquivO55Matrix.symm`. -/
def gl10ToSplitMat (g : GL10) : Mat55 :=
  mat55EquivO55Matrix.symm (g : O55Matrix)

theorem gl10ToSplitMat_one : gl10ToSplitMat 1 = (1 : Mat55) := by
  simp [gl10ToSplitMat]

theorem gl10ToSplitMat_mul (g h : GL10) :
    gl10ToSplitMat (g * h) = gl10ToSplitMat g * gl10ToSplitMat h := by
  simp [gl10ToSplitMat, Units.val_mul]

theorem gl10ToSplitMat_mul_inv (g : GL10) :
    gl10ToSplitMat g * gl10ToSplitMat g⁻¹ = (1 : Mat55) := by
  rw [← gl10ToSplitMat_mul, mul_inv_cancel, gl10ToSplitMat_one]

theorem gl10ToSplitMat_inv_mul (g : GL10) :
    gl10ToSplitMat g⁻¹ * gl10ToSplitMat g = (1 : Mat55) := by
  rw [← gl10ToSplitMat_mul, inv_mul_cancel, gl10ToSplitMat_one]

theorem mem_OrthogonalGroup55_iff_splitMetric (g : GL10) :
    g ∈ OrthogonalGroup55 ↔
      (gl10ToSplitMat g)ᵀ * splitMetric * gl10ToSplitMat g = splitMetric := by
  change orthogonalGroupPredicate g ↔ _
  unfold orthogonalGroupPredicate
  constructor
  · intro hg
    have h := congrArg mat55EquivO55Matrix.symm hg
    rw [map_mul, map_mul, mat55EquivO55Matrix_symm_transpose,
      mat55EquivO55Matrix_symm_O55Form] at h
    exact h
  · intro hg
    have h := congrArg mat55EquivO55Matrix hg
    rw [map_mul, map_mul, mat55EquivO55Matrix_transpose,
      mat55EquivO55Matrix_splitMetric] at h
    simpa [gl10ToSplitMat] using h

/-- Convert `f : V55 ≃ₗ[ℝ] V55` into `GL10` by conjugating with `v55EquivFin10`. -/
def linearEquiv55ToGL10 (f : V55 ≃ₗ[ℝ] V55) : GL10 :=
  Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ)).symm
      (v55EquivFin10.symm.trans (f.trans v55EquivFin10)))

/-- Convert `g : GL10` into `V55 ≃ₗ[ℝ] V55` by conjugating with `v55EquivFin10`. -/
def gl10ToLinearEquiv55 (g : GL10) : V55 ≃ₗ[ℝ] V55 :=
  v55EquivFin10.trans
    (((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ))
        (Matrix.GeneralLinearGroup.toLin g)).trans
      v55EquivFin10.symm)

theorem linearEquiv55ToGL10_mulVec (f : V55 ≃ₗ[ℝ] V55) (v : V55) :
    ((linearEquiv55ToGL10 f : GL10) : O55Matrix) *ᵥ v55EquivFin10 v =
      v55EquivFin10 (f v) := by
  let f10 : (Fin 10 → ℝ) ≃ₗ[ℝ] (Fin 10 → ℝ) :=
    v55EquivFin10.symm.trans (f.trans v55EquivFin10)
  let φ : LinearMap.GeneralLinearGroup ℝ (Fin 10 → ℝ) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ)).symm f10
  have h1 : Matrix.GeneralLinearGroup.toLin (linearEquiv55ToGL10 f) = φ :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply φ
  have h2 : (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ)) φ = f10 :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ)).apply_symm_apply f10
  have h3 := congrArg (fun ψ : LinearMap.GeneralLinearGroup ℝ (Fin 10 → ℝ) =>
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin 10 → ℝ)) ψ) (v55EquivFin10 v)) h1
  rw [h2] at h3
  simpa [f10, Matrix.GeneralLinearGroup.toLin_apply,
    LinearMap.GeneralLinearGroup.generalLinearEquiv] using h3

theorem gl10ToLinearEquiv55_apply (g : GL10) (v : V55) :
    v55EquivFin10 (gl10ToLinearEquiv55 g v) = ((g : GL10) : O55Matrix) *ᵥ v55EquivFin10 v := by
  simp [gl10ToLinearEquiv55, LinearMap.GeneralLinearGroup.generalLinearEquiv]

theorem linearEquiv55ToGL10_mem_OrthogonalGroup55 {f : V55 ≃ₗ[ℝ] V55}
    (hf : ∀ v : V55, Q55 (f v) = Q55 v) :
    linearEquiv55ToGL10 f ∈ OrthogonalGroup55 := by
  change orthogonalGroupPredicate (linearEquiv55ToGL10 f)
  unfold orthogonalGroupPredicate
  let M : O55Matrix := (linearEquiv55ToGL10 f : GL10)
  have hO : (O55Form (𝕜 := ℝ))ᵀ = O55Form := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [O55Form, hij, Ne.symm hij]
  have hQ : ∀ x : Fin 10 → ℝ, (M *ᵥ x) ⬝ᵥ (O55Form *ᵥ (M *ᵥ x)) = x ⬝ᵥ (O55Form *ᵥ x) := by
    intro x
    let v := v55EquivFin10.symm x
    have hx : x = v55EquivFin10 v := (v55EquivFin10.apply_symm_apply x).symm
    rw [hx, linearEquiv55ToGL10_mulVec, fin10_quadratic_eq_Q55, fin10_quadratic_eq_Q55, hf v]
  have hB : ∀ x y : Fin 10 → ℝ,
      x ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ y) = x ⬝ᵥ (O55Form *ᵥ y) := by
    intro x y
    have hsym : (Mᵀ * O55Form * M)ᵀ = Mᵀ * O55Form * M := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hO, mul_assoc]
    have hpol := hQ (x + y)
    have hx := hQ x
    have hy := hQ y
    have hxy : ∀ a b : Fin 10 → ℝ,
        (M *ᵥ a) ⬝ᵥ (O55Form *ᵥ (M *ᵥ b)) = a ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ b) := by
      intro a b
      calc
        (M *ᵥ a) ⬝ᵥ (O55Form *ᵥ (M *ᵥ b)) =
            (a ᵥ* Mᵀ) ⬝ᵥ (O55Form *ᵥ (M *ᵥ b)) := by rw [Matrix.vecMul_transpose]
        _ = a ⬝ᵥ (Mᵀ *ᵥ (O55Form *ᵥ (M *ᵥ b))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = a ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ b) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    have hleft : ((M *ᵥ (x + y)) ⬝ᵥ (O55Form *ᵥ (M *ᵥ (x + y)))) -
        ((M *ᵥ x) ⬝ᵥ (O55Form *ᵥ (M *ᵥ x))) -
        ((M *ᵥ y) ⬝ᵥ (O55Form *ᵥ (M *ᵥ y))) =
        2 * (x ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ y)) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      rw [hxy x y, hxy y x]
      have hcomm : y ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ x) = x ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ y) := by
        calc
          y ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ x) =
              ((Mᵀ * O55Form * M) *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
          _ = (x ᵥ* (Mᵀ * O55Form * M)ᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
          _ = (x ᵥ* (Mᵀ * O55Form * M)) ⬝ᵥ y := by rw [hsym]
          _ = x ⬝ᵥ ((Mᵀ * O55Form * M) *ᵥ y) := (Matrix.dotProduct_mulVec _ _ _).symm
      rw [hcomm]
      ring
    have hright : ((x + y) ⬝ᵥ (O55Form *ᵥ (x + y))) - (x ⬝ᵥ (O55Form *ᵥ x)) -
        (y ⬝ᵥ (O55Form *ᵥ y)) = 2 * (x ⬝ᵥ (O55Form *ᵥ y)) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      have hcomm : y ⬝ᵥ (O55Form *ᵥ x) = x ⬝ᵥ (O55Form *ᵥ y) := by
        calc
          y ⬝ᵥ (O55Form *ᵥ x) = (O55Form *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
          _ = (x ᵥ* (O55Form (𝕜 := ℝ))ᵀ) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
          _ = (x ᵥ* O55Form) ⬝ᵥ y := by rw [hO]
          _ = x ⬝ᵥ (O55Form *ᵥ y) := (Matrix.dotProduct_mulVec _ _ _).symm
      rw [hcomm]
      ring
    linarith
  ext i j
  let ei : Fin 10 → ℝ := fun k => if k = i then 1 else 0
  let ej : Fin 10 → ℝ := fun k => if k = j then 1 else 0
  have hij := hB ei ej
  simpa [ei, ej, Matrix.mulVec, dotProduct] using hij

theorem gl10ToLinearEquiv55_preserves_Q55 {g : GL10} (hg : g ∈ OrthogonalGroup55) (v : V55) :
    Q55 (gl10ToLinearEquiv55 g v) = Q55 v := by
  rw [← fin10_quadratic_eq_Q55, gl10ToLinearEquiv55_apply]
  have hpred : ((g : GL10) : O55Matrix)ᵀ * O55Form * (g : O55Matrix) = O55Form := hg
  calc
    (((g : GL10) : O55Matrix) *ᵥ v55EquivFin10 v) ⬝ᵥ
        (O55Form *ᵥ (((g : GL10) : O55Matrix) *ᵥ v55EquivFin10 v)) =
      (v55EquivFin10 v ᵥ* ((g : GL10) : O55Matrix)ᵀ) ⬝ᵥ
        (O55Form *ᵥ (((g : GL10) : O55Matrix) *ᵥ v55EquivFin10 v)) := by
      rw [Matrix.vecMul_transpose]
    _ = (v55EquivFin10 v) ⬝ᵥ
        ((((g : GL10) : O55Matrix)ᵀ * O55Form * (g : O55Matrix)) *ᵥ v55EquivFin10 v) := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    _ = (v55EquivFin10 v) ⬝ᵥ (O55Form *ᵥ v55EquivFin10 v) := by rw [hpred]
    _ = Q55 v := fin10_quadratic_eq_Q55 v

/-- Group equivalence `Clifford55.orthogonalGroup55 ≃* O55Representation.OrthogonalGroup55`. -/
def cliffordOrthogonal55EquivMatrix : orthogonalGroup55 ≃* OrthogonalGroup55 where
  toFun g := ⟨linearEquiv55ToGL10 g.1, linearEquiv55ToGL10_mem_OrthogonalGroup55 g.2⟩
  invFun g := ⟨gl10ToLinearEquiv55 g.1, gl10ToLinearEquiv55_preserves_Q55 g.2⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply v55EquivFin10.injective
    rw [gl10ToLinearEquiv55_apply]
    exact linearEquiv55ToGL10_mulVec g.1 v
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    let ej : Fin 10 → ℝ := fun k => if k = j then 1 else 0
    have hmul : (((linearEquiv55ToGL10 (gl10ToLinearEquiv55 g.1) : GL10) : O55Matrix) *ᵥ ej) i =
        (((g.1 : GL10) : O55Matrix) *ᵥ ej) i := by
      let v := v55EquivFin10.symm ej
      have hej : ej = v55EquivFin10 v := (v55EquivFin10.apply_symm_apply ej).symm
      rw [hej, linearEquiv55ToGL10_mulVec, gl10ToLinearEquiv55_apply]
    simpa [ej, Matrix.mulVec, dotProduct] using hmul
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    let ej : Fin 10 → ℝ := fun k => if k = j then 1 else 0
    let v := v55EquivFin10.symm ej
    have hej : ej = v55EquivFin10 v := (v55EquivFin10.apply_symm_apply ej).symm
    have hmul :
        (((linearEquiv55ToGL10 (g.1 * h.1) : GL10) : O55Matrix) *ᵥ ej) i =
          (((linearEquiv55ToGL10 g.1 * linearEquiv55ToGL10 h.1 : GL10) : O55Matrix) *ᵥ ej) i := by
      rw [hej, Units.val_mul, ← Matrix.mulVec_mulVec, linearEquiv55ToGL10_mulVec,
        linearEquiv55ToGL10_mulVec, linearEquiv55ToGL10_mulVec]
      rfl
    simpa [ej, Matrix.mulVec, dotProduct] using hmul

/-! ## 4. Four-Component Decomposition `(detPlus55, detMinus55)` and `SO_0(5, 5)` -/

/-- Canonical homomorphism from `ℤˣ = {±1}` into `ℝˣ`. -/
def unitsIntToUnitsReal : ℤˣ →* ℝˣ :=
  Units.map (Int.castRingHom ℝ).toMonoidHom

theorem unitsIntToUnitsReal_injective : Function.Injective unitsIntToUnitsReal := by
  intro x y hxy
  apply Units.ext
  have h := congrArg (fun u : ℝˣ => (u : ℝ)) hxy
  change ((x : ℤ) : ℝ) = ((y : ℤ) : ℝ) at h
  exact Int.cast_injective h

/-- Canonical group isomorphism `ℤˣ ≃* Multiplicative (ZMod 2)` (`1 ↦ 1`, `-1 ↦ ofAdd 1`). -/
def unitsIntEquivZMod2 : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  invFun z := if z = 1 then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv z := by
    rcases h : Multiplicative.toAdd z with ⟨v, hv⟩
    have hz : z = Multiplicative.ofAdd ⟨v, hv⟩ := by rw [← h]; rfl
    rw [hz]
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      decide

def signUnit (r : ℝ) : ℤˣ :=
  if 0 < r then 1 else -1

@[simp] theorem signUnit_pos {r : ℝ} (hr : 0 < r) : signUnit r = 1 := by
  simp [signUnit, hr]

@[simp] theorem signUnit_neg {r : ℝ} (hr : r < 0) : signUnit r = -1 := by
  simp [signUnit, not_lt_of_gt hr]

theorem signUnit_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signUnit (a * b) = signUnit a * signUnit b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    simp [signUnit_pos hab, signUnit_neg ha, signUnit_neg hb]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
    simp [signUnit_neg hab, signUnit_neg ha, signUnit_pos hb]
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    simp [signUnit_neg hab, signUnit_pos ha, signUnit_neg hb]
  · have hab : 0 < a * b := mul_pos ha hb
    simp [signUnit_pos hab, signUnit_pos ha, signUnit_pos hb]

/-- Top-left `5 × 5` block of `g ∈ O(5, 5)` in the orthonormal `(5, 5)` split basis. -/
def block11 (g : OrthogonalGroup55) : Matrix (Fin 5) (Fin 5) ℝ :=
  (gl10ToSplitMat g.1).toBlocks₁₁

/-- Top-right `5 × 5` block of `g ∈ O(5, 5)`. -/
def block12 (g : OrthogonalGroup55) : Matrix (Fin 5) (Fin 5) ℝ :=
  (gl10ToSplitMat g.1).toBlocks₁₂

/-- Bottom-left `5 × 5` block of `g ∈ O(5, 5)`. -/
def block21 (g : OrthogonalGroup55) : Matrix (Fin 5) (Fin 5) ℝ :=
  (gl10ToSplitMat g.1).toBlocks₂₁

/-- Bottom-right `5 × 5` block of `g ∈ O(5, 5)`. -/
def block22 (g : OrthogonalGroup55) : Matrix (Fin 5) (Fin 5) ℝ :=
  (gl10ToSplitMat g.1).toBlocks₂₂

theorem gl10ToSplitMat_eq_fromBlocks (g : OrthogonalGroup55) :
    gl10ToSplitMat g.1 = Matrix.fromBlocks (block11 g) (block12 g) (block21 g) (block22 g) :=
  (Matrix.fromBlocks_toBlocks (gl10ToSplitMat g.1)).symm

theorem block11_mul (g₁ g₂ : OrthogonalGroup55) :
    block11 (g₁ * g₂) = block11 g₁ * block11 g₂ + block12 g₁ * block21 g₂ := by
  have hmul : gl10ToSplitMat (g₁ * g₂).1 = gl10ToSplitMat g₁.1 * gl10ToSplitMat g₂.1 :=
    gl10ToSplitMat_mul g₁.1 g₂.1
  rw [gl10ToSplitMat_eq_fromBlocks g₁, gl10ToSplitMat_eq_fromBlocks g₂,
    Matrix.fromBlocks_multiply] at hmul
  have hb := congrArg Matrix.toBlocks₁₁ hmul
  simpa [block11] using hb

theorem block22_mul (g₁ g₂ : OrthogonalGroup55) :
    block22 (g₁ * g₂) = block22 g₁ * block22 g₂ + block21 g₁ * block12 g₂ := by
  have hmul : gl10ToSplitMat (g₁ * g₂).1 = gl10ToSplitMat g₁.1 * gl10ToSplitMat g₂.1 :=
    gl10ToSplitMat_mul g₁.1 g₂.1
  rw [gl10ToSplitMat_eq_fromBlocks g₁, gl10ToSplitMat_eq_fromBlocks g₂,
    Matrix.fromBlocks_multiply] at hmul
  have hb := congrArg Matrix.toBlocks₂₂ hmul
  simpa [block22, add_comm] using hb

theorem splitMat_transpose_metric_self (g : OrthogonalGroup55) :
    (gl10ToSplitMat g.1)ᵀ * splitMetric * gl10ToSplitMat g.1 = splitMetric :=
  (mem_OrthogonalGroup55_iff_splitMetric g.1).mp g.2

theorem splitMat_self_metric_transpose (g : OrthogonalGroup55) :
    gl10ToSplitMat g.1 * splitMetric * (gl10ToSplitMat g.1)ᵀ = splitMetric := by
  let G := gl10ToSplitMat g.1
  let Ginv := gl10ToSplitMat (g.1)⁻¹
  have hG : Gᵀ * splitMetric * G = splitMetric := splitMat_transpose_metric_self g
  have hleft : (splitMetric * Gᵀ * splitMetric) * G = 1 := by
    calc
      (splitMetric * Gᵀ * splitMetric) * G = splitMetric * (Gᵀ * splitMetric * G) := by
        noncomm_ring
      _ = splitMetric * splitMetric := by rw [hG]
      _ = 1 := splitMetric_sq
  have hinv : splitMetric * Gᵀ * splitMetric = Ginv := by
    calc
      splitMetric * Gᵀ * splitMetric = (splitMetric * Gᵀ * splitMetric) * (G * Ginv) := by
        rw [gl10ToSplitMat_mul_inv, mul_one]
      _ = ((splitMetric * Gᵀ * splitMetric) * G) * Ginv := by noncomm_ring
      _ = Ginv := by rw [hleft, one_mul]
  calc
    G * splitMetric * Gᵀ = G * (Ginv * splitMetric) := by
      have h1 : Ginv * splitMetric = splitMetric * Gᵀ := by
        rw [← hinv, mul_assoc, splitMetric_sq, mul_one]
      rw [h1, mul_assoc]
    _ = (G * Ginv) * splitMetric := by noncomm_ring
    _ = splitMetric := by rw [gl10ToSplitMat_mul_inv, one_mul]

theorem block11_transpose_mul_self_sub (g : OrthogonalGroup55) :
    (block11 g)ᵀ * block11 g - (block21 g)ᵀ * block21 g = 1 := by
  have h := splitMat_transpose_metric_self g
  rw [gl10ToSplitMat_eq_fromBlocks g, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h11 := congrArg Matrix.toBlocks₁₁ h
  simpa [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul] using h11

theorem block11_transpose_mul_block12 (g : OrthogonalGroup55) :
    (block11 g)ᵀ * block12 g - (block21 g)ᵀ * block22 g = 0 := by
  have h := splitMat_transpose_metric_self g
  rw [gl10ToSplitMat_eq_fromBlocks g, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h12 := congrArg Matrix.toBlocks₁₂ h
  simpa [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul] using h12

theorem block22_transpose_mul_self_sub (g : OrthogonalGroup55) :
    (block22 g)ᵀ * block22 g - (block12 g)ᵀ * block12 g = 1 := by
  have h := splitMat_transpose_metric_self g
  rw [gl10ToSplitMat_eq_fromBlocks g, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h22 := congrArg Matrix.toBlocks₂₂ h
  have h22' := congrArg Neg.neg h22
  simpa [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul, neg_add, add_comm] using h22'

theorem block11_mul_transpose_sub (g : OrthogonalGroup55) :
    block11 g * (block11 g)ᵀ - block12 g * (block12 g)ᵀ = 1 := by
  have h := splitMat_self_metric_transpose g
  rw [gl10ToSplitMat_eq_fromBlocks g, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h11 := congrArg Matrix.toBlocks₁₁ h
  simpa [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul] using h11

theorem block22_mul_transpose_sub (g : OrthogonalGroup55) :
    block22 g * (block22 g)ᵀ - block21 g * (block21 g)ᵀ = 1 := by
  have h := splitMat_self_metric_transpose g
  rw [gl10ToSplitMat_eq_fromBlocks g, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  have h22 := congrArg Matrix.toBlocks₂₂ h
  have h22' := congrArg Neg.neg h22
  simpa [sub_eq_add_neg, Matrix.mul_neg, Matrix.neg_mul, neg_add, add_comm] using h22'

theorem block11_det_ne_zero (g : OrthogonalGroup55) : (block11 g).det ≠ 0 := by
  have hEq : (block11 g)ᵀ * block11 g = 1 + (block21 g)ᵀ * block21 g :=
    eq_add_of_sub_eq (block11_transpose_mul_self_sub g)
  have hPos : ((block11 g)ᵀ * block11 g).PosDef := by
    rw [hEq]
    refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (block21 g)
  have hdetPos : 0 < ((block11 g)ᵀ * block11 g).det := hPos.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdetPos
  intro hzero
  rw [hzero] at hdetPos
  norm_num at hdetPos

theorem block22_det_ne_zero (g : OrthogonalGroup55) : (block22 g).det ≠ 0 := by
  have hEq : (block22 g)ᵀ * block22 g = 1 + (block12 g)ᵀ * block12 g :=
    eq_add_of_sub_eq (block22_transpose_mul_self_sub g)
  have hPos : ((block22 g)ᵀ * block22 g).PosDef := by
    rw [hEq]
    refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (block12 g)
  have hdetPos : 0 < ((block22 g)ᵀ * block22 g).det := hPos.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdetPos
  intro hzero
  rw [hzero] at hdetPos
  norm_num at hdetPos

lemma dotProduct_self_pos_of_ne_zero {w : Fin 5 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    apply hw
    ext i
    have hle : w i * w i ≤ ∑ j : Fin 5, w j * w j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    have hsum_eq : (∑ j : Fin 5, w j * w j) = w ⬝ᵥ w := rfl
    rw [hsum_eq, ← h0] at hle
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (w i)))
  · exact hpos

lemma det_one_add_mul_pos {X Y : Matrix (Fin 5) (Fin 5) ℝ}
    (hX : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) < z ⬝ᵥ z)
    (hY : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) < z ⬝ᵥ z) :
    0 < (1 + X * Y).det := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • (X * Y)).det ≠ 0 := by
    intro t ht hdet
    obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : z ⬝ᵥ ((1 + t • (X * Y)) *ᵥ z) = 0 := by
      rw [hMz, dotProduct_zero]
    have hexpand : z ⬝ᵥ ((1 + t • (X * Y)) *ᵥ z) =
        z ⬝ᵥ z + t * ((Xᵀ *ᵥ z) ⬝ᵥ (Y *ᵥ z)) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 1
      congr 1
      calc
        z ⬝ᵥ ((X * Y) *ᵥ z) = z ⬝ᵥ (X *ᵥ (Y *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
        _ = (z ᵥ* X) ⬝ᵥ (Y *ᵥ z) := Matrix.dotProduct_mulVec z X (Y *ᵥ z)
        _ = (Xᵀ *ᵥ z) ⬝ᵥ (Y *ᵥ z) := by
          rw [← Matrix.vecMul_transpose Xᵀ z, Matrix.transpose_transpose]
    let u := Xᵀ *ᵥ z
    let v := Y *ᵥ z
    have hsq : 0 ≤ ∑ i : Fin 5, (u i + v i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hcs : -(u ⬝ᵥ u + v ⬝ᵥ v) ≤ 2 * (u ⬝ᵥ v) := by
      have hsum : ∑ i : Fin 5, (u i + v i) ^ 2 = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
        simp only [dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        ring
      linarith
    have hu : u ⬝ᵥ u < z ⬝ᵥ z := hX z hz
    have hv : v ⬝ᵥ v < z ⬝ᵥ z := hY z hz
    have hneg : -(z ⬝ᵥ z) < u ⬝ᵥ v := by linarith
    have hzpos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz
    have ht_nonneg : 0 ≤ t := ht.1
    have ht_le : t ≤ 1 := ht.2
    have hpos : 0 < z ⬝ᵥ z + t * (u ⬝ᵥ v) := by
      rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
      · simpa using hzpos
      · have hstrict : t * (-(z ⬝ᵥ z)) < t * (u ⬝ᵥ v) :=
          mul_lt_mul_of_pos_left hneg ht_pos
        have hzz : 0 ≤ (1 - t) * (z ⬝ᵥ z) := mul_nonneg (sub_nonneg.mpr ht_le) hzpos.le
        linarith
    rw [hexpand] at hdot
    exact hpos.ne' hdot
  let f : ℝ → ℝ := fun t => (1 + t • (X * Y)).det
  have hf_cont : Continuous f := by
    refine Continuous.matrix_det ?_
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : f 0 = 1 := by simp [f]
  by_contra hle
  push Not at hle
  have hle' : f 1 ≤ 0 := by simpa [f] using hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hle', by linarith [hf0]⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0_mem
  exact hne t ht hft

lemma inv_mulVec_ne_zero {A : Matrix (Fin 5) (Fin 5) ℝ} [Invertible A]
    {z : Fin 5 → ℝ} (hz : z ≠ 0) : ⅟A *ᵥ z ≠ 0 := by
  intro h
  apply hz
  calc
    z = (A * ⅟A) *ᵥ z := by rw [mul_invOf_self, Matrix.one_mulVec]
    _ = A *ᵥ (⅟A *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

lemma inv_transpose_mulVec_ne_zero {A : Matrix (Fin 5) (Fin 5) ℝ} [Invertible A]
    {z : Fin 5 → ℝ} (hz : z ≠ 0) : (⅟A)ᵀ *ᵥ z ≠ 0 := by
  intro h
  apply hz
  calc
    z = (Aᵀ * (⅟A)ᵀ) *ᵥ z := by
      rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one, Matrix.one_mulVec]
    _ = Aᵀ *ᵥ ((⅟A)ᵀ *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

lemma block11_mul_det_sign (g₁ g₂ : OrthogonalGroup55) :
    0 < (block11 (g₁ * g₂)).det * ((block11 g₁).det * (block11 g₂).det) := by
  let A₁ := block11 g₁
  let B₁ := block12 g₁
  let C₂ := block21 g₂
  let A₂ := block11 g₂
  let : Invertible A₁ := Matrix.invertibleOfIsUnitDet A₁ (IsUnit.mk0 _ (block11_det_ne_zero g₁))
  let : Invertible A₂ := Matrix.invertibleOfIsUnitDet A₂ (IsUnit.mk0 _ (block11_det_ne_zero g₂))
  let X := ⅟A₁ * B₁
  let Y := C₂ * ⅟A₂
  have hX : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) < z ⬝ᵥ z := by
    intro z hz
    have hrel : X * Xᵀ = 1 - ⅟A₁ * (⅟A₁)ᵀ := by
      have h1 : A₁ * A₁ᵀ - B₁ * B₁ᵀ = 1 := block11_mul_transpose_sub g₁
      have h2 : B₁ * B₁ᵀ = A₁ * A₁ᵀ - 1 := eq_sub_iff_add_eq.mpr (by rw [← h1]; abel)
      dsimp [X]
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc B₁, h2]
      calc
        ⅟A₁ * ((A₁ * A₁ᵀ - 1) * (⅟A₁)ᵀ) =
          (⅟A₁ * A₁) * (A₁ᵀ * (⅟A₁)ᵀ) - ⅟A₁ * (⅟A₁)ᵀ := by noncomm_ring
        _ = 1 - ⅟A₁ * (⅟A₁)ᵀ := by
          rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one, one_mul]
    have hdot : (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) =
        z ⬝ᵥ z - ((⅟A₁)ᵀ *ᵥ z) ⬝ᵥ ((⅟A₁)ᵀ *ᵥ z) := by
      calc
        (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) = (z ᵥ* X) ⬝ᵥ (Xᵀ *ᵥ z) := by
          rw [← Matrix.vecMul_transpose Xᵀ z, Matrix.transpose_transpose]
        _ = z ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ z)) := (Matrix.dotProduct_mulVec z X (Xᵀ *ᵥ z)).symm
        _ = z ⬝ᵥ ((X * Xᵀ) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((1 - ⅟A₁ * (⅟A₁)ᵀ) *ᵥ z) := by rw [hrel]
        _ = z ⬝ᵥ z - z ⬝ᵥ ((⅟A₁ * (⅟A₁)ᵀ) *ᵥ z) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ = z ⬝ᵥ z - ((⅟A₁)ᵀ *ᵥ z) ⬝ᵥ ((⅟A₁)ᵀ *ᵥ z) := by
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          conv_lhs =>
            lhs
            rw [← Matrix.transpose_transpose (⅟A₁), Matrix.vecMul_transpose]
    rw [hdot]
    linarith [dotProduct_self_pos_of_ne_zero (inv_transpose_mulVec_ne_zero (A := A₁) hz)]
  have hY : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) < z ⬝ᵥ z := by
    intro z hz
    have hrel : Yᵀ * Y = 1 - (⅟A₂)ᵀ * ⅟A₂ := by
      have h1 : A₂ᵀ * A₂ - C₂ᵀ * C₂ = 1 := block11_transpose_mul_self_sub g₂
      have h2 : C₂ᵀ * C₂ = A₂ᵀ * A₂ - 1 := eq_sub_iff_add_eq.mpr (by rw [← h1]; abel)
      dsimp [Y]
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc C₂ᵀ, h2]
      calc
        (⅟A₂)ᵀ * ((A₂ᵀ * A₂ - 1) * ⅟A₂) =
          ((⅟A₂)ᵀ * A₂ᵀ) * (A₂ * ⅟A₂) - (⅟A₂)ᵀ * ⅟A₂ := by noncomm_ring
        _ = 1 - (⅟A₂)ᵀ * ⅟A₂ := by
          rw [← Matrix.transpose_mul, mul_invOf_self, Matrix.transpose_one, one_mul]
    have hdot : (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = z ⬝ᵥ z - (⅟A₂ *ᵥ z) ⬝ᵥ (⅟A₂ *ᵥ z) := by
      calc
        (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = (z ᵥ* Yᵀ) ⬝ᵥ (Y *ᵥ z) := by rw [Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Yᵀ *ᵥ (Y *ᵥ z)) := (Matrix.dotProduct_mulVec z Yᵀ (Y *ᵥ z)).symm
        _ = z ⬝ᵥ ((Yᵀ * Y) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((1 - (⅟A₂)ᵀ * ⅟A₂) *ᵥ z) := by rw [hrel]
        _ = z ⬝ᵥ z - z ⬝ᵥ (((⅟A₂)ᵀ * ⅟A₂) *ᵥ z) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ = z ⬝ᵥ z - (⅟A₂ *ᵥ z) ⬝ᵥ (⅟A₂ *ᵥ z) := by
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hdot]
    linarith [dotProduct_self_pos_of_ne_zero (inv_mulVec_ne_zero (A := A₂) hz)]
  have hpos : 0 < (1 + X * Y).det := det_one_add_mul_pos hX hY
  have hblock : block11 (g₁ * g₂) = A₁ * (1 + X * Y) * A₂ := by
    rw [block11_mul]
    dsimp [X, Y, A₁, A₂, B₁, C₂]
    calc
      block11 g₁ * block11 g₂ + block12 g₁ * block21 g₂ =
        block11 g₁ * block11 g₂ +
          (block11 g₁ * ⅟(block11 g₁)) * block12 g₁ * block21 g₂ *
            (⅟(block11 g₂) * block11 g₂) := by
          rw [mul_invOf_self, invOf_mul_self, one_mul, mul_one]
      _ = block11 g₁ * (1 + (⅟(block11 g₁) * block12 g₁) * (block21 g₂ * ⅟(block11 g₂))) *
            block11 g₂ := by noncomm_ring
  rw [hblock, Matrix.det_mul, Matrix.det_mul]
  have hsq : 0 < (A₁.det * A₂.det) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (block11_det_ne_zero g₁) (block11_det_ne_zero g₂))
  nlinarith

lemma block22_mul_det_sign (g₁ g₂ : OrthogonalGroup55) :
    0 < (block22 (g₁ * g₂)).det * ((block22 g₁).det * (block22 g₂).det) := by
  let D₁ := block22 g₁
  let C₁ := block21 g₁
  let B₂ := block12 g₂
  let D₂ := block22 g₂
  let : Invertible D₁ := Matrix.invertibleOfIsUnitDet D₁ (IsUnit.mk0 _ (block22_det_ne_zero g₁))
  let : Invertible D₂ := Matrix.invertibleOfIsUnitDet D₂ (IsUnit.mk0 _ (block22_det_ne_zero g₂))
  let X := ⅟D₁ * C₁
  let Y := B₂ * ⅟D₂
  have hX : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) < z ⬝ᵥ z := by
    intro z hz
    have hrel : X * Xᵀ = 1 - ⅟D₁ * (⅟D₁)ᵀ := by
      have h1 : D₁ * D₁ᵀ - C₁ * C₁ᵀ = 1 := block22_mul_transpose_sub g₁
      have h2 : C₁ * C₁ᵀ = D₁ * D₁ᵀ - 1 := eq_sub_iff_add_eq.mpr (by rw [← h1]; abel)
      dsimp [X]
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc C₁, h2]
      calc
        ⅟D₁ * ((D₁ * D₁ᵀ - 1) * (⅟D₁)ᵀ) =
          (⅟D₁ * D₁) * (D₁ᵀ * (⅟D₁)ᵀ) - ⅟D₁ * (⅟D₁)ᵀ := by noncomm_ring
        _ = 1 - ⅟D₁ * (⅟D₁)ᵀ := by
          rw [← Matrix.transpose_mul, invOf_mul_self, Matrix.transpose_one, one_mul]
    have hdot : (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) =
        z ⬝ᵥ z - ((⅟D₁)ᵀ *ᵥ z) ⬝ᵥ ((⅟D₁)ᵀ *ᵥ z) := by
      calc
        (Xᵀ *ᵥ z) ⬝ᵥ (Xᵀ *ᵥ z) = (z ᵥ* X) ⬝ᵥ (Xᵀ *ᵥ z) := by
          rw [← Matrix.vecMul_transpose Xᵀ z, Matrix.transpose_transpose]
        _ = z ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ z)) := (Matrix.dotProduct_mulVec z X (Xᵀ *ᵥ z)).symm
        _ = z ⬝ᵥ ((X * Xᵀ) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((1 - ⅟D₁ * (⅟D₁)ᵀ) *ᵥ z) := by rw [hrel]
        _ = z ⬝ᵥ z - z ⬝ᵥ ((⅟D₁ * (⅟D₁)ᵀ) *ᵥ z) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ = z ⬝ᵥ z - ((⅟D₁)ᵀ *ᵥ z) ⬝ᵥ ((⅟D₁)ᵀ *ᵥ z) := by
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          conv_lhs =>
            lhs
            rw [← Matrix.transpose_transpose (⅟D₁), Matrix.vecMul_transpose]
    rw [hdot]
    linarith [dotProduct_self_pos_of_ne_zero (inv_transpose_mulVec_ne_zero (A := D₁) hz)]
  have hY : ∀ z : Fin 5 → ℝ, z ≠ 0 → (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) < z ⬝ᵥ z := by
    intro z hz
    have hrel : Yᵀ * Y = 1 - (⅟D₂)ᵀ * ⅟D₂ := by
      have h1 : D₂ᵀ * D₂ - B₂ᵀ * B₂ = 1 := block22_transpose_mul_self_sub g₂
      have h2 : B₂ᵀ * B₂ = D₂ᵀ * D₂ - 1 := eq_sub_iff_add_eq.mpr (by rw [← h1]; abel)
      dsimp [Y]
      rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc B₂ᵀ, h2]
      calc
        (⅟D₂)ᵀ * ((D₂ᵀ * D₂ - 1) * ⅟D₂) =
          ((⅟D₂)ᵀ * D₂ᵀ) * (D₂ * ⅟D₂) - (⅟D₂)ᵀ * ⅟D₂ := by noncomm_ring
        _ = 1 - (⅟D₂)ᵀ * ⅟D₂ := by
          rw [← Matrix.transpose_mul, mul_invOf_self, Matrix.transpose_one, one_mul]
    have hdot : (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = z ⬝ᵥ z - (⅟D₂ *ᵥ z) ⬝ᵥ (⅟D₂ *ᵥ z) := by
      calc
        (Y *ᵥ z) ⬝ᵥ (Y *ᵥ z) = (z ᵥ* Yᵀ) ⬝ᵥ (Y *ᵥ z) := by rw [Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Yᵀ *ᵥ (Y *ᵥ z)) := (Matrix.dotProduct_mulVec z Yᵀ (Y *ᵥ z)).symm
        _ = z ⬝ᵥ ((Yᵀ * Y) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ ((1 - (⅟D₂)ᵀ * ⅟D₂) *ᵥ z) := by rw [hrel]
        _ = z ⬝ᵥ z - z ⬝ᵥ (((⅟D₂)ᵀ * ⅟D₂) *ᵥ z) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        _ = z ⬝ᵥ z - (⅟D₂ *ᵥ z) ⬝ᵥ (⅟D₂ *ᵥ z) := by
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hdot]
    linarith [dotProduct_self_pos_of_ne_zero (inv_mulVec_ne_zero (A := D₂) hz)]
  have hpos : 0 < (1 + X * Y).det := det_one_add_mul_pos hX hY
  have hblock : block22 (g₁ * g₂) = D₁ * (1 + X * Y) * D₂ := by
    rw [block22_mul]
    dsimp [X, Y, D₁, D₂, C₁, B₂]
    calc
      block22 g₁ * block22 g₂ + block21 g₁ * block12 g₂ =
        block22 g₁ * block22 g₂ +
          (block22 g₁ * ⅟(block22 g₁)) * block21 g₁ * block12 g₂ *
            (⅟(block22 g₂) * block22 g₂) := by
          rw [mul_invOf_self, invOf_mul_self, one_mul, mul_one]
      _ = block22 g₁ * (1 + (⅟(block22 g₁) * block21 g₁) * (block12 g₂ * ⅟(block22 g₂))) *
            block22 g₂ := by noncomm_ring
  rw [hblock, Matrix.det_mul, Matrix.det_mul]
  have hsq : 0 < (D₁.det * D₂.det) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (block22_det_ne_zero g₁) (block22_det_ne_zero g₂))
  nlinarith

/-- Sign of the determinant on the maximal positive 5-plane (`det_+ : O(5, 5) →* ℤˣ`). -/
def detPlus55 : OrthogonalGroup55 →* ℤˣ where
  toFun g := signUnit (block11 g).det
  map_one' := by
    have h : block11 1 = 1 := by
      change (gl10ToSplitMat 1).toBlocks₁₁ = 1
      rw [gl10ToSplitMat_one]
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    simp [h]
  map_mul' g₁ g₂ := by
    have hsign := block11_mul_det_sign g₁ g₂
    have h1 : (block11 g₁).det ≠ 0 := block11_det_ne_zero g₁
    have h2 : (block11 g₂).det ≠ 0 := block11_det_ne_zero g₂
    have h12 : (block11 (g₁ * g₂)).det ≠ 0 := block11_det_ne_zero (g₁ * g₂)
    rw [← signUnit_mul h1 h2]
    rcases lt_or_gt_of_ne h12 with ha | ha <;>
      rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with hb | hb
    · simp [signUnit_neg ha, signUnit_neg hb]
    · exfalso; nlinarith
    · exfalso; nlinarith
    · simp [signUnit_pos ha, signUnit_pos hb]

/-- Sign of the determinant on the maximal negative 5-plane (`det_- : O(5, 5) →* ℤˣ`). -/
def detMinus55 : OrthogonalGroup55 →* ℤˣ where
  toFun g := signUnit (block22 g).det
  map_one' := by
    have h : block22 1 = 1 := by
      change (gl10ToSplitMat 1).toBlocks₂₂ = 1
      rw [gl10ToSplitMat_one]
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    simp [h]
  map_mul' g₁ g₂ := by
    have hsign := block22_mul_det_sign g₁ g₂
    have h1 : (block22 g₁).det ≠ 0 := block22_det_ne_zero g₁
    have h2 : (block22 g₂).det ≠ 0 := block22_det_ne_zero g₂
    have h12 : (block22 (g₁ * g₂)).det ≠ 0 := block22_det_ne_zero (g₁ * g₂)
    rw [← signUnit_mul h1 h2]
    rcases lt_or_gt_of_ne h12 with ha | ha <;>
      rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with hb | hb
    · simp [signUnit_neg ha, signUnit_neg hb]
    · exfalso; nlinarith
    · exfalso; nlinarith
    · simp [signUnit_pos ha, signUnit_pos hb]

/-- Product component homomorphism `(detPlus55, detMinus55) : O(5, 5) →* ℤˣ × ℤˣ`. -/
def componentPair55 : OrthogonalGroup55 →* ℤˣ × ℤˣ :=
  MonoidHom.prod detPlus55 detMinus55

/-- Klein four-group `V_4 = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` homomorphism. -/
def componentPair55V4 :
    OrthogonalGroup55 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (MulEquiv.prodCongr unitsIntEquivZMod2 unitsIntEquivZMod2).toMonoidHom.comp componentPair55

theorem block22_det_mul_det_eq_block11_det (g : OrthogonalGroup55) :
    (block22 g).det * ((g : GL10) : O55Matrix).det = (block11 g).det := by
  let A := block11 g
  let B := block12 g
  let C := block21 g
  let D := block22 g
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (IsUnit.mk0 _ (block11_det_ne_zero g))
  have hdet_eq : ((g : GL10) : O55Matrix).det = (gl10ToSplitMat g.1).det := by
    change ((g : GL10) : O55Matrix).det =
      (Matrix.reindex (@finSumFinEquiv 5 5).symm (@finSumFinEquiv 5 5).symm
        (g.1 : O55Matrix)).det
    exact (Matrix.det_reindex_self (@finSumFinEquiv 5 5).symm (g.1 : O55Matrix)).symm
  rw [hdet_eq, gl10ToSplitMat_eq_fromBlocks g, Matrix.det_fromBlocks₁₁]
  have hschur : Dᵀ * (D - C * ⅟A * B) = 1 := by
    have h12 : Aᵀ * B = Cᵀ * D := sub_eq_zero.mp (block11_transpose_mul_block12 g)
    have h22 : Dᵀ * D - Bᵀ * B = 1 := block22_transpose_mul_self_sub g
    have hC : Dᵀ * C = Bᵀ * A := by
      have := congrArg Matrix.transpose h12
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using this.symm
    calc
      Dᵀ * (D - C * ⅟A * B) = Dᵀ * D - (Dᵀ * C) * ⅟A * B := by noncomm_ring
      _ = Dᵀ * D - (Bᵀ * A) * ⅟A * B := by rw [hC]
      _ = Dᵀ * D - Bᵀ * (A * ⅟A) * B := by noncomm_ring
      _ = Dᵀ * D - Bᵀ * B := by rw [mul_invOf_self, mul_one]
      _ = 1 := h22
  have hdet_prod : D.det * (D - C * ⅟A * B).det = 1 := by
    calc
      D.det * (D - C * ⅟A * B).det = Dᵀ.det * (D - C * ⅟A * B).det := by
        rw [Matrix.det_transpose]
      _ = (Dᵀ * (D - C * ⅟A * B)).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hschur, Matrix.det_one]
  calc
    D.det * (A.det * (D - C * ⅟A * B).det) = A.det * (D.det * (D - C * ⅟A * B).det) := by ring
    _ = A.det := by rw [hdet_prod, mul_one]

theorem det_eq_detPlus_mul_detMinus (g : OrthogonalGroup55) :
    orthogonal55Det g = unitsIntToUnitsReal (detPlus55 g * detMinus55 g) := by
  apply Units.ext
  have hLHS : ((orthogonal55Det g : ℝˣ) : ℝ) = ((g : GL10) : O55Matrix).det := by
    simp [orthogonal55Det, Matrix.GeneralLinearGroup.det]
  have hRHS : ((unitsIntToUnitsReal (detPlus55 g * detMinus55 g) : ℝˣ) : ℝ) =
      (((detPlus55 g * detMinus55 g : ℤˣ) : ℤ) : ℝ) := by
    simp [unitsIntToUnitsReal]
  rw [hLHS, hRHS]
  have hmul := block22_det_mul_det_eq_block11_det g
  have h1 : (block11 g).det ≠ 0 := block11_det_ne_zero g
  have h2 : (block22 g).det ≠ 0 := block22_det_ne_zero g
  rcases orthogonal55_det_sign g with hg | hg <;>
    rcases lt_or_gt_of_ne h1 with hA | hA <;>
    rcases lt_or_gt_of_ne h2 with hD | hD
  · have hdp : detPlus55 g = -1 := signUnit_neg hA
    have hdm : detMinus55 g = -1 := signUnit_neg hD
    rw [hdp, hdm, hg]; norm_num
  · exfalso; rw [hg, mul_one] at hmul; linarith
  · exfalso; rw [hg, mul_one] at hmul; linarith
  · have hdp : detPlus55 g = 1 := signUnit_pos hA
    have hdm : detMinus55 g = 1 := signUnit_pos hD
    rw [hdp, hdm, hg]; norm_num
  · exfalso; rw [hg, mul_neg_one] at hmul; linarith
  · have hdp : detPlus55 g = -1 := signUnit_neg hA
    have hdm : detMinus55 g = 1 := signUnit_pos hD
    rw [hdp, hdm, hg]; norm_num
  · have hdp : detPlus55 g = 1 := signUnit_pos hA
    have hdm : detMinus55 g = -1 := signUnit_neg hD
    rw [hdp, hdm, hg]; norm_num
  · exfalso; rw [hg, mul_neg_one] at hmul; linarith

theorem det_eq_detPlus_mul_detMinus_real (g : OrthogonalGroup55) :
    ((g : GL10) : O55Matrix).det = (((detPlus55 g * detMinus55 g : ℤˣ) : ℤ) : ℝ) := by
  have h := congrArg (fun u : ℝˣ => (u : ℝ)) (det_eq_detPlus_mul_detMinus g)
  simpa [orthogonal55Det, Matrix.GeneralLinearGroup.det, unitsIntToUnitsReal] using h

/-- Reflection along the first negative axis (`index 5 : Fin 10`). -/
def negCoordinateReflection : O55Matrix :=
  Matrix.diagonal (fun i : Fin 10 => if i = (5 : Fin 10) then (-1 : ℝ) else 1)

theorem negCoordinateReflection_det_ne_zero : negCoordinateReflection.det ≠ 0 := by
  norm_num [negCoordinateReflection, Matrix.det_diagonal, Finset.prod_ite]

def negCoordinateReflectionGL : GL10 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero negCoordinateReflection
    negCoordinateReflection_det_ne_zero

theorem negCoordinateReflectionGL_val :
    (negCoordinateReflectionGL : O55Matrix) = negCoordinateReflection := by
  ext i j
  rfl

theorem negCoordinateReflection_mem_OrthogonalGroup55 :
    negCoordinateReflectionGL ∈ OrthogonalGroup55 := by
  change orthogonalGroupPredicate negCoordinateReflectionGL
  unfold orthogonalGroupPredicate
  rw [negCoordinateReflectionGL_val]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = (5 : Fin 10)
    · subst i
      simp [negCoordinateReflection, O55Form, Matrix.mul_apply, Matrix.diagonal_apply]
    · simp [negCoordinateReflection, O55Form, Matrix.mul_apply, Matrix.diagonal_apply, hi]
  · simp [negCoordinateReflection, O55Form, Matrix.mul_apply, Matrix.diagonal_apply, h]

def negCoordinateReflectionElement : OrthogonalGroup55 :=
  ⟨negCoordinateReflectionGL, negCoordinateReflection_mem_OrthogonalGroup55⟩

theorem detPlus55_coordinateReflection :
    detPlus55 coordinateReflectionElement = -1 := by
  have h11 : block11 coordinateReflectionElement =
      Matrix.diagonal (fun i : Fin 5 => if i = 0 then (-1 : ℝ) else 1) := by
    ext i j
    simp only [block11, gl10ToSplitMat, Matrix.toBlocks₁₁, Matrix.of_apply,
      mat55EquivO55Matrix_symm_apply, coordinateReflectionElement, coordinateReflectionGL_val,
      coordinateReflection, Matrix.diagonal_apply, finSumFinEquiv_apply_left]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · subst i; simp
      · have hcast : (Fin.castAdd 5 i : Fin 10) ≠ 0 := by
          intro h; apply hi; ext; simpa using congrArg Fin.val h
        simp [hi, hcast]
    · have hcast : (Fin.castAdd 5 i : Fin 10) ≠ Fin.castAdd 5 j := by
        intro h; apply hij; ext; simpa using congrArg Fin.val h
      simp [hij, hcast]
  have hdet : (block11 coordinateReflectionElement).det = -1 := by
    rw [h11, Matrix.det_diagonal]
    norm_num [Finset.prod_ite]
  simp [detPlus55, hdet]

theorem detMinus55_coordinateReflection :
    detMinus55 coordinateReflectionElement = 1 := by
  have h22 : block22 coordinateReflectionElement = 1 := by
    ext i j
    simp only [block22, gl10ToSplitMat, Matrix.toBlocks₂₂, Matrix.of_apply,
      mat55EquivO55Matrix_symm_apply, coordinateReflectionElement, coordinateReflectionGL_val,
      coordinateReflection, Matrix.diagonal_apply, finSumFinEquiv_apply_right, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      have hcast : i.addNat 5 ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp [hcast]
    · have hcast : i.addNat 5 ≠ j.addNat 5 := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
      simp [hij, hcast]
  have hdet : (block22 coordinateReflectionElement).det = 1 := by
    rw [h22, Matrix.det_one]
  simp [detMinus55, hdet]

theorem detPlus55_negCoordinateReflection :
    detPlus55 negCoordinateReflectionElement = 1 := by
  have h11 : block11 negCoordinateReflectionElement = 1 := by
    ext i j
    simp only [block11, gl10ToSplitMat, Matrix.toBlocks₁₁, Matrix.of_apply,
      mat55EquivO55Matrix_symm_apply, negCoordinateReflectionElement, negCoordinateReflectionGL_val,
      negCoordinateReflection, Matrix.diagonal_apply, finSumFinEquiv_apply_left, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      have hcast : (Fin.castAdd 5 i : Fin 10) ≠ (5 : Fin 10) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hcast]
    · have hcast : (Fin.castAdd 5 i : Fin 10) ≠ Fin.castAdd 5 j := by
        intro h; apply hij; ext; simpa using congrArg Fin.val h
      simp [hij, hcast]
  have hdet : (block11 negCoordinateReflectionElement).det = 1 := by
    rw [h11, Matrix.det_one]
  simp [detPlus55, hdet]

theorem detMinus55_negCoordinateReflection :
    detMinus55 negCoordinateReflectionElement = -1 := by
  have h22 : block22 negCoordinateReflectionElement =
      Matrix.diagonal (fun i : Fin 5 => if i = 0 then (-1 : ℝ) else 1) := by
    ext i j
    simp only [block22, gl10ToSplitMat, Matrix.toBlocks₂₂, Matrix.of_apply,
      mat55EquivO55Matrix_symm_apply, negCoordinateReflectionElement, negCoordinateReflectionGL_val,
      negCoordinateReflection, Matrix.diagonal_apply, finSumFinEquiv_apply_right]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · subst i; simp
      · have hcast : i.addNat 5 ≠ (5 : Fin 10) := by
          intro h; apply hi; ext; have := congrArg Fin.val h; simp at this; omega
        simp [hi, hcast]
    · have hcast : i.addNat 5 ≠ j.addNat 5 := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
      simp [hij, hcast]
  have hdet : (block22 negCoordinateReflectionElement).det = -1 := by
    rw [h22, Matrix.det_diagonal]
    norm_num [Finset.prod_ite]
  simp [detMinus55, hdet]

theorem componentPair55_surjective : Function.Surjective componentPair55 := by
  rintro ⟨a, b⟩
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl
  · refine ⟨1, ?_⟩
    simp [componentPair55]
  · refine ⟨negCoordinateReflectionElement, ?_⟩
    simp [componentPair55, detPlus55_negCoordinateReflection, detMinus55_negCoordinateReflection]
  · refine ⟨coordinateReflectionElement, ?_⟩
    simp [componentPair55, detPlus55_coordinateReflection, detMinus55_coordinateReflection]
  · refine ⟨coordinateReflectionElement * negCoordinateReflectionElement, ?_⟩
    simp [componentPair55, detPlus55_coordinateReflection, detMinus55_coordinateReflection,
      detPlus55_negCoordinateReflection, detMinus55_negCoordinateReflection]

theorem componentPair55V4_surjective : Function.Surjective componentPair55V4 :=
  (MulEquiv.prodCongr unitsIntEquivZMod2 unitsIntEquivZMod2).surjective.comp
    componentPair55_surjective

/-- Multiplication homomorphism `(a, b) ↦ a * b` on `ℤˣ × ℤˣ`. -/
def unitsIntProdMul : ℤˣ × ℤˣ →* ℤˣ :=
  (MonoidHom.fst ℤˣ ℤˣ) * (MonoidHom.snd ℤˣ ℤˣ)

theorem SO55_eq_ker_prod :
    specialOrthogonal55 = (unitsIntProdMul.comp componentPair55).ker := by
  ext g
  simp only [specialOrthogonal55, MonoidHom.mem_ker]
  have hval : (unitsIntProdMul.comp componentPair55) g = detPlus55 g * detMinus55 g := rfl
  rw [hval, det_eq_detPlus_mul_detMinus g]
  constructor
  · intro h
    exact unitsIntToUnitsReal_injective (by simpa [map_one] using h)
  · intro h
    rw [h, map_one]

theorem mem_specialOrthogonal55_iff_detPlus_eq_detMinus (g : OrthogonalGroup55) :
    g ∈ specialOrthogonal55 ↔ detPlus55 g = detMinus55 g := by
  rw [SO55_eq_ker_prod, MonoidHom.mem_ker]
  have hval : (unitsIntProdMul.comp componentPair55) g = detPlus55 g * detMinus55 g := rfl
  rw [hval]
  rcases Int.units_eq_one_or (detPlus55 g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (detMinus55 g) with h2 | h2 <;>
    simp [h1, h2]

/-- Identity component `SO_0(5, 5)` defined as `ker (detPlus55, detMinus55)`. -/
@[reducible] def SO0_55 : Subgroup OrthogonalGroup55 :=
  componentPair55.ker

theorem mem_SO0_55_iff (g : OrthogonalGroup55) :
    g ∈ SO0_55 ↔ 0 < (block11 g).det ∧ 0 < (block22 g).det := by
  change componentPair55 g = (1, 1) ↔ _
  simp only [componentPair55, MonoidHom.prod_apply, Prod.ext_iff]
  change (signUnit (block11 g).det = 1 ∧ signUnit (block22 g).det = 1) ↔ _
  have h1 : (block11 g).det ≠ 0 := block11_det_ne_zero g
  have h2 : (block22 g).det ≠ 0 := block22_det_ne_zero g
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra hle
      have hlt : (block11 g).det < 0 := lt_of_le_of_ne (not_lt.mp hle) h1
      rw [signUnit_neg hlt] at ha
      exact absurd ha (by decide)
    · by_contra hle
      have hlt : (block22 g).det < 0 := lt_of_le_of_ne (not_lt.mp hle) h2
      rw [signUnit_neg hlt] at hb
      exact absurd hb (by decide)
  · rintro ⟨ha, hb⟩
    exact ⟨signUnit_pos ha, signUnit_pos hb⟩

theorem SO0_55_le_specialOrthogonal55 : SO0_55 ≤ specialOrthogonal55 := by
  intro g hg
  rw [SO55_eq_ker_prod, MonoidHom.mem_ker]
  change (detPlus55 g) * (detMinus55 g) = 1
  have hpair : componentPair55 g = 1 := MonoidHom.mem_ker.mp hg
  have h1 : detPlus55 g = 1 := congrArg Prod.fst hpair
  have h2 : detMinus55 g = 1 := congrArg Prod.snd hpair
  rw [h1, h2, mul_one]

theorem SO0_55_lt_specialOrthogonal55 : SO0_55 < specialOrthogonal55 := by
  refine lt_of_le_of_ne SO0_55_le_specialOrthogonal55 ?_
  intro heq
  let g := coordinateReflectionElement * negCoordinateReflectionElement
  have hSO : g ∈ specialOrthogonal55 := by
    rw [mem_specialOrthogonal55_iff_detPlus_eq_detMinus]
    simp [g, detPlus55_coordinateReflection, detMinus55_coordinateReflection,
      detPlus55_negCoordinateReflection, detMinus55_negCoordinateReflection]
  rw [← heq] at hSO
  have hpair : componentPair55 g = 1 := MonoidHom.mem_ker.mp hSO
  have h1 : detPlus55 g = 1 := congrArg Prod.fst hpair
  have hval : detPlus55 g = -1 := by
    simp [g, detPlus55_coordinateReflection, detPlus55_negCoordinateReflection]
  rw [hval] at h1
  exact absurd h1 (by decide)

/-- Quotient `O(5, 5) / SO_0(5, 5) ≃* V_4`. -/
def quotientSO0_55EquivV4 :
    (OrthogonalGroup55 ⧸ SO0_55) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientKerEquivOfSurjective componentPair55 componentPair55_surjective).trans
    (MulEquiv.prodCongr unitsIntEquivZMod2 unitsIntEquivZMod2)

theorem SO0_55_index_eq_four : SO0_55.index = 4 := by
  have hker : SO0_55 = componentPair55V4.ker := by
    ext g
    simp only [SO0_55, MonoidHom.mem_ker, componentPair55V4, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    exact (MulEquiv.map_eq_one_iff (MulEquiv.prodCongr unitsIntEquivZMod2 unitsIntEquivZMod2)).symm
  rw [hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr componentPair55V4_surjective]
  simp [Nat.card_eq_fintype_card]

/-- Pullback of `detPlus55` to `Clifford55.orthogonalGroup55`. -/
def cliffordDetPlus55 : orthogonalGroup55 →* ℤˣ :=
  detPlus55.comp cliffordOrthogonal55EquivMatrix.toMonoidHom

/-- Pullback of `detMinus55` to `Clifford55.orthogonalGroup55`. -/
def cliffordDetMinus55 : orthogonalGroup55 →* ℤˣ :=
  detMinus55.comp cliffordOrthogonal55EquivMatrix.toMonoidHom

private def o55MatA : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def o55MatB : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem o55Mat_noncomm : o55MatA * o55MatB ≠ o55MatB * o55MatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [o55MatA, o55MatB, Matrix.mul_apply, Fin.sum_univ_five] at h01

end InfoGeometry.Canonical.Orthogonal55FourComponents
end noncomputable section
