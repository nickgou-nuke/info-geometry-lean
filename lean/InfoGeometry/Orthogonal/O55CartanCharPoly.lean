/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Orthogonal.O55CartanClassification

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Orthogonal.O55CartanCharPoly

open scoped Matrix
open Polynomial
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Orthogonal.O55CartanClassification (H10 H10_isO55Odd H10_mul_of_ne)

export InfoGeometry.Orthogonal.O55CartanClassification (H10)

/-! ## Algebraic identities for the `10 × 10` Cartan boost generators `H10 k` -/

theorem H10_mem_isO55Odd (k : Fin 5) : IsO55Odd (H10 k) :=
  H10_isO55Odd k

theorem H10_sq (k : Fin 5) :
    H10 k * H10 k =
      Matrix.fromBlocks (Matrix.single k k (1 : ℝ)) 0 0 (Matrix.single k k (1 : ℝ)) := by
  rw [H10, Matrix.fromBlocks_multiply]
  simp

theorem H10_pow_three (k : Fin 5) : H10 k ^ 3 = H10 k := by
  rw [pow_succ, pow_two, H10_sq, H10, Matrix.fromBlocks_multiply]
  simp

theorem H10_mul_eq_zero_of_ne {i j : Fin 5} (hij : i ≠ j) : H10 i * H10 j = 0 :=
  H10_mul_of_ne hij

theorem H10_comm (i j : Fin 5) : H10 i * H10 j - H10 j * H10 i = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [H10_mul_of_ne hij, H10_mul_of_ne (Ne.symm hij), sub_zero]

theorem H10_anticomm_offdiag {i j : Fin 5} (hij : i ≠ j) :
    H10 i * H10 j + H10 j * H10 i = 0 := by
  rw [H10_mul_of_ne hij, H10_mul_of_ne hij.symm, add_zero]

theorem H10_noncomm_rotPlus :
    H10 0 * O55CartanClassification.rotPlus 0 1 ≠
      O55CartanClassification.rotPlus 0 1 * H10 0 := by
  intro h
  have h1 := congrFun (congrFun h (Sum.inl 1)) (Sum.inr 0)
  simp [H10, O55CartanClassification.rotPlus, Matrix.mul_apply, Matrix.fromBlocks,
    Matrix.single_apply, Fintype.sum_sum_type] at h1

theorem matrix5_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℝ), Matrix.single 1 0 (1 : ℝ), ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-! ## Witt null eigenbasis and orthogonal 8-plane on `SplitIndex → ℝ` -/

def eVec (i : Fin 5) : SplitIndex → ℝ :=
  Sum.elim (Pi.single i (1 : ℝ)) 0

def fVec (i : Fin 5) : SplitIndex → ℝ :=
  Sum.elim 0 (Pi.single i (1 : ℝ))

def wPlus (k : Fin 5) : SplitIndex → ℝ :=
  eVec k + fVec k

def wMinus (k : Fin 5) : SplitIndex → ℝ :=
  eVec k - fVec k

def wMinusNormalized (k : Fin 5) : SplitIndex → ℝ :=
  (1 / 2 : ℝ) • wMinus k

@[simp] theorem eVec_inl (i j : Fin 5) : eVec i (Sum.inl j) = if j = i then 1 else 0 := by
  simp [eVec, Pi.single_apply]

@[simp] theorem eVec_inr (i j : Fin 5) : eVec i (Sum.inr j) = 0 := by
  simp [eVec]

@[simp] theorem fVec_inl (i j : Fin 5) : fVec i (Sum.inl j) = 0 := by
  simp [fVec]

@[simp] theorem fVec_inr (i j : Fin 5) : fVec i (Sum.inr j) = if j = i then 1 else 0 := by
  simp [fVec, Pi.single_apply]

theorem H10_mulVec_eVec_self (k : Fin 5) : H10 k *ᵥ eVec k = fVec k := by
  rw [H10, eVec, fVec, Matrix.fromBlocks_mulVec]
  simp [Matrix.single_mulVec_eq]

theorem H10_mulVec_fVec_self (k : Fin 5) : H10 k *ᵥ fVec k = eVec k := by
  rw [H10, eVec, fVec, Matrix.fromBlocks_mulVec]
  simp [Matrix.single_mulVec_eq]

theorem H10_mulVec_orthEightPlane (k : Fin 5) (v : SplitIndex → ℝ)
    (h1 : v (Sum.inl k) = 0) (h2 : v (Sum.inr k) = 0) :
    H10 k *ᵥ v = 0 := by
  ext p
  rcases p with i | i
  · simp [H10, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.single_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : k = a
    · subst ha; simp [h2]
    · simp [ha]
  · simp [H10, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.single_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : k = a
    · subst ha; simp [h1]
    · simp [ha]

theorem H10_mulVec_eVec_ne {k j : Fin 5} (hjk : j ≠ k) : H10 k *ᵥ eVec j = 0 :=
  H10_mulVec_orthEightPlane k (eVec j) (by simp [hjk.symm]) (by simp)

theorem H10_mulVec_fVec_ne {k j : Fin 5} (hjk : j ≠ k) : H10 k *ᵥ fVec j = 0 :=
  H10_mulVec_orthEightPlane k (fVec j) (by simp) (by simp [hjk.symm])

theorem H10_mulVec_wPlus (k : Fin 5) : H10 k *ᵥ wPlus k = wPlus k := by
  rw [wPlus, Matrix.mulVec_add, H10_mulVec_eVec_self, H10_mulVec_fVec_self, add_comm]

theorem H10_mulVec_wMinus (k : Fin 5) : H10 k *ᵥ wMinus k = -wMinus k := by
  rw [wMinus, Matrix.mulVec_sub, H10_mulVec_eVec_self, H10_mulVec_fVec_self]
  abel

theorem H10_mulVec_wPlus_ne {k j : Fin 5} (hjk : j ≠ k) : H10 k *ᵥ wPlus j = 0 := by
  rw [wPlus, Matrix.mulVec_add, H10_mulVec_eVec_ne hjk, H10_mulVec_fVec_ne hjk, add_zero]

theorem H10_mulVec_wMinus_ne {k j : Fin 5} (hjk : j ≠ k) : H10 k *ᵥ wMinus j = 0 := by
  rw [wMinus, Matrix.mulVec_sub, H10_mulVec_eVec_ne hjk, H10_mulVec_fVec_ne hjk, sub_zero]

theorem H10_ker_iff (k : Fin 5) (v : SplitIndex → ℝ) :
    v ∈ LinearMap.ker (H10 k).mulVecLin ↔ v (Sum.inl k) = 0 ∧ v (Sum.inr k) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hL := congrFun hv (Sum.inl k)
    have hR := congrFun hv (Sum.inr k)
    simp [H10, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Matrix.single_apply,
      Fintype.sum_sum_type] at hL hR
    exact ⟨hR, hL⟩
  · rintro ⟨h1, h2⟩
    exact H10_mulVec_orthEightPlane k v h1 h2

theorem finrank_ker_H10 (k : Fin 5) :
    Module.finrank ℝ (LinearMap.ker (H10 k).mulVecLin) = 8 := by
  let proj : (SplitIndex → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (v (Sum.inl k), v (Sum.inr k))
      map_add' := fun u v => rfl
      map_smul' := fun r u => rfl }
  have hker : LinearMap.ker (H10 k).mulVecLin = LinearMap.ker proj := by
    ext v
    rw [H10_ker_iff, LinearMap.mem_ker]
    simp [proj, Prod.ext_iff]
  have hsurj : Function.Surjective proj := by
    rintro ⟨a, b⟩
    refine ⟨a • eVec k + b • fVec k, ?_⟩
    simp [proj]
  have hrk := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at hrk
  rw [hker]
  omega

private theorem splitMetric_mulVec_sumElim (u v : Fin 5 → ℝ) :
    splitMetric *ᵥ Sum.elim u v = Sum.elim u (-v) := by
  rw [splitMetric, Matrix.fromBlocks_mulVec]
  simp [Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec]

private theorem dotProduct_sumElim (u₁ v₁ u₂ v₂ : Fin 5 → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem wPlus_eq_sumElim (k : Fin 5) :
    wPlus k = Sum.elim (Pi.single k 1) (Pi.single k 1) := by
  ext p; rcases p with i | i <;> simp [wPlus, eVec, fVec, Pi.single_apply]

private theorem wMinus_eq_sumElim (k : Fin 5) :
    wMinus k = Sum.elim (Pi.single k 1) (-Pi.single k 1) := by
  ext p; rcases p with i | i <;> simp [wMinus, eVec, fVec, Pi.single_apply]

private theorem single_dotProduct_single (i j : Fin 5) :
    Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [dotProduct, Pi.single_apply]
  · simp [dotProduct, Pi.single_apply, hij, Ne.symm hij]

theorem wPlus_null (k : Fin 5) :
    wPlus k ⬝ᵥ (splitMetric *ᵥ wPlus k) = 0 := by
  rw [wPlus_eq_sumElim, splitMetric_mulVec_sumElim, dotProduct_sumElim, dotProduct_neg,
    single_dotProduct_single]
  simp

theorem wMinus_null (k : Fin 5) :
    wMinus k ⬝ᵥ (splitMetric *ᵥ wMinus k) = 0 := by
  rw [wMinus_eq_sumElim, splitMetric_mulVec_sumElim, neg_neg, dotProduct_sumElim,
    neg_dotProduct, single_dotProduct_single]
  simp

theorem wPlus_wMinus_pairing (k : Fin 5) :
    wPlus k ⬝ᵥ (splitMetric *ᵥ wMinus k) = 2 := by
  rw [wPlus_eq_sumElim, wMinus_eq_sumElim, splitMetric_mulVec_sumElim, neg_neg,
    dotProduct_sumElim, single_dotProduct_single]
  norm_num

theorem wPlus_wMinusNormalized_pairing (k : Fin 5) :
    wPlus k ⬝ᵥ (splitMetric *ᵥ wMinusNormalized k) = 1 := by
  rw [wMinusNormalized, Matrix.mulVec_smul, dotProduct_smul, wPlus_wMinus_pairing]
  norm_num

theorem witt_cross_null {i j : Fin 5} (hij : i ≠ j) :
    wPlus i ⬝ᵥ (splitMetric *ᵥ wPlus j) = 0 ∧
    wMinus i ⬝ᵥ (splitMetric *ᵥ wMinus j) = 0 ∧
    wPlus i ⬝ᵥ (splitMetric *ᵥ wMinus j) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wPlus_eq_sumElim, wPlus_eq_sumElim, splitMetric_mulVec_sumElim, dotProduct_sumElim,
      dotProduct_neg, single_dotProduct_single]
    simp [hij]
  · rw [wMinus_eq_sumElim, wMinus_eq_sumElim, splitMetric_mulVec_sumElim, neg_neg,
      dotProduct_sumElim, neg_dotProduct, single_dotProduct_single]
    simp [hij]
  · rw [wPlus_eq_sumElim, wMinus_eq_sumElim, splitMetric_mulVec_sumElim, neg_neg,
      dotProduct_sumElim, single_dotProduct_single]
    simp [hij]

def wittEigenVec (p : Fin 2 × Fin 5) : SplitIndex → ℝ :=
  if p.1 = 0 then wPlus p.2 else wMinus p.2

theorem wittEigenVec_linearIndependent : LinearIndependent ℝ wittEigenVec := by
  rw [Fintype.linearIndependent_iff]
  intro f hf p
  rcases p with ⟨s, k⟩
  have hinl := congrFun hf (Sum.inl k)
  have hinr := congrFun hf (Sum.inr k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue] at hinl hinr
  have hL : f (0, k) + f (1, k) = 0 := by
    have h0 : ∑ j : Fin 5, f (0, j) * wittEigenVec (0, j) (Sum.inl k) = f (0, k) := by
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro j _ hj; simp [wittEigenVec, wPlus, eVec, fVec, hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [wittEigenVec, wPlus, eVec, fVec]
    have h1 : ∑ j : Fin 5, f (1, j) * wittEigenVec (1, j) (Sum.inl k) = f (1, k) := by
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro j _ hj; simp [wittEigenVec, wMinus, eVec, fVec, hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [wittEigenVec, wMinus, eVec, fVec]
    linarith
  have hR : f (0, k) - f (1, k) = 0 := by
    have h0 : ∑ j : Fin 5, f (0, j) * wittEigenVec (0, j) (Sum.inr k) = f (0, k) := by
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro j _ hj; simp [wittEigenVec, wPlus, eVec, fVec, hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [wittEigenVec, wPlus, eVec, fVec]
    have h1 : ∑ j : Fin 5, f (1, j) * wittEigenVec (1, j) (Sum.inr k) = -f (1, k) := by
      refine (Finset.sum_eq_single k ?_ ?_).trans ?_
      · intro j _ hj; simp [wittEigenVec, wMinus, eVec, fVec, hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [wittEigenVec, wMinus, eVec, fVec]
    linarith
  have hf0 : f (0, k) = 0 := by linarith
  have hf1 : f (1, k) = 0 := by linarith
  fin_cases s
  · exact hf0
  · exact hf1

theorem wittEigenVec_span_top :
    Submodule.span ℝ (Set.range wittEigenVec) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let c : Fin 2 × Fin 5 → ℝ := fun p =>
    if p.1 = 0 then (1 / 2 : ℝ) * (v (Sum.inl p.2) + v (Sum.inr p.2))
    else (1 / 2 : ℝ) * (v (Sum.inl p.2) - v (Sum.inr p.2))
  have hv : v = ∑ p : Fin 2 × Fin 5, c p • wittEigenVec p := by
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, c, wittEigenVec, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_succ_ne_one]
    rcases q with k | k
    · have h0 : ∑ j : Fin 5,
          ((1 / 2 : ℝ) * (v (Sum.inl j) + v (Sum.inr j))) * wPlus j (Sum.inl k) =
          (1 / 2 : ℝ) * (v (Sum.inl k) + v (Sum.inr k)) := by
        refine (Finset.sum_eq_single k ?_ ?_).trans ?_
        · intro j _ hj; simp [wPlus, eVec, fVec, hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
        · simp [wPlus, eVec, fVec]
      have h1 : ∑ j : Fin 5,
          ((1 / 2 : ℝ) * (v (Sum.inl j) - v (Sum.inr j))) * wMinus j (Sum.inl k) =
          (1 / 2 : ℝ) * (v (Sum.inl k) - v (Sum.inr k)) := by
        refine (Finset.sum_eq_single k ?_ ?_).trans ?_
        · intro j _ hj; simp [wMinus, eVec, fVec, hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
        · simp [wMinus, eVec, fVec]
      rw [h0, h1]
      ring
    · have h0 : ∑ j : Fin 5,
          ((1 / 2 : ℝ) * (v (Sum.inl j) + v (Sum.inr j))) * wPlus j (Sum.inr k) =
          (1 / 2 : ℝ) * (v (Sum.inl k) + v (Sum.inr k)) := by
        refine (Finset.sum_eq_single k ?_ ?_).trans ?_
        · intro j _ hj; simp [wPlus, eVec, fVec, hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
        · simp [wPlus, eVec, fVec]
      have h1 : ∑ j : Fin 5,
          ((1 / 2 : ℝ) * (v (Sum.inl j) - v (Sum.inr j))) * wMinus j (Sum.inr k) =
          -((1 / 2 : ℝ) * (v (Sum.inl k) - v (Sum.inr k))) := by
        refine (Finset.sum_eq_single k ?_ ?_).trans ?_
        · intro j _ hj; simp [wMinus, eVec, fVec, hj.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
        · simp [wMinus, eVec, fVec]
      rw [h0, h1]
      ring
  rw [hv]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

def wittEigenBasis : Module.Basis (Fin 2 × Fin 5) ℝ (SplitIndex → ℝ) :=
  Module.Basis.mk wittEigenVec_linearIndependent (le_of_eq wittEigenVec_span_top.symm)

/-! ## Characteristic polynomial `(H10 k).charpoly = X ^ 8 * (X - 1) * (X + 1)` -/

private def wittConjP (k : Fin 5) : Mat55 :=
  let E : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single k k 1
  Matrix.fromBlocks 1 E E (1 - (2 : ℝ) • E)

private def wittConjQ (k : Fin 5) : Mat55 :=
  let E : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single k k 1
  Matrix.fromBlocks (1 - (1 / 2 : ℝ) • E) ((1 / 2 : ℝ) • E)
    ((1 / 2 : ℝ) • E) (1 - (3 / 2 : ℝ) • E)

private theorem diagSingle_mul (k : Fin 5) (a b : ℝ) :
    Matrix.single k k a * Matrix.single k k b = Matrix.single k k (a * b) := by
  ext i j
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk; simp [Matrix.mul_apply, Matrix.single_apply]
  · subst hik; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hjk]
  · subst hjk; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hik]
  · simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hik, Ne.symm hjk]

private theorem wittConjP_mul_wittConjQ (k : Fin 5) :
    wittConjP k * wittConjQ k = 1 := by
  dsimp [wittConjP, wittConjQ]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  all_goals
    simp only [Matrix.smul_single, smul_eq_mul, mul_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      diagSingle_mul, add_zero, zero_add]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hki : k = i
      · subst hki
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.one_apply, Matrix.single_apply, and_self, ↓reduceIte]
        norm_num
      · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.one_apply, Matrix.single_apply, hki, and_self, ↓reduceIte]
        norm_num
    · have hnot : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
        Matrix.one_apply, Matrix.single_apply, hij, hnot, ↓reduceIte]
      norm_num

private theorem wittConjQ_mul_H10_mul_wittConjP (k : Fin 5) :
    wittConjQ k * H10 k * wittConjP k =
      Matrix.fromBlocks (Matrix.single k k (1 : ℝ)) 0 0 (-Matrix.single k k (1 : ℝ)) := by
  dsimp [wittConjQ, wittConjP]
  rw [H10, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  all_goals
    simp only [Matrix.smul_single, smul_eq_mul, mul_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      diagSingle_mul, add_zero, zero_add]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hki : k = i
      · subst hki
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.one_apply, Matrix.single_apply, and_self, ↓reduceIte]
        norm_num
      · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.one_apply, Matrix.single_apply, hki, and_self, ↓reduceIte]
        norm_num
    · have hnot : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
        Matrix.one_apply, Matrix.single_apply, hij, hnot, ↓reduceIte]
      norm_num

private theorem prod_sub_single_eq (k : Fin 5) (a : ℝ) :
    (∏ i : Fin 5, (X - C (Pi.single k a i))) = (X - C a) * X ^ 4 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.prod_univ_five] <;> ring

private theorem charpoly_single_diag (k : Fin 5) (a : ℝ) :
    (Matrix.single k k a).charpoly = (X - C a) * X ^ 4 := by
  rw [← Matrix.diagonal_single, Matrix.charpoly_diagonal]
  exact prod_sub_single_eq k a

theorem H10_charpoly (k : Fin 5) :
    (H10 k).charpoly = X ^ 8 * (X - 1) * (X + 1) := by
  have hconj : (H10 k).charpoly = (wittConjQ k * H10 k * wittConjP k).charpoly := by
    calc
      (H10 k).charpoly = ((wittConjP k * wittConjQ k) * H10 k).charpoly := by
        rw [wittConjP_mul_wittConjQ, Matrix.one_mul]
      _ = (wittConjP k * (wittConjQ k * H10 k)).charpoly := by rw [Matrix.mul_assoc]
      _ = (wittConjQ k * H10 k * wittConjP k).charpoly := by
        rw [Matrix.charpoly_mul_comm]
  rw [hconj, wittConjQ_mul_H10_mul_wittConjP, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.single_neg, charpoly_single_diag k (1 : ℝ), charpoly_single_diag k (-1 : ℝ)]
  simp only [map_one, map_neg, sub_neg_eq_add]
  ring

end InfoGeometry.Orthogonal.O55CartanCharPoly

end noncomputable section
