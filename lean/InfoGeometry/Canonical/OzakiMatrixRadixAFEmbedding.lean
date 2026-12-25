/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
import InfoGeometry.Algebra.UHFColimitCStarCompletion

set_option autoImplicit false

/-!
# Ozaki Matrix Radix-Slice Algebra, CRT Splitting, and AF Colimit Embeddings

This module bridges finite-precision Ozaki Scheme I/II matrix representations
with the injective block-doubling stage embeddings of the $2^\infty$ AF/UHF
inductive colimit:

1. **Ozaki Scheme I Radix-Slice Matrix Evaluation (`evalRadixMatrix`)**:
   Represents real matrices $A = \sum_{k=0}^{s-1} 2^{-kB} A^{(k)}$ with integer
   slice matrices $A^{(k)} \in M_{m,n}(\mathbb{Z})$, proves exact additivity,
   noncommutative matrix-product bilinear expansion over slice pairs `(p, q)`,
   bit-width accumulator non-overflow per matrix entry, and the upper-triangle
   tail truncation bound for `p + q ≥ s`.
2. **Injective Precision-Refinement Embeddings (`zeroExtendSlices`)**:
   Extends `s`-slice tuples to `(s + 1)`-slice (and `t ≥ s`) tuples by zero
   padding while preserving `evalRadixMatrix` identically.
3. **Polymorphic Block-Doubling AF Stage Embeddings (`uhfStepMat`)**:
   Generalizes `UHFColimitCStarCompletion.uhfStep` to a unital ring homomorphism
   over any `[Semiring R]`, proves injectivity, noncommutativity preservation,
   concrete $2 \times 2$ noncommutativity witnesses over `ℝ` and `ℤ`, and
   exact commutation with `evalRadixMatrix` and `DirectLimit` / `UHFAlg`.
4. **Ozaki II CRT Matrix-Ring Coupling (`uhfStepZMod_crtMatrixEquiv_comm`)**:
   Proves that `uhfStepMat` intertwines `crtMatrixEquiv` componentwise across
   coprime moduli and commutes with Garner exact integer matrix recovery.
-/

namespace InfoGeometry.Canonical.OzakiMatrixRadixAFEmbedding

open scoped BigOperators
open Matrix
open InfoGeometry.Canonical.OzakiISliceExactness
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
open InfoGeometry.Algebra.UHFColimitCStarCompletion

section NoncommutativityWitnesses

/-- Concrete noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem real_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem int_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 0 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

section OzakiRadixMatrix

/-- Finite-precision Ozaki Scheme I radix-slice matrix evaluation:
`evalRadixMatrix s B A = ∑ k : Fin s, 2^{-(k * B)} • (A k : Matrix _ _ ℝ)`. -/
noncomputable def evalRadixMatrix {m n : ℕ} (s B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ k : Fin s, ((2 : ℝ) ^ (-((k.val * B : ℕ) : ℤ))) • (A k).map (Int.cast : ℤ → ℝ)

@[simp]
theorem evalRadixMatrix_apply {m n : ℕ} (s B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    evalRadixMatrix s B A i j =
      ∑ k : Fin s, (2 : ℝ) ^ (-((k.val * B : ℕ) : ℤ)) * (A k i j : ℝ) := by
  simp [evalRadixMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem evalRadixMatrix_zero {m n : ℕ} (s B : ℕ) :
    evalRadixMatrix s B (fun _ => (0 : Matrix (Fin m) (Fin n) ℤ)) = 0 := by
  ext i j
  simp [evalRadixMatrix_apply]

theorem evalRadixMatrix_add {m n : ℕ} (s B : ℕ)
    (A C : Fin s → Matrix (Fin m) (Fin n) ℤ) :
    evalRadixMatrix s B (fun k => A k + C k) =
      evalRadixMatrix s B A + evalRadixMatrix s B C := by
  ext i j
  simp only [evalRadixMatrix_apply, Matrix.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

/-- **Exact Ozaki Scheme I Matrix-Product Bilinear Expansion**:
multiplying two radix-slice matrices expands into the double sum over slice pairs
`(p, q) : Fin s × Fin t` of the exact integer slice matrix products `A p * C q`
scaled by `2^{-((p + q) * B)}`. -/
theorem evalRadixMatrix_mul_expansion {m k n : ℕ} (s t B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin k) ℤ)
    (C : Fin t → Matrix (Fin k) (Fin n) ℤ) :
    evalRadixMatrix s B A * evalRadixMatrix t B C =
      ∑ p : Fin s, ∑ q : Fin t,
        ((2 : ℝ) ^ (-(((p.val + q.val) * B : ℕ) : ℤ))) •
          ((A p * C q).map (Int.cast : ℤ → ℝ)) := by
  ext i j
  simp only [Matrix.mul_apply, evalRadixMatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  have hexp : ∀ l : Fin k,
      (∑ p : Fin s, (2 : ℝ) ^ (-((p.val * B : ℕ) : ℤ)) * (A p i l : ℝ)) *
      (∑ q : Fin t, (2 : ℝ) ^ (-((q.val * B : ℕ) : ℤ)) * (C q l j : ℝ)) =
      ∑ p : Fin s, ∑ q : Fin t,
        (2 : ℝ) ^ (-(((p.val + q.val) * B : ℕ) : ℤ)) * ((A p i l : ℝ) * (C q l j : ℝ)) := by
    intro l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hz :
        (2 : ℝ) ^ (-((p.val * B : ℕ) : ℤ)) * (2 : ℝ) ^ (-((q.val * B : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(((p.val + q.val) * B : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    calc
      (2 : ℝ) ^ (-((p.val * B : ℕ) : ℤ)) * (A p i l : ℝ) *
          ((2 : ℝ) ^ (-((q.val * B : ℕ) : ℤ)) * (C q l j : ℝ))
          = ((2 : ℝ) ^ (-((p.val * B : ℕ) : ℤ)) * (2 : ℝ) ^ (-((q.val * B : ℕ) : ℤ))) *
              ((A p i l : ℝ) * (C q l j : ℝ)) := by ring
      _ = (2 : ℝ) ^ (-(((p.val + q.val) * B : ℕ) : ℤ)) *
              ((A p i l : ℝ) * (C q l j : ℝ)) := by rw [hz]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

/-- Lower-triangle approximation of the Ozaki Scheme I matrix product keeping
only slice pairs `(p, q)` with `p + q < s`. -/
noncomputable def evalRadixMatrixLowerMul {m k n : ℕ} (s B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin k) ℤ)
    (C : Fin s → Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ p : Fin s, ∑ q : Fin s,
    if p.val + q.val < s then
      ((2 : ℝ) ^ (-(((p.val + q.val) * B : ℕ) : ℤ))) •
        ((A p * C q).map (Int.cast : ℤ → ℝ))
    else 0

/-- Exact bit-width accumulator safety for each integer slice matrix product `(A p * C q) i j`. -/
theorem evalRadixMatrix_mul_slice_bitwidth_exact {m k n : ℕ} (r b p_acc : ℕ)
    (hk : k ≤ 2 ^ r) (hw : 2 * b + r ≤ p_acc)
    (A : Matrix (Fin m) (Fin k) ℤ) (C : Matrix (Fin k) (Fin n) ℤ)
    (hA : ∀ i l, |A i l| ≤ (2 : ℤ) ^ b)
    (hC : ∀ l j, |C l j| ≤ (2 : ℤ) ^ b)
    (i : Fin m) (j : Fin n) :
    |(A * C) i j| ≤ (2 : ℤ) ^ p_acc := by
  simpa [Matrix.mul_apply] using
    ozaki1_bitwidth_exact_accumulation k r b p_acc hk hw (fun l => A i l) (fun l => C l j)
      (hA i) (fun l => hC l j)

/-- **Upper-Triangle Tail Truncation Bound** for Ozaki Scheme I matrix multiplication:
dropping slice pairs `p + q ≥ s` incurs entrywise error at most
`s² * k * M² * 2^{-(s * B)}`. -/
theorem evalRadixMatrix_triangular_truncation_bound {m k n : ℕ} (s B : ℕ) (M : ℤ)
    (hM : 0 ≤ M)
    (A : Fin s → Matrix (Fin m) (Fin k) ℤ)
    (C : Fin s → Matrix (Fin k) (Fin n) ℤ)
    (hA : ∀ p i l, |A p i l| ≤ M)
    (hC : ∀ q l j, |C q l j| ≤ M)
    (i : Fin m) (j : Fin n) :
    |(evalRadixMatrix s B A * evalRadixMatrix s B C -
        evalRadixMatrixLowerMul s B A C) i j| ≤
      (s : ℝ) ^ 2 * ((k : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ (-((s * B : ℕ) : ℤ))) := by
  have hdiff :
      (evalRadixMatrix s B A * evalRadixMatrix s B C -
          evalRadixMatrixLowerMul s B A C) i j =
        ∑ p : Fin s, ∑ q : Fin s,
          if s ≤ p.val + q.val then
            (2 : ℝ) ^ (-((B * (p.val + q.val) : ℕ) : ℤ)) *
              ((∑ l : Fin k, A p i l * C q l j : ℤ) : ℝ)
          else 0 := by
    rw [Matrix.sub_apply, evalRadixMatrix_mul_expansion]
    unfold evalRadixMatrixLowerMul
    simp only [Matrix.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p.val + q.val < s
    · have hnot : ¬ s ≤ p.val + q.val := by omega
      simp [hpq, hnot]
    · have hle : s ≤ p.val + q.val := by omega
      simp [hpq, hle, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
        smul_eq_mul, mul_comm B (p.val + q.val)]
  rw [hdiff]
  have hbound := ozaki1_triangular_truncation_error k s B M hM
    (fun p l => A p i l) (fun q l => C q l j)
    (fun p l => hA p i l) (fun q l => hC q l j)
  simpa [mul_comm B s] using hbound

end OzakiRadixMatrix

section SlicePrecisionEmbedding

/-- Injective precision-refinement embedding extending `s` integer matrix slices to `s + 1`
slices by appending a zero slice at index `s`. -/
def zeroExtendSlices {m n s : ℕ} (A : Fin s → Matrix (Fin m) (Fin n) ℤ) :
    Fin (s + 1) → Matrix (Fin m) (Fin n) ℤ :=
  fun k => if h : k.val < s then A ⟨k.val, h⟩ else 0

theorem zeroExtendSlices_injective {m n s : ℕ} :
    Function.Injective (zeroExtendSlices (m := m) (n := n) (s := s)) := by
  intro A C h
  ext k i j
  have hk := congrFun h k.castSucc
  simp only [zeroExtendSlices, Fin.val_castSucc, k.isLt, ↓reduceDIte] at hk
  exact congrArg (fun M : Matrix (Fin m) (Fin n) ℤ => M i j) hk

theorem evalRadixMatrix_zeroExtendSlices {m n : ℕ} (s B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin n) ℤ) :
    evalRadixMatrix (s + 1) B (zeroExtendSlices A) = evalRadixMatrix s B A := by
  ext i j
  simp only [evalRadixMatrix_apply, Fin.sum_univ_castSucc]
  have hzero : (2 : ℝ) ^ (-(((Fin.last s).val * B : ℕ) : ℤ)) *
      (zeroExtendSlices A (Fin.last s) i j : ℝ) = 0 := by
    simp [zeroExtendSlices]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [zeroExtendSlices, k.isLt]

/-- General precision-refinement embedding from `s` slices to any `t ≥ s` slices. -/
def zeroExtendSlicesLe {m n s t : ℕ} (_h : s ≤ t)
    (A : Fin s → Matrix (Fin m) (Fin n) ℤ) :
    Fin t → Matrix (Fin m) (Fin n) ℤ :=
  fun k => if hk : k.val < s then A ⟨k.val, hk⟩ else 0

theorem zeroExtendSlicesLe_injective {m n s t : ℕ} (h : s ≤ t) :
    Function.Injective (zeroExtendSlicesLe (m := m) (n := n) h) := by
  intro A C heq
  ext k i j
  let k' : Fin t := ⟨k.val, lt_of_lt_of_le k.isLt h⟩
  have hk := congrFun heq k'
  simp only [zeroExtendSlicesLe, k', k.isLt, ↓reduceDIte] at hk
  exact congrArg (fun M : Matrix (Fin m) (Fin n) ℤ => M i j) hk

theorem evalRadixMatrix_zeroExtendSlicesLe {m n s t : ℕ} (h : s ≤ t) (B : ℕ)
    (A : Fin s → Matrix (Fin m) (Fin n) ℤ) :
    evalRadixMatrix t B (zeroExtendSlicesLe h A) = evalRadixMatrix s B A := by
  ext i j
  simp only [evalRadixMatrix_apply]
  let f : Fin t → ℝ := fun k =>
    (2 : ℝ) ^ (-((k.val * B : ℕ) : ℤ)) * (zeroExtendSlicesLe h A k i j : ℝ)
  change ∑ k : Fin t, f k = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin t)) (fun k => k.val < s) f]
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin t => ¬ k.val < s), f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_filter] at hk
    simp [f, zeroExtendSlicesLe, hk.2]
  rw [htail, add_zero]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
    (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    (fun k hk => by
      rw [Finset.mem_filter] at hk
      simp [f, zeroExtendSlicesLe, hk.2])

end SlicePrecisionEmbedding

section PolymorphicAFEmbedding

/-- Polymorphic unital block-doubling step embedding
`M_{2^n}(R) →+* M_{2^(n+1)}(R)` mapping `A ↦ diag(A, A)`. -/
def uhfStepMat (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R →+*
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R where
  toFun A := Matrix.reindex (finSumTwoPow n) (finSumTwoPow n) (Matrix.fromBlocks A 0 0 A)
  map_one' := by
    rw [Matrix.fromBlocks_one, Matrix.reindex_apply]
    exact Matrix.submatrix_one_equiv (finSumTwoPow n).symm
  map_mul' A B := by
    change Matrix.reindex (finSumTwoPow n) (finSumTwoPow n)
        (Matrix.fromBlocks (A * B) 0 0 (A * B)) =
      Matrix.reindex (finSumTwoPow n) (finSumTwoPow n) (Matrix.fromBlocks A 0 0 A) *
      Matrix.reindex (finSumTwoPow n) (finSumTwoPow n) (Matrix.fromBlocks B 0 0 B)
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv (Matrix.fromBlocks A 0 0 A) (Matrix.fromBlocks B 0 0 B)
        (finSumTwoPow n).symm (finSumTwoPow n).symm (finSumTwoPow n).symm]
    congr 1
    rw [Matrix.fromBlocks_multiply]
    simp
  map_zero' := by
    rw [Matrix.fromBlocks_zero, Matrix.reindex_apply]
    rfl
  map_add' A B := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
    rcases (finSumTwoPow n).symm i with i₁ | i₂ <;>
      rcases (finSumTwoPow n).symm j with j₁ | j₂ <;>
      simp

theorem uhfStepMat_ℂ_eq_uhfStep (n : ℕ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    uhfStepMat ℂ n A = uhfStep n A :=
  rfl

theorem uhfStepMat_injective (R : Type*) [Semiring R] (n : ℕ) :
    Function.Injective (uhfStepMat R n) := by
  intro A B h
  dsimp [uhfStepMat] at h
  have hfb : Matrix.fromBlocks A 0 0 A = Matrix.fromBlocks B 0 0 B :=
    (Matrix.reindex (finSumTwoPow n) (finSumTwoPow n)).injective h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) R =>
    M (Sum.inl i) (Sum.inl j)) hfb
  simpa only [Matrix.fromBlocks_apply₁₁] using hij

theorem uhfStepMat_preserves_noncomm (R : Type*) [Semiring R] (n : ℕ)
    {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R} (h : A * B ≠ B * A) :
    uhfStepMat R n A * uhfStepMat R n B ≠ uhfStepMat R n B * uhfStepMat R n A := by
  intro heq
  rw [← map_mul, ← map_mul] at heq
  exact h (uhfStepMat_injective R n heq)

theorem uhfStepMat_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    (uhfStepMat R n A).map φ = uhfStepMat S n (A.map φ) := by
  ext i j
  simp only [uhfStepMat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumTwoPow n).symm i with i₁ | i₂ <;>
    rcases (finSumTwoPow n).symm j with j₁ | j₂ <;>
    simp

theorem uhfStepMat_smul (R : Type*) [CommSemiring R] (n : ℕ) (c : R)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    uhfStepMat R n (c • A) = c • uhfStepMat R n A := by
  ext i j
  simp only [uhfStepMat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
  rcases (finSumTwoPow n).symm i with i₁ | i₂ <;>
    rcases (finSumTwoPow n).symm j with j₁ | j₂ <;>
    simp

end PolymorphicAFEmbedding

section RadixAFColimitCompatibility

/-- **Radix-Slice / AF Step Commutation**:
block-doubling a real radix-slice matrix coincides with evaluating the
block-doubled integer slices. -/
theorem uhfStepMat_commutes_evalRadixMatrix (n s B : ℕ)
    (A : Fin s → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :
    uhfStepMat ℝ n (evalRadixMatrix s B A) =
      evalRadixMatrix s B (fun k => uhfStepMat ℤ n (A k)) := by
  unfold evalRadixMatrix
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uhfStepMat_smul]
  congr 1
  change (uhfStepMat ℝ n ((A k).map (Int.castRingHom ℝ))) =
    ((uhfStepMat ℤ n (A k)).map (Int.castRingHom ℝ))
  exact (uhfStepMat_map ℤ ℝ (Int.castRingHom ℝ) n (A k)).symm

/-- Level-`n` matrix ring over `R` of dimension `2 ^ n × 2 ^ n`. -/
abbrev UHFMatStage (R : Type*) (n : ℕ) : Type _ :=
  Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R

/-- Dimension-cast ring isomorphism across equal stage indices `m = n`. -/
def castStageMat (R : Type*) [Semiring R] {m n : ℕ} (h : m = n) :
    UHFMatStage R m →+* UHFMatStage R n where
  toFun A := Matrix.reindex (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv
    (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv A
  map_one' := by
    rw [Matrix.reindex_apply]
    exact Matrix.submatrix_one_equiv (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv.symm
  map_mul' A B := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv A B
      (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv.symm
      (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv.symm
      (Fin.castOrderIso (congrArg (2 ^ ·) h)).toEquiv.symm).symm
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem castStageMat_apply (R : Type*) [Semiring R] {m n : ℕ} (h : m = n)
    (A : UHFMatStage R m) (i j : Fin (2 ^ n)) :
    castStageMat R h A i j = A (i.cast (congrArg (2 ^ ·) h.symm)) (j.cast (congrArg (2 ^ ·) h.symm)) := by
  subst h
  rfl

theorem castStageMat_rfl (R : Type*) [Semiring R] {n : ℕ} (A : UHFMatStage R n) :
    castStageMat R rfl A = A := by
  ext i j
  simp

theorem castStageMat_injective (R : Type*) [Semiring R] {m n : ℕ} (h : m = n) :
    Function.Injective (castStageMat R h) := by
  intro A B heq
  ext i j
  have hij := congrArg (fun M : UHFMatStage R n =>
    M (i.cast (congrArg (2 ^ ·) h)) (j.cast (congrArg (2 ^ ·) h))) heq
  simpa using hij

theorem castStageMat_trans (R : Type*) [Semiring R] {m n p : ℕ} (h₁ : m = n) (h₂ : n = p)
    (A : UHFMatStage R m) :
    castStageMat R h₂ (castStageMat R h₁ A) = castStageMat R (h₁.trans h₂) A := by
  subst h₁ h₂
  ext i j
  simp

theorem castStageMat_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S)
    {m n : ℕ} (h : m = n) (A : UHFMatStage R m) :
    (castStageMat R h A).map φ = castStageMat S h (A.map φ) := by
  subst h
  ext i j
  simp

theorem castStageMat_smul (R : Type*) [CommSemiring R] {m n : ℕ} (h : m = n)
    (c : R) (A : UHFMatStage R m) :
    castStageMat R h (c • A) = c • castStageMat R h A := by
  subst h
  ext i j
  simp

/-- Iterated polymorphic block-doubling ring homomorphism `M_{2^n}(R) →+* M_{2^(n+k)}(R)`. -/
def uhfStepMatIter (R : Type*) [Semiring R] :
    ∀ {n : ℕ} (k : ℕ), UHFMatStage R n →+* UHFMatStage R (n + k)
  | _, 0 => RingHom.id _
  | _, k + 1 => (uhfStepMat R _).comp (uhfStepMatIter R k)

theorem uhfStepMatIter_injective (R : Type*) [Semiring R] {n : ℕ} (k : ℕ) :
    Function.Injective (uhfStepMatIter R (n := n) k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact (uhfStepMat_injective R _).comp ih

theorem uhfStepMatIter_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S)
    {n : ℕ} (k : ℕ) (A : UHFMatStage R n) :
    (uhfStepMatIter R k A).map φ = uhfStepMatIter S k (A.map φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [uhfStepMatIter, RingHom.comp_apply, uhfStepMat_map, ih]

theorem uhfStepMatIter_smul (R : Type*) [CommSemiring R] {n : ℕ} (k : ℕ) (c : R)
    (A : UHFMatStage R n) :
    uhfStepMatIter R k (c • A) = c • uhfStepMatIter R k A := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [uhfStepMatIter, RingHom.comp_apply, ih, uhfStepMat_smul]

theorem uhfStepMat_castStageMat (R : Type*) [Semiring R] {m n : ℕ} (h : m = n)
    (A : UHFMatStage R m) :
    uhfStepMat R n (castStageMat R h A) =
      castStageMat R (congrArg (· + 1) h) (uhfStepMat R m A) := by
  subst h
  rw [castStageMat_rfl, castStageMat_rfl]

theorem uhfStepMatIter_castStageMat (R : Type*) [Semiring R] {m n : ℕ} (h : m = n) (k : ℕ)
    (A : UHFMatStage R m) :
    uhfStepMatIter R k (castStageMat R h A) =
      castStageMat R (congrArg (· + k) h) (uhfStepMatIter R k A) := by
  induction k with
  | zero =>
      subst h
      rfl
  | succ k ih =>
      simp only [uhfStepMatIter, RingHom.comp_apply]
      rw [ih, uhfStepMat_castStageMat]
      rfl

theorem uhfStepMatIter_congr (R : Type*) [Semiring R] {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (A : UHFMatStage R n) :
    uhfStepMatIter R k₁ A = castStageMat R (by rw [hk]) (uhfStepMatIter R k₂ A) := by
  subst hk
  exact (castStageMat_rfl R _).symm

theorem uhfStepMatIter_add (R : Type*) [Semiring R] {n : ℕ} (k d : ℕ) (A : UHFMatStage R n) :
    uhfStepMatIter R (k + d) A =
      castStageMat R (Nat.add_assoc n k d) (uhfStepMatIter R d (uhfStepMatIter R k A)) := by
  induction d with
  | zero =>
      ext i j
      simp [uhfStepMatIter]
  | succ d ih =>
      change uhfStepMat R (n + (k + d)) (uhfStepMatIter R (k + d) A) =
        castStageMat R (Nat.add_assoc n k (d + 1))
          (uhfStepMat R (n + k + d) (uhfStepMatIter R d (uhfStepMatIter R k A)))
      rw [ih, uhfStepMat_castStageMat]

theorem uhfStepMatIter_add_symm (R : Type*) [Semiring R] {n : ℕ} (k d : ℕ) (A : UHFMatStage R n) :
    uhfStepMatIter R d (uhfStepMatIter R k A) =
      castStageMat R (Nat.add_assoc n k d).symm (uhfStepMatIter R (k + d) A) := by
  rw [uhfStepMatIter_add, castStageMat_trans]
  exact (castStageMat_rfl R _).symm

/-- Directed-system transition ring homomorphisms `M_{2^i}(R) →+* M_{2^j}(R)` for `i ≤ j`. -/
def uhfStepMatTransition (R : Type*) [Semiring R] {i j : ℕ} (h : i ≤ j) :
    UHFMatStage R i →+* UHFMatStage R j :=
  (castStageMat R (Nat.add_sub_cancel' h)).comp (uhfStepMatIter R (j - i))

theorem uhfStepMatTransition_injective (R : Type*) [Semiring R] {i j : ℕ} (h : i ≤ j) :
    Function.Injective (uhfStepMatTransition R h) :=
  (castStageMat_injective R (Nat.add_sub_cancel' h)).comp (uhfStepMatIter_injective R (j - i))

theorem uhfStepMatTransition_succ (R : Type*) [Semiring R] (n : ℕ) (A : UHFMatStage R n) :
    uhfStepMatTransition R (Nat.le_succ n) A = uhfStepMat R n A := by
  have hd : n + 1 - n = 1 := by omega
  simp only [uhfStepMatTransition, RingHom.comp_apply]
  rw [uhfStepMatIter_congr R hd A, castStageMat_trans]
  simpa [uhfStepMatIter] using castStageMat_rfl R (uhfStepMat R n A)

theorem uhfStepMatTransition_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S)
    {i j : ℕ} (h : i ≤ j) (A : UHFMatStage R i) :
    (uhfStepMatTransition R h A).map φ = uhfStepMatTransition S h (A.map φ) := by
  simp only [uhfStepMatTransition, RingHom.comp_apply, castStageMat_map, uhfStepMatIter_map]

theorem uhfStepMatTransition_smul (R : Type*) [CommSemiring R] {i j : ℕ} (h : i ≤ j)
    (c : R) (A : UHFMatStage R i) :
    uhfStepMatTransition R h (c • A) = c • uhfStepMatTransition R h A := by
  simp only [uhfStepMatTransition, RingHom.comp_apply, uhfStepMatIter_smul, castStageMat_smul]

instance instDirectedSystemUHFMatStage (R : Type*) [Semiring R] :
    DirectedSystem (UHFMatStage R) (fun _ _ h => uhfStepMatTransition R h) where
  map_self i A := by
    simp only [uhfStepMatTransition, RingHom.comp_apply]
    rw [uhfStepMatIter_congr R (Nat.sub_self i) A, castStageMat_trans]
    exact castStageMat_rfl R A
  map_map {a b c} hab hbc A := by
    simp only [uhfStepMatTransition, RingHom.comp_apply]
    rw [uhfStepMatIter_castStageMat, uhfStepMatIter_add_symm, castStageMat_trans, castStageMat_trans]
    have hsum : (b - c) + (a - b) = a - c := by omega
    rw [uhfStepMatIter_congr R hsum A, castStageMat_trans]

/-- Noncommutative inductive colimit ring `varinjlim_n M_{2^n}(R)` via `DirectLimit`. -/
abbrev UHFMatDirectLimit (R : Type*) [Semiring R] :=
  DirectLimit (UHFMatStage R) (fun _ _ h => uhfStepMatTransition R h)

/-- Canonical stage embedding into `UHFMatDirectLimit R`. -/
noncomputable def uhfMatOf (R : Type*) [Semiring R] (n : ℕ) :
    UHFMatStage R n →+* UHFMatDirectLimit R :=
  DirectLimit.Ring.of (UHFMatStage R) (fun _ _ h => uhfStepMatTransition R h) n

theorem uhfMatOf_injective (R : Type*) [Semiring R] (n : ℕ) :
    Function.Injective (uhfMatOf R n) :=
  DirectLimit.mk_injective (fun _ _ h => uhfStepMatTransition R h)
    (fun _ _ h => uhfStepMatTransition_injective R h) n

theorem uhfStepMatTransition_commutes_evalRadixMatrix {i j : ℕ} (h : i ≤ j) (s B : ℕ)
    (A : Fin s → Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℤ) :
    uhfStepMatTransition ℝ h (evalRadixMatrix s B A) =
      evalRadixMatrix s B (fun k => uhfStepMatTransition ℤ h (A k)) := by
  unfold evalRadixMatrix
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uhfStepMatTransition_smul]
  congr 1
  change (uhfStepMatTransition ℝ h ((A k).map (Int.castRingHom ℝ))) =
    ((uhfStepMatTransition ℤ h (A k)).map (Int.castRingHom ℝ))
  exact (uhfStepMatTransition_map ℤ ℝ (Int.castRingHom ℝ) h (A k)).symm

/-- **Radix-Slice Direct-Limit Compatibility Theorem**:
evaluating `evalRadixMatrix` after an arbitrary AF stage transition `uhfStepMatTransition ℤ h`
maps to the identical element in `UHFMatDirectLimit ℝ`. -/
theorem uhfRadixDirectLimit_compatibility {i j : ℕ} (h : i ≤ j) (s B : ℕ)
    (A : Fin s → Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℤ) :
    uhfMatOf ℝ j (evalRadixMatrix s B (fun k => uhfStepMatTransition ℤ h (A k))) =
      uhfMatOf ℝ i (evalRadixMatrix s B A) := by
  rw [← uhfStepMatTransition_commutes_evalRadixMatrix h s B A]
  exact DirectLimit.Ring.of_f (G := UHFMatStage ℝ) (f := fun _ _ h' => uhfStepMatTransition ℝ h') h
    (evalRadixMatrix s B A)

/-- Joint precision-refinement (`zeroExtendSlices`) and AF block-doubling (`uhfStepMat`)
compatibility in `UHFMatDirectLimit ℝ`. -/
theorem uhfRadixDirectLimit_zeroExtend_compatibility (n s B : ℕ)
    (A : Fin s → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :
    uhfMatOf ℝ (n + 1)
        (evalRadixMatrix (s + 1) B (zeroExtendSlices (fun k => uhfStepMat ℤ n (A k)))) =
      uhfMatOf ℝ n (evalRadixMatrix s B A) := by
  rw [evalRadixMatrix_zeroExtendSlices, ← uhfStepMat_commutes_evalRadixMatrix,
    ← uhfStepMatTransition_succ]
  exact DirectLimit.Ring.of_f (G := UHFMatStage ℝ) (f := fun _ _ h' => uhfStepMatTransition ℝ h')
    (Nat.le_succ n) (evalRadixMatrix s B A)

/-- Compatibility of `evalRadixMatrix` with the complex $2^\infty$ UHF algebra `UHFAlg`
from `UHFColimitCStarCompletion`. -/
theorem uhfAlg_radix_compatibility (n s B : ℕ)
    (A : Fin s → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :
    toUHF (n + 1) ((evalRadixMatrix s B (fun k => uhfStepMat ℤ n (A k))).map Complex.ofReal) =
      toUHF n ((evalRadixMatrix s B A).map Complex.ofReal) := by
  rw [← uhfStepMat_commutes_evalRadixMatrix]
  change toUHF (n + 1) ((uhfStepMat ℝ n (evalRadixMatrix s B A)).map Complex.ofRealHom) =
    toUHF n ((evalRadixMatrix s B A).map Complex.ofReal)
  rw [uhfStepMat_map ℝ ℂ Complex.ofRealHom n, uhfStepMat_ℂ_eq_uhfStep]
  exact toUHF_uhfStep n ((evalRadixMatrix s B A).map Complex.ofReal)

/-- Noncommutativity of the polymorphic direct-limit ring `UHFMatDirectLimit R`
for every nontrivial semiring `R`. -/
theorem uhfMatDirectLimit_noncomm (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ x y : UHFMatDirectLimit R, x * y ≠ y * x := by
  let i₀ : Fin (2 ^ 1) := ⟨0, by decide⟩
  let i₁ : Fin (2 ^ 1) := ⟨1, by decide⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i₀, i₁] at hv
  let A : UHFMatStage R 1 := fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let B : UHFMatStage R 1 := fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hAB : (A * B) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [A, B, i₀, i₁]
    · intro k _ hki
      have hAi : A i₀ k = 0 := by simp [A, hki]
      rw [hAi, zero_mul]
    · simp
  have hBA : (B * A) i₀ i₀ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hBi : B i₀ k = 0 := by simp [B, hi]
    rw [hBi, zero_mul]
  refine ⟨uhfMatOf R 1 A, uhfMatOf R 1 B, ?_⟩
  intro heq
  rw [← map_mul, ← map_mul] at heq
  have hneq : A * B ≠ B * A := by
    intro hmat
    have h00 := congrArg (fun M : UHFMatStage R 1 => M i₀ i₀) hmat
    rw [hAB, hBA] at h00
    exact one_ne_zero h00
  exact hneq (uhfMatOf_injective R 1 heq)

end RadixAFColimitCompatibility

section CRTAndAFStepCoupling

/-- **CRT / AF Block-Doubling Intertwining**:
for coprime moduli `m` and `k`, `uhfStepMat (ZMod (m * k)) n` intertwines
`crtMatrixEquiv h` componentwise into `(uhfStepMat (ZMod m) n, uhfStepMat (ZMod k) n)`. -/
theorem uhfStepZMod_crtMatrixEquiv_comm {m k : ℕ} (h : m.Coprime k) (n : ℕ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod (m * k))) :
    crtMatrixEquiv h (uhfStepMat (ZMod (m * k)) n A) =
      (uhfStepMat (ZMod m) n (crtMatrixEquiv h A).1,
       uhfStepMat (ZMod k) n (crtMatrixEquiv h A).2) := by
  let e : ZMod (m * k) ≃+* ZMod m × ZMod k := ZMod.chineseRemainder h
  let φ₁ : ZMod (m * k) →+* ZMod m := (RingHom.fst (ZMod m) (ZMod k)).comp e.toRingHom
  let φ₂ : ZMod (m * k) →+* ZMod k := (RingHom.snd (ZMod m) (ZMod k)).comp e.toRingHom
  ext i j
  · change ((uhfStepMat (ZMod (m * k)) n A).map φ₁) i j =
      (uhfStepMat (ZMod m) n (A.map φ₁)) i j
    rw [uhfStepMat_map (ZMod (m * k)) (ZMod m) φ₁ n A]
  · change ((uhfStepMat (ZMod (m * k)) n A).map φ₂) i j =
      (uhfStepMat (ZMod k) n (A.map φ₂)) i j
    rw [uhfStepMat_map (ZMod (m * k)) (ZMod k) φ₂ n A]

/-- Exact Garner CRT recovery of block-doubled integer matrix products
`uhfStepMat ℤ n A * uhfStepMat ℤ n B = uhfStepMat ℤ n (A * B)`. -/
theorem uhfStepMat_garner_recovery (n : ℕ) (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)
    (i j : Fin (2 ^ (n + 1)))
    (hbound : 2 * |(uhfStepMat ℤ n A * uhfStepMat ℤ n B) i j| < (ms.prod : ℤ)) :
    symmetricCenter ms.prod
        (garnerReconstruct ms (ms.map fun m => ((uhfStepMat ℤ n A * uhfStepMat ℤ n B) i j) % (m : ℤ))) =
      (uhfStepMat ℤ n (A * B)) i j := by
  have hrec := ozaki_matrix_entry_garner_recovery ms hpos hpair (uhfStepMat ℤ n A) (uhfStepMat ℤ n B) i j hbound
  simpa only [← map_mul (uhfStepMat ℤ n)] using hrec

end CRTAndAFStepCoupling

end InfoGeometry.Canonical.OzakiMatrixRadixAFEmbedding