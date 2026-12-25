/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace NewtonSchurMetriplecticSingularities

open Matrix

section SchurComplementAndSingularity

def IsSymPosSemidef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  Mᵀ = M ∧ ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

def IsSymPosDef {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  Mᵀ = M ∧ ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)

theorem IsSymPosDef.toPosSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : IsSymPosDef M) : IsSymPosSemidef M :=
  ⟨hM.1, fun v => by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hM.2 v hv).le⟩

theorem IsSymPosDef.det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : IsSymPosDef M) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  have hpos := hM.2 v hv0
  rw [hv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem IsSymPosSemidef.add_smul_one_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSymPosSemidef M) {lam : ℝ} (hlam : 0 < lam) :
    IsSymPosDef (M + lam • (1 : Matrix n n ℝ)) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hM.1]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ v ⬝ᵥ (M *ᵥ v) := hM.2 v
    have hvv : 0 < v ⬝ᵥ v := by
      have hne : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      obtain ⟨i, hi⟩ := hne
      have hle : v i * v i ≤ ∑ j : n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
    have h2 : 0 < lam * (v ⬝ᵥ v) := mul_pos hlam hvv
    exact add_pos_of_nonneg_of_pos h1 h2

def schurComplement {m n : Type*} [Fintype m] [DecidableEq m]
    (Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  C - Bᵀ * Ainv * B

theorem schur_block_factorization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1) :
    let L := Matrix.fromBlocks (1 : Matrix m m ℝ) 0 (Bᵀ * Ainv) (1 : Matrix n n ℝ)
    let D := Matrix.fromBlocks A 0 0 (schurComplement Ainv B C)
    let U := Matrix.fromBlocks (1 : Matrix m m ℝ) (Ainv * B) 0 (1 : Matrix n n ℝ)
    L * D * U = Matrix.fromBlocks A B Bᵀ C := by
  intro L D U
  have hLD : L * D = Matrix.fromBlocks A 0 Bᵀ (schurComplement Ainv B C) := by
    dsimp [L, D]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul,
      Matrix.mul_assoc, hAL, Matrix.mul_one]
  rw [hLD]
  dsimp [U]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero,
    ← Matrix.mul_assoc A Ainv B, hAR, Matrix.one_mul, schurComplement]
  congr 1
  rw [Matrix.mul_assoc]
  abel

theorem schur_det_factorization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1) :
    (Matrix.fromBlocks A B Bᵀ C).det = A.det * (schurComplement Ainv B C).det := by
  rw [← schur_block_factorization A Ainv B C hAL hAR, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  simp only [Matrix.det_one, one_mul, mul_one]

theorem schur_singularity_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1) :
    (Matrix.fromBlocks A B Bᵀ C).det = 0 ↔ (schurComplement Ainv B C).det = 0 := by
  have hAdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hAL
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [schur_det_factorization A Ainv B C hAL hAR, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hAdet, fun h => Or.inr h⟩

theorem schur_quadratic_completion {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hAT : Aᵀ = A) (hAR : A * Ainv = 1)
    (x : m → ℝ) (y : n → ℝ) :
    let M := Matrix.fromBlocks A B Bᵀ C
    let S := schurComplement Ainv B C
    let z := x + Ainv *ᵥ (B *ᵥ y)
    Sum.elim x y ⬝ᵥ (M *ᵥ Sum.elim x y) = z ⬝ᵥ (A *ᵥ z) + y ⬝ᵥ (S *ᵥ y) := by
  intro M S z
  have hz_eq : A *ᵥ z = A *ᵥ x + B *ᵥ y := by
    dsimp [z]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec]
  have hS_eq : S *ᵥ y = C *ᵥ y - Bᵀ *ᵥ (Ainv *ᵥ (B *ᵥ y)) := by
    dsimp [S, schurComplement]
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hB_dot : x ⬝ᵥ (B *ᵥ y) = (Bᵀ *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hBT_dot : (Ainv *ᵥ (B *ᵥ y)) ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (Bᵀ *ᵥ (Ainv *ᵥ (B *ᵥ y))) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hM_mul : M *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (Bᵀ *ᵥ x + C *ᵥ y) := by
    ext (i | j)
    · simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
    · simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  have hLHS : Sum.elim x y ⬝ᵥ (M *ᵥ Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ y) + (y ⬝ᵥ (Bᵀ *ᵥ x) + y ⬝ᵥ (C *ᵥ y)) := by
    rw [hM_mul]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  have hAx_dot : (Ainv *ᵥ (B *ᵥ y)) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    have h1 : (Ainv *ᵥ (B *ᵥ y)) ⬝ᵥ (A *ᵥ x) = ((Ainv *ᵥ (B *ᵥ y)) ᵥ* A) ⬝ᵥ x :=
      Matrix.dotProduct_mulVec (Ainv *ᵥ (B *ᵥ y)) A x
    have h2 : (Ainv *ᵥ (B *ᵥ y)) ᵥ* A = Aᵀ *ᵥ (Ainv *ᵥ (B *ᵥ y)) :=
      (Matrix.mulVec_transpose A (Ainv *ᵥ (B *ᵥ y))).symm
    have h3 : A *ᵥ (Ainv *ᵥ (B *ᵥ y)) = B *ᵥ y := by
      rw [Matrix.mulVec_mulVec (B *ᵥ y) A Ainv, hAR, Matrix.one_mulVec]
    rw [h1, h2, hAT, h3, dotProduct_comm]
  have hRHS : z ⬝ᵥ (A *ᵥ z) + y ⬝ᵥ (S *ᵥ y) =
      x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (C *ᵥ y) := by
    dsimp [z]
    rw [hz_eq, add_dotProduct, dotProduct_add, dotProduct_add, hS_eq, dotProduct_sub,
      hAx_dot, ← hBT_dot]
    ring
  rw [hLHS, hRHS, hB_dot, dotProduct_comm y (Bᵀ *ᵥ x)]
  ring

theorem schur_stiffness_infimum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (hA : IsSymPosSemidef A) (hAR : A * Ainv = 1)
    (x : m → ℝ) (y : n → ℝ) :
    let M := Matrix.fromBlocks A B Bᵀ C
    let S := schurComplement Ainv B C
    y ⬝ᵥ (S *ᵥ y) ≤ Sum.elim x y ⬝ᵥ (M *ᵥ Sum.elim x y) ∧
      Sum.elim (-(Ainv *ᵥ (B *ᵥ y))) y ⬝ᵥ (M *ᵥ Sum.elim (-(Ainv *ᵥ (B *ᵥ y))) y) =
        y ⬝ᵥ (S *ᵥ y) := by
  intro M S
  have h1 := schur_quadratic_completion A Ainv B C hA.1 hAR x y
  have h2 := schur_quadratic_completion A Ainv B C hA.1 hAR (-(Ainv *ᵥ (B *ᵥ y))) y
  simp only [neg_add_cancel, zero_dotProduct, zero_add] at h2
  refine ⟨?_, h2⟩
  rw [h1]
  exact le_add_of_nonneg_left (hA.2 (x + Ainv *ᵥ (B *ᵥ y)))

theorem schur_block_inverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A Ainv : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ)
    (Sinv : Matrix n n ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1)
    (hSL : Sinv * schurComplement Ainv B C = 1)
    (hSR : schurComplement Ainv B C * Sinv = 1) :
    let M := Matrix.fromBlocks A B Bᵀ C
    let Minv := Matrix.fromBlocks
      (Ainv + Ainv * B * Sinv * Bᵀ * Ainv)
      (-(Ainv * B * Sinv))
      (-(Sinv * Bᵀ * Ainv))
      Sinv
    M * Minv = 1 ∧ Minv * M = 1 := by
  intro M Minv
  set S := schurComplement Ainv B C with hS_def
  have hC : C = S + Bᵀ * Ainv * B := by
    rw [hS_def, schurComplement, sub_add_cancel]
  constructor
  · dsimp [M, Minv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.mul_neg]
      have hterm : A * (Ainv * B * Sinv * Bᵀ * Ainv) = B * (Sinv * Bᵀ * Ainv) := by
        calc A * (Ainv * B * Sinv * Bᵀ * Ainv)
            = (A * Ainv) * (B * Sinv * Bᵀ * Ainv) := by
                simp only [Matrix.mul_assoc]
          _ = B * (Sinv * Bᵀ * Ainv) := by
                rw [hAR, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      rw [hAR, hterm, add_neg_cancel_right]
    · rw [Matrix.mul_neg]
      have hterm : A * (Ainv * B * Sinv) = B * Sinv := by
        calc A * (Ainv * B * Sinv)
            = (A * Ainv) * (B * Sinv) := by simp only [Matrix.mul_assoc]
          _ = B * Sinv := by rw [hAR, Matrix.one_mul]
      rw [hterm, neg_add_cancel]
    · rw [hC, Matrix.mul_add, Matrix.mul_neg, Matrix.add_mul]
      have h1 : Bᵀ * (Ainv * B * Sinv * Bᵀ * Ainv) = Bᵀ * Ainv * B * (Sinv * Bᵀ * Ainv) := by
        simp only [Matrix.mul_assoc]
      have h2 : S * (Sinv * Bᵀ * Ainv) = Bᵀ * Ainv := by
        calc S * (Sinv * Bᵀ * Ainv)
            = (S * Sinv) * (Bᵀ * Ainv) := by simp only [Matrix.mul_assoc]
          _ = Bᵀ * Ainv := by rw [hSR, Matrix.one_mul]
      rw [h1, h2, add_neg_cancel]
    · rw [hC, Matrix.mul_neg, Matrix.add_mul]
      have h1 : Bᵀ * (Ainv * B * Sinv) = Bᵀ * Ainv * B * Sinv := by
        simp only [Matrix.mul_assoc]
      rw [h1, hSR, add_comm (-(Bᵀ * Ainv * B * Sinv)), add_assoc,
        add_neg_cancel, add_zero]
  · dsimp [M, Minv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.add_mul, Matrix.neg_mul]
      have hterm : Ainv * B * Sinv * Bᵀ * Ainv * A = Ainv * B * Sinv * Bᵀ := by
        calc Ainv * B * Sinv * Bᵀ * Ainv * A
            = Ainv * B * Sinv * Bᵀ * (Ainv * A) := by simp only [Matrix.mul_assoc]
          _ = Ainv * B * Sinv * Bᵀ := by rw [hAL, Matrix.mul_one]
      rw [hAL, hterm, add_neg_cancel_right]
    · rw [hC, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add]
      have h1 : Ainv * B * Sinv * Bᵀ * Ainv * B = Ainv * B * Sinv * (Bᵀ * Ainv * B) := by
        simp only [Matrix.mul_assoc]
      have h2 : Ainv * B * Sinv * S = Ainv * B := by
        calc Ainv * B * Sinv * S
            = Ainv * B * (Sinv * S) := by simp only [Matrix.mul_assoc]
          _ = Ainv * B := by rw [hSL, Matrix.mul_one]
      rw [h1, neg_add, h2, add_comm (-(Ainv * B)), add_assoc,
        add_neg_cancel_left, add_neg_cancel]
    · rw [Matrix.neg_mul]
      have hterm : Sinv * Bᵀ * Ainv * A = Sinv * Bᵀ := by
        calc Sinv * Bᵀ * Ainv * A
            = Sinv * Bᵀ * (Ainv * A) := by simp only [Matrix.mul_assoc]
          _ = Sinv * Bᵀ := by rw [hAL, Matrix.mul_one]
      rw [hterm, neg_add_cancel]
    · rw [hC, Matrix.neg_mul, Matrix.mul_add]
      have h1 : Sinv * Bᵀ * Ainv * B = Sinv * (Bᵀ * Ainv * B) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hSL, add_comm (-(Sinv * (Bᵀ * Ainv * B))), add_assoc,
        add_neg_cancel, add_zero]

end SchurComplementAndSingularity

section DikinBarrierAndLogGeodesic

def dikinBarrier (x : ℝ) : ℝ :=
  -Real.log x

def dikinStiffness (x : ℝ) : ℝ :=
  x⁻¹ ^ 2

def dikinNorm (x dx : ℝ) : ℝ :=
  dx ^ 2 * dikinStiffness x

theorem dikinBarrier_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt dikinBarrier (-x⁻¹) x :=
  (Real.hasDerivAt_log hx.ne').neg

theorem dikinBarrier_secondDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -t⁻¹) (dikinStiffness x) x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv hx.ne'
  convert hinv.neg using 1
  unfold dikinStiffness
  rw [neg_neg, inv_pow]

theorem dikinStiffness_tendsto_atTop :
    Filter.Tendsto dikinStiffness (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hsq : Filter.Tendsto (fun y : ℝ => y ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  exact hsq.comp hinv

theorem dikin_ellipsoid_subset_pos {x dx : ℝ} (hx : 0 < x) (hd : dikinNorm x dx < 1) :
    0 < x + dx := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hdx2 : dx ^ 2 < x ^ 2 := by
    unfold dikinNorm dikinStiffness at hd
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one hx2] at hd
    exact hd
  nlinarith

theorem dikin_newton_step_eq {x : ℝ} (hx : x ≠ 0) :
    -(dikinStiffness x)⁻¹ * (-x⁻¹) = x := by
  unfold dikinStiffness
  rw [inv_pow, inv_inv, neg_mul_neg, sq, mul_assoc, mul_inv_cancel₀ hx, mul_one]

theorem damped_dikin_step_stays_positive {x α : ℝ} (hx : 0 < x) (hα0 : -1 < α) (hα1 : α < 1) :
    dikinNorm x (α * x) < 1 ∧ 0 < x + α * x := by
  have hnorm : dikinNorm x (α * x) = α ^ 2 := by
    unfold dikinNorm dikinStiffness
    rw [inv_pow]
    field_simp [hx.ne']
  have hlt : α ^ 2 < 1 := by nlinarith [hα0, hα1]
  rw [← hnorm] at hlt
  exact ⟨hlt, dikin_ellipsoid_subset_pos hx hlt⟩

theorem log_reparam_removes_barrier_singularity (u du : ℝ) :
    dikinNorm (Real.exp u) (Real.exp u * du) = du ^ 2 := by
  unfold dikinNorm dikinStiffness
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  rw [inv_pow]
  field_simp [hexp]

theorem matrix_dikin_ellipsoid_posDef {n : Type*} [Fintype n]
    {A H : Matrix n n ℝ} (hA : IsSymPosDef A) (hHT : Hᵀ = H)
    (hdikin : ∀ v : n → ℝ, v ≠ 0 → |v ⬝ᵥ (H *ᵥ v)| < v ⬝ᵥ (A *ᵥ v)) :
    IsSymPosDef (A + H) := by
  refine ⟨by rw [Matrix.transpose_add, hA.1, hHT], fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  have h := (abs_lt.mp (hdikin v hv)).1
  have hlt := add_lt_add_right h (v ⬝ᵥ (A *ᵥ v))
  simpa [add_comm] using hlt

end DikinBarrierAndLogGeodesic

section FisherMetricHeatCapacityAndLegendre

def partitionFn {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin m, Real.exp (-θ * E i)

def logPartitionFn {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) : ℝ :=
  Real.log (partitionFn E θ)

def gibbsProb {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) (i : Fin m) : ℝ :=
  Real.exp (-θ * E i) / partitionFn E θ

def gibbsExpectation {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) (f : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, gibbsProb E θ i * f i

def gibbsVariance {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin m, gibbsProb E θ i * (E i - gibbsExpectation E θ E) ^ 2

theorem partitionFn_pos {m : ℕ} (hm : 0 < m) (E : Fin m → ℝ) (θ : ℝ) :
    0 < partitionFn E θ := by
  unfold partitionFn
  let i0 : Fin m := ⟨0, hm⟩
  have hle : Real.exp (-θ * E i0) ≤ ∑ j : Fin m, Real.exp (-θ * E j) :=
    Finset.single_le_sum (f := fun j : Fin m => Real.exp (-θ * E j))
      (fun j _ => (Real.exp_pos (-θ * E j)).le) (Finset.mem_univ i0)
  exact lt_of_lt_of_le (Real.exp_pos (-θ * E i0)) hle

theorem gibbsProb_pos {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) (i : Fin m) (hm : 0 < m) :
    0 < gibbsProb E θ i :=
  div_pos (Real.exp_pos (-θ * E i)) (partitionFn_pos hm E θ)

theorem gibbsProb_sum_one {m : ℕ} (hm : 0 < m) (E : Fin m → ℝ) (θ : ℝ) :
    ∑ i : Fin m, gibbsProb E θ i = 1 := by
  have hZ := (partitionFn_pos hm E θ).ne'
  simp only [gibbsProb, ← Finset.sum_div]
  exact div_self hZ

theorem partitionFn_hasDerivAt {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) :
    HasDerivAt (partitionFn E) (-(∑ i : Fin m, E i * Real.exp (-θ * E i))) θ := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t : ℝ => Real.exp (-t * E i)) (-E i * Real.exp (-θ * E i)) θ := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => -t * E i) (-E i) θ := by
      simpa using ((hasDerivAt_id θ).neg.mul_const (E i))
    simpa [mul_comm] using hlin.exp
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hterm i
  exact hsum.congr_deriv (by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_mul _ _)

theorem logPartitionFn_hasDerivAt {m : ℕ} (hm : 0 < m) (E : Fin m → ℝ) (θ : ℝ) :
    HasDerivAt (logPartitionFn E) (-gibbsExpectation E θ E) θ := by
  have hZ := partitionFn_hasDerivAt E θ
  have hZpos := (partitionFn_pos hm E θ).ne'
  have hlog := hZ.log hZpos
  exact hlog.congr_deriv (by
    simp only [gibbsExpectation, gibbsProb, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [neg_div]
    have hswap : (∑ i : Fin m, Real.exp (-θ * E i) * E i) =
        ∑ i : Fin m, E i * Real.exp (-θ * E i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hswap])

theorem gibbsExpectation_hasDerivAt {m : ℕ} (hm : 0 < m) (E : Fin m → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => gibbsExpectation E t E) (-gibbsVariance E θ) θ := by
  have hZpos := partitionFn_pos hm E θ
  have hZ := partitionFn_hasDerivAt E θ
  have hnum : HasDerivAt (fun t => ∑ i : Fin m, Real.exp (-t * E i) * E i)
      (-(∑ i : Fin m, E i ^ 2 * Real.exp (-θ * E i))) θ := by
    have hterm : ∀ i : Fin m,
        HasDerivAt (fun t => Real.exp (-t * E i) * E i)
          (-(E i ^ 2 * Real.exp (-θ * E i))) θ := by
      intro i
      have hlin : HasDerivAt (fun t : ℝ => -t * E i) (-E i) θ := by
        simpa using ((hasDerivAt_id θ).neg.mul_const (E i))
      have hexp := (hlin.exp).mul_const (E i)
      convert hexp using 1
      ring
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hterm i
    simpa [Finset.sum_neg_distrib] using hsum
  have hdiv := hnum.div hZ hZpos.ne'
  have heq : (fun t => gibbsExpectation E t E) =
      fun t => (∑ i : Fin m, Real.exp (-t * E i) * E i) / partitionFn E t := by
    funext t
    simp only [gibbsExpectation, gibbsProb, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [heq]
  refine hdiv.congr_deriv ?_
  have hvar : gibbsVariance E θ =
      (∑ i : Fin m, E i ^ 2 * Real.exp (-θ * E i)) / partitionFn E θ -
        (gibbsExpectation E θ E) ^ 2 := by
    unfold gibbsVariance
    have hexp : ∀ i : Fin m,
        gibbsProb E θ i * (E i - gibbsExpectation E θ E) ^ 2 =
          gibbsProb E θ i * E i ^ 2 -
            2 * gibbsExpectation E θ E * (gibbsProb E θ i * E i) +
            (gibbsExpectation E θ E) ^ 2 * gibbsProb E θ i := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      gibbsProb_sum_one hm E θ, mul_one]
    have hE : (∑ i : Fin m, gibbsProb E θ i * E i) = gibbsExpectation E θ E := rfl
    have hE2 : (∑ i : Fin m, gibbsProb E θ i * E i ^ 2) =
        (∑ i : Fin m, E i ^ 2 * Real.exp (-θ * E i)) / partitionFn E θ := by
      simp only [gibbsProb, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hE, hE2]
    ring
  rw [hvar]
  have hE : gibbsExpectation E θ E = (∑ i : Fin m, E i * Real.exp (-θ * E i)) / partitionFn E θ := by
    simp only [gibbsExpectation, gibbsProb, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hE]
  have hswap : (∑ i : Fin m, Real.exp (-θ * E i) * E i) =
      ∑ i : Fin m, E i * Real.exp (-θ * E i) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hswap2 : (∑ i : Fin m, E i ^ 2 * Real.exp (-(E i * θ))) =
      ∑ i : Fin m, E i ^ 2 * Real.exp (-(θ * E i)) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_comm (E i) θ]
  rw [hswap]
  field_simp [hZpos.ne']
  rw [hswap2]
  ring

def fisherMetric {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin m, gibbsProb E θ i * (-E i + gibbsExpectation E θ E) ^ 2

theorem fisherMetric_eq_variance {m : ℕ} (E : Fin m → ℝ) (θ : ℝ) :
    fisherMetric E θ = gibbsVariance E θ := by
  unfold fisherMetric gibbsVariance
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def heatCapacity {m : ℕ} (E : Fin m → ℝ) (β : ℝ) : ℝ :=
  β ^ 2 * gibbsVariance E β

theorem heatCapacity_eq_beta_sq_fisher {m : ℕ} (E : Fin m → ℝ) (β : ℝ) :
    heatCapacity E β = β ^ 2 * fisherMetric E β := by
  rw [heatCapacity, fisherMetric_eq_variance]

theorem fisherMetric_zero_iff_constant_energy {m : ℕ} (hm : 0 < m) (E : Fin m → ℝ) (θ : ℝ) :
    fisherMetric E θ = 0 ↔ ∀ i : Fin m, E i = gibbsExpectation E θ E := by
  rw [fisherMetric_eq_variance, gibbsVariance]
  have hnonneg : ∀ i : Fin m, 0 ≤ gibbsProb E θ i * (E i - gibbsExpectation E θ E) ^ 2 :=
    fun i => mul_nonneg (gibbsProb_pos E θ i hm).le (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)]
  constructor
  · intro h i
    have h0 := h i (Finset.mem_univ i)
    have hp := (gibbsProb_pos E θ i hm).ne'
    have hsq : (E i - gibbsExpectation E θ E) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    rw [h i, sub_self, sq, mul_zero, mul_zero]

theorem legendre_secondDeriv_inv {f' fstar' : ℝ → ℝ} {θ η g gstar : ℝ}
    (hf : HasDerivAt f' g θ) (hfstar : HasDerivAt fstar' gstar η)
    (hη : f' θ = η) (hinv : ∀ x, fstar' (f' x) = x) :
    gstar * g = 1 := by
  have hcomp : HasDerivAt (fun x => fstar' (f' x)) (gstar * g) θ :=
    (hη.symm ▸ hfstar).comp θ hf
  have hid : HasDerivAt (fun x : ℝ => x) 1 θ := hasDerivAt_id θ
  have hcomp' : HasDerivAt (fun x : ℝ => x) (gstar * g) θ := by
    simpa [funext hinv] using hcomp
  exact hcomp'.unique hid

theorem damped_newton_strict_descent {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsSymPosSemidef M) {lam : ℝ} (hlam : 0 < lam)
    {grad : n → ℝ} (hgrad : grad ≠ 0) :
    let H := M + lam • (1 : Matrix n n ℝ)
    let d := -(H⁻¹ *ᵥ grad)
    H.det ≠ 0 ∧ grad ⬝ᵥ d < 0 := by
  intro H d
  have hH : IsSymPosDef H := hM.add_smul_one_posDef hlam
  have hdet : H.det ≠ 0 := hH.det_ne_zero
  have hHR : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hdet)
  have hHinvg_ne : H⁻¹ *ᵥ grad ≠ 0 := by
    intro h0
    apply hgrad
    calc grad = (1 : Matrix n n ℝ) *ᵥ grad := (Matrix.one_mulVec grad).symm
      _ = (H * H⁻¹) *ᵥ grad := by rw [hHR]
      _ = H *ᵥ (H⁻¹ *ᵥ grad) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos : 0 < (H⁻¹ *ᵥ grad) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ grad)) := hH.2 _ hHinvg_ne
  rw [Matrix.mulVec_mulVec, hHR, Matrix.one_mulVec, dotProduct_comm] at hpos
  refine ⟨hdet, ?_⟩
  dsimp [d]
  rw [dotProduct_neg]
  linarith

def IsDrazinInverse {A : Type*} [Monoid A] (M D : A) (k : ℕ) : Prop :=
  M * D = D * M ∧ D * M * D = D ∧ M ^ (k + 1) * D = M ^ k

theorem drazin_newton_core_projection {n : Type*} [Fintype n] [DecidableEq n]
    (M D : Matrix n n ℝ) (k : ℕ) (hMD : IsDrazinInverse M D k) (grad : n → ℝ) :
    let Pcore := M * D
    let Pshell := 1 - M * D
    let d := -(D *ᵥ grad)
    M *ᵥ d = -(Pcore *ᵥ grad) ∧ Pshell *ᵥ d = 0 := by
  intro Pcore Pshell d
  have hP : Pshell * D = 0 := by
    dsimp [Pshell]
    rw [Matrix.sub_mul, Matrix.one_mul, hMD.1, hMD.2.1, sub_self]
  constructor
  · dsimp [d, Pcore]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  · dsimp [d]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hP, Matrix.zero_mulVec, neg_zero]

end FisherMetricHeatCapacityAndLegendre

section MetriplecticDynamicsAndConversionAnomaly

structure MetriplecticSystem (n : ℕ) where
  J : Matrix (Fin n) (Fin n) ℝ
  M : Matrix (Fin n) (Fin n) ℝ
  dH : Fin n → ℝ
  dS : Fin n → ℝ
  hJ : Jᵀ = -J
  hM : IsSymPosSemidef M
  hJS : J *ᵥ dS = 0
  hMH : M *ᵥ dH = 0

def sampleMetriplecticSystem : MetriplecticSystem 2 :=
  ⟨0, 0, 0, 0, by simp, ⟨by simp, fun _ => by simp⟩, by simp, by simp⟩

instance (n : ℕ) : Inhabited (MetriplecticSystem n) :=
  ⟨⟨0, 0, 0, 0, by simp, ⟨by simp, fun _ => by simp⟩, by simp, by simp⟩⟩

def MetriplecticSystem.flow {n : ℕ} (G : MetriplecticSystem n) : Fin n → ℝ :=
  G.J *ᵥ G.dH + G.M *ᵥ G.dS

private theorem real_eq_zero_of_eq_neg (r : ℝ) (h : r = -r) : r = 0 :=
  eq_zero_of_neg_eq h.symm

private theorem real_mul_reassoc (a b c d : ℝ) : a * (b * c * d) = a * b * (d * c) := by
  ring

private theorem skew_dot_self_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Jᵀ = -J) (v : Fin n → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hJ, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (J *ᵥ v) v] at h1
  exact real_eq_zero_of_eq_neg (v ⬝ᵥ (J *ᵥ v)) h1

theorem metriplectic_first_law {n : ℕ} (G : MetriplecticSystem n) :
    G.dH ⬝ᵥ G.flow = 0 := by
  unfold MetriplecticSystem.flow
  rw [dotProduct_add, skew_dot_self_zero G.hJ G.dH, zero_add]
  have hsym : G.dH ⬝ᵥ (G.M *ᵥ G.dS) = G.dS ⬝ᵥ (G.M *ᵥ G.dH) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.hM.1, dotProduct_comm]
  rw [hsym, G.hMH, dotProduct_zero]

theorem metriplectic_second_law {n : ℕ} (G : MetriplecticSystem n) :
    0 ≤ G.dS ⬝ᵥ G.flow := by
  unfold MetriplecticSystem.flow
  have hrev : G.dS ⬝ᵥ (G.J *ᵥ G.dH) = 0 := by
    have h1 : G.dS ⬝ᵥ (G.J *ᵥ G.dH) = -(G.dH ⬝ᵥ (G.J *ᵥ G.dS)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.hJ,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [h1, G.hJS, dotProduct_zero, neg_zero]
  rw [dotProduct_add, hrev, zero_add]
  exact G.hM.2 G.dS

def energyOrthogonalMetric {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (dH : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  G - (1 / (dH ⬝ᵥ (G *ᵥ dH))) • Matrix.vecMulVec (G *ᵥ dH) (G *ᵥ dH)

theorem energyOrthogonalMetric_symm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hGT : Gᵀ = G) (dH : Fin n → ℝ) :
    (energyOrthogonalMetric G dH)ᵀ = energyOrthogonalMetric G dH := by
  unfold energyOrthogonalMetric
  rw [Matrix.transpose_sub, Matrix.transpose_smul, hGT]
  congr 2
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem energyOrthogonalMetric_degenerate {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsSymPosDef G) {dH : Fin n → ℝ} (hdH : dH ≠ 0) :
    energyOrthogonalMetric G dH *ᵥ dH = 0 := by
  have hden : dH ⬝ᵥ (G *ᵥ dH) ≠ 0 := (hG.2 dH hdH).ne'
  unfold energyOrthogonalMetric
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hvec : Matrix.vecMulVec (G *ᵥ dH) (G *ᵥ dH) *ᵥ dH =
      (dH ⬝ᵥ (G *ᵥ dH)) • (G *ᵥ dH) := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    calc ∑ j : Fin n, (∑ k, G i k * dH k) * (∑ k, G j k * dH k) * dH j
        = (∑ k, G i k * dH k) * ∑ j : Fin n, dH j * (∑ k, G j k * dH k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, dH j * (∑ k, G j k * dH k) * (∑ k, G i k * dH k) := by
            rw [mul_comm, Finset.sum_mul]
  rw [hvec, smul_smul, one_div_mul_cancel hden, one_smul, sub_self]

theorem energyOrthogonalMetric_posSemidef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsSymPosDef G) {dH : Fin n → ℝ} (hdH : dH ≠ 0) :
    IsSymPosSemidef (energyOrthogonalMetric G dH) := by
  refine ⟨energyOrthogonalMetric_symm hG.1 dH, fun v => ?_⟩
  have hden : 0 < dH ⬝ᵥ (G *ᵥ dH) := hG.2 dH hdH
  have hcs : (v ⬝ᵥ (G *ᵥ dH)) ^ 2 ≤ (dH ⬝ᵥ (G *ᵥ dH)) * (v ⬝ᵥ (G *ᵥ v)) := by
    let t : ℝ := v ⬝ᵥ (G *ᵥ dH) / (dH ⬝ᵥ (G *ᵥ dH))
    have hnn : 0 ≤ (v - t • dH) ⬝ᵥ (G *ᵥ (v - t • dH)) :=
      hG.toPosSemidef.2 (v - t • dH)
    have hsym : dH ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ dH) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.1, dotProduct_comm]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym] at hnn
    have hpoly : 0 ≤ v ⬝ᵥ (G *ᵥ v) - 2 * t * (v ⬝ᵥ (G *ᵥ dH)) + t ^ 2 * (dH ⬝ᵥ (G *ᵥ dH)) := by
      linarith
    have hclear : 0 ≤ (v ⬝ᵥ (G *ᵥ v) * (dH ⬝ᵥ (G *ᵥ dH)) - (v ⬝ᵥ (G *ᵥ dH)) ^ 2) /
        (dH ⬝ᵥ (G *ᵥ dH)) := by
      have heq : (v ⬝ᵥ (G *ᵥ v) * (dH ⬝ᵥ (G *ᵥ dH)) - (v ⬝ᵥ (G *ᵥ dH)) ^ 2) /
            (dH ⬝ᵥ (G *ᵥ dH)) =
          v ⬝ᵥ (G *ᵥ v) - 2 * t * (v ⬝ᵥ (G *ᵥ dH)) + t ^ 2 * (dH ⬝ᵥ (G *ᵥ dH)) := by
        dsimp [t]
        field_simp [hden.ne']
        ring
      rw [heq]
      exact hpoly
    have hmul := mul_nonneg hclear hden.le
    rw [div_mul_cancel₀ _ hden.ne', mul_comm (v ⬝ᵥ (G *ᵥ v))] at hmul
    exact sub_nonneg.mp hmul
  have hquad : v ⬝ᵥ (energyOrthogonalMetric G dH *ᵥ v) =
      v ⬝ᵥ (G *ᵥ v) - (v ⬝ᵥ (G *ᵥ dH)) ^ 2 / (dH ⬝ᵥ (G *ᵥ dH)) := by
    unfold energyOrthogonalMetric
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hvv : v ⬝ᵥ (Matrix.vecMulVec (G *ᵥ dH) (G *ᵥ dH) *ᵥ v) = (v ⬝ᵥ (G *ᵥ dH)) ^ 2 := by
      rw [sq]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ =>
        real_mul_reassoc (v i) ((G *ᵥ dH) i) ((G *ᵥ dH) j) (v j)
    rw [hvv, one_div_mul_eq_div]
  rw [hquad, sub_nonneg, div_le_iff₀ hden, mul_comm]
  exact hcs

theorem energyOrthogonalMetric_det_zero {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsSymPosDef G) {dH : Fin n → ℝ} (hdH : dH ≠ 0) :
    (energyOrthogonalMetric G dH).det = 0 :=
  (Matrix.exists_mulVec_eq_zero_iff (M := energyOrthogonalMetric G dH)).mp
    ⟨dH, hdH, energyOrthogonalMetric_degenerate hG hdH⟩

theorem metriplectic_equilibrium_entropy_freeze {n : ℕ} (G : MetriplecticSystem n)
    (lam : ℝ) (heq : G.dS = lam • G.dH) :
    G.M *ᵥ G.dS = 0 ∧ G.dS ⬝ᵥ G.flow = 0 := by
  have hMS : G.M *ᵥ G.dS = 0 := by
    rw [heq, Matrix.mulVec_smul, G.hMH, smul_zero]
  refine ⟨hMS, ?_⟩
  have hrev : G.dS ⬝ᵥ (G.J *ᵥ G.dH) = 0 := by
    have h1 : G.dS ⬝ᵥ (G.J *ᵥ G.dH) = -(G.dH ⬝ᵥ (G.J *ᵥ G.dS)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.hJ,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [h1, G.hJS, dotProduct_zero, neg_zero]
  unfold MetriplecticSystem.flow
  rw [dotProduct_add, hrev, hMS, dotProduct_zero, add_zero]

theorem metriplectic_conversion_anomaly {n : ℕ}
    (J M : Matrix (Fin n) (Fin n) ℝ) (hJ : Jᵀ = -J) (hM : Mᵀ = M)
    (dH dS : Fin n → ℝ) :
    let δH := M *ᵥ dH
    let δS := J *ᵥ dS
    let flow := J *ᵥ dH + M *ᵥ dS
    dH ⬝ᵥ flow = δH ⬝ᵥ dS ∧
      dS ⬝ᵥ flow = dS ⬝ᵥ (M *ᵥ dS) - δS ⬝ᵥ dH := by
  intro δH δS flow
  have hsymM : dH ⬝ᵥ (M *ᵥ dS) = (M *ᵥ dH) ⬝ᵥ dS := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
  have hskewJ : dS ⬝ᵥ (J *ᵥ dH) = -((J *ᵥ dS) ⬝ᵥ dH) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ,
      Matrix.neg_mulVec, neg_dotProduct]
  refine ⟨?_, ?_⟩
  · dsimp [flow, δH]
    rw [dotProduct_add, skew_dot_self_zero hJ dH, zero_add, hsymM]
  · dsimp [flow, δS]
    rw [dotProduct_add, hskewJ, add_comm, sub_eq_add_neg]

private theorem discrete_euler_scalar_eq (a b h : ℝ) :
    (1 / 2 : ℝ) * (a + h * 0 + (h * 0 + h * (h * b))) - (1 / 2 : ℝ) * a =
      (h ^ 2 / 2) * b := by
  ring

theorem discrete_euler_energy_anomaly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (z v : Fin n → ℝ) (h : ℝ)
    (htan : (A *ᵥ z) ⬝ᵥ v = 0) :
    let H := fun w : Fin n → ℝ => (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w))
    H (z + h • v) - H z = (h ^ 2 / 2) * (v ⬝ᵥ (A *ᵥ v)) := by
  intro H
  have hsym : v ⬝ᵥ (A *ᵥ z) = (A *ᵥ z) ⬝ᵥ v := dotProduct_comm _ _
  have hsym2 : z ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  dsimp [H]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, hsym2, hsym, htan]
  exact discrete_euler_scalar_eq (z ⬝ᵥ (A *ᵥ z)) (v ⬝ᵥ (A *ᵥ v)) h

theorem discrete_gradient_exact_conservation {n : ℕ}
    (H S : (Fin n → ℝ) → ℝ)
    (J M : Matrix (Fin n) (Fin n) ℝ) (hJ : Jᵀ = -J) (hM : IsSymPosSemidef M)
    (z z' dHbar dSbar : Fin n → ℝ)
    (hstep : z' - z = J *ᵥ dHbar + M *ᵥ dSbar)
    (hH_dg : H z' - H z = dHbar ⬝ᵥ (z' - z))
    (hS_dg : S z' - S z = dSbar ⬝ᵥ (z' - z))
    (hJS : J *ᵥ dSbar = 0)
    (hMH : M *ᵥ dHbar = 0) :
    H z' = H z ∧ 0 ≤ S z' - S z := by
  let G : MetriplecticSystem n := ⟨J, M, dHbar, dSbar, hJ, hM, hJS, hMH⟩
  have hflow : z' - z = G.flow := hstep
  have h1 : H z' - H z = 0 := by
    rw [hH_dg, hflow]
    exact metriplectic_first_law G
  have h2 : 0 ≤ S z' - S z := by
    rw [hS_dg, hflow]
    exact metriplectic_second_law G
  exact ⟨sub_eq_zero.mp h1, h2⟩

end MetriplecticDynamicsAndConversionAnomaly

end NewtonSchurMetriplecticSingularities
