/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical
import InfoGeometry.Orthogonal.O55D5RootMultigrading
import InfoGeometry.Orthogonal.O55ContactHeisenberg

set_option autoImplicit false

/-!
# Split-Orthogonal `so(N,N)` Killing Form, Nilradical Isotropy, and `so(5,5)` 5-Grading

This module formalizes Pillar 2 & Pillar 4 on top of the existing owners
`InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical`,
`InfoGeometry.Orthogonal.O55D5RootMultigrading`, and
`InfoGeometry.Orthogonal.O55ContactHeisenberg` (without duplicating them):

1. **General `so(N,N)` Split-Orthogonal Lie Algebra & Nilradical Isotropy**:
   Defines `etaSplit N` and the split-orthogonal Lie subalgebra `splitOrthogonalLieN N`
   in `Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ`, proves `ad`-invariance of the scaled trace
   bilinear form `(2 * N - 2 : ℝ) * Tr(X * Y)` (`split_orthogonal_trace_form_invariant`),
   and instantiates `GradedKillingIsotropyAndNilradical.positive_nilradical_killing_isotropic`
   directly to prove that every positive-grade `k`-step nilradical of `so(N,N)` is totally
   Killing-isotropic (`split_orthogonal_positive_nilradical_isotropic`).
2. **Concrete `so(2,2)` (`N = 2`) Killing Matrix & Signature `(4, 2)` Witness**:
   Constructs the explicit 6D basis `so22Basis : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ`, its
   `6 × 6` adjoint representation `so22AdMatrix`, verifies the exact Killing identity
   `Tr(ad(eᵢ) * ad(eⱼ)) = 2 * Tr(eᵢ * eⱼ)` for all `i, j : Fin 6`, verifies the Killing
   signature `(4, 2)` (`4` positive, `2` negative eigenvalues), and constructs an explicit
   2D positive-grade nilradical with identically zero Killing form.
3. **`so(5,5)` 5-Grading `{-2: 1, -1: 12, 0: 19, +1: 12, +2: 1}` & `[g₊₁, g₊₁] = g₊₂`**:
   Reuses `O55D5.d5_multigrading_packet` and `O55Contact.positiveOne_bracket` /
   `positiveOne_bracket_scalar`, proving `o55_grade_plus_two_ne_zero` and explicit
   non-vanishing / surjectivity of the `[g₊₁, g₊₁] → g₊₂` Heisenberg bracket.
4. **Closed T16 Non-Commutativity Witnesses**:
   Provides closed witnesses on `Matrix (Fin 4) (Fin 4) ℝ` and `Matrix (Fin 6) (Fin 6) ℝ`.
-/

namespace InfoGeometry.FiniteDimAudit.SplitOrthogonalKillingFiveGrading

open scoped BigOperators Matrix
open InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical
open InfoGeometry.Orthogonal.O55D5
open InfoGeometry.Orthogonal.O55Contact

section SplitOrthogonalGeneral

/-- Split bilinear form matrix `η_{N,N} = diag(+I_N, -I_N)` on `ℝ^{2N}`. -/
def etaSplit (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.diagonal fun i => if i.val < N then (1 : ℝ) else (-1 : ℝ)

/-- Split-orthogonal skew-symmetry condition `Xᵀ η + η X = 0`. -/
def IsSplitSkewMat {N : ℕ} (X : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) : Prop :=
  Xᵀ * etaSplit N + etaSplit N * X = 0

theorem is_split_skew_mat_zero (N : ℕ) :
    IsSplitSkewMat (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) := by
  simp [IsSplitSkewMat]

theorem is_split_skew_mat_add {N : ℕ}
    {X Y : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hX : IsSplitSkewMat X) (hY : IsSplitSkewMat Y) :
    IsSplitSkewMat (X + Y) := by
  unfold IsSplitSkewMat at hX hY ⊢
  rw [Matrix.transpose_add, add_mul, mul_add]
  calc
    (Xᵀ * etaSplit N + Yᵀ * etaSplit N) + (etaSplit N * X + etaSplit N * Y)
        = (Xᵀ * etaSplit N + etaSplit N * X) + (Yᵀ * etaSplit N + etaSplit N * Y) := by abel
    _ = 0 + 0 := by rw [hX, hY]
    _ = 0 := add_zero 0

theorem is_split_skew_mat_smul {N : ℕ} (c : ℝ)
    {X : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hX : IsSplitSkewMat X) :
    IsSplitSkewMat (c • X) := by
  unfold IsSplitSkewMat at hX ⊢
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]

theorem is_split_skew_mat_comm {N : ℕ}
    {X Y : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hX : IsSplitSkewMat X) (hY : IsSplitSkewMat Y) :
    IsSplitSkewMat (X * Y - Y * X) := by
  unfold IsSplitSkewMat at hX hY ⊢
  have hXt : Xᵀ * etaSplit N = -(etaSplit N * X) := eq_neg_of_add_eq_zero_left hX
  have hYt : Yᵀ * etaSplit N = -(etaSplit N * Y) := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub]
  calc
    (Yᵀ * Xᵀ * etaSplit N - Xᵀ * Yᵀ * etaSplit N) +
        (etaSplit N * (X * Y) - etaSplit N * (Y * X))
        = Yᵀ * (Xᵀ * etaSplit N) - Xᵀ * (Yᵀ * etaSplit N) +
            ((etaSplit N * X) * Y - (etaSplit N * Y) * X) := by
              simp only [mul_assoc]
    _ = Yᵀ * (-(etaSplit N * X)) - Xᵀ * (-(etaSplit N * Y)) +
          ((etaSplit N * X) * Y - (etaSplit N * Y) * X) := by rw [hXt, hYt]
    _ = -((Yᵀ * etaSplit N) * X) + (Xᵀ * etaSplit N) * Y +
          ((etaSplit N * X) * Y - (etaSplit N * Y) * X) := by
            simp only [mul_neg, mul_assoc]
            abel
    _ = -((-(etaSplit N * Y)) * X) + (-(etaSplit N * X)) * Y +
          ((etaSplit N * X) * Y - (etaSplit N * Y) * X) := by rw [hXt, hYt]
    _ = 0 := by
          simp only [neg_mul, neg_neg]
          abel

/-- The Lie algebra `so(N,N)` as a `Submodule ℝ (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)`. -/
def splitOrthogonalSubmodule (N : ℕ) :
    Submodule ℝ (Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) where
  carrier := {X | IsSplitSkewMat (N := N) X}
  zero_mem' := is_split_skew_mat_zero N
  add_mem' := fun hX hY => is_split_skew_mat_add (N := N) hX hY
  smul_mem' := fun c _ hX => is_split_skew_mat_smul (N := N) c hX

/-- Scaled trace form `K_c(X, Y) = c * Tr(X * Y)` as a bilinear map on `M_m(ℝ)`. -/
def scaledTraceForm {m : Type*} [Fintype m] [DecidableEq m] (c : ℝ) :
    Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => c * Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, mul_add]
      map_smul' := fun r Y => by
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm c r (Matrix.trace (X * Y)) }
  map_add' X₁ X₂ := by
    ext Y
    simp [add_mul, Matrix.trace_add, mul_add]
  map_smul' r X := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      Matrix.smul_mul, Matrix.trace_smul]
    exact mul_left_comm c r (Matrix.trace (X * Y))

/-- Matrix adjoint operator `ad_D(X) = D * X - X * D`. -/
def matrixAd {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    Matrix m m ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun X := D * X - X * D
  map_add' X Y := by
    rw [mul_add, add_mul]
    abel
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- Adjoint invariance of the matrix trace form: `Tr([Z, X] * Y) + Tr(X * [Z, Y]) = 0`. -/
theorem split_orthogonal_trace_form_invariant {N : ℕ}
    (Z X Y : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)) = 0 := by
  have hcyc : Matrix.trace (Z * (X * Y)) = Matrix.trace ((X * Y) * Z) :=
    Matrix.trace_mul_comm Z (X * Y)
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  simp only [mul_assoc] at hcyc ⊢
  linarith [hcyc]

/-- Any positive-grade `k`-step nilradical of `so(N,N)` (graded by `ad_D` for `D ∈ so(N,N)`)
is totally Killing-isotropic under `K(X, Y) = (2 * N - 2) * Tr(X * Y)`, directly reusing
`GradedKillingIsotropyAndNilradical.positive_nilradical_killing_isotropic`. -/
theorem split_orthogonal_positive_nilradical_isotropic (N : ℕ)
    (D X Y : splitOrthogonalSubmodule N)
    (i j : ℤ) (hi : 0 < i) (hj : 0 < j)
    (hX_grade : matrixAd D.1 X.1 = (i : ℝ) • X.1)
    (hY_grade : matrixAd D.1 Y.1 = (j : ℝ) • Y.1) :
    ((2 * (N : ℝ) - 2) * Matrix.trace (X.1 * Y.1)) = 0 := by
  have hK_inv : ∀ A B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ,
      scaledTraceForm (2 * (N : ℝ) - 2) (matrixAd D.1 A) B +
        scaledTraceForm (2 * (N : ℝ) - 2) A (matrixAd D.1 B) = 0 := by
    intro A B
    change (2 * (N : ℝ) - 2) * Matrix.trace ((D.1 * A - A * D.1) * B) +
      (2 * (N : ℝ) - 2) * Matrix.trace (A * (D.1 * B - B * D.1)) = 0
    rw [← mul_add, split_orthogonal_trace_form_invariant D.1 A B, mul_zero]
  exact positive_nilradical_killing_isotropic (matrixAd D.1)
    (scaledTraceForm (2 * (N : ℝ) - 2)) hK_inv X.1 Y.1 i j hi hj hX_grade hY_grade

end SplitOrthogonalGeneral

section ConcreteSO22Witness

abbrev Mat4R := Matrix (Fin 4) (Fin 4) ℝ
abbrev Mat6R := Matrix (Fin 6) (Fin 6) ℝ

/-- Explicit 6D basis of `so(2,2)` (4 boosts `e₀..e₃` and 2 compact rotations `e₄, e₅`). -/
def so22Basis : Fin 6 → Mat4R
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
  | 2 => !![0, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 1, 0, 0]
  | 4 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 5 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

theorem so22_basis_mem (i : Fin 6) :
    IsSplitSkewMat (N := 2) (so22Basis i) := by
  fin_cases i <;>
    · unfold IsSplitSkewMat
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [etaSplit, so22Basis, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Structure coefficients of `[so22Basis i, so22Basis j]` in the `so22Basis` basis,
packed as the `6 × 6` adjoint matrix `ad(so22Basis i)`. -/
def so22AdMatrix : Fin 6 → Mat6R
  | 0 => !![0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, -1;
            0, 0, 0, 0, -1, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, -1, 0, 0, 0;
            0, -1, 0, 0, 0, 0]
  | 1 => !![0, 0, 0, 0, 0, 1;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, -1, 0;
            0, 0, 0, -1, 0, 0;
            1, 0, 0, 0, 0, 0]
  | 2 => !![0, 0, 0, 0, 1, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, -1;
            1, 0, 0, 0, 0, 0;
            0, 0, 0, -1, 0, 0]
  | 3 => !![0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 1, 0;
            0, 0, 0, 0, 0, 1;
            0, 0, 0, 0, 0, 0;
            0, 1, 0, 0, 0, 0;
            0, 0, 1, 0, 0, 0]
  | 4 => !![0, 0, -1, 0, 0, 0;
            0, 0, 0, -1, 0, 0;
            1, 0, 0, 0, 0, 0;
            0, 1, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0]
  | 5 => !![0, -1, 0, 0, 0, 0;
            1, 0, 0, 0, 0, 0;
            0, 0, 0, -1, 0, 0;
            0, 0, 1, 0, 0, 0;
            0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0]

private lemma so22_ad_matrix_row0 (j : Fin 6) :
    so22Basis 0 * so22Basis j - so22Basis j * so22Basis 0 =
      ∑ k : Fin 6, so22AdMatrix 0 k j • so22Basis k := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [so22Basis, so22AdMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]

private lemma so22_ad_matrix_row1 (j : Fin 6) :
    so22Basis 1 * so22Basis j - so22Basis j * so22Basis 1 =
      ∑ k : Fin 6, so22AdMatrix 1 k j • so22Basis k := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [so22Basis, so22AdMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]

private lemma so22_ad_matrix_row2 (j : Fin 6) :
    so22Basis 2 * so22Basis j - so22Basis j * so22Basis 2 =
      ∑ k : Fin 6, so22AdMatrix 2 k j • so22Basis k := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [so22Basis, so22AdMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]

private lemma so22_ad_matrix_row3 (j : Fin 6) :
    so22Basis 3 * so22Basis j - so22Basis j * so22Basis 3 =
      ∑ k : Fin 6, so22AdMatrix 3 k j • so22Basis k := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [so22Basis, so22AdMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]

private lemma so22_ad_matrix_row4 (j : Fin 6) :
    so22Basis 4 * so22Basis j - so22Basis j * so22Basis 4 =
      ∑ k : Fin 6, so22AdMatrix 4 k j • so22Basis k := by
  fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    norm_num [so22Basis, so22AdMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]

private lemma so22_ad_matrix_row5 (j : Fin 6) :
    so22Basis 5 * so22Basis j - so22Basis j * so22Basis 5 =
      ∑ k : Fin 6, so22AdMatrix 5 k j • so22Basis k := by
  fin_cases j <;>
    · ext r c
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_six, Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases r <;> fin_cases c <;> norm_num [so22Basis, so22AdMatrix]

theorem so22_ad_matrix_correct (i j : Fin 6) :
    so22Basis i * so22Basis j - so22Basis j * so22Basis i =
      ∑ k : Fin 6, so22AdMatrix i k j • so22Basis k := by
  fin_cases i
  · exact so22_ad_matrix_row0 j
  · exact so22_ad_matrix_row1 j
  · exact so22_ad_matrix_row2 j
  · exact so22_ad_matrix_row3 j
  · exact so22_ad_matrix_row4 j
  · exact so22_ad_matrix_row5 j

/-- Exact `so(2,2)` Killing identity `Tr(ad(eᵢ) * ad(eⱼ)) = (2*2 - 2) * Tr(eᵢ * eⱼ)` and
Killing signature `(4, 2)` (`+4` on `i ∈ {0,1,2,3}`, `-4` on `i ∈ {4,5}`). -/
theorem so22_killing_signature_witness (i j : Fin 6) :
    Matrix.trace (so22AdMatrix i * so22AdMatrix j) =
        2 * Matrix.trace (so22Basis i * so22Basis j) ∧
      Matrix.trace (so22AdMatrix i * so22AdMatrix j) =
        (if i = j then (if i.val < 4 then (4 : ℝ) else (-4 : ℝ)) else 0) := by
  fin_cases i <;> fin_cases j <;>
    · constructor <;>
        norm_num [so22AdMatrix, so22Basis, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four]

/-- Explicit 2D positive-grade nilradical in `so(2,2)` under `ad_{e₀}`, with identically
vanishing Killing form on the nilradical (signature `(0, 0)`). -/
theorem so22_nilradical_killing_zero :
    let d : Mat4R := so22Basis 0
    let n1 : Mat4R := so22Basis 1 - so22Basis 5
    let n2 : Mat4R := so22Basis 2 - so22Basis 4
    d * n1 - n1 * d = (1 : ℝ) • n1 ∧
      d * n2 - n2 * d = (1 : ℝ) • n2 ∧
      2 * Matrix.trace (n1 * n1) = 0 ∧
      2 * Matrix.trace (n1 * n2) = 0 ∧
      2 * Matrix.trace (n2 * n2) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [so22Basis, Matrix.mul_apply, Fin.sum_univ_four]
  · ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [so22Basis, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [so22Basis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [so22Basis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [so22Basis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]

/-- Closed T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem matrix_four_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Closed T16 non-commutativity witness for `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem matrix_six_real_noncomm_witness :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
             0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
          !![0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
             0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_six] at h00

end ConcreteSO22Witness

section O55FiveGrading

/-- Non-vanishing of the canonical `+2` contact generator `O55Contact.gradePlusTwoH`. -/
theorem o55_grade_plus_two_ne_zero : gradePlusTwoH ≠ 0 := by
  intro h
  have hEnd : (gradePlusTwoH : End55) = 0 := congrArg Subtype.val h
  have hApp := congrArg (fun f : End55 => f (coordinateVector 0) 9) hEnd
  norm_num [gradePlusTwoH, splitRankTwo, splitRankTwoEnd, coordinateVector, splitPairing] at hApp

/-- Every bracket of two `+1` contact generators lies in `realContactGradeSpace 2`. -/
theorem o55_pos_one_bracket_mem_grade_two
    (a b : Outer2) (w z : Middle6) :
    ⁅positiveOneGeneratorH a w, positiveOneGeneratorH b z⁆ ∈
      realContactGradeSpace 2 := by
  rcases embedded_weight_packet with ⟨_, h0, hp⟩
  exact contactGrade_bracket
    (by simpa [positiveOneGeneratorH] using splitRankTwo_grade (hp a) (h0 w))
    (by simpa [positiveOneGeneratorH] using splitRankTwo_grade (hp b) (h0 z))

/-- Complete `so(5,5)` 5-grading profile `{-2: 1, -1: 12, 0: 19, +1: 12, +2: 1}` (total `45`)
from `O55D5.d5_multigrading_packet`, paired with explicit surjectivity `[g₊₁, g₊₁] = g₊₂`
via `O55Contact.positiveOne_bracket_scalar`. -/
theorem o55_five_grading_dimension_profile :
    Fintype.card Root = 40 ∧
      contactGradeDimension (-2) = 1 ∧
      contactGradeDimension (-1) = 12 ∧
      contactGradeDimension 0 = 19 ∧
      contactGradeDimension 1 = 12 ∧
      contactGradeDimension 2 = 1 ∧
      contactGradeDimension (-2) + contactGradeDimension (-1) +
        contactGradeDimension 0 + contactGradeDimension 1 +
        contactGradeDimension 2 = 45 ∧
      (∀ c : ℝ, ∃ a b : Outer2, ∃ w z : Middle6,
        ⁅positiveOneGeneratorH a w, positiveOneGeneratorH b z⁆ = c • gradePlusTwoH) ∧
      gradePlusTwoH ≠ 0 := by
  have hp := d5_multigrading_packet
  refine ⟨hp.1, contactGradeDimension_neg_two, contactGradeDimension_neg_one,
    hp.2.2.2.2.2.2.1, contactGradeDimension_one, contactGradeDimension_two,
    hp.2.2.2.2.2.2.2, ?_, o55_grade_plus_two_ne_zero⟩
  intro c
  refine ⟨![1, 0], ![0, 1], ![-c, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ?_⟩
  rw [positiveOne_bracket_scalar]
  have hmid : middlePairing ![-c, 0, 0, 0, 0, 0] ![1, 0, 0, 0, 0, 0] = -c := by
    simp [middlePairing]
  have hout : outerArea ![1, 0] ![0, 1] = 1 := by
    simp [outerArea]
  rw [hmid, hout]
  simp

end O55FiveGrading

#print axioms split_orthogonal_trace_form_invariant
#print axioms split_orthogonal_positive_nilradical_isotropic
#print axioms so22_basis_mem
#print axioms so22_ad_matrix_correct
#print axioms so22_killing_signature_witness
#print axioms so22_nilradical_killing_zero
#print axioms matrix_four_real_noncomm_witness
#print axioms matrix_six_real_noncomm_witness
#print axioms o55_grade_plus_two_ne_zero
#print axioms o55_pos_one_bracket_mem_grade_two
#print axioms o55_five_grading_dimension_profile

end InfoGeometry.FiniteDimAudit.SplitOrthogonalKillingFiveGrading
