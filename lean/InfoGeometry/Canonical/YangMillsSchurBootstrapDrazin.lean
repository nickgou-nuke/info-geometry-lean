/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import InfoGeometry.Canonical.Drazin

/-!
# Kazakov–Zheng Yang–Mills Schur Bootstrap and Drazin Null-Boundary

This module formalizes the convex relaxation and Drazin null-boundary geometry
for the large-`N_c` lattice Yang–Mills loop bootstrap of Kazakov and Zheng
(`Phys. Rev. D 107, L051501 (2023)`):

1. `ymBootMatrix W Q`: the `(1 + n) × (1 + n)` block correlation matrix
   `[1, Wᵀ; W, Q]` over `Fin 1 ⊕ Fin n`.
2. Exact Schur-complement PSD equivalence:
   `(ymBootMatrix W Q).PosSemidef ↔ (Q - Matrix.vecMulVec W W).PosSemidef`.
3. Rank-1 large-`N_c` factorization vacuum boundary (`Q = Matrix.vecMulVec W W`):
   - `M * M = (1 + W ⬝ᵥ W) • M`;
   - exact `n`-dimensional kernel spanned by `Sum.elim (fun _ => -(W ⬝ᵥ u)) u`;
   - exact index-1 Drazin inverse `(1 + W ⬝ᵥ W)⁻¹ ^ 2 • M` in `Canonical.Drazin`
     with idempotent core projector `(1 + W ⬝ᵥ W)⁻¹ • M` and zero nilpotent part.
4. `L = 2` plaquette correlation bound:
   `(!![(1 : ℝ), u_P; u_P, 1]).PosSemidef ↔ u_P ^ 2 ≤ 1`.
5. Orthogonal `G`-symmetry projector PSD preservation and block reduction for
   invariant semidefinite programming (`P² = P`, `Pᵀ = P`, `P * M = M * P`).
-/

namespace InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin

open scoped Matrix
open InfoGeometry.Canonical.Drazin

section BootstrapMatrix

variable {n : ℕ}

/-- The Kazakov–Zheng Yang–Mills bootstrap correlation matrix `[1, Wᵀ; W, Q]`
over `Fin 1 ⊕ Fin n`. -/
def ymBootMatrix (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (!![(1 : ℝ)]) (fun _ j => W j) (fun i _ => W i) Q

@[simp]
theorem ymBootMatrix_apply_inl_inl (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin 1) :
    ymBootMatrix W Q (Sum.inl i) (Sum.inl j) = 1 := by
  fin_cases i
  fin_cases j
  rfl

@[simp]
theorem ymBootMatrix_apply_inl_inr (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin 1) (j : Fin n) :
    ymBootMatrix W Q (Sum.inl i) (Sum.inr j) = W j :=
  rfl

@[simp]
theorem ymBootMatrix_apply_inr_inl (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (j : Fin 1) :
    ymBootMatrix W Q (Sum.inr i) (Sum.inl j) = W i :=
  rfl

@[simp]
theorem ymBootMatrix_apply_inr_inr (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ymBootMatrix W Q (Sum.inr i) (Sum.inr j) = Q i j :=
  rfl

/-- Symmetry equivalence for the Yang–Mills bootstrap matrix. -/
theorem ymBootMatrix_isSymm_iff (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (ymBootMatrix W Q).IsSymm ↔ Q.IsSymm := by
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ =>
      M (Sum.inr i) (Sum.inr j)) h
    simpa using hij
  · intro hQ
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp
    · simp
    · simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hQ

/-- If `Q` is symmetric, then `ymBootMatrix W Q` is symmetric. -/
theorem ymBootMatrix_isSymm (W : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    (ymBootMatrix W Q).IsSymm :=
  (ymBootMatrix_isSymm_iff W Q).mpr hQ

private lemma one_by_one_one_eq_one : (!![(1 : ℝ)]) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma one_by_one_one_posDef : (!![(1 : ℝ)]).PosDef := by
  rw [one_by_one_one_eq_one]
  exact Matrix.PosDef.one

private lemma row_conjTranspose_mul_inv_one_mul_row (W : Fin n → ℝ) :
    let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => W j)
    Bᴴ * (!![(1 : ℝ)])⁻¹ * B = Matrix.vecMulVec W W := by
  intro B
  rw [one_by_one_one_eq_one, inv_one, Matrix.mul_one]
  ext i j
  simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Exact Schur-complement PSD equivalence for the Yang–Mills bootstrap matrix:
`ymBootMatrix W Q` is positive semidefinite if and only if the Schur complement
`Q - Matrix.vecMulVec W W` is positive semidefinite. -/
theorem ymBootMatrix_posSemidef_iff (W : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (ymBootMatrix W Q).PosSemidef ↔ (Q - Matrix.vecMulVec W W).PosSemidef := by
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => W j)
  have hB : Bᴴ = Matrix.of (fun i _ => W i) := by
    ext i j
    simp [B, Matrix.conjTranspose_apply]
  have hA : (!![(1 : ℝ)]).PosDef := one_by_one_one_posDef
  let _ : Invertible (!![(1 : ℝ)]) := hA.isUnit.invertible
  have hM : ymBootMatrix W Q = Matrix.fromBlocks (!![(1 : ℝ)]) B Bᴴ Q := by
    rw [hB]
    rfl
  rw [hM, Matrix.PosDef.fromBlocks₁₁ B Q hA]
  have hschur : Bᴴ * (!![(1 : ℝ)])⁻¹ * B = Matrix.vecMulVec W W :=
    row_conjTranspose_mul_inv_one_mul_row W
  rw [hschur]

/-- Symmetric-matrix quadratic-form version of the Schur-complement PSD equivalence. -/
theorem ymBootMatrix_posSemidef_iff_quadForm (W : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    (ymBootMatrix W Q).PosSemidef ↔
      ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ ((Q - Matrix.vecMulVec W W) *ᵥ u) := by
  have hHerm : (Q - Matrix.vecMulVec W W).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hQ
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply] at hij ⊢
    rw [hij]
    ring
  rw [ymBootMatrix_posSemidef_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [star_trivial, hHerm, true_and]

end BootstrapMatrix

section RankOneVacuumBoundary

variable {n : ℕ}

/-- The augmented Wilson loop vector `(1, W)` on `Fin 1 ⊕ Fin n`. -/
def ymVacVec (W : Fin n → ℝ) : Fin 1 ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => (1 : ℝ)) W

/-- The Rank-1 large-`N_c` factorization boundary matrix `ymBootMatrix W (vecMulVec W W)`. -/
def ymVacBoundary (W : Fin n → ℝ) : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
  ymBootMatrix W (Matrix.vecMulVec W W)

/-- At the large-`N_c` factorization boundary `Q = Matrix.vecMulVec W W`,
the bootstrap matrix equals the rank-1 outer product of `(1, W)`. -/
theorem ymVacBoundary_eq_vecMulVec (W : Fin n → ℝ) :
    ymVacBoundary W = Matrix.vecMulVec (ymVacVec W) (ymVacVec W) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [ymVacBoundary, ymVacVec, Matrix.vecMulVec_apply]

/-- The Rank-1 large-`N_c` boundary matrix is positive semidefinite. -/
theorem ymVacBoundary_posSemidef (W : Fin n → ℝ) :
    (ymVacBoundary W).PosSemidef := by
  rw [ymVacBoundary, ymBootMatrix_posSemidef_iff, sub_self]
  exact Matrix.PosSemidef.zero

private lemma ymVacVec_dotProduct_self (W : Fin n → ℝ) :
    ymVacVec W ⬝ᵥ ymVacVec W = 1 + W ⬝ᵥ W := by
  simp [dotProduct, Fintype.sum_sum_type, ymVacVec]

private lemma one_add_dotProduct_pos (W : Fin n → ℝ) : 0 < 1 + W ⬝ᵥ W := by
  have hnn : 0 ≤ W ⬝ᵥ W := by
    refine Finset.sum_nonneg fun i _ => mul_self_nonneg (W i)
  linarith

private lemma one_add_dotProduct_ne_zero (W : Fin n → ℝ) : 1 + W ⬝ᵥ W ≠ 0 :=
  (one_add_dotProduct_pos W).ne'

/-- At `Q = Matrix.vecMulVec W W`, the bootstrap matrix satisfies the scalar-multiple
square law `M * M = (1 + W ⬝ᵥ W) • M`. -/
theorem ymVacBoundary_mul_self (W : Fin n → ℝ) :
    ymVacBoundary W * ymVacBoundary W = (1 + W ⬝ᵥ W) • ymVacBoundary W := by
  rw [ymVacBoundary_eq_vecMulVec]
  ext i j
  have hdot : (∑ k : Fin 1 ⊕ Fin n, ymVacVec W k * ymVacVec W k) = 1 + W ⬝ᵥ W := by
    simpa [dotProduct] using ymVacVec_dotProduct_self W
  have hsum :
      (Matrix.vecMulVec (ymVacVec W) (ymVacVec W) *
          Matrix.vecMulVec (ymVacVec W) (ymVacVec W)) i j =
        ymVacVec W i * (∑ k : Fin 1 ⊕ Fin n, ymVacVec W k * ymVacVec W k) * ymVacVec W j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc
      ∑ k : Fin 1 ⊕ Fin n, ymVacVec W i * ymVacVec W k * (ymVacVec W k * ymVacVec W j)
          = ∑ k : Fin 1 ⊕ Fin n,
              (ymVacVec W i * (ymVacVec W k * ymVacVec W k)) * ymVacVec W j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
      _ = (∑ k : Fin 1 ⊕ Fin n, ymVacVec W i * (ymVacVec W k * ymVacVec W k)) * ymVacVec W j := by
            rw [← Finset.sum_mul]
      _ = ymVacVec W i * (∑ k : Fin 1 ⊕ Fin n, ymVacVec W k * ymVacVec W k) * ymVacVec W j := by
            rw [← Finset.mul_sum]
  rw [hsum, hdot]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

/-- Canonical lift of a fluctuation `u : Fin n → ℝ` into the null space of the
Rank-1 Yang–Mills boundary matrix: `Sum.elim (fun _ => -(W ⬝ᵥ u)) u`. -/
def ymVacNullLift (W u : Fin n → ℝ) : Fin 1 ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => -(W ⬝ᵥ u)) u

/-- Every vector `Sum.elim (fun _ => -(W ⬝ᵥ u)) u` lies in the kernel of `ymVacBoundary W`. -/
theorem ymVacNullLift_mulVec_eq_zero (W u : Fin n → ℝ) :
    ymVacBoundary W *ᵥ ymVacNullLift W u = 0 := by
  rw [ymVacBoundary_eq_vecMulVec]
  ext i
  have hdot : ymVacVec W ⬝ᵥ ymVacNullLift W u = 0 := by
    simp [dotProduct, Fintype.sum_sum_type, ymVacVec, ymVacNullLift]
  change (∑ j : Fin 1 ⊕ Fin n, ymVacVec W i * ymVacVec W j * ymVacNullLift W u j) = 0
  have hfac :
      (∑ j : Fin 1 ⊕ Fin n, ymVacVec W i * ymVacVec W j * ymVacNullLift W u j) =
        ymVacVec W i * (ymVacVec W ⬝ᵥ ymVacNullLift W u) := by
    calc
      ∑ j : Fin 1 ⊕ Fin n, ymVacVec W i * ymVacVec W j * ymVacNullLift W u j
          = ∑ j : Fin 1 ⊕ Fin n, ymVacVec W i * (ymVacVec W j * ymVacNullLift W u j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = ymVacVec W i * (∑ j : Fin 1 ⊕ Fin n, ymVacVec W j * ymVacNullLift W u j) := by
            rw [← Finset.mul_sum]
  rw [hfac, hdot, mul_zero]

private lemma head_eq_neg_dotProduct_of_mulVec_eq_zero (W : Fin n → ℝ)
    {v : Fin 1 ⊕ Fin n → ℝ} (hv : ymVacBoundary W *ᵥ v = 0) :
    v (Sum.inl 0) = -(W ⬝ᵥ fun j => v (Sum.inr j)) := by
  have hv0 := congrFun hv (Sum.inl 0)
  have hdot : v (Sum.inl 0) + W ⬝ᵥ (fun j => v (Sum.inr j)) = 0 := by
    have hcalc : (ymVacBoundary W *ᵥ v) (Sum.inl 0) =
        v (Sum.inl 0) + W ⬝ᵥ (fun j => v (Sum.inr j)) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ymVacBoundary]
    simpa [hcalc] using hv0
  exact eq_neg_of_add_eq_zero_left hdot

/-- Exact characterization of the null space of `ymVacBoundary W`:
`M *ᵥ v = 0` if and only if `v = Sum.elim (fun _ => -(W ⬝ᵥ u)) u` for some `u : Fin n → ℝ`. -/
theorem ymVacBoundary_mulVec_eq_zero_iff (W : Fin n → ℝ) (v : Fin 1 ⊕ Fin n → ℝ) :
    ymVacBoundary W *ᵥ v = 0 ↔ ∃ u : Fin n → ℝ, v = ymVacNullLift W u := by
  constructor
  · intro hv
    refine ⟨fun j => v (Sum.inr j), ?_⟩
    have hhead := head_eq_neg_dotProduct_of_mulVec_eq_zero W hv
    ext k
    rcases k with i | j
    · fin_cases i
      exact hhead
    · rfl
  · rintro ⟨u, rfl⟩
    exact ymVacNullLift_mulVec_eq_zero W u

/-- Explicit linear isomorphism between `Fin n → ℝ` and the kernel of `ymVacBoundary W`,
showing that the vectors `Sum.elim (fun _ => -(W ⬝ᵥ u)) u` span the `n`-dimensional kernel. -/
noncomputable def ymVacBoundaryKerEquiv (W : Fin n → ℝ) :
    (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.ker (ymVacBoundary W).mulVecLin where
  toFun u :=
    ⟨ymVacNullLift W u, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact ymVacNullLift_mulVec_eq_zero W u⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    ext k
    rcases k with i | j
    · simp only [Submodule.coe_add, Pi.add_apply, ymVacNullLift, Sum.elim_inl, dotProduct_add]
      ring
    · simp [ymVacNullLift]
  map_smul' c u := by
    apply Subtype.ext
    ext k
    rcases k with i | j
    · simp [ymVacNullLift, dotProduct_smul, smul_eq_mul]
    · simp [ymVacNullLift]
  invFun v := fun j => v.1 (Sum.inr j)
  left_inv u := by
    ext j
    rfl
  right_inv v := by
    apply Subtype.ext
    have hv : ymVacBoundary W *ᵥ v.1 = 0 := by
      have hk := v.2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
      exact hk
    have hhead := head_eq_neg_dotProduct_of_mulVec_eq_zero W hv
    ext k
    rcases k with i | j
    · fin_cases i
      exact hhead.symm
    · rfl

/-- The kernel of `ymVacBoundary W` has exact dimension `n`. -/
theorem ymVacBoundary_finrank_ker (W : Fin n → ℝ) :
    Module.finrank ℝ (LinearMap.ker (ymVacBoundary W).mulVecLin) = n := by
  rw [← (ymVacBoundaryKerEquiv W).finrank_eq, Module.finrank_fin_fun]

/-- Exact index-1 Drazin inverse of the Rank-1 Yang–Mills boundary matrix:
`((1 + W ⬝ᵥ W)⁻¹ ^ 2) • M` is an index-1 Drazin inverse of `M = ymVacBoundary W`. -/
theorem ymVacBoundary_isDrazinInverse (W : Fin n → ℝ) :
    IsDrazinInverse (ymVacBoundary W) ((1 + W ⬝ᵥ W)⁻¹ ^ 2 • ymVacBoundary W) 1 := by
  set M := ymVacBoundary W
  set c : ℝ := 1 + W ⬝ᵥ W
  have hc : c ≠ 0 := one_add_dotProduct_ne_zero W
  have hM2 : M * M = c • M := ymVacBoundary_mul_self W
  have hM3 : M * M * M = c ^ 2 • M := by
    calc
      M * M * M = (c • M) * M := by rw [hM2]
      _ = c • (M * M) := by rw [Matrix.smul_mul]
      _ = c • (c • M) := by rw [hM2]
      _ = c ^ 2 • M := by rw [smul_smul, pow_two]
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · calc
      (c⁻¹ ^ 2 • M) * M * (c⁻¹ ^ 2 • M)
          = (c⁻¹ ^ 2 * c⁻¹ ^ 2) • (M * M * M) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = (c⁻¹ ^ 2 * c⁻¹ ^ 2 * c ^ 2) • M := by rw [hM3, smul_smul]
      _ = c⁻¹ ^ 2 • M := by
        congr 1
        field_simp [hc]
  · have hswap : c⁻¹ ^ 2 * c * c = c * c⁻¹ ^ 2 * c := by
      rw [mul_comm (c⁻¹ ^ 2) c]
    have hpow : M ^ (1 + 1) * (c⁻¹ ^ 2 • M) = (c * c⁻¹ ^ 2 * c) • M := by
      rw [pow_two, Matrix.mul_smul, hM2, Matrix.smul_mul, hM2, smul_smul, smul_smul, hswap]
    have hcoeff : c * c⁻¹ ^ 2 * c = 1 := by
      field_simp [hc]
    rw [hpow, hcoeff, one_smul, pow_one]

/-- The Drazin core projector of `ymVacBoundary W` equals `(1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W`. -/
theorem ymVacBoundary_drazinProjection_eq (W : Fin n → ℝ) :
    IsDrazinInverse.projection (ymVacBoundary W) ((1 + W ⬝ᵥ W)⁻¹ ^ 2 • ymVacBoundary W) =
      (1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W := by
  have hc : 1 + W ⬝ᵥ W ≠ 0 := one_add_dotProduct_ne_zero W
  unfold IsDrazinInverse.projection
  rw [Matrix.mul_smul, ymVacBoundary_mul_self W, smul_smul]
  congr 1
  field_simp [hc]

/-- The Drazin core projector `(1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W` is idempotent. -/
theorem ymVacBoundary_drazinProjection_idempotent (W : Fin n → ℝ) :
    ((1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W) * ((1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W) =
      (1 + W ⬝ᵥ W)⁻¹ • ymVacBoundary W := by
  rw [← ymVacBoundary_drazinProjection_eq W]
  exact IsDrazinInverse.projection_is_idempotent (ymVacBoundary_isDrazinInverse W)

/-- Because the Rank-1 boundary matrix has Drazin index 1, its Fitting nilpotent
part `M * (1 - P_core)` vanishes identically. -/
theorem ymVacBoundary_fittingNilpotentPart_eq_zero (W : Fin n → ℝ) :
    IsDrazinInverse.fittingNilpotentPart (ymVacBoundary W)
        ((1 + W ⬝ᵥ W)⁻¹ ^ 2 • ymVacBoundary W) =
      0 := by
  unfold IsDrazinInverse.fittingNilpotentPart IsDrazinInverse.complementaryProjection
  rw [ymVacBoundary_drazinProjection_eq W, mul_sub, Matrix.mul_one, Matrix.mul_smul,
    ymVacBoundary_mul_self W, smul_smul]
  have hscalar : (1 + W ⬝ᵥ W)⁻¹ * (1 + W ⬝ᵥ W) = 1 :=
    inv_mul_cancel₀ (one_add_dotProduct_ne_zero W)
  rw [hscalar, one_smul, sub_self]

end RankOneVacuumBoundary

section PlaquetteBound

/-- The `L = 2` plaquette correlation matrix `!![(1 : ℝ), u_P; u_P, 1]` is positive
semidefinite if and only if `u_P ^ 2 ≤ 1`. -/
theorem plaquetteL2_posSemidef_iff (u_P : ℝ) :
    (!![(1 : ℝ), u_P; u_P, 1]).PosSemidef ↔ u_P ^ 2 ≤ 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), u_P; u_P, 1]
  have hHerm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  constructor
  · intro hM
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ![-u_P, 1]
    have hval : star ![-u_P, 1] ⬝ᵥ (M *ᵥ ![-u_P, 1]) = 1 - u_P ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval] at hq
    linarith
  · intro hu
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x => ?_⟩
    have hval :
        star x ⬝ᵥ (M *ᵥ x) = (x 0 + u_P * x 1) ^ 2 + (1 - u_P ^ 2) * (x 1) ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hval]
    have h1 : 0 ≤ (x 0 + u_P * x 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 - u_P ^ 2) * (x 1) ^ 2 := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
    linarith

/-- Non-commutativity of the Rank-1 `L = 2` plaquette boundary matrix
`!![(1 : ℝ), 1; 1, 1]` with the symmetry-breaking single-path projector
`!![(1 : ℝ), 0; 0, 0]`, witnessing genuine matrix non-commutativity on `Fin 2`. -/
theorem plaquetteL2_noncommuting_with_pathProjector :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![(1 : ℝ), 1; 1, 1], !![(1 : ℝ), 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end PlaquetteBound

section SymmetryProjection

variable {ι : Type*} [Fintype ι]

/-- Orthogonal `G`-symmetry projector PSD preservation and invariance collapse:
for an orthogonal projector `P` (`P * P = P`, `Pᵀ = P`) commuting with a
positive semidefinite matrix `M` (`P * M = M * P`), the projected block
`P * M * P` equals `P * M` and is positive semidefinite. -/
theorem orthogonalProjector_posSemidef_and_eq {P M : Matrix ι ι ℝ}
    (hPidem : P * P = P) (hPsymm : Pᵀ = P) (hPcomm : P * M = M * P)
    (hM : M.PosSemidef) :
    (P * M * P).PosSemidef ∧ P * M * P = P * M := by
  have hPSD : (P * M * P).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hPsymm] using
      hM.conjTranspose_mul_mul_same P
  have hEq : P * M * P = P * M := by
    calc
      P * M * P = (M * P) * P := by rw [hPcomm]
      _ = M * (P * P) := by rw [Matrix.mul_assoc]
      _ = M * P := by rw [hPidem]
      _ = P * M := hPcomm.symm
  exact ⟨hPSD, hEq⟩

/-- Direct orthogonal `G`-symmetry projector PSD preservation for `P * M * P`. -/
theorem orthogonalProjector_mul_posSemidef {P M : Matrix ι ι ℝ}
    (hPidem : P * P = P) (hPsymm : Pᵀ = P) (hPcomm : P * M = M * P)
    (hM : M.PosSemidef) :
    (P * M * P).PosSemidef :=
  (orthogonalProjector_posSemidef_and_eq hPidem hPsymm hPcomm hM).1

/-- Orthogonal `G`-irrep block splitting: an invariant PSD matrix `M` decomposes
orthogonally into two PSD blocks `P * M * P + (1 - P) * M * (1 - P)`. -/
theorem orthogonalProjector_block_split [DecidableEq ι] {P M : Matrix ι ι ℝ}
    (hPidem : P * P = P) (hPsymm : Pᵀ = P) (hPcomm : P * M = M * P)
    (hM : M.PosSemidef) :
    M = P * M * P + (1 - P) * M * (1 - P) ∧
      (P * M * P).PosSemidef ∧
      ((1 - P) * M * (1 - P)).PosSemidef := by
  have hQidem : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, sub_mul, Matrix.one_mul, hPidem, sub_self,
      sub_zero]
  have hQsymm : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPsymm]
  have hQcomm : (1 - P) * M = M * (1 - P) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPcomm]
  have hcross1 : P * M * (1 - P) = 0 := by
    calc
      P * M * (1 - P) = M * P * (1 - P) := by rw [hPcomm]
      _ = M * (P * (1 - P)) := by rw [Matrix.mul_assoc]
      _ = M * (P - P * P) := by rw [mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hPidem, sub_self, Matrix.mul_zero]
  have hcross2 : (1 - P) * M * P = 0 := by
    calc
      (1 - P) * M * P = (1 - P) * (P * M) := by rw [Matrix.mul_assoc, hPcomm]
      _ = ((1 - P) * P) * M := by rw [Matrix.mul_assoc]
      _ = (P - P * P) * M := by rw [sub_mul, Matrix.one_mul]
      _ = 0 := by rw [hPidem, sub_self, Matrix.zero_mul]
  have hsplit : M = P * M * P + (1 - P) * M * (1 - P) := by
    calc
      M = (P + (1 - P)) * M * (P + (1 - P)) := by
        simp [add_sub_cancel]
      _ = P * M * P + P * M * (1 - P) + ((1 - P) * M * P + (1 - P) * M * (1 - P)) := by
        simp only [add_mul, mul_add]
        abel
      _ = P * M * P + (1 - P) * M * (1 - P) := by
        rw [hcross1, hcross2, add_zero, zero_add]
  exact ⟨hsplit,
    orthogonalProjector_mul_posSemidef hPidem hPsymm hPcomm hM,
    orthogonalProjector_mul_posSemidef hQidem hQsymm hQcomm hM⟩

/-- Kazakov–Zheng `G`-irrep reduction on `ymBootMatrix W Q`: for a nontrivial irrep
projector `P` annihilating the Wilson loop vector (`P *ᵥ W = 0`) and commuting with `Q`,
the lifted projector `fromBlocks 0 0 0 P` preserves PSD and isolates `P * Q * P`. -/
theorem ymBootMatrix_nontrivialIrrep_projection {n : ℕ}
    {W : Fin n → ℝ} {Q P : Matrix (Fin n) (Fin n) ℝ}
    (hPidem : P * P = P) (hPsymm : Pᵀ = P) (hPcomm : P * Q = Q * P)
    (hPW : P *ᵥ W = 0) (hBoot : (ymBootMatrix W Q).PosSemidef) :
    let P_lift : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ := Matrix.fromBlocks 0 0 0 P
    P_lift * P_lift = P_lift ∧
      P_liftᵀ = P_lift ∧
      P_lift * ymBootMatrix W Q = ymBootMatrix W Q * P_lift ∧
      (P_lift * ymBootMatrix W Q * P_lift).PosSemidef ∧
      P_lift * ymBootMatrix W Q * P_lift = Matrix.fromBlocks 0 0 0 (P * Q * P) := by
  intro P_lift
  have hPWt : Matrix.of (fun _ j => W j : Fin 1 → Fin n → ℝ) * P = 0 := by
    ext i j
    have hv := congrFun hPW j
    have hsum : (∑ k : Fin n, W k * P k j) = (P *ᵥ W) j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : P k j = P j k :=
        (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k j) hPsymm).symm
      rw [hk, mul_comm]
    simpa [Matrix.mul_apply, hsum] using hv
  have hPWc : P * Matrix.of (fun i _ => W i : Fin n → Fin 1 → ℝ) = 0 := by
    ext i j
    have hv := congrFun hPW i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
  have hLiftIdem : P_lift * P_lift = P_lift := by
    dsimp [P_lift]
    rw [Matrix.fromBlocks_multiply]
    simp [hPidem]
  have hLiftSymm : P_liftᵀ = P_lift := by
    dsimp [P_lift]
    rw [Matrix.fromBlocks_transpose]
    simp [hPsymm]
  have hLiftComm : P_lift * ymBootMatrix W Q = ymBootMatrix W Q * P_lift := by
    dsimp [P_lift, ymBootMatrix]
    change Matrix.fromBlocks 0 0 0 P *
        Matrix.fromBlocks (!![(1 : ℝ)]) (Matrix.of (fun _ j => W j))
          (Matrix.of (fun i _ => W i)) Q =
      Matrix.fromBlocks (!![(1 : ℝ)]) (Matrix.of (fun _ j => W j))
        (Matrix.of (fun i _ => W i)) Q * Matrix.fromBlocks 0 0 0 P
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hPWc, hPWt, hPcomm]
  have hLiftPSD : (P_lift * ymBootMatrix W Q * P_lift).PosSemidef :=
    orthogonalProjector_mul_posSemidef hLiftIdem hLiftSymm hLiftComm hBoot
  have hBlock : P_lift * ymBootMatrix W Q * P_lift = Matrix.fromBlocks 0 0 0 (P * Q * P) := by
    dsimp [P_lift, ymBootMatrix]
    change Matrix.fromBlocks 0 0 0 P *
        Matrix.fromBlocks (!![(1 : ℝ)]) (Matrix.of (fun _ j => W j))
          (Matrix.of (fun i _ => W i)) Q *
        Matrix.fromBlocks 0 0 0 P =
      Matrix.fromBlocks 0 0 0 (P * Q * P)
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hPWc]
  exact ⟨hLiftIdem, hLiftSymm, hLiftComm, hLiftPSD, hBlock⟩

end SymmetryProjection

end InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin
