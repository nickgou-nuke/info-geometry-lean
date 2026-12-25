/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace InfoGeometry.Nuclear.DiracNumerovGcmWhitening

/-!
### 1. Dirac Scalar vs. Baryon Density Inequality (`∫ ρ_s < A`)
-/

section DiracScalarVectorDensity

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/--
Pointwise Dirac densities from upper (`u`) and lower (`l`) spinor components:
- Vector/baryon density: `ρ_v = u² + l²`
- Scalar density (Krein `γ⁰` form): `ρ_s = u² - l²`
-/
def diracVectorDensity (u l : R) : R := u * u + l * l
def diracScalarDensity (u l : R) : R := u * u - l * l

set_option linter.unusedSectionVars false in
theorem dirac_vector_sub_scalar_eq (u l : R) :
    diracVectorDensity u l - diracScalarDensity u l = 2 * (l * l) := by
  unfold diracVectorDensity diracScalarDensity
  ring

theorem dirac_scalar_le_vector (u l : R) :
    diracScalarDensity u l ≤ diracVectorDensity u l := by
  have h : 0 ≤ 2 * (l * l) := mul_nonneg (by norm_num) (mul_self_nonneg l)
  linarith [dirac_vector_sub_scalar_eq u l]

theorem dirac_scalar_strict_lt_vector_of_lower_ne_zero {u l : R} (hl : l ≠ 0) :
    diracScalarDensity u l < diracVectorDensity u l := by
  have h : 0 < 2 * (l * l) := mul_pos (by norm_num) (mul_self_pos.mpr hl)
  linarith [dirac_vector_sub_scalar_eq u l]

theorem dirac_abs_scalar_le_vector (u l : R) :
    -diracVectorDensity u l ≤ diracScalarDensity u l ∧
    diracScalarDensity u l ≤ diracVectorDensity u l := by
  constructor
  · have h : 0 ≤ 2 * (u * u) := mul_nonneg (by norm_num) (mul_self_nonneg u)
    unfold diracVectorDensity diracScalarDensity
    linarith
  · exact dirac_scalar_le_vector u l

end DiracScalarVectorDensity

/-!
### 2. Fourth-Order Numerov Radial Discretization Exact Cancellation (Through `O(h⁵)`)
-/

section NumerovFourthOrder

variable {R : Type*} [CommRing R]

/--
Exact denominator-free 5th-order Taylor jet cancellation for the Numerov radial scheme:
`y(±h)` scaled by `120` and `y''(±h)` scaled by `6` satisfy
`(y₊ - 240 y₀ + y₋) = 5 h² (y''₊ + 60 y₂ + y''₋)` identically through `O(h⁵)`,
leaving `O(h⁶)` local truncation error.
-/
theorem numerov_stencil_exact_through_h5 (y₀ y₁ y₂ y₃ y₄ y₅ h : R) :
    let yPlus120 :=
      120 * y₀ + 120 * h * y₁ + 60 * h^2 * y₂ + 20 * h^3 * y₃ + 5 * h^4 * y₄ + h^5 * y₅
    let yMinus120 :=
      120 * y₀ - 120 * h * y₁ + 60 * h^2 * y₂ - 20 * h^3 * y₃ + 5 * h^4 * y₄ - h^5 * y₅
    let y2Plus6 :=
      6 * y₂ + 6 * h * y₃ + 3 * h^2 * y₄ + h^3 * y₅
    let y2Minus6 :=
      6 * y₂ - 6 * h * y₃ + 3 * h^2 * y₄ - h^3 * y₅
    3 * (yPlus120 - 240 * y₀ + yMinus120) - 5 * h^2 * (y2Plus6 + 60 * y₂ + y2Minus6) = 0 := by
  ring

/--
Numerov radial ODE step (`y'' = f`) specialization:
substituting `y''_± = f_±` and `y''₀ = f₀` into the 4th-order Numerov stencil.
-/
theorem numerov_ode_step_exact (y₀ y₁ f₀ y₃ y₄ y₅ h : R) :
    let yPlus120 :=
      120 * y₀ + 120 * h * y₁ + 60 * h^2 * f₀ + 20 * h^3 * y₃ + 5 * h^4 * y₄ + h^5 * y₅
    let yMinus120 :=
      120 * y₀ - 120 * h * y₁ + 60 * h^2 * f₀ - 20 * h^3 * y₃ + 5 * h^4 * y₄ - h^5 * y₅
    let fPlus6 :=
      6 * f₀ + 6 * h * y₃ + 3 * h^2 * y₄ + h^3 * y₅
    let fMinus6 :=
      6 * f₀ - 6 * h * y₃ + 3 * h^2 * y₄ - h^3 * y₅
    3 * (yPlus120 - 240 * y₀ + yMinus120) = 5 * h^2 * (fPlus6 + 60 * f₀ + fMinus6) := by
  have h0 := numerov_stencil_exact_through_h5 y₀ y₁ f₀ y₃ y₄ y₅ h
  exact sub_eq_zero.mp h0

end NumerovFourthOrder

/-!
### 3. Projected Hill–Wheeler Whitening (`W N W = P`) & SVD ↔ CRT Gauge Invariance
-/

section ProjectedHillWheelerWhitening

variable {A : Type*} [Ring A] [StarRing A]

set_option linter.unusedSectionVars false in
/--
Exact projected Hill–Wheeler residual identity on the kept subspace (`P y = y`):
`W (H (W y) - E N (W y)) = (W H W) y - E y`.
-/
theorem projected_hill_wheeler_residual_exact
    {N H P W y E : A}
    (hWNW : W * N * W = P)
    (hy : P * y = y)
    (hE_comm : E * W = W * E) :
    W * (H * (W * y) - E * (N * (W * y))) = (W * H * W) * y - E * y := by
  calc W * (H * (W * y) - E * (N * (W * y)))
      = (W * H * W) * y - (W * E) * (N * (W * y)) := by noncomm_ring
    _ = (W * H * W) * y - (E * W) * (N * (W * y)) := by rw [hE_comm]
    _ = (W * H * W) * y - E * ((W * N * W) * y) := by noncomm_ring
    _ = (W * H * W) * y - E * (P * y) := by rw [hWNW]
    _ = (W * H * W) * y - E * y := by rw [hy]

/--
**SVD ↔ Ozaki-II CRT Whitening Gauge Invariance Theorem:**
If `W_CRT = W_SVD * O` for a kept-subspace unitary `O` (`O⋆ O = P`, `O O⋆ = P`, `P O = O`),
then transforming kept-subspace vectors by `y_CRT = O⋆ y_SVD` leaves:
1. the projected whitening norm `W_CRT⋆ N W_CRT = P` exact,
2. the physical GCM state `W_CRT y_CRT = W_SVD y_SVD` identical,
3. the whitened eigensystem `(W_CRT⋆ H W_CRT) y_CRT = O⋆ (W_SVD H W_SVD) y_SVD` unitarily equivalent,
4. every multipole transition matrix element `B(E2) / B(E3)` strictly invariant:
   `y_{f,CRT}⋆ (W_{f,CRT}⋆ Q W_{i,CRT}) y_{i,CRT} = y_{f,SVD}⋆ (W_{f,SVD}⋆ Q W_{i,SVD}) y_{i,SVD}`.
-/
theorem svd_crt_whitening_gauge_invariance
    {N H Q P_i P_f W_i_svd W_f_svd O_i O_f y_i y_f : A}
    (hWi_star : star W_i_svd = W_i_svd)
    (hWf_star : star W_f_svd = W_f_svd)
    (hPf_star : star P_f = P_f)
    (hWi_WNW : W_i_svd * N * W_i_svd = P_i)
    (hOi_L : star O_i * O_i = P_i) (hOi_R : O_i * star O_i = P_i)
    (hOi_P : P_i * O_i = O_i)
    (hOf_R : O_f * star O_f = P_f)
    (hy_i : P_i * y_i = y_i) (hy_f : P_f * y_f = y_f) :
    let W_i_crt := W_i_svd * O_i
    let W_f_crt := W_f_svd * O_f
    let y_i_crt := star O_i * y_i
    let y_f_crt := star O_f * y_f
    star W_i_crt * N * W_i_crt = P_i ∧
    W_i_crt * y_i_crt = W_i_svd * y_i ∧
    (star W_i_crt * H * W_i_crt) * y_i_crt = star O_i * ((W_i_svd * H * W_i_svd) * y_i) ∧
    star y_f_crt * (star W_f_crt * Q * W_i_crt) * y_i_crt =
      star y_f * (star W_f_svd * Q * W_i_svd) * y_i := by
  intro W_i_crt W_f_crt y_i_crt y_f_crt
  have hWi_star_crt : star W_i_crt = star O_i * W_i_svd := by
    change star (W_i_svd * O_i) = star O_i * W_i_svd
    rw [star_mul, hWi_star]
  have hWf_star_crt : star W_f_crt = star O_f * W_f_svd := by
    change star (W_f_svd * O_f) = star O_f * W_f_svd
    rw [star_mul, hWf_star]
  have hyf_star : star y_f_crt = star y_f * O_f := by
    change star (star O_f * y_f) = star y_f * O_f
    rw [star_mul, star_star]
  have hPf_star_vec : star y_f * P_f = star y_f := by
    have h := congrArg star hy_f
    simpa [star_mul, hPf_star] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hWi_star_crt]
    calc (star O_i * W_i_svd) * N * (W_i_svd * O_i)
        = star O_i * (W_i_svd * N * W_i_svd) * O_i := by noncomm_ring
      _ = star O_i * P_i * O_i := by rw [hWi_WNW]
      _ = star O_i * O_i := by rw [mul_assoc, hOi_P]
      _ = P_i := hOi_L
  · calc (W_i_svd * O_i) * (star O_i * y_i)
        = W_i_svd * (O_i * star O_i) * y_i := by noncomm_ring
      _ = W_i_svd * (P_i * y_i) := by rw [hOi_R, mul_assoc]
      _ = W_i_svd * y_i := by rw [hy_i]
  · rw [hWi_star_crt]
    calc (star O_i * W_i_svd * H * (W_i_svd * O_i)) * (star O_i * y_i)
        = star O_i * (W_i_svd * H * W_i_svd) * (O_i * star O_i) * y_i := by noncomm_ring
      _ = star O_i * (W_i_svd * H * W_i_svd) * (P_i * y_i) := by rw [hOi_R]; noncomm_ring
      _ = star O_i * ((W_i_svd * H * W_i_svd) * y_i) := by rw [hy_i]; noncomm_ring
  · rw [hyf_star, hWf_star_crt]
    calc (star y_f * O_f) * (star O_f * W_f_svd * Q * (W_i_svd * O_i)) * (star O_i * y_i)
        = (star y_f * (O_f * star O_f)) * W_f_svd * Q * W_i_svd * ((O_i * star O_i) * y_i) := by
            noncomm_ring
      _ = (star y_f * P_f) * W_f_svd * Q * W_i_svd * (P_i * y_i) := by rw [hOf_R, hOi_R]
      _ = star y_f * W_f_svd * Q * W_i_svd * y_i := by rw [hPf_star_vec, hy_i]
      _ = star y_f * (star W_f_svd * Q * W_i_svd) * y_i := by rw [hWf_star]; noncomm_ring

end ProjectedHillWheelerWhitening

/-!
### 4. Robledo / Thouless Pfaffian Overlap Bridge (`Pf(M_Rob)² = det(M_Rob)`)
-/

section RobledoThoulessPfaffianBridge

open scoped BigOperators
open Matrix

section ThoulessBlockAndDet

variable {R : Type*} [CommRing R]

/-- Invertible-`U` Thouless overlap matrix `M_Thouless = [[Z_b^R, -I], [I, -Z_a*]]`. -/
def thoulessOverlapMatrix {n : ℕ} (ZbR ZaConj : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks ZbR (-1) 1 (-ZaConj)

/-- For skew-symmetric Thouless matrices `Z_b^Rᵀ = -Z_b^R` and `Z_a*ᵀ = -Z_a*`,
`M_Thouless` is strictly skew-symmetric: `M_Thoulessᵀ = -M_Thouless`. -/
theorem thoulessOverlapMatrix_skew {n : ℕ} {ZbR ZaConj : Matrix (Fin n) (Fin n) R}
    (hZb : ZbRᵀ = -ZbR) (hZa : ZaConjᵀ = -ZaConj) :
    (thoulessOverlapMatrix ZbR ZaConj)ᵀ = -thoulessOverlapMatrix ZbR ZaConj := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [thoulessOverlapMatrix, Matrix.transpose_apply, show ZbR j i = -ZbR i j from
      by have h := congrFun (congrFun hZb i) j; simpa [Matrix.transpose_apply] using h]
  · simp [thoulessOverlapMatrix, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · simp [thoulessOverlapMatrix, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · simp [thoulessOverlapMatrix, Matrix.transpose_apply, show ZaConj j i = -ZaConj i j from
      by have h := congrFun (congrFun hZa i) j; simpa [Matrix.transpose_apply] using h]

private theorem det_fromBlocks_zero_one_neg_one_zero (n : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R)
      (1 : Matrix (Fin n) (Fin n) R) (-1) 0).det = 1 := by
  let I : Matrix (Fin n) (Fin n) R := 1
  let Z : Matrix (Fin n) (Fin n) R := 0
  have hfac :
      Matrix.fromBlocks Z I (-I) Z =
        Matrix.fromBlocks I I Z I *
        Matrix.fromBlocks I Z (-I) I *
        Matrix.fromBlocks I I Z I := by
    simp only [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [I, Z]
  rw [show Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R)
      (1 : Matrix (Fin n) (Fin n) R) (-1) 0 = Matrix.fromBlocks Z I (-I) Z
    from rfl, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₁₂]
  simp [I, Matrix.det_one]

/-- **Exact Onishi–Yoshida / Thouless Block Determinant Identity (Arbitrary Dimension `n`):**
`det [[Z_b^R, -I_n], [I_n, -Z_a*]] = det (I_n - Z_b^R * Z_a*)`. -/
theorem thoulessOverlapMatrix_det_eq {n : ℕ} (ZbR ZaConj : Matrix (Fin n) (Fin n) R) :
    (thoulessOverlapMatrix ZbR ZaConj).det = (1 - ZbR * ZaConj).det := by
  have hL :
      Matrix.fromBlocks 1 (-ZbR) 0 1 * thoulessOverlapMatrix ZbR ZaConj =
        Matrix.fromBlocks 0 (-(1 - ZbR * ZaConj)) 1 (-ZaConj) := by
    unfold thoulessOverlapMatrix
    simp only [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg, add_comm]
  have hS :
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) 1 (-1) 0 *
        Matrix.fromBlocks 0 (-(1 - ZbR * ZaConj)) 1 (-ZaConj) =
        Matrix.fromBlocks 1 (-ZaConj) 0 (1 - ZbR * ZaConj) := by
    simp only [Matrix.fromBlocks_multiply]
    congr 1 <;> simp
  have hdet1 := congrArg Matrix.det hL
  have hdet2 := congrArg Matrix.det hS
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, one_mul] at hdet1
  rw [Matrix.det_mul, det_fromBlocks_zero_one_neg_one_zero, one_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet2
  exact hdet1.trans hdet2

/-- Unpaired Hartree–Fock (`V = 0`, `Z_a = Z_b = 0`) Thouless determinant equals `1`. -/
theorem thoulessOverlapMatrix_hf_det_one (n : ℕ) :
    (thoulessOverlapMatrix (0 : Matrix (Fin n) (Fin n) R) 0).det = 1 := by
  rw [thoulessOverlapMatrix_det_eq, zero_mul, sub_zero, Matrix.det_one]

/-- Canonical `2 × 2` skew-symmetric block `[[0, a], [-a, 0]]`. -/
def skewBlock2 (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, a; -a, 0]

/-- Canonical `2p × 2p` block-diagonal skew-symmetric matrix. -/
def blockSkewMatrix2n (p : ℕ) (a : Fin p → R) :
    Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) R :=
  Matrix.blockDiagonal (fun k => skewBlock2 (a k))

/-- Pfaffian of the `2p × 2p` canonical block-diagonal skew matrix. -/
def pfaffianBlock2n (p : ℕ) (a : Fin p → R) : R :=
  ∏ k : Fin p, a k

theorem pfaffianBlock2n_sq_eq_det (p : ℕ) (a : Fin p → R) :
    (pfaffianBlock2n p a) ^ 2 = (blockSkewMatrix2n p a).det := by
  unfold pfaffianBlock2n blockSkewMatrix2n
  rw [Matrix.det_blockDiagonal]
  have hdet2 : ∀ x : R, (skewBlock2 x).det = x ^ 2 := by
    intro x
    simp [skewBlock2, Matrix.det_fin_two, pow_two]
  simp only [hdet2]
  rw [Finset.prod_pow]

/-- Exact 4×4 block Pfaffian on `Fin 2 ⊕ Fin 2`. -/
def pfaffian4Block (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : R :=
  M (Sum.inl 0) (Sum.inl 1) * M (Sum.inr 0) (Sum.inr 1) -
  M (Sum.inl 0) (Sum.inr 0) * M (Sum.inl 1) (Sum.inr 1) +
  M (Sum.inl 0) (Sum.inr 1) * M (Sum.inl 1) (Sum.inr 0)

/-- Exact identity `Pf(M)² = det(M)` for any 4×4 alternating skew-symmetric block matrix
(`Mᵀ = -M` and `∀ i, M i i = 0`) over any commutative ring `R`. -/
theorem pfaffian4Block_sq_eq_det_of_alt (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
    (hskew : Mᵀ = -M) (hdiag : ∀ i, M i i = 0) :
    (pfaffian4Block M) ^ 2 = M.det := by
  have hent : ∀ i j : Fin 2 ⊕ Fin 2, M j i = -M i j := by
    intro i j
    have h := congrFun (congrFun hskew i) j
    simpa [Matrix.transpose_apply] using h
  have hdet_eq : M.det = (M.reindex finSumFinEquiv finSumFinEquiv).det :=
    (Matrix.det_reindex_self finSumFinEquiv M).symm
  rw [hdet_eq]
  set N : Matrix (Fin 4) (Fin 4) R := M.reindex finSumFinEquiv finSumFinEquiv
  have hN_ent : ∀ i j : Fin 4, N j i = -N i j := fun i j =>
    hent (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  have hN_diag : ∀ i : Fin 4, N i i = 0 := fun i =>
    hdiag (finSumFinEquiv.symm i)
  have hN00 : N 0 0 = 0 := hN_diag 0
  have hN11 : N 1 1 = 0 := hN_diag 1
  have hN22 : N 2 2 = 0 := hN_diag 2
  have hN33 : N 3 3 = 0 := hN_diag 3
  have hN10 : N 1 0 = -N 0 1 := hN_ent 0 1
  have hN20 : N 2 0 = -N 0 2 := hN_ent 0 2
  have hN30 : N 3 0 = -N 0 3 := hN_ent 0 3
  have hN21 : N 2 1 = -N 1 2 := hN_ent 1 2
  have hN31 : N 3 1 = -N 1 3 := hN_ent 1 3
  have hN32 : N 3 2 = -N 2 3 := hN_ent 2 3
  have hpf_eq : pfaffian4Block M = N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2 := by
    have h01 : N 0 1 = M (Sum.inl 0) (Sum.inl 1) := rfl
    have h23 : N 2 3 = M (Sum.inr 0) (Sum.inr 1) := rfl
    have h02 : N 0 2 = M (Sum.inl 0) (Sum.inr 0) := rfl
    have h13 : N 1 3 = M (Sum.inl 1) (Sum.inr 1) := rfl
    have h03 : N 0 3 = M (Sum.inl 0) (Sum.inr 1) := rfl
    have h12 : N 1 2 = M (Sum.inl 1) (Sum.inr 0) := rfl
    rw [h01, h23, h02, h13, h03, h12]
    rfl
  rw [hpf_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue, Fin.succAbove]
  norm_num [hN00, hN11, hN22, hN33, hN10, hN20, hN30, hN21, hN31, hN32]
  ring

/-- Over any commutative domain of characteristic zero (including `ℝ` and `ℂ`), skew-symmetry
`Mᵀ = -M` implies zero diagonal and `Pf(M)² = det(M)` for `4 × 4` block matrices. -/
theorem pfaffian4Block_skew_sq_eq_det [NoZeroDivisors R] [CharZero R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (hskew : Mᵀ = -M) :
    (pfaffian4Block M) ^ 2 = M.det := by
  refine pfaffian4Block_sq_eq_det_of_alt M hskew (fun i => ?_)
  have h := congrFun (congrFun hskew i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h2 : (2 : R) * M i i = 0 := by
    calc (2 : R) * M i i = M i i + M i i := two_mul (M i i)
      _ = M i i + (-M i i) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end ThoulessBlockAndDet

section RobledoCanonicalAndInvariance

open Complex

/-- General `U`-free Robledo canonical-occupation overlap matrix in block form:
`M_Rob = [[V_bᵀ U_b, V_bᵀ R(Ω)ᵀ V_a*], [-V_aᴴ R(Ω) V_b, U_aᴴ V_a*]]`. -/
def robledoOverlapMatrix {n m : ℕ}
    (Va Vb Ua Ub : Matrix (Fin n) (Fin m) ℂ) (R_rot : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (Vbᵀ * Ub)
    (Vbᵀ * R_rotᵀ * Va.map star)
    (-(Vaᴴ * R_rot * Vb))
    (Uaᴴ * Va.map star)

/-- `M_Rob` is strictly skew-symmetric whenever the diagonal canonical blocks
`V_bᵀ U_b` and `U_aᴴ V_a*` are skew-symmetric (e.g. HFB `Uᵀ V + Vᵀ U = 0`). -/
theorem robledoOverlapMatrix_skew {n m : ℕ}
    {Va Vb Ua Ub : Matrix (Fin n) (Fin m) ℂ} {R_rot : Matrix (Fin n) (Fin n) ℂ}
    (hVbUb : (Vbᵀ * Ub)ᵀ = -(Vbᵀ * Ub))
    (hUaVa : (Uaᴴ * Va.map star)ᵀ = -(Uaᴴ * Va.map star)) :
    (robledoOverlapMatrix Va Vb Ua Ub R_rot)ᵀ = -robledoOverlapMatrix Va Vb Ua Ub R_rot := by
  unfold robledoOverlapMatrix
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hVbUb, hUaVa]
  have h12 : (-(Vaᴴ * R_rot * Vb))ᵀ = -(Vbᵀ * R_rotᵀ * Va.map star) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    congr 1
  have h21 : (Vbᵀ * R_rotᵀ * Va.map star)ᵀ = Vaᴴ * R_rot * Vb := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 1
  rw [h12, h21, neg_neg]

/-- Canonical 1-pair (`n = 2`) BCS Bogoliubov blocks: `U = diag(u, u)` and
`V = [[0, v], [-v, 0]]`. -/
def bcsPairU (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u, 0; 0, u]

def bcsPairV (v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, v; -v, 0]

/-- Explicit 1-pair Robledo overlap matrix for `(u_a, v_a)` and `(u_b, v_b)` at `R(Ω) = I_2`. -/
def robledoPairBlock (ua va ub vb : ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  robledoOverlapMatrix (bcsPairV va) (bcsPairV vb) (bcsPairU ua) (bcsPairU ub) 1

theorem robledoPairBlock_skew (ua va ub vb : ℂ) :
    (robledoPairBlock ua va ub vb)ᵀ = -robledoPairBlock ua va ub vb := by
  unfold robledoPairBlock
  refine robledoOverlapMatrix_skew ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bcsPairV, bcsPairU, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bcsPairV, bcsPairU, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- **1-Pair Robledo Pfaffian Determinant Identity:** `Pf(M_Rob)² = det(M_Rob)`. -/
theorem robledoPairBlock_pfaffian_sq_eq_det (ua va ub vb : ℂ) :
    (pfaffian4Block (robledoPairBlock ua va ub vb)) ^ 2 =
      (robledoPairBlock ua va ub vb).det :=
  pfaffian4Block_skew_sq_eq_det _ (robledoPairBlock_skew ua va ub vb)

/-- Exact 1-pair Robledo Pfaffian value:
`Pf(M_Rob) = -(v_a* * v_b * (u_a* * u_b + v_a* * v_b))`. -/
theorem robledoPairBlock_pfaffian_eq (ua va ub vb : ℂ) :
    pfaffian4Block (robledoPairBlock ua va ub vb) =
      -(star va * vb * (star ua * ub + star va * vb)) := by
  unfold pfaffian4Block robledoPairBlock robledoOverlapMatrix bcsPairU bcsPairV
  simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ring

/-- **1-Pair BCS Exact Overlap Reduction (General `U`-free Robledo Formula):**
for `v_a ≠ 0`, `v_b ≠ 0`,
`((-1) / (v_a* * v_b)) * Pf(M_Rob) = u_a* * u_b + v_a* * v_b`.
In particular, for a normalized state `(u_a = u_b = u, v_a = v_b = v)` with `u* u + v* v = 1`,
the Robledo overlap equals `1`. -/
theorem robledoPairBlock_bcs_exact {ua va ub vb : ℂ}
    (hva : va ≠ 0) (hvb : vb ≠ 0) :
    ((-1 : ℂ) / (star va * vb)) * pfaffian4Block (robledoPairBlock ua va ub vb) =
      star ua * ub + star va * vb := by
  rw [robledoPairBlock_pfaffian_eq]
  have hne : star va * vb ≠ 0 := mul_ne_zero (star_ne_zero.mpr hva) hvb
  calc ((-1 : ℂ) / (star va * vb)) * -(star va * vb * (star ua * ub + star va * vb))
      = ((star va * vb) / (star va * vb)) * (star ua * ub + star va * vb) := by ring
    _ = 1 * (star ua * ub + star va * vb) := by rw [div_self hne]
    _ = star ua * ub + star va * vb := one_mul _

theorem robledoPairBlock_bcs_self_norm_one {u v : ℂ}
    (hv : v ≠ 0) (hnorm : star u * u + star v * v = 1) :
    ((-1 : ℂ) / (star v * v)) * pfaffian4Block (robledoPairBlock u v u v) = 1 := by
  rw [robledoPairBlock_bcs_exact hv hv, hnorm]

/-- Multi-pair (`n_occ = 2p`) block-diagonal Robledo matrix and its exact Pfaffian. -/
def robledoMultiPairMatrix (p : ℕ) (ua va ub vb : Fin p → ℂ) :
    Matrix ((Fin 2 ⊕ Fin 2) × Fin p) ((Fin 2 ⊕ Fin 2) × Fin p) ℂ :=
  Matrix.blockDiagonal (fun k => robledoPairBlock (ua k) (va k) (ub k) (vb k))

def robledoMultiPairPfaffian (p : ℕ) (ua va ub vb : Fin p → ℂ) : ℂ :=
  ∏ k : Fin p, pfaffian4Block (robledoPairBlock (ua k) (va k) (ub k) (vb k))

theorem robledoMultiPairMatrix_skew (p : ℕ) (ua va ub vb : Fin p → ℂ) :
    (robledoMultiPairMatrix p ua va ub vb)ᵀ = -robledoMultiPairMatrix p ua va ub vb := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [robledoMultiPairMatrix, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.blockDiagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1
    have h := congrFun (congrFun (robledoPairBlock_skew (ua k₂) (va k₂) (ub k₂) (vb k₂)) i₁) i₂
    simpa [Matrix.transpose_apply] using h
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **Multi-Pair Robledo Pfaffian Determinant Identity:**
`Pf(M_Rob)² = det(M_Rob)` for arbitrary `p` canonical occupied pairs (`n_occ = 2p`). -/
theorem robledoMultiPairPfaffian_sq_eq_det (p : ℕ) (ua va ub vb : Fin p → ℂ) :
    (robledoMultiPairPfaffian p ua va ub vb) ^ 2 =
      (robledoMultiPairMatrix p ua va ub vb).det := by
  unfold robledoMultiPairPfaffian robledoMultiPairMatrix
  rw [Matrix.det_blockDiagonal]
  have hsq :
      (∏ k : Fin p, pfaffian4Block (robledoPairBlock (ua k) (va k) (ub k) (vb k))) ^ 2 =
        ∏ k : Fin p, (pfaffian4Block (robledoPairBlock (ua k) (va k) (ub k) (vb k))) ^ 2 := by
    rw [Finset.prod_pow]
  rw [hsq]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact robledoPairBlock_pfaffian_sq_eq_det (ua k) (va k) (ub k) (vb k)

/-- **Multi-Pair BCS Exact Overlap Reduction (`n_occ = 2p`):**
`((-1)^p / (∏ v_a* * ∏ v_b)) * Pf(M_Rob) = ∏ (u_a* * u_b + v_a* * v_b)`. -/
theorem robledoMultiPair_bcs_exact (p : ℕ) (ua va ub vb : Fin p → ℂ)
    (hva : ∀ k, va k ≠ 0) (hvb : ∀ k, vb k ≠ 0) :
    ((-1 : ℂ) ^ p / ((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k))) *
        robledoMultiPairPfaffian p ua va ub vb =
      ∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k) := by
  unfold robledoMultiPairPfaffian
  have hprod_pf :
      ∏ k : Fin p, pfaffian4Block (robledoPairBlock (ua k) (va k) (ub k) (vb k)) =
        ∏ k : Fin p, (-(star (va k) * vb k * (star (ua k) * ub k + star (va k) * vb k))) := by
    refine Finset.prod_congr rfl fun k _ => robledoPairBlock_pfaffian_eq (ua k) (va k) (ub k) (vb k)
  rw [hprod_pf]
  have hsplit :
      (∏ k : Fin p, (-(star (va k) * vb k * (star (ua k) * ub k + star (va k) * vb k)))) =
        (-1 : ℂ) ^ p *
          (((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k)) *
            (∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k))) := by
    calc (∏ k : Fin p, (-(star (va k) * vb k * (star (ua k) * ub k + star (va k) * vb k))))
        = ∏ k : Fin p, ((-1 : ℂ) * ((star (va k) * vb k) *
            (star (ua k) * ub k + star (va k) * vb k))) := by
              refine Finset.prod_congr rfl fun k _ => by ring
      _ = (∏ _k : Fin p, (-1 : ℂ)) *
            ∏ k : Fin p, ((star (va k) * vb k) *
              (star (ua k) * ub k + star (va k) * vb k)) := by
            rw [Finset.prod_mul_distrib]
      _ = (-1 : ℂ) ^ p *
            ((∏ k : Fin p, (star (va k) * vb k)) *
              (∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib]
      _ = (-1 : ℂ) ^ p *
            (((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k)) *
              (∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k))) := by
            rw [Finset.prod_mul_distrib]
  rw [hsplit]
  have hne : (∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => star_ne_zero.mpr (hva k)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hvb k
  have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← mul_pow]
    norm_num
  calc ((-1 : ℂ) ^ p / ((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k))) *
        ((-1 : ℂ) ^ p *
          (((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k)) *
            (∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k))))
      = (((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) *
          ((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k)) /
          ((∏ k : Fin p, star (va k)) * (∏ k : Fin p, vb k))) *
          (∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k)) := by ring
    _ = ∏ k : Fin p, (star (ua k) * ub k + star (va k) * vb k) := by
          rw [hsign, one_mul, div_self hne, one_mul]

/-- Invertible-`U` Thouless 1-pair (`n = 2`) overlap reduction:
in the unpaired HF limit (`v = 0`), `-(u_a* * u_b) * Pf([[0, -I_2], [I_2, 0]]) = u_a* * u_b`;
for general BCS (`z_a* = v_a* / u_a*`, `z_b = v_b / u_b`),
`-(u_a* * u_b) * Pf(M_Thouless) = u_a* * u_b + v_a* * v_b` and `Pf² = det`. -/
theorem thoulessPairBlock_hf_and_bcs (ua va ub vb : ℂ) :
    (-1 : ℂ) * pfaffian4Block (thoulessOverlapMatrix (0 : Matrix (Fin 2) (Fin 2) ℂ) 0) = 1 ∧
    (pfaffian4Block (thoulessOverlapMatrix (bcsPairV (vb / ub)) (bcsPairV (star va / star ua)))) ^ 2 =
      (thoulessOverlapMatrix (bcsPairV (vb / ub)) (bcsPairV (star va / star ua))).det := by
  refine ⟨?_, ?_⟩
  · simp [pfaffian4Block, thoulessOverlapMatrix, Matrix.fromBlocks]
  · refine pfaffian4Block_skew_sq_eq_det _ (thoulessOverlapMatrix_skew ?_ ?_)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [bcsPairV, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [bcsPairV, Matrix.transpose_apply]

theorem thoulessPairBlock_bcs_exact {ua va ub vb : ℂ}
    (hua : ua ≠ 0) (hub : ub ≠ 0) :
    (-(star ua * ub)) *
        pfaffian4Block (thoulessOverlapMatrix (bcsPairV (vb / ub)) (bcsPairV (star va / star ua))) =
      star ua * ub + star va * vb := by
  have hpf :
      pfaffian4Block (thoulessOverlapMatrix (bcsPairV (vb / ub)) (bcsPairV (star va / star ua))) =
        -(1 + (vb / ub) * (star va / star ua)) := by
    simp [pfaffian4Block, thoulessOverlapMatrix, bcsPairV, Matrix.fromBlocks]
    ring
  rw [hpf]
  have hua' : star ua ≠ 0 := star_ne_zero.mpr hua
  field_simp [hua', hub]

/-- **Sign-Consistent Phase-Free Norm Overlap Invariance Under Unitary Basis Rotation:**
Under any `U(n)` single-particle unitary transformation `Q` (`Q * Qᴴ = 1`),
the Thouless matrix transforms by congruence `diag(Q, Q*) * M * diag(Qᵀ, Qᴴ)`, preserving
both skew-symmetry and the exact overlap determinant `det(M)` (and hence `|Pf(M)|²` and
phase-free norm overlap `|⟨Φ_a | Φ_b⟩|`) without sign or phase drift. -/
theorem thoulessOverlapMatrix_unitary_basis_invariance {n : ℕ}
    (Q ZbR ZaConj : Matrix (Fin n) (Fin n) ℂ)
    (hQ_unit : Q * Qᴴ = 1) :
    let U_blk := Matrix.fromBlocks Q 0 0 (Q.map star)
    let M := thoulessOverlapMatrix ZbR ZaConj
    let M_rot := thoulessOverlapMatrix (Q * ZbR * Qᵀ) (Q.map star * ZaConj * Qᴴ)
    U_blk * M * U_blkᵀ = M_rot ∧
    M_rot.det = M.det := by
  intro U_blk M M_rot
  have hQstar_T : (Q.map (starRingEnd ℂ))ᵀ = Qᴴ := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]
  have hQQstarT : Q * (Q.map (starRingEnd ℂ))ᵀ = 1 := by
    rw [hQstar_T, hQ_unit]
  have hQstarQT : Q.map (starRingEnd ℂ) * Qᵀ = 1 := by
    have h : Q.map (starRingEnd ℂ) * Qᵀ = (Q * Qᴴ).map (starRingEnd ℂ) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [h, hQ_unit]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hconj : U_blk * M * U_blkᵀ = M_rot := by
    dsimp [U_blk, M, M_rot, thoulessOverlapMatrix]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp [Matrix.mul_assoc]
    · simp [hQQstarT]
    · simp [hQstarQT]
    · simp [hQstar_T, Matrix.mul_assoc]
  have hdetU : U_blk.det * U_blkᵀ.det = 1 := by
    dsimp [U_blk]
    rw [Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁]
    have hmap : (Q.map (starRingEnd ℂ)).det = star Q.det := by
      have h : Q.map (starRingEnd ℂ) = Qᵀᴴ := by
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [h, Matrix.det_conjTranspose, Matrix.det_transpose]
    rw [hmap]
    have hmul : Q.det * star Q.det = 1 := by
      have hd := congrArg Matrix.det hQ_unit
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
      exact hd
    calc (Q.det * star Q.det) * (Q.det * star Q.det) = 1 * 1 := by rw [hmul]
      _ = 1 := one_mul 1
  refine ⟨hconj, ?_⟩
  rw [← hconj, Matrix.det_mul, Matrix.det_mul]
  calc (U_blk.det * M.det) * U_blkᵀ.det = (U_blk.det * U_blkᵀ.det) * M.det := by ring
    _ = 1 * M.det := by rw [hdetU]
    _ = M.det := one_mul _

/-- **Phase-Free Norm Overlap Invariance Under Bogoliubov Congruence (`det(C) = ±1` or `|det(C)| = 1`):**
for any real Bogoliubov / orthogonal transformation `C` (`Cᵀ C = 1` or `C.det ^ 2 = 1`) and
real skew-symmetric overlap matrix `M` with `pf_M ^ 2 = M.det` and `pf_CM ^ 2 = (C * M * Cᵀ).det`,
`|pf_CM| = |pf_M|` identically, independent of branch sign. -/
theorem bogoliubov_phase_free_norm_overlap_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C M : Matrix ι ι ℝ) (hC : C.det ^ 2 = 1)
    {pf_M pf_CM : ℝ} (hpf_M : pf_M ^ 2 = M.det) (hpf_CM : pf_CM ^ 2 = (C * M * Cᵀ).det) :
    (C * M * Cᵀ).det = M.det ∧ |pf_CM| = |pf_M| := by
  have hdet : (C * M * Cᵀ).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc (C.det * M.det) * C.det = C.det ^ 2 * M.det := by ring
      _ = 1 * M.det := by rw [hC]
      _ = M.det := one_mul _
  refine ⟨hdet, ?_⟩
  have hsq : |pf_CM| ^ 2 = |pf_M| ^ 2 := by
    rw [sq_abs, sq_abs, hpf_CM, hdet, hpf_M]
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

end RobledoCanonicalAndInvariance

end RobledoThoulessPfaffianBridge

end InfoGeometry.Nuclear.DiracNumerovGcmWhitening
