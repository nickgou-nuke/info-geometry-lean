/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Kato–Bruhat Horizon Exactness and Onishi–Thouless Frame Correspondence

This module formalizes the noncommutative two-projection Kato–Bruhat horizon algebra and its
finite-dimensional Hermitian and frame/overlap specializations:

1. **Bare noncommutative ring algebra (`[Ring A]`)**:
   - `katoUpsilon R₀ R := R₀ * R + (1 - R) * (1 - R₀)` and `diffOp R₀ R := R - R₀`.
   - `katoUpsilon_eq_one_sub_sq`: for idempotents `R₀² = R₀` and `R² = R`,
     `Υ(R₀, R) = 1 - (R - R₀)²`.
   - Commutation (`katoUpsilon_comm_left`, `katoUpsilon_comm_right`), corner compression
     (`left_mul_katoUpsilon`, `compl_left_mul_katoUpsilon`), and horizon equivalences
     (`katoUpsilon_eq_zero_iff_diff_sq_eq_one`, `katoUpsilon_eq_zero_of_compl`,
     `katoUpsilon_eq_zero_iff_compl_of_mul_zero`).
2. **Hermitian star-projection equivalence and non-Hermitian obstruction**:
   - `katoUpsilon_nonhermitian_counterexample`: explicit `2 × 2` real upper-triangular witness
     with `R₀² = R₀`, `R² = R`, `R₀ᴴ = R₀`, `Rᴴ ≠ R`, `Υ(R₀, R) = 0`, and `(R - R₀)² = 1`,
     yet `R ≠ 1 - R₀`.
   - `katoUpsilon_eq_zero_iff_compl_matrix` and `diff_sq_eq_one_iff_compl_matrix`: for Hermitian
     projections over any `[PartialOrder 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]` (including `ℝ`
     and `ℂ` under `ComplexOrder`), `Υ(R₀, R) = 0 ↔ (R - R₀)² = 1 ↔ R = 1 - R₀`.
3. **Module kernel and Onishi–Thouless frame/singular-value correspondence**:
   - `katoUpsilon_smul_eq_zero_iff` and `katoUpsilon_mulVec_eq_zero_iff`:
     `Υ(R₀, R) • v = 0 ↔ (R - R₀)² • v = v`.
   - For orthonormal frames `W₀ᴴ * W₀ = 1` and `Wᴴ * W = 1` with `R₀ = W₀ * W₀ᴴ`, `R = W * Wᴴ`,
     and overlap `M = W₀ᴴ * W`:
     - `frameProj_idem`, `frameProj_hermitian`,
     - `frameProj_katoUpsilon_corner` / `frameProj_katoUpsilon_corner_real`,
     - `frame_compress_katoUpsilon` / `frame_compress_katoUpsilon_real`: `W₀ᴴ Υ W₀ = M Mᴴ`,
     - `frame_katoUpsilon_rayleigh_eq_overlap_norm`: `vᴴ Υ v = ‖Mᴴ u‖²` for `v = W₀ u`,
     - `frame_katoUpsilon_kernel_iff_overlap_kernel`: `Υ (W₀ u) = 0 ↔ Mᴴ u = 0 ↔ Wᴴ (W₀ u) = 0`.
-/

namespace InfoGeometry.OperatorAlgebra.KatoBruhatHorizonExactness

open scoped Matrix

/-! ### 1. Bare Noncommutative Ring Algebra -/

section BareRing

variable {A : Type*} [Ring A]

/-- Kato's transition operator `Υ(R₀, R) = R₀ R + (1 - R)(1 - R₀)`. -/
def katoUpsilon (R₀ R : A) : A := R₀ * R + (1 - R) * (1 - R₀)

/-- Projection difference operator `D = R - R₀`. -/
def diffOp (R₀ R : A) : A := R - R₀

/-- For any two idempotents `R₀² = R₀` and `R² = R`, Kato's transition operator equals
`1 - (R - R₀)²`. -/
theorem katoUpsilon_eq_one_sub_sq {R₀ R : A}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) :
    katoUpsilon R₀ R = 1 - (R - R₀) * (R - R₀) := by
  unfold katoUpsilon
  calc
    R₀ * R + (1 - R) * (1 - R₀)
        = 1 - (R - R₀) * (R - R₀) + (R * R - R) + (R₀ * R₀ - R₀) := by noncomm_ring
    _ = 1 - (R - R₀) * (R - R₀) := by rw [hR, hR₀]; noncomm_ring

/-- Difference-operator phrasing of `katoUpsilon_eq_one_sub_sq`. -/
theorem katoUpsilon_eq_one_sub_diffOp_sq {R₀ R : A}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) :
    katoUpsilon R₀ R = 1 - diffOp R₀ R * diffOp R₀ R :=
  katoUpsilon_eq_one_sub_sq hR₀ hR

/-- Left corner compression of `katoUpsilon`: `R₀ * Υ(R₀, R) = R₀ * R * R₀` when `R₀² = R₀`. -/
theorem left_mul_katoUpsilon {R₀ R : A} (hR₀ : R₀ * R₀ = R₀) :
    R₀ * katoUpsilon R₀ R = R₀ * R * R₀ := by
  unfold katoUpsilon
  calc
    R₀ * (R₀ * R + (1 - R) * (1 - R₀))
        = R₀ * R * R₀ + (R₀ * R₀ - R₀) * R + (R₀ - R₀ * R₀) := by noncomm_ring
    _ = R₀ * R * R₀ := by rw [hR₀]; noncomm_ring

/-- Kato's transition operator commutes with the left idempotent `R₀`. -/
theorem katoUpsilon_comm_left {R₀ R : A} (hR₀ : R₀ * R₀ = R₀) :
    katoUpsilon R₀ R * R₀ = R₀ * katoUpsilon R₀ R := by
  rw [left_mul_katoUpsilon hR₀]
  unfold katoUpsilon
  calc
    (R₀ * R + (1 - R) * (1 - R₀)) * R₀
        = R₀ * R * R₀ + (1 - R) * (R₀ - R₀ * R₀) := by noncomm_ring
    _ = R₀ * R * R₀ := by rw [hR₀]; noncomm_ring

/-- Kato's transition operator commutes with the right idempotent `R`. -/
theorem katoUpsilon_comm_right {R₀ R : A} (hR : R * R = R) :
    katoUpsilon R₀ R * R = R * katoUpsilon R₀ R := by
  unfold katoUpsilon
  calc
    (R₀ * R + (1 - R) * (1 - R₀)) * R
        = R * R₀ * R + R₀ * (R * R - R) + (R - R * R) := by noncomm_ring
    _ = R * R₀ * R := by rw [hR]; noncomm_ring
    _ = R * R₀ * R + (R - R * R) * (1 - R₀) := by rw [hR]; noncomm_ring
    _ = R * (R₀ * R + (1 - R) * (1 - R₀)) := by noncomm_ring

/-- Complementary-corner compression of `katoUpsilon`:
`(1 - R₀) * Υ(R₀, R) = (1 - R₀) * (1 - R) * (1 - R₀)` when `R₀² = R₀`. -/
theorem compl_left_mul_katoUpsilon {R₀ R : A} (hR₀ : R₀ * R₀ = R₀) :
    (1 - R₀) * katoUpsilon R₀ R = (1 - R₀) * (1 - R) * (1 - R₀) := by
  unfold katoUpsilon
  calc
    (1 - R₀) * (R₀ * R + (1 - R) * (1 - R₀))
        = (1 - R₀) * (1 - R) * (1 - R₀) + (R₀ - R₀ * R₀) * R := by noncomm_ring
    _ = (1 - R₀) * (1 - R) * (1 - R₀) := by rw [hR₀]; noncomm_ring

/-- In any ring, for two idempotents `R₀` and `R`, `Υ(R₀, R) = 0 ↔ (R - R₀)² = 1`. -/
theorem katoUpsilon_eq_zero_iff_diff_sq_eq_one {R₀ R : A}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) :
    katoUpsilon R₀ R = 0 ↔ (R - R₀) * (R - R₀) = 1 := by
  rw [katoUpsilon_eq_one_sub_sq hR₀ hR, sub_eq_zero, eq_comm]

/-- If `R₀² = R₀` and `R = 1 - R₀`, then `Υ(R₀, R) = 0`. -/
theorem katoUpsilon_eq_zero_of_compl {R₀ R : A}
    (hR₀ : R₀ * R₀ = R₀) (hcompl : R = 1 - R₀) :
    katoUpsilon R₀ R = 0 := by
  subst hcompl
  unfold katoUpsilon
  calc
    R₀ * (1 - R₀) + (1 - (1 - R₀)) * (1 - R₀)
        = 2 * (R₀ - R₀ * R₀) := by noncomm_ring
    _ = 0 := by rw [hR₀]; noncomm_ring

/-- When both cross-products vanish (`R₀ * R = 0` and `R * R₀ = 0`), `Υ(R₀, R) = 0`
characterizes exact complementarity `R = 1 - R₀`. -/
theorem katoUpsilon_eq_zero_iff_compl_of_mul_zero {R₀ R : A}
    (h0 : R₀ * R = 0) (h1 : R * R₀ = 0) :
    katoUpsilon R₀ R = 0 ↔ R = 1 - R₀ := by
  have hk : katoUpsilon R₀ R = (1 - R₀) - R := by
    unfold katoUpsilon
    calc
      R₀ * R + (1 - R) * (1 - R₀)
          = (1 - R₀) - R + R₀ * R + R * R₀ := by noncomm_ring
      _ = (1 - R₀) - R := by rw [h0, h1]; noncomm_ring
  rw [hk, sub_eq_zero, eq_comm]

end BareRing

/-! ### 2. Non-Hermitian Counterexample and Hermitian Star-Projection Equivalence -/

section MatrixHorizon

/-- Explicit `2 × 2` real orthogonal projection onto the first coordinate. -/
def counterexampleR₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Explicit `2 × 2` real upper-triangular non-Hermitian idempotent `R` satisfying
`Υ(R₀, R) = 0` and `(R - R₀)² = 1`, yet `R ≠ 1 - R₀`. -/
def counterexampleR : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]

/-- Over a noncommutative ring without Hermitian symmetry, `Υ(R₀, R) = 0` and `(R - R₀)² = 1`
do not force `R = 1 - R₀`: `counterexampleR₀` and `counterexampleR` provide an explicit `2 × 2`
real counterexample where `R₀` is Hermitian idempotent, `R` is non-Hermitian idempotent,
`Υ(R₀, R) = 0`, and `(R - R₀)² = 1`, yet `R ≠ 1 - R₀`. -/
theorem katoUpsilon_nonhermitian_counterexample :
    counterexampleR₀ * counterexampleR₀ = counterexampleR₀ ∧
      counterexampleR * counterexampleR = counterexampleR ∧
      counterexampleR₀ᴴ = counterexampleR₀ ∧
      counterexampleRᴴ ≠ counterexampleR ∧
      katoUpsilon counterexampleR₀ counterexampleR = 0 ∧
      (counterexampleR - counterexampleR₀) * (counterexampleR - counterexampleR₀) = 1 ∧
      counterexampleR ≠ 1 - counterexampleR₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, counterexampleR₀]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, counterexampleR]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [counterexampleR₀]
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [counterexampleR] at h10
  · unfold katoUpsilon
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, counterexampleR₀, counterexampleR]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, counterexampleR₀, counterexampleR]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [counterexampleR₀, counterexampleR] at h01

/-- For Hermitian idempotents (`R₀² = R₀`, `R² = R`, `R₀ᴴ = R₀`, `Rᴴ = R`) over any proper
star-ordered ring, `Υ(R₀, R) = 0 ↔ R = 1 - R₀`. -/
theorem katoUpsilon_eq_zero_iff_compl_matrix
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    {R₀ R : Matrix n n 𝕜}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R)
    (hR₀H : R₀ᴴ = R₀) (hRH : Rᴴ = R) :
    katoUpsilon R₀ R = 0 ↔ R = 1 - R₀ := by
  constructor
  · intro hυ
    have h0 : R₀ * R * R₀ = 0 := by
      rw [← left_mul_katoUpsilon hR₀, hυ, mul_zero]
    have hgram : (R * R₀)ᴴ * (R * R₀) = 0 := by
      calc
        (R * R₀)ᴴ * (R * R₀) = (R₀ᴴ * Rᴴ) * (R * R₀) := by rw [Matrix.conjTranspose_mul]
        _ = (R₀ * R) * (R * R₀) := by rw [hR₀H, hRH]
        _ = R₀ * (R * R) * R₀ := by simp only [mul_assoc]
        _ = R₀ * R * R₀ := by rw [hR]
        _ = 0 := h0
    have h1 : R * R₀ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hgram
    have h2 : R₀ * R = 0 := by
      have hconj := congrArg Matrix.conjTranspose h1
      rw [Matrix.conjTranspose_mul, hR₀H, hRH, Matrix.conjTranspose_zero] at hconj
      exact hconj
    exact (katoUpsilon_eq_zero_iff_compl_of_mul_zero h2 h1).mp hυ
  · exact katoUpsilon_eq_zero_of_compl hR₀

/-- For Hermitian idempotents over any proper star-ordered ring, `(R - R₀)² = 1 ↔ R = 1 - R₀`. -/
theorem diff_sq_eq_one_iff_compl_matrix
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    {R₀ R : Matrix n n 𝕜}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R)
    (hR₀H : R₀ᴴ = R₀) (hRH : Rᴴ = R) :
    (R - R₀) * (R - R₀) = 1 ↔ R = 1 - R₀ := by
  rw [← katoUpsilon_eq_zero_iff_diff_sq_eq_one hR₀ hR]
  exact katoUpsilon_eq_zero_iff_compl_matrix hR₀ hR hR₀H hRH

end MatrixHorizon

/-! ### 3. Module Kernel and Onishi–Thouless Frame/Singular-Value Correspondence -/

section ModuleAndFrame

/-- In any left `A`-module, `Υ(R₀, R) • v = 0 ↔ (R - R₀)² • v = v` for idempotents `R₀, R`. -/
theorem katoUpsilon_smul_eq_zero_iff {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
    {R₀ R : A} {v : V} (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) :
    katoUpsilon R₀ R • v = 0 ↔ ((R - R₀) * (R - R₀)) • v = v := by
  rw [katoUpsilon_eq_one_sub_sq hR₀ hR, sub_smul, one_smul, sub_eq_zero, eq_comm]

/-- Matrix-vector specialization of `katoUpsilon_smul_eq_zero_iff`:
`Υ(R₀, R) *ᵥ v = 0 ↔ (R - R₀)² *ᵥ v = v`. -/
theorem katoUpsilon_mulVec_eq_zero_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]
    {R₀ R : Matrix n n 𝕜} {v : n → 𝕜} (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) :
    katoUpsilon R₀ R *ᵥ v = 0 ↔ ((R - R₀) * (R - R₀)) *ᵥ v = v := by
  rw [katoUpsilon_eq_one_sub_sq hR₀ hR, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- An orthonormal frame `W` (`Wᴴ * W = 1`) induces an idempotent projector `W * Wᴴ`. -/
theorem frameProj_idem {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Ring 𝕜] [StarRing 𝕜] {W : Matrix n r 𝕜} (hW : Wᴴ * W = 1) :
    (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Wᴴ), hW, Matrix.one_mul]

/-- The frame projector `W * Wᴴ` is always Hermitian. -/
theorem frameProj_hermitian {n r 𝕜 : Type*} [Fintype r]
    [NonUnitalNonAssocSemiring 𝕜] [StarRing 𝕜] (W : Matrix n r 𝕜) :
    (W * Wᴴ)ᴴ = W * Wᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Corner compression `(W₀ W₀ᴴ)(W Wᴴ)(W₀ W₀ᴴ) = W₀ (M Mᴴ) W₀ᴴ` where `M = W₀ᴴ W`. -/
theorem frameProj_katoUpsilon_corner {n r 𝕜 : Type*} [Fintype n] [Fintype r]
    [Ring 𝕜] [StarRing 𝕜] (W₀ W : Matrix n r 𝕜) :
    (W₀ * W₀ᴴ) * (W * Wᴴ) * (W₀ * W₀ᴴ) =
      W₀ * ((W₀ᴴ * W) * (W₀ᴴ * W)ᴴ) * W₀ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Real transpose specialization of `frameProj_katoUpsilon_corner`. -/
theorem frameProj_katoUpsilon_corner_real {n r : Type*} [Fintype n] [Fintype r]
    (W₀ W : Matrix n r ℝ) :
    (W₀ * W₀ᵀ) * (W * Wᵀ) * (W₀ * W₀ᵀ) =
      W₀ * ((W₀ᵀ * W) * (W₀ᵀ * W)ᵀ) * W₀ᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    frameProj_katoUpsilon_corner W₀ W

/-- Frame compression of Kato's transition operator equals the Onishi–Thouless Gram matrix:
`W₀ᴴ * Υ(W₀ W₀ᴴ, W Wᴴ) * W₀ = (W₀ᴴ * W) * (W₀ᴴ * W)ᴴ`. -/
theorem frame_compress_katoUpsilon {n r 𝕜 : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] [Ring 𝕜] [StarRing 𝕜]
    {W₀ W : Matrix n r 𝕜} (hW₀ : W₀ᴴ * W₀ = 1) :
    W₀ᴴ * katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) * W₀ = (W₀ᴴ * W) * (W₀ᴴ * W)ᴴ := by
  have h1 : (1 - W₀ * W₀ᴴ) * W₀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW₀, Matrix.mul_one, sub_self]
  unfold katoUpsilon
  rw [Matrix.mul_add, Matrix.add_mul]
  have h2 : W₀ᴴ * ((1 - W * Wᴴ) * (1 - W₀ * W₀ᴴ)) * W₀ = 0 := by
    calc
      W₀ᴴ * ((1 - W * Wᴴ) * (1 - W₀ * W₀ᴴ)) * W₀
          = W₀ᴴ * ((1 - W * Wᴴ) * ((1 - W₀ * W₀ᴴ) * W₀)) := by
              simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.mul_zero]
  rw [h2, add_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    W₀ᴴ * (W₀ * W₀ᴴ * (W * Wᴴ)) * W₀
        = (W₀ᴴ * W₀) * (W₀ᴴ * (W * (Wᴴ * W₀))) := by simp only [Matrix.mul_assoc]
    _ = W₀ᴴ * (W * (Wᴴ * W₀)) := by rw [hW₀, Matrix.one_mul]
    _ = (W₀ᴴ * W) * (Wᴴ * W₀) := by simp only [Matrix.mul_assoc]

/-- Real transpose specialization of `frame_compress_katoUpsilon`. -/
theorem frame_compress_katoUpsilon_real {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {W₀ W : Matrix n r ℝ} (hW₀ : W₀ᵀ * W₀ = 1) :
    W₀ᵀ * katoUpsilon (W₀ * W₀ᵀ) (W * Wᵀ) * W₀ = (W₀ᵀ * W) * (W₀ᵀ * W)ᵀ := by
  have hW₀' : W₀ᴴ * W₀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW₀
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    frame_compress_katoUpsilon (W := W) hW₀'

/-- Rayleigh identity on `Ran(W₀)`: for `v = W₀ *ᵥ u`,
`star v ⬝ᵥ (Υ(W₀ W₀ᴴ, W Wᴴ) *ᵥ v) = star ((W₀ᴴ * W)ᴴ *ᵥ u) ⬝ᵥ ((W₀ᴴ * W)ᴴ *ᵥ u)`. -/
theorem frame_katoUpsilon_rayleigh_eq_overlap_norm {n r 𝕜 : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] [Ring 𝕜] [StarRing 𝕜]
    {W₀ W : Matrix n r 𝕜} (hW₀ : W₀ᴴ * W₀ = 1) (u : r → 𝕜) :
    star (W₀ *ᵥ u) ⬝ᵥ (katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u)) =
      star ((W₀ᴴ * W)ᴴ *ᵥ u) ⬝ᵥ ((W₀ᴴ * W)ᴴ *ᵥ u) := by
  calc
    star (W₀ *ᵥ u) ⬝ᵥ (katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u))
        = (star u ᵥ* W₀ᴴ) ⬝ᵥ (katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u)) := by
            rw [Matrix.star_mulVec]
    _ = star u ⬝ᵥ (W₀ᴴ *ᵥ (katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = star u ⬝ᵥ ((W₀ᴴ * katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) * W₀) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = star u ⬝ᵥ (((W₀ᴴ * W) * (W₀ᴴ * W)ᴴ) *ᵥ u) := by
          rw [frame_compress_katoUpsilon hW₀]
    _ = star u ⬝ᵥ ((W₀ᴴ * W) *ᵥ ((W₀ᴴ * W)ᴴ *ᵥ u)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (star u ᵥ* (W₀ᴴ * W)) ⬝ᵥ ((W₀ᴴ * W)ᴴ *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec]
    _ = star ((W₀ᴴ * W)ᴴ *ᵥ u) ⬝ᵥ ((W₀ᴴ * W)ᴴ *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- Overlap-kernel equivalence `(W₀ᴴ * W)ᴴ *ᵥ u = 0 ↔ Wᴴ *ᵥ (W₀ *ᵥ u) = 0`. -/
theorem frame_overlap_kernel_iff_mulVec_conjTranspose {n r 𝕜 : Type*}
    [Fintype n] [Fintype r] [NonUnitalSemiring 𝕜] [StarRing 𝕜]
    (W₀ W : Matrix n r 𝕜) (u : r → 𝕜) :
    (W₀ᴴ * W)ᴴ *ᵥ u = 0 ↔ Wᴴ *ᵥ (W₀ *ᵥ u) = 0 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]

/-- Kato–Bruhat horizon exactness on `Ran(W₀)` over any proper star-ordered ring:
`Υ(W₀ W₀ᴴ, W Wᴴ) *ᵥ (W₀ *ᵥ u) = 0 ↔ (W₀ᴴ * W)ᴴ *ᵥ u = 0`. -/
theorem frame_katoUpsilon_kernel_iff_overlap_kernel
    {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    {W₀ W : Matrix n r 𝕜} (hW₀ : W₀ᴴ * W₀ = 1) (u : r → 𝕜) :
    katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u) = 0 ↔ (W₀ᴴ * W)ᴴ *ᵥ u = 0 := by
  constructor
  · intro hk
    have hray := frame_katoUpsilon_rayleigh_eq_overlap_norm (W := W) hW₀ u
    rw [hk, dotProduct_zero] at hray
    exact dotProduct_star_self_eq_zero.mp hray.symm
  · intro hM
    have hW_ortho : Wᴴ *ᵥ (W₀ *ᵥ u) = 0 :=
      (frame_overlap_kernel_iff_mulVec_conjTranspose W₀ W u).mp hM
    have hR : (W * Wᴴ) *ᵥ (W₀ *ᵥ u) = 0 := by
      rw [← Matrix.mulVec_mulVec, hW_ortho, Matrix.mulVec_zero]
    have hR₀ : (W₀ * W₀ᴴ) *ᵥ (W₀ *ᵥ u) = W₀ *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hW₀, Matrix.mul_one]
    have hcompl : (1 - W₀ * W₀ᴴ) *ᵥ (W₀ *ᵥ u) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hR₀, sub_self]
    unfold katoUpsilon
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero, zero_add,
      ← Matrix.mulVec_mulVec, hcompl, Matrix.mulVec_zero]

/-- Equivalently, `Υ(W₀ W₀ᴴ, W Wᴴ) *ᵥ (W₀ *ᵥ u) = 0` iff `W₀ *ᵥ u` is orthogonal to `Ran(W)`. -/
theorem frame_katoUpsilon_kernel_iff_range_ortho
    {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    {W₀ W : Matrix n r 𝕜} (hW₀ : W₀ᴴ * W₀ = 1) (u : r → 𝕜) :
    katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u) = 0 ↔ Wᴴ *ᵥ (W₀ *ᵥ u) = 0 :=
  (frame_katoUpsilon_kernel_iff_overlap_kernel hW₀ u).trans
    (frame_overlap_kernel_iff_mulVec_conjTranspose W₀ W u)

/-- Full horizon-eigenspace correspondence for orthonormal frames `W₀, W`:
`((W Wᴴ - W₀ W₀ᴴ)² ) *ᵥ (W₀ *ᵥ u) = W₀ *ᵥ u ↔ (W₀ᴴ * W)ᴴ *ᵥ u = 0`. -/
theorem frame_diff_sq_fixed_iff_overlap_kernel
    {n r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [IsProperStar 𝕜]
    {W₀ W : Matrix n r 𝕜} (hW₀ : W₀ᴴ * W₀ = 1) (hW : Wᴴ * W = 1) (u : r → 𝕜) :
    ((W * Wᴴ - W₀ * W₀ᴴ) * (W * Wᴴ - W₀ * W₀ᴴ)) *ᵥ (W₀ *ᵥ u) = W₀ *ᵥ u ↔
      (W₀ᴴ * W)ᴴ *ᵥ u = 0 := by
  rw [← katoUpsilon_mulVec_eq_zero_iff (frameProj_idem hW₀) (frameProj_idem hW)]
  exact frame_katoUpsilon_kernel_iff_overlap_kernel hW₀ u

end ModuleAndFrame

/-! ### 4. Instantiations over `ℝ` and `ℂ` (`ComplexOrder`) -/

section RealAndComplexInstances

open scoped ComplexOrder

/-- Real specialization of `katoUpsilon_eq_zero_iff_compl_matrix`. -/
theorem katoUpsilon_eq_zero_iff_compl_matrix_real
    {n : Type*} [Fintype n] [DecidableEq n] {R₀ R : Matrix n n ℝ}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) (hR₀T : R₀ᵀ = R₀) (hRT : Rᵀ = R) :
    katoUpsilon R₀ R = 0 ↔ R = 1 - R₀ := by
  refine katoUpsilon_eq_zero_iff_compl_matrix hR₀ hR ?_ ?_
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR₀T
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hRT

/-- Complex specialization of `katoUpsilon_eq_zero_iff_compl_matrix` under `ComplexOrder`. -/
theorem katoUpsilon_eq_zero_iff_compl_matrix_complex
    {n : Type*} [Fintype n] [DecidableEq n] {R₀ R : Matrix n n ℂ}
    (hR₀ : R₀ * R₀ = R₀) (hR : R * R = R) (hR₀H : R₀ᴴ = R₀) (hRH : Rᴴ = R) :
    katoUpsilon R₀ R = 0 ↔ R = 1 - R₀ :=
  katoUpsilon_eq_zero_iff_compl_matrix hR₀ hR hR₀H hRH

/-- Real specialization of `frame_katoUpsilon_kernel_iff_overlap_kernel`. -/
theorem frame_katoUpsilon_kernel_iff_overlap_kernel_real
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {W₀ W : Matrix n r ℝ} (hW₀ : W₀ᵀ * W₀ = 1) (u : r → ℝ) :
    katoUpsilon (W₀ * W₀ᵀ) (W * Wᵀ) *ᵥ (W₀ *ᵥ u) = 0 ↔ (W₀ᵀ * W)ᵀ *ᵥ u = 0 := by
  have hW₀' : W₀ᴴ * W₀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW₀
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    frame_katoUpsilon_kernel_iff_overlap_kernel (W := W) hW₀' u

/-- Complex specialization of `frame_katoUpsilon_kernel_iff_overlap_kernel` under
`ComplexOrder`. -/
theorem frame_katoUpsilon_kernel_iff_overlap_kernel_complex
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {W₀ W : Matrix n r ℂ} (hW₀ : W₀ᴴ * W₀ = 1) (u : r → ℂ) :
    katoUpsilon (W₀ * W₀ᴴ) (W * Wᴴ) *ᵥ (W₀ *ᵥ u) = 0 ↔ (W₀ᴴ * W)ᴴ *ᵥ u = 0 :=
  frame_katoUpsilon_kernel_iff_overlap_kernel hW₀ u

end RealAndComplexInstances

end InfoGeometry.OperatorAlgebra.KatoBruhatHorizonExactness
