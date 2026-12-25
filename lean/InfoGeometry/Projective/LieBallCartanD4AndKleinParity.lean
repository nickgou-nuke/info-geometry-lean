/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Type IV Lie Ball `D_IV^4`, 4D Minkowski Cayley Section, Dikin Barrier Hessian, and Klein Parity

Formalizes the Type IV Cartan domain (Lie ball) `D_IV^n` and its `n = 4` matrix realization:

1. **Lie Ball `D_IV^n` & Pauli Matrix Cayley/Dikin Equivalence (`n = 4`)**:
   - `lieNormSq`, `lieHolomorphicSq`, `InLieBall`, `in_lie_ball_zero`, real-slice identity,
     and `lie_cauchy_schwarz`.
   - `pauliMatrixOfVec` (`z₀ I₂ + i(z₁ σ₁ + z₂ σ₂ + z₃ σ₃)`), proving
     `det (1 - Wᴴ * W) = 1 + |z·z|² - 2‖z‖²`, `trace (1 - Wᴴ * W) = 2(1 - ‖z‖²)`,
     and `in_lie_ball4_iff_dikin_pos_def`.

2. **4D Minkowski Cayley Affine Cross-Section, Shilov Boundary, & Dikin Barrier Hessian**:
   - `OnShilovBoundary`, `shilov_real_unit_sphere`, `shilov_implies_horizon_det_zero`.
   - `cayleyTransform2 (Z ZpI_inv) := (Z - iI₂) * ZpI_inv`, proving
     `cayley_minkowski_shilov_unitary` (`Z = Zᴴ ↦ Wᴴ * W = 1`) and
     `cayley_future_tube_in_lie_ball4` (`Im Z ≻ 0 ↦ 1 - Wᴴ * W ≻ 0` and `InLieBall`).
   - `dikin_barrier_pos` and `dikin_barrier_hessian_pos_def` (second variation of
     `-log det(I₂ - Wᴴ W)` along `t ↦ t V` at `W = 0` via `HasDerivAt`).

3. **Klein Bottle Parity / Crosscap Involution**:
   - `lieConj`, `lie_conj_involutive`, invariance of `InLieBall`, `OnShilovBoundary`,
     `det (1 - Wᴴ * W)`, and `dikinBarrier`, plus `pauli_conj_equivariant`.
   - `kleinGlide (θ φ : ℝ) := (θ + π, -φ)` (`klein_glide_sq_mod_two_pi`,
     `klein_glide_no_fixed_point_mod_two_pi`, `klein_glide_det_neg_one`) and crosscap
     fixed locus `sin φ = 0`.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Topology

namespace InfoGeometry.Projective.LieBallCartanD4AndKleinParity

open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain

/-! ## Section 1: Lie Ball `D_IV^n` & Matrix Cayley/Dikin Equivalence (`n = 4`) -/

section LieBallAndPauli

/-- Squared Euclidean norm `‖z‖² = ∑ i, |zᵢ|²` on `ℂⁿ`. -/
def lieNormSq {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (z i)

/-- Holomorphic quadratic form `z · z = ∑ i, zᵢ²` on `ℂⁿ`. -/
def lieHolomorphicSq {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, z i ^ 2

/-- Membership in the Type IV Lie ball `D_IV^n`:
`‖z‖² < 1` and `1 + |z · z|² - 2 ‖z‖² > 0`. -/
def InLieBall {n : ℕ} (z : Fin n → ℂ) : Prop :=
  lieNormSq z < 1 ∧ 0 < 1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z

theorem lie_norm_sq_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ lieNormSq z :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (z i))

theorem lie_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < lieNormSq z := by
  by_contra hle
  push Not at hle
  have hzero : lieNormSq z = 0 := le_antisymm hle (lie_norm_sq_nonneg z)
  apply hz
  ext i
  have hi : Complex.normSq (z i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (z j))).mp hzero
      i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

@[simp]
theorem lie_norm_sq_zero (n : ℕ) : lieNormSq (0 : Fin n → ℂ) = 0 := by
  simp [lieNormSq]

@[simp]
theorem lie_holomorphic_sq_zero (n : ℕ) : lieHolomorphicSq (0 : Fin n → ℂ) = 0 := by
  simp [lieHolomorphicSq]

theorem in_lie_ball_zero (n : ℕ) : InLieBall (0 : Fin n → ℂ) := by
  simp [InLieBall]

/-- Real slice norm identity: for `x : Fin n → ℝ`, `‖x‖² = ∑ xᵢ²`. -/
theorem lie_norm_sq_of_real {n : ℕ} (x : Fin n → ℝ) :
    lieNormSq (fun i => (x i : ℂ)) = ∑ i : Fin n, (x i) ^ 2 := by
  simp [lieNormSq, Complex.normSq_ofReal, sq]

/-- Real slice holomorphic square identity: `(x · x) = (∑ xᵢ² : ℂ)`. -/
theorem lie_holomorphic_sq_of_real {n : ℕ} (x : Fin n → ℝ) :
    lieHolomorphicSq (fun i => (x i : ℂ)) = ((∑ i : Fin n, (x i) ^ 2 : ℝ) : ℂ) := by
  simp [lieHolomorphicSq]

/-- On the real slice `ℝⁿ ⊂ ℂⁿ`, `1 + |x · x|² - 2‖x‖² = (1 - ‖x‖²)²`. -/
theorem lie_ball_real_slice_identity {n : ℕ} (x : Fin n → ℝ) :
    1 + Complex.normSq (lieHolomorphicSq (fun i => (x i : ℂ))) -
        2 * lieNormSq (fun i => (x i : ℂ)) =
      (1 - ∑ i : Fin n, (x i) ^ 2) ^ 2 := by
  rw [lie_holomorphic_sq_of_real, lie_norm_sq_of_real, Complex.normSq_ofReal]
  ring

/-- The real slice of the Lie ball `D_IV^n` is the open Euclidean unit ball `∑ xᵢ² < 1`. -/
theorem in_lie_ball_real_slice_iff {n : ℕ} (x : Fin n → ℝ) :
    InLieBall (fun i => (x i : ℂ)) ↔ ∑ i : Fin n, (x i) ^ 2 < 1 := by
  unfold InLieBall
  rw [lie_ball_real_slice_identity, lie_norm_sq_of_real]
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, sq_pos_of_pos (sub_pos.mpr h)⟩

/-- Cauchy–Schwarz bound for the Lie holomorphic quadratic form: `|z · z|² ≤ (‖z‖²)²`. -/
theorem lie_cauchy_schwarz {n : ℕ} (z : Fin n → ℂ) :
    Complex.normSq (lieHolomorphicSq z) ≤ (lieNormSq z) ^ 2 := by
  have htri : ‖lieHolomorphicSq z‖ ≤ lieNormSq z := by
    unfold lieHolomorphicSq lieNormSq
    calc
      ‖∑ i : Fin n, z i ^ 2‖ ≤ ∑ i : Fin n, ‖z i ^ 2‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, Complex.normSq (z i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [norm_pow, Complex.normSq_eq_norm_sq]
  have hsq : ‖lieHolomorphicSq z‖ ^ 2 ≤ (lieNormSq z) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  simpa [Complex.normSq_eq_norm_sq] using hsq

/-- First Pauli matrix `σ₁ = !![0, 1; 1, 0]`. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Second Pauli matrix `σ₂ = !![0, -i; i, 0]`. -/
def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Third Pauli matrix `σ₃ = !![1, 0; 0, -1]`. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Pauli matrix embedding `W(z) = z₀ I₂ + i (z₁ σ₁ + z₂ σ₂ + z₃ σ₃)` for `z ∈ ℂ⁴`. -/
def pauliMatrixOfVec (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  z 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    Complex.I • (z 1 • pauliSigma1 + z 2 • pauliSigma2 + z 3 • pauliSigma3)

/-- Inverse Pauli coordinate extraction from a `2 × 2` complex matrix. -/
def vecOfPauliMatrix (W : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(W 0 0 + W 1 1) / 2,
    -(Complex.I / 2) * (W 0 1 + W 1 0),
    (W 0 1 - W 1 0) / 2,
    -(Complex.I / 2) * (W 0 0 - W 1 1)]

@[simp]
theorem pauli_matrix_apply_00 (z : Fin 4 → ℂ) :
    pauliMatrixOfVec z 0 0 = z 0 + Complex.I * z 3 := by
  simp [pauliMatrixOfVec, pauliSigma1, pauliSigma2, pauliSigma3]

@[simp]
theorem pauli_matrix_apply_01 (z : Fin 4 → ℂ) :
    pauliMatrixOfVec z 0 1 = Complex.I * z 1 + z 2 := by
  simp [pauliMatrixOfVec, pauliSigma1, pauliSigma2, pauliSigma3]
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp]
theorem pauli_matrix_apply_10 (z : Fin 4 → ℂ) :
    pauliMatrixOfVec z 1 0 = Complex.I * z 1 - z 2 := by
  simp [pauliMatrixOfVec, pauliSigma1, pauliSigma2, pauliSigma3]
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp]
theorem pauli_matrix_apply_11 (z : Fin 4 → ℂ) :
    pauliMatrixOfVec z 1 1 = z 0 - Complex.I * z 3 := by
  simp [pauliMatrixOfVec, pauliSigma1, pauliSigma2, pauliSigma3]
  ring

@[simp]
theorem pauli_matrix_of_vec_of_pauli (W : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliMatrixOfVec (vecOfPauliMatrix W) = W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [vecOfPauliMatrix]
    ring_nf
    rw [Complex.I_sq]
    ring

@[simp]
theorem vec_of_pauli_matrix_of_vec (z : Fin 4 → ℂ) :
    vecOfPauliMatrix (pauliMatrixOfVec z) = z := by
  ext i
  fin_cases i
  · simp [vecOfPauliMatrix]
  · simp [vecOfPauliMatrix]; ring_nf; rw [Complex.I_sq]; ring
  · simp [vecOfPauliMatrix]
  · simp [vecOfPauliMatrix]; ring_nf; rw [Complex.I_sq]; ring

/-- Determinant of `W(z)` equals the holomorphic quadratic form `z · z`. -/
theorem pauli_matrix_det (z : Fin 4 → ℂ) :
    (pauliMatrixOfVec z).det = lieHolomorphicSq z := by
  rw [Matrix.det_fin_two, pauli_matrix_apply_00, pauli_matrix_apply_01,
    pauli_matrix_apply_10, pauli_matrix_apply_11]
  unfold lieHolomorphicSq
  rw [Fin.sum_univ_four]
  calc
    (z 0 + Complex.I * z 3) * (z 0 - Complex.I * z 3) -
        (Complex.I * z 1 + z 2) * (Complex.I * z 1 - z 2)
        = z 0 ^ 2 - (Complex.I * Complex.I) * z 3 ^ 2 -
            ((Complex.I * Complex.I) * z 1 ^ 2 - z 2 ^ 2) := by ring
    _ = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by rw [Complex.I_mul_I]; ring

private theorem complex_mul_star_eq_normSq (w : ℂ) :
    w * star w = (Complex.normSq w : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private theorem complex_star_mul_eq_normSq (w : ℂ) :
    star w * w = (Complex.normSq w : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Trace of `W(z)ᴴ * W(z)` equals `2 ‖z‖²`. -/
theorem pauli_matrix_conj_mul_trace (z : Fin 4 → ℂ) :
    ((pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).trace = ((2 * lieNormSq z : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    pauli_matrix_apply_00, pauli_matrix_apply_01, pauli_matrix_apply_10, pauli_matrix_apply_11]
  have hsum :
      star (z 0 + Complex.I * z 3) * (z 0 + Complex.I * z 3) +
        star (Complex.I * z 1 - z 2) * (Complex.I * z 1 - z 2) +
        (star (Complex.I * z 1 + z 2) * (Complex.I * z 1 + z 2) +
          star (z 0 - Complex.I * z 3) * (z 0 - Complex.I * z 3)) =
      2 * (star (z 0) * z 0 + star (z 1) * z 1 + star (z 2) * z 2 + star (z 3) * z 3) := by
    simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum]
  simp only [complex_star_mul_eq_normSq, lieNormSq, Fin.sum_univ_four]
  push_cast
  ring

/-- Trace of the Dikin defect matrix `I₂ - W(z)ᴴ W(z)` equals `2(1 - ‖z‖²)`. -/
theorem pauli_matrix_dikin_trace (z : Fin 4 → ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).trace =
      ((2 * (1 - lieNormSq z) : ℝ) : ℂ) := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, pauli_matrix_conj_mul_trace]
  push_cast
  ring

/-- Exact `2 × 2` identity `det(I₂ - A) = 1 - Tr(A) + det(A)`. -/
private theorem det_one_sub_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 1 - A.trace + A.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true]
  ring

/-- Determinant of `I₂ - W(z)ᴴ W(z)` equals `1 + |z · z|² - 2‖z‖²`. -/
theorem pauli_matrix_dikin_det (z : Fin 4 → ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).det =
      ((1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z : ℝ) : ℂ) := by
  rw [det_one_sub_fin_two, pauli_matrix_conj_mul_trace, Matrix.det_mul,
    Matrix.det_conjTranspose, pauli_matrix_det]
  rw [complex_star_mul_eq_normSq]
  push_cast
  ring

private theorem isHermitian_dikin_defect (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W).IsHermitian := by
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W)ᴴ = 1 - Wᴴ * W
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private theorem isHermitian_fin_two_entries {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) :
    (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ M 1 0 = star (M 0 1) := by
  have h00 : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq 0) 0
  have h11 : star (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq 1) 1
  have h10 : star (M 0 1) = M 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq 1) 0
  refine ⟨?_, ?_, h10.symm⟩
  · have := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  · have := congrArg Complex.im h11
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith

private theorem posDef_fin_two_of_trace_pos_det_pos {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) (htr : 0 < M.trace.re) (hdet : 0 < M.det.re) :
    M.PosDef := by
  rcases isHermitian_fin_two_entries hM with ⟨h00im, h11im, h10⟩
  have htr_eq : M.trace.re = (M 0 0).re + (M 1 1).re := by
    rw [Matrix.trace_fin_two, Complex.add_re]
  have h00_eq : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00im
  have h11_eq : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11im
  have hdet_eq : M.det.re = (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) := by
    have hd : M.det = M 0 0 * M 1 1 - M 0 1 * star (M 0 1) := by
      rw [Matrix.det_fin_two, h10]
    rw [hd, complex_mul_star_eq_normSq]
    conv_lhs =>
      rw [h00_eq, h11_eq]
      rw [show ((M 0 0).re : ℂ) * ((M 1 1).re : ℂ) = (((M 0 0).re * (M 1 1).re : ℝ) : ℂ) by
        push_cast; rfl]
      rw [← Complex.ofReal_sub, Complex.ofReal_re]
  have hprod_pos : 0 < (M 0 0).re * (M 1 1).re := by
    have hns := Complex.normSq_nonneg (M 0 1)
    linarith
  have h00_pos : 0 < (M 0 0).re := by
    by_contra hle
    push Not at hle
    have h11_pos : 0 < (M 1 1).re := by linarith only [htr, htr_eq, hle]
    have : (M 0 0).re * (M 1 1).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h11_pos.le
    linarith only [hprod_pos, this]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM ?_
  intro v hv
  have hv_re :
      (star v ⬝ᵥ (M *ᵥ v)).re =
        (M 0 0).re * Complex.normSq (v 0) +
          2 * (star (v 0) * M 0 1 * v 1).re +
          (M 1 1).re * Complex.normSq (v 1) := by
    have hq :
        star v ⬝ᵥ (M *ᵥ v) =
          (M 0 0).re * (star (v 0) * v 0) +
            (star (v 0) * M 0 1 * v 1 + star (star (v 0) * M 0 1 * v 1)) +
            (M 1 1).re * (star (v 1) * v 1) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      conv_lhs => rw [h10, h00_eq, h11_eq]
      simp only [star_mul, star_star, Pi.star_apply]
      ring
    rw [hq, Complex.add_re, Complex.add_re, complex_star_mul_eq_normSq (v 0),
      complex_star_mul_eq_normSq (v 1)]
    have h1 : (((M 0 0).re : ℂ) * (Complex.normSq (v 0) : ℂ)).re =
        (M 0 0).re * Complex.normSq (v 0) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (((M 1 1).re : ℂ) * (Complex.normSq (v 1) : ℂ)).re =
        (M 1 1).re * Complex.normSq (v 1) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have h3 : (star (v 0) * M 0 1 * v 1 + star (star (v 0) * M 0 1 * v 1)).re =
        2 * (star (v 0) * M 0 1 * v 1).re := by
      rw [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [h1, h2, h3]
  have hv_im : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
    have hs : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
      calc
        star (star v ⬝ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ v := by
            rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = (star v ᵥ* M) ⬝ᵥ v := by rw [hM.eq]
        _ = star v ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec (star v) M v).symm
    have := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith only [this]
  have hcomplete :
      (M 0 0).re * (star v ⬝ᵥ (M *ᵥ v)).re =
        Complex.normSq ((M 0 0).re * v 0 + M 0 1 * v 1) +
          M.det.re * Complex.normSq (v 1) := by
    have hns_exp :
        Complex.normSq ((M 0 0).re * v 0 + M 0 1 * v 1) =
          (M 0 0).re ^ 2 * Complex.normSq (v 0) +
            2 * (M 0 0).re * (star (v 0) * M 0 1 * v 1).re +
            Complex.normSq (M 0 1) * Complex.normSq (v 1) := by
      rw [← Complex.ofReal_re (Complex.normSq ((M 0 0).re * v 0 + M 0 1 * v 1)),
        ← complex_star_mul_eq_normSq]
      have hid :
          star (((M 0 0).re : ℂ) * v 0 + M 0 1 * v 1) * (((M 0 0).re : ℂ) * v 0 + M 0 1 * v 1) =
            ((M 0 0).re ^ 2 : ℝ) * (star (v 0) * v 0) +
              ((M 0 0).re : ℂ) * (star (v 0) * M 0 1 * v 1 +
                star (star (v 0) * M 0 1 * v 1)) +
              (star (M 0 1) * M 0 1) * (star (v 1) * v 1) := by
        simp only [star_add, star_mul, star_star]
        rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [hid, complex_star_mul_eq_normSq (v 0), complex_star_mul_eq_normSq (v 1),
        complex_star_mul_eq_normSq (M 0 1)]
      have hre1 : ((((M 0 0).re ^ 2 : ℝ) : ℂ) * (Complex.normSq (v 0) : ℂ)).re =
          (M 0 0).re ^ 2 * Complex.normSq (v 0) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hre2 : (((M 0 0).re : ℂ) * (star (v 0) * M 0 1 * v 1 +
          star (star (v 0) * M 0 1 * v 1))).re =
          2 * (M 0 0).re * (star (v 0) * M 0 1 * v 1).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.star_def, Complex.conj_re]
        ring
      have hre3 : ((Complex.normSq (M 0 1) : ℂ) * (Complex.normSq (v 1) : ℂ)).re =
          Complex.normSq (M 0 1) * Complex.normSq (v 1) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [Complex.add_re, Complex.add_re, hre1, hre2, hre3]
    rw [hv_re, hns_exp, hdet_eq]
    ring
  have hpos_prod : 0 < (M 0 0).re * (star v ⬝ᵥ (M *ᵥ v)).re := by
    rw [hcomplete]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        apply hv
        ext i
        fin_cases i <;> simp [hv0, hv1]
      have hns0 : 0 < Complex.normSq ((M 0 0).re * v 0 + M 0 1 * v 1) := by
        rw [hv1, mul_zero, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
        exact mul_pos (mul_pos h00_pos h00_pos) (Complex.normSq_pos.mpr hv0)
      have hns1 : 0 ≤ M.det.re * Complex.normSq (v 1) := by
        rw [hv1, Complex.normSq_zero, mul_zero]
      linarith
    · have hns1 : 0 < M.det.re * Complex.normSq (v 1) :=
        mul_pos hdet (Complex.normSq_pos.mpr hv1)
      linarith [Complex.normSq_nonneg ((M 0 0).re * v 0 + M 0 1 * v 1)]
  have hre_pos : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := by
    nlinarith
  rw [Complex.pos_iff]
  exact ⟨hre_pos, hv_im.symm⟩

private lemma two_mul_one_sub_pos {r : ℝ} (h : r < 1) : 0 < 2 * (1 - r) := by
  linarith only [h]

private lemma lt_one_of_two_mul_one_sub_pos {r : ℝ} (h : 0 < 2 * (1 - r)) : r < 1 := by
  linarith only [h]

/-- **Lie Ball `D_IV^4` ↔ Dikin/Cayley Matrix Interior Equivalence:**
`z ∈ D_IV^4` if and only if `I₂ - W(z)ᴴ W(z)` is strictly positive definite. -/
theorem in_lie_ball4_iff_dikin_pos_def (z : Fin 4 → ℂ) :
    InLieBall z ↔ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    1 - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z
  have hHerm : M.IsHermitian := isHermitian_dikin_defect (pauliMatrixOfVec z)
  have htr : M.trace.re = 2 * (1 - lieNormSq z) := by
    rw [pauli_matrix_dikin_trace, Complex.ofReal_re]
  have hdet : M.det.re = 1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z := by
    rw [pauli_matrix_dikin_det, Complex.ofReal_re]
  constructor
  · rintro ⟨h1, h2⟩
    refine posDef_fin_two_of_trace_pos_det_pos hHerm ?_ ?_
    · rw [htr]; exact two_mul_one_sub_pos h1
    · rw [hdet]; exact h2
  · intro hpd
    have htr_pos : 0 < M.trace.re := (Complex.pos_iff.mp hpd.trace_pos).1
    have hdet_pos : 0 < M.det.re := (Complex.pos_iff.mp hpd.det_pos).1
    rw [htr] at htr_pos
    rw [hdet] at hdet_pos
    exact ⟨lt_one_of_two_mul_one_sub_pos htr_pos, hdet_pos⟩

end LieBallAndPauli

/-! ## Section 2: 4D Minkowski Cayley Cross-Section, Shilov Boundary, & Dikin Barrier -/

section ShilovCayleyAndDikinBarrier

/-- Shilov boundary `Š` of the Lie ball `D_IV^n`: `‖z‖² = 1` and `|z · z|² = 1`. -/
def OnShilovBoundary {n : ℕ} (z : Fin n → ℂ) : Prop :=
  lieNormSq z = 1 ∧ Complex.normSq (lieHolomorphicSq z) = 1

/-- Real points on the Shilov boundary form the unit sphere `S^{n-1}`. -/
theorem shilov_real_unit_sphere {n : ℕ} (x : Fin n → ℝ) :
    OnShilovBoundary (fun i => (x i : ℂ)) ↔ ∑ i : Fin n, (x i) ^ 2 = 1 := by
  unfold OnShilovBoundary
  rw [lie_norm_sq_of_real, lie_holomorphic_sq_of_real, Complex.normSq_ofReal]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, by rw [h]; ring⟩

/-- Any phase-rotated real unit vector `e^{iθ} x` (`‖x‖ = 1`) lies on the Shilov boundary. -/
theorem on_shilov_boundary_phase_real_sphere {n : ℕ} (θ : ℝ) (x : Fin n → ℝ)
    (hx : ∑ i : Fin n, (x i) ^ 2 = 1) :
    OnShilovBoundary (fun i => Complex.exp (Complex.I * θ) * (x i : ℂ)) := by
  have hexp_norm : Complex.normSq (Complex.exp (Complex.I * θ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  unfold OnShilovBoundary lieNormSq lieHolomorphicSq
  constructor
  · simp only [Complex.normSq_mul, hexp_norm, one_mul, Complex.normSq_ofReal, ← sq, hx]
  · have hsum : (∑ i : Fin n, (Complex.exp (Complex.I * θ) * (x i : ℂ)) ^ 2) =
        Complex.exp (Complex.I * θ) ^ 2 * ((∑ i : Fin n, (x i) ^ 2 : ℝ) : ℂ) := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      push_cast
      rfl
    rw [hsum, hx, Complex.ofReal_one, mul_one, pow_two, Complex.normSq_mul, hexp_norm, one_mul]

private theorem hermitian_fin_two_zero_of_trace_det {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) (htr : M.trace = 0) (hdet : M.det = 0) : M = 0 := by
  rcases isHermitian_fin_two_entries hM with ⟨h00im, h11im, h10⟩
  have htr_re : (M 0 0).re + (M 1 1).re = 0 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace_fin_two] using this
  have h11_re : (M 1 1).re = -(M 0 0).re := by linarith only [htr_re]
  have h00_eq : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00im
  have h11_eq : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11im
  have hdet_re : (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) = 0 := by
    have h0 := congrArg Complex.re hdet
    rw [Matrix.det_fin_two, h10, complex_mul_star_eq_normSq, h00_eq, h11_eq] at h0
    have hmul : ((M 0 0).re : ℂ) * ((M 1 1).re : ℂ) = (((M 0 0).re * (M 1 1).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hmul, ← Complex.ofReal_sub, Complex.ofReal_re, Complex.zero_re] at h0
    exact h0
  set a : ℝ := (M 0 0).re
  set b : ℝ := Complex.normSq (M 0 1)
  have hb_nonneg : 0 ≤ b := Complex.normSq_nonneg (M 0 1)
  have hab : a * (-a) - b = 0 := by
    rw [← h11_re]
    exact hdet_re
  have ha0 : a = 0 := by nlinarith only [sq_nonneg a, hb_nonneg, hab]
  have hb0 : b = 0 := by nlinarith only [ha0, hab]
  have hM00 : M 0 0 = 0 := by rw [h00_eq]; simpa [a] using congrArg Complex.ofReal ha0
  have hM11 : M 1 1 = 0 := by
    rw [h11_eq, h11_re]
    simpa [a] using congrArg (fun r : ℝ => ((-r : ℝ) : ℂ)) ha0
  have hM01 : M 0 1 = 0 := Complex.normSq_eq_zero.mp hb0
  have hM10 : M 1 0 = 0 := by rw [h10, hM01, star_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- On the Shilov boundary of `D_IV^4`, `W(z)` is unitary (`Wᴴ * W = 1`) and lies on the
Dikin horizon `det(I₂ - Wᴴ * W) = 0`. -/
theorem shilov_implies_horizon_det_zero {z : Fin 4 → ℂ} (hz : OnShilovBoundary z) :
    (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z = 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).det = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    1 - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z
  have hHerm : M.IsHermitian := isHermitian_dikin_defect (pauliMatrixOfVec z)
  have htr : M.trace = 0 := by
    rw [pauli_matrix_dikin_trace, hz.1]
    norm_num
  have hdet : M.det = 0 := by
    rw [pauli_matrix_dikin_det, hz.1, hz.2]
    norm_num
  have hM0 : M = 0 := hermitian_fin_two_zero_of_trace_det hHerm htr hdet
  have hunit : (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z = 1 :=
    (sub_eq_zero.mp hM0).symm
  exact ⟨hunit, hdet⟩

/-- `2 × 2` complex matrix Cayley transform `W = (Z - i I₂) (Z + i I₂)⁻¹`. -/
def cayleyTransform2 (Z ZpI_inv : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Z - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ZpI_inv

/-- Imaginary-part matrix `Im Z = (1 / (2i))(Z - Zᴴ) = -(i/2)(Z - Zᴴ)` for `Z ∈ Mat₂(ℂ)`. -/
def imagPart2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(Complex.I / 2)) • (Z - Zᴴ)

private def matrix2ComplexUnit :
    CentralImaginaryUnit (Matrix (Fin 2) (Fin 2) ℂ) where
  I := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  sq := by simp [smul_smul, Complex.I_mul_I]
  star_eq := by
    rw [star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul]
  comm M := by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- **4D Minkowski Shilov Boundary Unitarity:**
Every Hermitian `2 × 2` Minkowski matrix `Z = Zᴴ` maps under `cayleyTransform2` onto the
Shilov boundary `Wᴴ * W = 1` (and `det(I₂ - Wᴴ W) = 0`). -/
theorem cayley_minkowski_shilov_unitary (Z ZpI_inv : Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : Z.IsHermitian)
    (hL : ZpI_inv * (Z + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1) :
    let W := cayleyTransform2 Z ZpI_inv
    Wᴴ * W = 1 ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W).det = 0 := by
  intro W
  have hR : (Z + matrix2ComplexUnit.I) * ZpI_inv = 1 :=
    mul_eq_one_comm.mp hL
  have hHerm' : star Z = Z := by
    rw [Matrix.star_eq_conjTranspose]
    exact hHerm.eq
  have hW_eq : W = (Z - matrix2ComplexUnit.I) * ZpI_inv := rfl
  have hL' : ZpI_inv * (Z + matrix2ComplexUnit.I) = 1 := hL
  have hzero := CentralImaginaryUnit.cayley_shilov_boundary_hermitian
    matrix2ComplexUnit Z W ZpI_inv hHerm' hL' hW_eq
  have hR_star : ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ = 1 := by
    calc
      ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ
          = ((Z + matrix2ComplexUnit.I) * ZpI_inv)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hR]
      _ = 1 := Matrix.conjTranspose_one
  have hd : 1 - Wᴴ * W = 0 := by
    calc
      1 - Wᴴ * W
          = (ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ) * (1 - star W * W) *
              ((Z + matrix2ComplexUnit.I) * ZpI_inv) := by
            rw [hR_star, hR, one_mul, mul_one, Matrix.star_eq_conjTranspose]
      _ = ZpI_invᴴ * (star (Z + matrix2ComplexUnit.I) * (1 - star W * W) *
            (Z + matrix2ComplexUnit.I)) * ZpI_inv := by
          rw [Matrix.star_eq_conjTranspose]
          noncomm_ring
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  have hunit : Wᴴ * W = 1 := (sub_eq_zero.mp hd).symm
  exact ⟨hunit, by rw [hd, Matrix.det_zero]⟩

private lemma two_neg_I_eq_four_neg_I_div_two :
    (2 : ℂ) * (-Complex.I) = 4 * -(Complex.I / 2) := by ring

/-- **4D Minkowski Future Tube → `D_IV^4` Embedding:**
If `Im Z ≻ 0` (`(imagPart2 Z).PosDef`), then `W = cayleyTransform2 Z ZpI_inv` satisfies
`(1 - Wᴴ * W).PosDef` and its Pauli coordinates `vecOfPauliMatrix W` lie in `InLieBall`. -/
theorem cayley_future_tube_in_lie_ball4 (Z ZpI_inv : Matrix (Fin 2) (Fin 2) ℂ)
    (hIm : (imagPart2 Z).PosDef)
    (hL : ZpI_inv * (Z + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1) :
    let W := cayleyTransform2 Z ZpI_inv
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W).PosDef ∧ InLieBall (vecOfPauliMatrix W) := by
  intro W
  have hR : (Z + matrix2ComplexUnit.I) * ZpI_inv = 1 :=
    mul_eq_one_comm.mp hL
  have hmetric := CentralImaginaryUnit.cayley_domain_metric_identity
    matrix2ComplexUnit Z W ZpI_inv hL rfl
  have h2I_diff : 2 * (-matrix2ComplexUnit.I) * (Z - star Z) =
      (4 : ℂ) • imagPart2 Z := by
    dsimp [matrix2ComplexUnit, imagPart2]
    rw [Matrix.star_eq_conjTranspose]
    calc
      2 * -(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Z - Zᴴ)
          = -(2 * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (Z - Zᴴ))) := by noncomm_ring
      _ = -((2 : ℂ) • (Complex.I • (Z - Zᴴ))) := by
          rw [Matrix.smul_mul, one_mul, two_mul, ← two_smul ℂ]
      _ = ((2 : ℂ) * (-Complex.I)) • (Z - Zᴴ) := by
          rw [smul_smul, ← neg_smul, mul_neg]
      _ = (4 : ℂ) • (-(Complex.I / 2) • (Z - Zᴴ)) := by
          rw [two_neg_I_eq_four_neg_I_div_two, ← smul_smul]
  have hR_star : ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ = 1 := by
    calc
      ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ
          = ((Z + matrix2ComplexUnit.I) * ZpI_inv)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rw [hR]
      _ = 1 := Matrix.conjTranspose_one
  have hcongr : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W =
      ZpI_invᴴ * ((4 : ℂ) • imagPart2 Z) * ZpI_inv := by
    calc
      1 - Wᴴ * W
          = (ZpI_invᴴ * (Z + matrix2ComplexUnit.I)ᴴ) * (1 - star W * W) *
              ((Z + matrix2ComplexUnit.I) * ZpI_inv) := by
            rw [hR_star, hR, one_mul, mul_one, Matrix.star_eq_conjTranspose]
      _ = ZpI_invᴴ * (star (Z + matrix2ComplexUnit.I) * (1 - star W * W) *
            (Z + matrix2ComplexUnit.I)) * ZpI_inv := by
          rw [Matrix.star_eq_conjTranspose]
          noncomm_ring
      _ = ZpI_invᴴ * ((4 : ℂ) • imagPart2 Z) * ZpI_inv := by rw [hmetric, h2I_diff]
  have hZpI_unit : IsUnit ZpI_inv :=
    ⟨⟨ZpI_inv, Z + matrix2ComplexUnit.I, hL, hR⟩, rfl⟩
  have h4pos : (0 : ℂ) < (4 : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_lt_real.mpr (by norm_num)
  have hpd : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Wᴴ * W).PosDef := by
    rw [hcongr]
    exact (hIm.smul h4pos).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hZpI_unit)
  have hin : InLieBall (vecOfPauliMatrix W) := by
    rw [in_lie_ball4_iff_dikin_pos_def, pauli_matrix_of_vec_of_pauli]
    exact hpd
  exact ⟨hpd, hin⟩

/-- Dikin barrier `Ψ(z) = -log(1 + |z · z|² - 2‖z‖²)` on `D_IV^n`. -/
def dikinBarrier {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  -Real.log (1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z)

/-- Strict positivity of the Dikin barrier `Ψ(z) > 0` for `z ∈ D_IV^n` with `0 < ‖z‖² < 1`. -/
theorem dikin_barrier_pos {n : ℕ} {z : Fin n → ℂ} (hz : InLieBall z)
    (hpos : 0 < lieNormSq z) :
    0 < dikinBarrier z := by
  have hdet_pos : 0 < 1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z := hz.2
  have hcs := lie_cauchy_schwarz z
  have hsq_lt : (lieNormSq z) ^ 2 < lieNormSq z := by
    nlinarith [hz.1, hpos]
  have hdet_lt_one : 1 + Complex.normSq (lieHolomorphicSq z) - 2 * lieNormSq z < 1 := by
    linarith
  unfold dikinBarrier
  exact neg_pos.mpr (Real.log_neg hdet_pos hdet_lt_one)

/-- Dikin barrier along the line `t ↦ t V` (`t : ℝ`) at `W = 0`:
`ψ_V(t) = -log Re(det(I₂ - (t V)ᴴ (t V)))`. -/
def dikinBarrierLine (V : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ℝ :=
  -Real.log ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
    ((t : ℂ) • V)ᴴ * ((t : ℂ) • V)).det.re

/-- First-derivative rational function along `t ↦ t V` for `ψ_V(t)`. -/
def dikinBarrierLineDeriv (V : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ℝ :=
  (2 * (Vᴴ * V).trace.re * t - 4 * (Vᴴ * V).det.re * t ^ 3) /
    (1 - (Vᴴ * V).trace.re * t ^ 2 + (Vᴴ * V).det.re * t ^ 4)

private theorem dikin_line_det_re (V : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - ((t : ℂ) • V)ᴴ * ((t : ℂ) • V)).det.re =
      1 - (Vᴴ * V).trace.re * t ^ 2 + (Vᴴ * V).det.re * t ^ 4 := by
  have hprod : ((t : ℂ) • V)ᴴ * ((t : ℂ) • V) = (t ^ 2 : ℂ) • (Vᴴ * V) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, sq]
  rw [hprod, det_one_sub_fin_two, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin]
  have htr : ((t ^ 2 : ℂ) • (Vᴴ * V).trace).re = (Vᴴ * V).trace.re * t ^ 2 := by
    rw [smul_eq_mul]
    have ht : (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdet : ((t ^ 2 : ℂ) ^ 2 * (Vᴴ * V).det).re = (Vᴴ * V).det.re * t ^ 4 := by
    have ht : (t ^ 2 : ℂ) ^ 2 = ((t ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, htr, hdet]

private theorem trace_conj_mul_re_eq_sum_normSq (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (Vᴴ * V).trace.re = ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (V i j) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, complex_star_mul_eq_normSq, Complex.add_re, Complex.ofReal_re]
  ring

private theorem trace_conj_mul_re_pos {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ≠ 0) :
    0 < (Vᴴ * V).trace.re := by
  rw [trace_conj_mul_re_eq_sum_normSq]
  by_contra hle
  push Not at hle
  have hzero : ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (V i j) = 0 :=
    le_antisymm hle (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))
  apply hV
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp hzero i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- **Dikin Barrier Hessian Metric Positive-Definiteness:**
Along any direction `V ∈ Mat₂(ℂ)` (`t ↦ t V`), in a neighborhood of `t = 0`:
- the first derivative of `ψ_V(t) = -log det(I₂ - (t V)ᴴ (t V))` is `dikinBarrierLineDeriv V t`;
- the second derivative at `t = 0` equals `2 Tr(Vᴴ V)` (so the Hessian quadratic form
  `½ ψ_V''(0) = Tr(Vᴴ V)`), which is strictly positive whenever `V ≠ 0`. -/
theorem dikin_barrier_hessian_pos_def (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (dikinBarrierLine V) (dikinBarrierLineDeriv V t) t) ∧
      HasDerivAt (dikinBarrierLineDeriv V) (2 * (Vᴴ * V).trace.re) 0 ∧
      (V ≠ 0 → 0 < (Vᴴ * V).trace.re ∧ 0 < 2 * (Vᴴ * V).trace.re) := by
  let a : ℝ := (Vᴴ * V).trace.re
  let b : ℝ := (Vᴴ * V).det.re
  let f : ℝ → ℝ := fun t => 1 - a * t ^ 2 + b * t ^ 4
  have hf_cont : Continuous f := by fun_prop
  have hf_pos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := by
    have h0 : 0 < f 0 := by simp [f]
    exact hf_cont.continuousAt.eventually (lt_mem_nhds h0)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-2 * a * t + 4 * b * t ^ 3) t := by
    intro t
    have h2 : HasDerivAt (fun x : ℝ => a * x ^ 2) (a * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul a
    have h4 : HasDerivAt (fun x : ℝ => b * x ^ 4) (b * (4 * t ^ (4 - 1))) t :=
      (hasDerivAt_pow 4 t).const_mul b
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hall := (hc.sub h2).add h4
    convert hall using 1
    ring
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (dikinBarrierLine V) (dikinBarrierLineDeriv V t) t := by
    filter_upwards [hf_pos_nhds] with t ht
    have hlog : HasDerivAt (fun x => -Real.log (f x))
        (-((-2 * a * t + 4 * b * t ^ 3) / f t)) t :=
      ((hf_deriv t).log ht.ne').neg
    have hfun : (fun x => -Real.log (f x)) = dikinBarrierLine V := by
      funext x
      unfold dikinBarrierLine
      rw [dikin_line_det_re]
    rw [hfun] at hlog
    convert hlog using 1
    unfold dikinBarrierLineDeriv
    dsimp [a, b, f]
    ring
  have h2 : HasDerivAt (dikinBarrierLineDeriv V) (2 * a) 0 := by
    let num : ℝ → ℝ := fun t => 2 * a * t - 4 * b * t ^ 3
    have hnum : HasDerivAt num (2 * a) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => (2 * a) * t) ((2 * a) * 1) 0 :=
        (hasDerivAt_id 0).const_mul (2 * a)
      have hcub : HasDerivAt (fun t : ℝ => (4 * b) * t ^ 3) ((4 * b) * (3 * (0 : ℝ) ^ 2)) 0 :=
        (hasDerivAt_pow 3 0).const_mul (4 * b)
      convert hlin.sub hcub using 1
      simp
    have hden0 : HasDerivAt f 0 0 := by
      simpa using hf_deriv 0
    have hdiv := hnum.div hden0 (by simp [f])
    change HasDerivAt (dikinBarrierLineDeriv V) ((2 * a * f 0 - num 0 * 0) / f 0 ^ 2) 0 at hdiv
    convert hdiv using 1
    simp [f]
  refine ⟨h1, h2, fun hV => ?_⟩
  have htr : 0 < (Vᴴ * V).trace.re := trace_conj_mul_re_pos hV
  exact ⟨htr, by linarith⟩

end ShilovCayleyAndDikinBarrier

/-! ## Section 3: Klein Bottle Parity / Crosscap Involution -/

section KleinParity

/-- Entrywise complex conjugation `z ↦ z̄` on `ℂⁿ`. -/
def lieConj {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => star (z i)

theorem lie_conj_involutive (n : ℕ) : Function.Involutive (lieConj (n := n)) := by
  intro z
  ext i
  simp [lieConj]

@[simp]
theorem lie_conj_norm_sq {n : ℕ} (z : Fin n → ℂ) :
    lieNormSq (lieConj z) = lieNormSq z := by
  simp [lieNormSq, lieConj, Complex.normSq_conj]

@[simp]
theorem lie_conj_holomorphic_sq {n : ℕ} (z : Fin n → ℂ) :
    lieHolomorphicSq (lieConj z) = star (lieHolomorphicSq z) := by
  simp [lieHolomorphicSq, lieConj]

theorem in_lie_ball_lie_conj {n : ℕ} (z : Fin n → ℂ) :
    InLieBall (lieConj z) ↔ InLieBall z := by
  simp [InLieBall]

theorem on_shilov_boundary_lie_conj {n : ℕ} (z : Fin n → ℂ) :
    OnShilovBoundary (lieConj z) ↔ OnShilovBoundary z := by
  simp [OnShilovBoundary]

theorem pauli_dikin_det_lie_conj (z : Fin 4 → ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (pauliMatrixOfVec (lieConj z))ᴴ * pauliMatrixOfVec (lieConj z)).det =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).det := by
  simp [pauli_matrix_dikin_det]

theorem dikin_barrier_lie_conj {n : ℕ} (z : Fin n → ℂ) :
    dikinBarrier (lieConj z) = dikinBarrier z := by
  simp [dikinBarrier]

/-- **Pauli Conjugation Equivariance (Klein Crosscap Parity):**
Entrywise complex conjugation `W ↦ W.map star` intertwines `pauliMatrixOfVec z` with
`pauliMatrixOfVec (lieConj z)` via charge conjugation `σ₂ · σ₂`, flips signs on the
antisymmetric/real-imaginary Pauli axes `(1, 3)`, and preserves `det(I₂ - Wᴴ W)`. -/
theorem pauli_conj_equivariant (z : Fin 4 → ℂ) :
    pauliSigma2 * (pauliMatrixOfVec z).map star * pauliSigma2 =
        pauliMatrixOfVec (lieConj z) ∧
      (pauliMatrixOfVec z).map star =
        pauliMatrixOfVec ![star (z 0), -star (z 1), star (z 2), -star (z 3)] ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((pauliMatrixOfVec z).map star)ᴴ * ((pauliMatrixOfVec z).map star)).det =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).det := by
  have h1 : pauliSigma2 * (pauliMatrixOfVec z).map star * pauliSigma2 =
      pauliMatrixOfVec (lieConj z) := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
        pauli_matrix_apply_00, pauli_matrix_apply_01,
        pauli_matrix_apply_10, pauli_matrix_apply_11,
        star_add, star_sub, star_mul]
      dsimp [pauliSigma2, lieConj]
      simp only [Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq, hI3]
      ring
  have h2 : (pauliMatrixOfVec z).map star =
      pauliMatrixOfVec ![star (z 0), -star (z 1), star (z 2), -star (z 3)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h3 :
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((pauliMatrixOfVec z).map star)ᴴ * ((pauliMatrixOfVec z).map star)).det =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (pauliMatrixOfVec z)ᴴ * pauliMatrixOfVec z).det := by
    rw [h2, pauli_matrix_dikin_det, pauli_matrix_dikin_det]
    have hnorm : lieNormSq ![star (z 0), -star (z 1), star (z 2), -star (z 3)] = lieNormSq z := by
      simp [lieNormSq, Fin.sum_univ_four, Complex.normSq_conj]
    have hhol : lieHolomorphicSq ![star (z 0), -star (z 1), star (z 2), -star (z 3)] =
        star (lieHolomorphicSq z) := by
      simp [lieHolomorphicSq, Fin.sum_univ_four]
    rw [hnorm, hhol, Complex.star_def, Complex.normSq_conj]
  exact ⟨h1, h2, h3⟩

/-- Fundamental Klein bottle glide reflection `(θ, φ) ↦ (θ + π, -φ)` on `ℝ × ℝ`. -/
def kleinGlide (θ φ : ℝ) : ℝ × ℝ :=
  (θ + Real.pi, -φ)

/-- Crosscap reflection `(θ, φ) ↦ (θ, -φ)` on `ℝ × ℝ`. -/
def crosscapReflect (θ φ : ℝ) : ℝ × ℝ :=
  (θ, -φ)

/-- Linear Jacobian matrix `diag(1, -1)` of `kleinGlide` and `crosscapReflect`. -/
def kleinGlideJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Squaring `kleinGlide` advances `θ` by `2π` and restores `φ` identically. -/
theorem klein_glide_sq_mod_two_pi (θ φ : ℝ) :
    let p₁ := kleinGlide θ φ
    let p₂ := kleinGlide p₁.1 p₁.2
    p₂.1 = θ + 2 * Real.pi ∧ p₂.2 = φ := by
  simp only [kleinGlide, neg_neg]
  exact ⟨by ring, trivial⟩

/-- `kleinGlide` acts freely on the 2-torus `ℝ² / (2πℤ)²`: it has no fixed point mod `2π`. -/
theorem klein_glide_no_fixed_point_mod_two_pi (θ φ : ℝ) :
    ¬ ∃ k₁ k₂ : ℤ,
      (kleinGlide θ φ).1 - θ = (k₁ : ℝ) * (2 * Real.pi) ∧
      (kleinGlide θ φ).2 - φ = (k₂ : ℝ) * (2 * Real.pi) := by
  rintro ⟨k₁, _k₂, hk₁, _hk₂⟩
  simp only [kleinGlide, add_sub_cancel_left] at hk₁
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2k : (1 : ℝ) = (2 * k₁ : ℤ) := by
    have hmul : (1 : ℝ) * Real.pi = ((2 * k₁ : ℤ) : ℝ) * Real.pi := by
      push_cast
      linarith
    exact mul_right_cancel₀ hpi hmul
  have hint : (1 : ℤ) = 2 * k₁ := Int.cast_injective h2k
  omega

/-- The Fréchet derivative of `kleinGlide` (as a map `Fin 2 → ℝ → Fin 2 → ℝ`) is the linear
map represented by `kleinGlideJacobian`. -/
theorem klein_glide_has_fderiv_at (v : Fin 2 → ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ => ![x 0 + Real.pi, -x 1])
      (LinearMap.toContinuousLinearMap (Matrix.toLin' kleinGlideJacobian)) v := by
  have hf0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0 + Real.pi)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) v := by
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.add_const
      Real.pi)
  have hf1 : HasFDerivAt (fun x : Fin 2 → ℝ => -x 1)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.neg
  have hpi : HasFDerivAt (fun x : Fin 2 → ℝ => fun i : Fin 2 => if i = 0 then x 0 + Real.pi else -x 1)
      (ContinuousLinearMap.pi (fun i : Fin 2 =>
        if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
        else -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) v := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf0
    · simpa using hf1
  have hfun : (fun x : Fin 2 → ℝ => ![x 0 + Real.pi, -x 1]) =
      (fun x : Fin 2 → ℝ => fun i : Fin 2 => if i = 0 then x 0 + Real.pi else -x 1) := by
    funext x i
    fin_cases i <;> rfl
  rw [hfun]
  convert hpi using 1
  ext x i
  fin_cases i <;> simp [kleinGlideJacobian, Matrix.toLin'_apply, Matrix.mulVec] <;> rfl

/-- `kleinGlide` is orientation-reversing: its Jacobian determinant is `-1 < 0`. -/
theorem klein_glide_det_neg_one :
    kleinGlideJacobian.det = -1 ∧ kleinGlideJacobian.det < 0 := by
  have hdet : kleinGlideJacobian.det = -1 := by
    simp [kleinGlideJacobian, Matrix.det_fin_two]
  exact ⟨hdet, by linarith⟩

/-- Fixed locus of the crosscap reflection `(θ, φ) ↦ (θ, -φ)` mod `2π` is `sin φ = 0`
(`φ ∈ π ℤ`). -/
theorem crosscap_fixed_locus_iff_sin_zero (θ φ : ℝ) :
    (∃ k : ℤ, (crosscapReflect θ φ).2 - φ = (k : ℝ) * (2 * Real.pi)) ↔ Real.sin φ = 0 := by
  simp only [crosscapReflect]
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linarith

end KleinParity

/-! ## Section 4: Non-Commutativity Witnesses (OpenGauss T16) -/

section NonCommutativityWitnesses

/-- Closed non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  norm_num [Matrix.mul_apply] at h00

/-- Closed non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  norm_num [Matrix.mul_apply] at h00

end NonCommutativityWitnesses

end InfoGeometry.Projective.LieBallCartanD4AndKleinParity

end
