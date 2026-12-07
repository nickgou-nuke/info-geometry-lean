/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Canonical.SplitCayleyDicksonEquiv

open Matrix

/-!
# Split quaternion algebra equivalence

This module proves an `AlgEquiv ℝ` from Mathlib's quaternion algebra with
parameters `(-1, 0, 1)` to the real 2-by-2 matrix algebra, together with its
exact algebraic invariants:
- `det (Φ q) = q.re² + q.imI² - q.imJ² - q.imK²` and `trace (Φ q) = 2 * q.re`,
- quaternion conjugation `star q` maps to `Matrix.adjugate (Φ q) = J * (Φ q)ᵀ * (-J)`
  and **explicitly does NOT commute with matrix transpose `Mᵀ`** (witnessed on `j`),
- right-annihilator criterion `(∃ r ≠ 0, q * r = 0) ↔ det (Φ q) = 0`, including `q = 0`,
- purely algebraic unit-norm characterization: `q * star q = 1 ↔ det (Φ q) = 1`.

These are purely algebraic statements about these carriers; they do not by
themselves identify a spin group, a conformal group, or a topological structure.
-/

/-- The split quaternion algebra represented by `QuaternionAlgebra` with
parameters `(-1, 0, 1)`. -/
abbrev SplitQuaternion := QuaternionAlgebra ℝ (-1) 0 1

/-- The explicit algebra map into real 2-by-2 matrices. -/
def splitQuaternionToMatrix (q : SplitQuaternion) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![q.re + q.imJ, q.imI - q.imK],
    ![-q.imI - q.imK, q.re - q.imJ]]

/-- The inverse coordinate map from real 2-by-2 matrices. -/
def matrixToSplitQuaternion (M : Matrix (Fin 2) (Fin 2) ℝ) : SplitQuaternion :=
  let half : ℝ := 1 / 2
  { re := half * (M 0 0 + M 1 1)
    imI := half * (M 0 1 - M 1 0)
    imJ := half * (M 0 0 - M 1 1)
    imK := half * (-M 0 1 - M 1 0) }

/-- The split quaternion algebra is algebra-isomorphic to `Mat₂(ℝ)`. -/
def splitQuaternionEquivMatrix : SplitQuaternion ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := splitQuaternionToMatrix
  invFun := matrixToSplitQuaternion
  left_inv q := by
    ext <;> dsimp [splitQuaternionToMatrix, matrixToSplitQuaternion] <;> ring
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [splitQuaternionToMatrix, matrixToSplitQuaternion] <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply] <;>
      simp [splitQuaternionToMatrix, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two] <;>
      ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.add_apply] <;>
      simp [splitQuaternionToMatrix, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitQuaternionToMatrix, Algebra.algebraMap_eq_smul_one]

/-- Exact split `(2, 2)` quadratic norm equals matrix determinant. -/
theorem det_splitQuaternionToMatrix (q : SplitQuaternion) :
    Matrix.det (splitQuaternionToMatrix q) =
      q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [splitQuaternionToMatrix]
  ring

/-- Matrix trace equals twice the real part. -/
theorem trace_splitQuaternionToMatrix (q : SplitQuaternion) :
    Matrix.trace (splitQuaternionToMatrix q) = 2 * q.re := by
  simp only [splitQuaternionToMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The symplectic structure matrix `J = Φ(i) = !![0, 1; -1, 0]`. -/
def sympJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- **Conjugation Intertwines with Adjugate (Symplectic Involution), NOT Transpose:**
`Φ(star q) = adjugate (Φ q) = J * (Φ q)ᵀ * (-J)`. -/
theorem splitQuaternionToMatrix_star_eq_adjugate (q : SplitQuaternion) :
    splitQuaternionToMatrix (star q) = Matrix.adjugate (splitQuaternionToMatrix q) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitQuaternionToMatrix] <;> ring

theorem splitQuaternionToMatrix_star_eq_sympConj (q : SplitQuaternion) :
    splitQuaternionToMatrix (star q) = sympJ * (splitQuaternionToMatrix q)ᵀ * (-sympJ) := by
  rw [splitQuaternionToMatrix_star_eq_adjugate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.transpose_apply, sympJ,
      Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

private theorem neg_one_ne_one : (-1 : ℝ) ≠ 1 := by norm_num

private theorem splitQuaternionToMatrix_smul_one (r : ℝ) :
    splitQuaternionToMatrix (r • (1 : SplitQuaternion)) = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  change splitQuaternionEquivMatrix (r • (1 : SplitQuaternion)) = _
  rw [map_smul, map_one]

/-- **Explicit Falsification of Transpose-Star Compatibility:**
This specific coordinate map does not send quaternionic conjugation to ordinary
matrix transpose; the counterexample is `j = ⟨0, 0, 1, 0⟩`. -/
theorem splitQuaternionToMatrix_not_transpose_star :
    let j : SplitQuaternion := ⟨0, 0, 1, 0⟩
    splitQuaternionToMatrix (star j) ≠ (splitQuaternionToMatrix j)ᵀ := by
  intro j h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.transpose_apply] at h00
  simp [j, splitQuaternionToMatrix] at h00
  exact neg_one_ne_one h00

/-- Norm identities `q * star q = det(Φ q) • 1` and `star q * q = det(Φ q) • 1`. -/
theorem mul_star_eq_det_smul_one (q : SplitQuaternion) :
    q * star q = (Matrix.det (splitQuaternionToMatrix q)) • (1 : SplitQuaternion) := by
  apply splitQuaternionEquivMatrix.injective
  change splitQuaternionToMatrix (q * star q) =
    splitQuaternionToMatrix ((Matrix.det (splitQuaternionToMatrix q)) • (1 : SplitQuaternion))
  rw [show splitQuaternionToMatrix (q * star q) =
        splitQuaternionToMatrix q * splitQuaternionToMatrix (star q) from
        splitQuaternionEquivMatrix.map_mul q (star q),
      splitQuaternionToMatrix_star_eq_adjugate,
      Matrix.mul_adjugate,
      splitQuaternionToMatrix_smul_one]

theorem star_mul_eq_det_smul_one (q : SplitQuaternion) :
    star q * q = (Matrix.det (splitQuaternionToMatrix q)) • (1 : SplitQuaternion) := by
  apply splitQuaternionEquivMatrix.injective
  change splitQuaternionToMatrix (star q * q) =
    splitQuaternionToMatrix ((Matrix.det (splitQuaternionToMatrix q)) • (1 : SplitQuaternion))
  rw [show splitQuaternionToMatrix (star q * q) =
        splitQuaternionToMatrix (star q) * splitQuaternionToMatrix q from
        splitQuaternionEquivMatrix.map_mul (star q) q,
      splitQuaternionToMatrix_star_eq_adjugate,
      Matrix.adjugate_mul,
      splitQuaternionToMatrix_smul_one]

/-- **Zero-Divisor Criterion:** A split quaternion has a nonzero right
annihilator exactly when its matrix determinant vanishes. The zero quaternion
is included: its right annihilator contains `1`. -/
theorem splitQuaternion_zero_divisor_iff (q : SplitQuaternion) :
    (∃ r : SplitQuaternion, r ≠ 0 ∧ q * r = 0) ↔
      Matrix.det (splitQuaternionToMatrix q) = 0 := by
  constructor
  · rintro ⟨r, hr, hqr⟩
    have h : (Matrix.det (splitQuaternionToMatrix q)) • r = 0 := by
      calc (Matrix.det (splitQuaternionToMatrix q)) • r
          = ((Matrix.det (splitQuaternionToMatrix q)) • (1 : SplitQuaternion)) * r := by
              rw [smul_mul_assoc, one_mul]
        _ = (star q * q) * r := by rw [star_mul_eq_det_smul_one]
        _ = star q * (q * r) := mul_assoc _ _ _
        _ = 0 := by rw [hqr, mul_zero]
    exact (smul_eq_zero.mp h).resolve_right hr
  · intro hdet
    by_cases hq : q = 0
    · subst q
      exact ⟨1, one_ne_zero, by simp⟩
    · refine ⟨star q, fun h => hq (by rw [← star_star q, h, star_zero]), ?_⟩
      rw [mul_star_eq_det_smul_one, hdet, zero_smul]

/-- Purely algebraic unit-norm characterization: `q * star q = 1 ↔ det (Φ q) = 1`. -/
theorem mul_star_eq_one_iff_det_eq_one (q : SplitQuaternion) :
    q * star q = 1 ↔ Matrix.det (splitQuaternionToMatrix q) = 1 := by
  rw [mul_star_eq_det_smul_one]
  constructor
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    simpa using hre
  · intro h
    rw [h, one_smul]

/-- Canonical basis unit `i = ⟨0, 1, 0, 0⟩` in `SplitQuaternion`. -/
def splitQuatI : SplitQuaternion := ⟨0, 1, 0, 0⟩

/-- Canonical basis unit `j = ⟨0, 0, 1, 0⟩` in `SplitQuaternion`. -/
def splitQuatJ : SplitQuaternion := ⟨0, 0, 1, 0⟩

/-- Matrix image `Φ(j) = !![1, 0; 0, -1]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def basisJMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- **Explicit Non-Commutativity Witness (`SplitQuaternion`):**
`i * j ≠ j * i`. -/
theorem splitQuaternion_noncomm : splitQuatI * splitQuatJ ≠ splitQuatJ * splitQuatI := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [splitQuatI, splitQuatJ] at hk
  have h2 : (2 : ℝ) = 0 := by
    calc (2 : ℝ) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [← hk]
      _ = 0 := add_neg_cancel 1
  exact two_ne_zero h2

/-- **Anticommutation of `i` and `j` (`SplitQuaternion`):** `i * j + j * i = 0`. -/
theorem splitQuaternion_anticomm : splitQuatI * splitQuatJ + splitQuatJ * splitQuatI = 0 := by
  ext <;> simp [splitQuatI, splitQuatJ]

/-- **Explicit Non-Commutativity Witness (`Mat₂(ℝ)`):**
`sympJ * basisJMat ≠ basisJMat * sympJ`. -/
theorem splitQuaternionToMatrix_noncomm : sympJ * basisJMat ≠ basisJMat * sympJ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sympJ, basisJMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact neg_one_ne_one h01

end InfoGeometry.Canonical.SplitCayleyDicksonEquiv
