/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace InfoGeometry.PureMath.CayleyDicksonRealificationBridge

open scoped Matrix

def realifyComplex (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -b; b, a]

def rotJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

theorem rot_j2_sq_and_skew :
    rotJ2 * rotJ2 = -1 ∧ rotJ2.transpose = -rotJ2 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotJ2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.transpose_apply, Matrix.neg_apply]; norm_num [rotJ2])

theorem realify_complex_add (a b c d : ℝ) :
    realifyComplex a b + realifyComplex c d = realifyComplex (a + c) (b + d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realifyComplex] <;> ring

theorem realify_complex_mul (a b c d : ℝ) :
    realifyComplex a b * realifyComplex c d =
      realifyComplex (a * c - b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [realifyComplex, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem realify_complex_conj_transpose (a b : ℝ) :
    (realifyComplex a b).transpose = realifyComplex a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [realifyComplex, Matrix.transpose_apply]

theorem realify_complex_det (a b : ℝ) :
    (realifyComplex a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [realifyComplex]
  ring

def blockRealify {R : Type*} [Ring R] (ar ai : R) : Matrix (Fin 2) (Fin 2) R :=
  !![ar, -ai; ai, ar]

theorem karatsuba_3m_identities {R : Type*} [Ring R] (ar ai br bi : R) :
    let p1 := ar * br
    let p2 := ai * bi
    let p3 := (ar + ai) * (br + bi)
    p1 - p2 = ar * br - ai * bi ∧
    p3 - p1 - p2 = ar * bi + ai * br := by
  intro p1 p2 p3
  constructor
  · rfl
  · dsimp only [p1, p2, p3]
    noncomm_ring

theorem block_realify_mul_eq_karatsuba {R : Type*} [Ring R] (ar ai br bi : R) :
    let p1 := ar * br
    let p2 := ai * bi
    let p3 := (ar + ai) * (br + bi)
    blockRealify ar ai * blockRealify br bi =
      blockRealify (p1 - p2) (p3 - p1 - p2) := by
  intro p1 p2 p3
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [blockRealify, Matrix.mul_apply, Fin.sum_univ_two, p1, p2, p3];
     noncomm_ring)

def quatMat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, -star b; b, star a]

def splitQuatMat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, star b; b, star a]

theorem quat_mat_mul_closed (a b c d : ℂ) :
    quatMat a b * quatMat c d = quatMat (a * c - star b * d) (b * c + star a * d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quat_mat_det (a b : ℂ) :
    (quatMat a b).det = a * star a + b * star b := by
  rw [Matrix.det_fin_two]
  simp [quatMat]
  ring

theorem quat_mat_noncomm :
    ∃ a b c d : ℂ, quatMat a b * quatMat c d ≠ quatMat c d * quatMat a b := by
  refine ⟨Complex.I, 0, 0, 1, ?_⟩
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have him := congrArg Complex.im h10
  norm_num at him

theorem split_quat_mat_mul_closed (a b c d : ℂ) :
    splitQuatMat a b * splitQuatMat c d =
      splitQuatMat (a * c + star b * d) (b * c + star a * d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [splitQuatMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem split_quat_mat_det (a b : ℂ) :
    (splitQuatMat a b).det = a * star a - b * star b := by
  rw [Matrix.det_fin_two]
  simp [splitQuatMat]
  ring

theorem split_quat_zero_divisor :
    ∃ a b c d : ℂ,
      splitQuatMat a b ≠ 0 ∧ splitQuatMat c d ≠ 0 ∧
      splitQuatMat a b * splitQuatMat c d = 0 := by
  refine ⟨1, 1, 1, -1, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [splitQuatMat] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [splitQuatMat] at h00
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [splitQuatMat, Matrix.mul_apply, Fin.sum_univ_two]

def quatAnsatz (a b : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  !![a, -star b; b, star a]

theorem m2_quat_mul_assoc (A B C : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    (A * B) * C = A * (B * C) :=
  Matrix.mul_assoc A B C

theorem cd_quat_ansatz_not_closed :
    ∃ a b c d : Quaternion ℝ,
      ∀ x y : Quaternion ℝ, quatAnsatz a b * quatAnsatz c d ≠ quatAnsatz x y := by
  refine ⟨⟨0, 1, 0, 0⟩, 0, ⟨0, 0, 1, 0⟩, 0, ?_⟩
  intro x y h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) => M 0 0) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) => M 1 1) h
  have hx : x = ⟨0, 0, 0, 1⟩ := by
    simpa [quatAnsatz, Matrix.mul_apply, Fin.sum_univ_two] using h00.symm
  have hk := congrArg QuaternionAlgebra.imK h11
  simp [quatAnsatz, Matrix.mul_apply, Fin.sum_univ_two, hx] at hk
  norm_num at hk

@[ext]
structure ZornOct where
  a : ℝ
  u1 : ℝ
  u2 : ℝ
  u3 : ℝ
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  b : ℝ

instance : Inhabited ZornOct := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

def zornMul (x y : ZornOct) : ZornOct where
  a := x.a * y.a + (x.u1 * y.v1 + x.u2 * y.v2 + x.u3 * y.v3)
  u1 := x.a * y.u1 + y.b * x.u1 - (x.v2 * y.v3 - x.v3 * y.v2)
  u2 := x.a * y.u2 + y.b * x.u2 - (x.v3 * y.v1 - x.v1 * y.v3)
  u3 := x.a * y.u3 + y.b * x.u3 - (x.v1 * y.v2 - x.v2 * y.v1)
  v1 := y.a * x.v1 + x.b * y.v1 + (x.u2 * y.u3 - x.u3 * y.u2)
  v2 := y.a * x.v2 + x.b * y.v2 + (x.u3 * y.u1 - x.u1 * y.u3)
  v3 := y.a * x.v3 + x.b * y.v3 + (x.u1 * y.u2 - x.u2 * y.u1)
  b := x.b * y.b + (x.v1 * y.u1 + x.v2 * y.u2 + x.v3 * y.u3)

def zornNorm (x : ZornOct) : ℝ :=
  x.a * x.b - (x.u1 * x.v1 + x.u2 * x.v2 + x.u3 * x.v3)

theorem zorn_norm_mul (x y : ZornOct) :
    zornNorm (zornMul x y) = zornNorm x * zornNorm y := by
  simp only [zornNorm, zornMul]
  ring

theorem zorn_left_alt (x y : ZornOct) :
    zornMul (zornMul x x) y = zornMul x (zornMul x y) := by
  ext <;> simp only [zornMul] <;> ring

theorem zorn_right_alt (x y : ZornOct) :
    zornMul (zornMul x y) y = zornMul x (zornMul y y) := by
  ext <;> simp only [zornMul] <;> ring

theorem zorn_nonassoc :
    ∃ x y z : ZornOct, zornMul (zornMul x y) z ≠ zornMul x (zornMul y z) := by
  refine ⟨⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
          ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
          ⟨0, 0, 0, 0, 1, 0, 0, 0⟩, ?_⟩
  intro h
  have hu2 := congrArg ZornOct.u2 h
  norm_num [zornMul] at hu2

theorem zorn_zero_divisor :
    ∃ x y : ZornOct, x ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
      y ≠ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
      zornMul x y = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ?_, ?_, ?_⟩
  · intro h; have ha := congrArg ZornOct.a h; norm_num at ha
  · intro h; have hb := congrArg ZornOct.b h; norm_num at hb
  · ext <;> norm_num [zornMul]

def witnessMatA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def witnessMatB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem mat2_real_noncomm : witnessMatA * witnessMatB ≠ witnessMatB * witnessMatA := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [witnessMatA, witnessMatB, Matrix.mul_apply, Fin.sum_univ_two] at h01

def witnessMatAC : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def witnessMatBC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem mat2_complex_noncomm : witnessMatAC * witnessMatBC ≠ witnessMatBC * witnessMatAC := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [witnessMatAC, witnessMatBC, Matrix.mul_apply, Fin.sum_univ_two] at h01

def witnessMatAQ : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := !![1, 0; 0, 0]
def witnessMatBQ : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := !![0, 1; 0, 0]

theorem mat2_quat_noncomm : witnessMatAQ * witnessMatBQ ≠ witnessMatBQ * witnessMatAQ := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) => (M 0 1).re) h
  norm_num [witnessMatAQ, witnessMatBQ, Matrix.mul_apply, Fin.sum_univ_two] at h01

#print axioms rot_j2_sq_and_skew
#print axioms realify_complex_add
#print axioms realify_complex_mul
#print axioms realify_complex_conj_transpose
#print axioms realify_complex_det
#print axioms karatsuba_3m_identities
#print axioms block_realify_mul_eq_karatsuba
#print axioms quat_mat_mul_closed
#print axioms quat_mat_det
#print axioms quat_mat_noncomm
#print axioms split_quat_mat_mul_closed
#print axioms split_quat_mat_det
#print axioms split_quat_zero_divisor
#print axioms m2_quat_mul_assoc
#print axioms cd_quat_ansatz_not_closed
#print axioms zorn_norm_mul
#print axioms zorn_left_alt
#print axioms zorn_right_alt
#print axioms zorn_nonassoc
#print axioms zorn_zero_divisor
#print axioms mat2_real_noncomm
#print axioms mat2_complex_noncomm
#print axioms mat2_quat_noncomm

end InfoGeometry.PureMath.CayleyDicksonRealificationBridge
