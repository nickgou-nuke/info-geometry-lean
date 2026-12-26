/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KreinFundamentalSymmetry

open Matrix

/-- A real finite-dimensional Krein fundamental symmetry `J` with `Jᵀ = J` and `J² = 1`. -/
structure KreinSymmetry (ι : Type*) [Fintype ι] [DecidableEq ι] where
  J : Matrix ι ι ℝ
  symm : Jᵀ = J
  sq : J * J = 1

namespace KreinSymmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : KreinSymmetry ι)

/-- Indefinite Krein bilinear form `[x, y]_J = xᵀ J y`. -/
def kreinInner (x y : ι → ℝ) : ℝ :=
  dotProduct x (K.J.mulVec y)

/-- Krein adjoint `A♯ = J Aᵀ J`. -/
def kreinAdjoint (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  K.J * Aᵀ * K.J

/-- Krein self-adjointness `A♯ = A`. -/
def IsKreinSelfAdjoint (A : Matrix ι ι ℝ) : Prop :=
  K.kreinAdjoint A = A

/-- Positive fundamental projector `P₊ = ½ (I + J)`. -/
def posProj : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 + K.J)

/-- Negative fundamental projector `P₋ = ½ (I - J)`. -/
def negProj : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 - K.J)

/-- Nonzero Krein-isotropic (null) vector: `x ≠ 0` and `[x, x]_J = 0`. -/
def IsIsotropic (x : ι → ℝ) : Prop :=
  x ≠ 0 ∧ K.kreinInner x x = 0

theorem kreinInner_symm (x y : ι → ℝ) : K.kreinInner x y = K.kreinInner y x := by
  unfold kreinInner
  rw [dotProduct_mulVec, ← mulVec_transpose, K.symm, dotProduct_comm]

theorem kreinAdjoint_involutive (A : Matrix ι ι ℝ) :
    K.kreinAdjoint (K.kreinAdjoint A) = A := by
  unfold kreinAdjoint
  rw [Matrix.transpose_mul, Matrix.transpose_mul, K.symm, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, K.sq, one_mul, Matrix.mul_assoc, K.sq, mul_one]

theorem kreinAdjoint_zero : K.kreinAdjoint 0 = 0 := by
  simp [kreinAdjoint]

theorem kreinAdjoint_one : K.kreinAdjoint 1 = 1 := by
  unfold kreinAdjoint
  rw [Matrix.transpose_one, mul_one, K.sq]

theorem kreinAdjoint_add (A B : Matrix ι ι ℝ) :
    K.kreinAdjoint (A + B) = K.kreinAdjoint A + K.kreinAdjoint B := by
  unfold kreinAdjoint
  rw [Matrix.transpose_add, mul_add, add_mul]

theorem kreinAdjoint_sub (A B : Matrix ι ι ℝ) :
    K.kreinAdjoint (A - B) = K.kreinAdjoint A - K.kreinAdjoint B := by
  unfold kreinAdjoint
  rw [Matrix.transpose_sub, mul_sub, sub_mul]

theorem kreinAdjoint_neg (A : Matrix ι ι ℝ) :
    K.kreinAdjoint (-A) = -K.kreinAdjoint A := by
  unfold kreinAdjoint
  rw [Matrix.transpose_neg, mul_neg, neg_mul]

theorem kreinAdjoint_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    K.kreinAdjoint (c • A) = c • K.kreinAdjoint A := by
  unfold kreinAdjoint
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem kreinAdjoint_mul (A B : Matrix ι ι ℝ) :
    K.kreinAdjoint (A * B) = K.kreinAdjoint B * K.kreinAdjoint A := by
  unfold kreinAdjoint
  rw [Matrix.transpose_mul]
  calc
    K.J * (Bᵀ * Aᵀ) * K.J = K.J * Bᵀ * 1 * Aᵀ * K.J := by noncomm_ring
    _ = K.J * Bᵀ * (K.J * K.J) * Aᵀ * K.J := by rw [K.sq]
    _ = K.J * Bᵀ * K.J * (K.J * Aᵀ * K.J) := by noncomm_ring

theorem kreinAdjoint_pow (A : Matrix ι ι ℝ) (n : ℕ) :
    K.kreinAdjoint (A ^ n) = (K.kreinAdjoint A) ^ n := by
  induction n with
  | zero => simpa using K.kreinAdjoint_one
  | succ n ih =>
    rw [pow_succ, K.kreinAdjoint_mul, ih, pow_succ']

theorem kreinInner_adjoint (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    K.kreinInner (A.mulVec x) y = K.kreinInner x ((K.kreinAdjoint A).mulVec y) := by
  unfold kreinInner kreinAdjoint
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.sq, one_mul]

theorem kreinInner_selfAdjoint {A : Matrix ι ι ℝ} (hA : K.IsKreinSelfAdjoint A)
    (x y : ι → ℝ) :
    K.kreinInner (A.mulVec x) y = K.kreinInner x (A.mulVec y) := by
  rw [K.kreinInner_adjoint, hA]

theorem posProj_add_negProj : K.posProj + K.negProj = 1 := by
  unfold posProj negProj
  rw [← smul_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem posProj_sub_negProj : K.posProj - K.negProj = K.J := by
  unfold posProj negProj
  rw [← smul_sub]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem posProj_idempotent : K.posProj * K.posProj = K.posProj := by
  unfold posProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 + K.J) * (1 + K.J) = (2 : ℝ) • (1 + K.J) := by
    calc
      (1 + K.J) * (1 + K.J) = 1 + K.J + K.J + K.J * K.J := by noncomm_ring
      _ = 1 + K.J + K.J + 1 := by rw [K.sq]
      _ = (2 : ℝ) • (1 + K.J) := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h, smul_smul]
  norm_num

theorem negProj_idempotent : K.negProj * K.negProj = K.negProj := by
  unfold negProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 - K.J) * (1 - K.J) = (2 : ℝ) • (1 - K.J) := by
    calc
      (1 - K.J) * (1 - K.J) = 1 - K.J - K.J + K.J * K.J := by noncomm_ring
      _ = 1 - K.J - K.J + 1 := by rw [K.sq]
      _ = (2 : ℝ) • (1 - K.J) := by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h, smul_smul]
  norm_num

theorem posProj_mul_negProj : K.posProj * K.negProj = 0 := by
  unfold posProj negProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 + K.J) * (1 - K.J) = 0 := by
    calc
      (1 + K.J) * (1 - K.J) = 1 - K.J * K.J := by noncomm_ring
      _ = 0 := by rw [K.sq, sub_self]
  rw [h, smul_zero]

theorem negProj_mul_posProj : K.negProj * K.posProj = 0 := by
  unfold posProj negProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 - K.J) * (1 + K.J) = 0 := by
    calc
      (1 - K.J) * (1 + K.J) = 1 - K.J * K.J := by noncomm_ring
      _ = 0 := by rw [K.sq, sub_self]
  rw [h, smul_zero]

theorem posProj_selfAdjoint : K.IsKreinSelfAdjoint K.posProj := by
  unfold IsKreinSelfAdjoint posProj
  rw [K.kreinAdjoint_smul, K.kreinAdjoint_add, K.kreinAdjoint_one]
  congr 1
  unfold kreinAdjoint
  rw [K.symm, K.sq, one_mul]

theorem negProj_selfAdjoint : K.IsKreinSelfAdjoint K.negProj := by
  unfold IsKreinSelfAdjoint negProj
  rw [K.kreinAdjoint_smul, K.kreinAdjoint_sub, K.kreinAdjoint_one]
  congr 1
  unfold kreinAdjoint
  rw [K.symm, K.sq, one_mul]

/-- Krein fundamental decomposition of the quadratic form into positive and negative parts. -/
theorem kreinInner_fundamental_decomp (x : ι → ℝ) :
    K.kreinInner x x =
      dotProduct (K.posProj.mulVec x) (K.posProj.mulVec x) -
      dotProduct (K.negProj.mulVec x) (K.negProj.mulVec x) := by
  have hpT : K.posProjᵀ = K.posProj := by
    unfold posProj
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, K.symm]
  have hnT : K.negProjᵀ = K.negProj := by
    unfold negProj
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, K.symm]
  rw [dotProduct_mulVec, ← mulVec_transpose, hpT, Matrix.mulVec_mulVec, K.posProj_idempotent]
  rw [dotProduct_mulVec, ← mulVec_transpose, hnT, Matrix.mulVec_mulVec, K.negProj_idempotent]
  rw [← sub_dotProduct, ← Matrix.sub_mulVec, K.posProj_sub_negProj,
      dotProduct_comm, K.kreinInner_symm]
  rfl

end KreinSymmetry

instance : Inhabited (KreinSymmetry (Fin 1)) where
  default :=
    { J := 1
      symm := Matrix.transpose_one
      sq := one_mul 1 }

end InfoGeometry.Physics.KreinFundamentalSymmetry
