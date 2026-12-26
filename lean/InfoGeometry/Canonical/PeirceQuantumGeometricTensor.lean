/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceQuantumGeometricTensor
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.PeirceQuantumGeometricTensor

open InfoGeometry.Canonical.ProjectorChernWeilBianchi
open scoped BigOperators Matrix

section AlgebraicQGT
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Operator-valued Grassmannian quantum geometric tensor `G_P(X, Y) = P X (1 - P) Y P`. -/
def qgt (P X Y : A) : A := P * X * (1 - P) * Y * P

/-- Symmetric (metric-generating) polarization of the quantum geometric tensor. -/
def qgtSym (P X Y : A) : A := (1 / 2 : ℝ) • (qgt P X Y + qgt P Y X)

/-- Antisymmetric (curvature-generating) polarization of the quantum geometric tensor. -/
def qgtSkew (P X Y : A) : A := (1 / 2 : ℝ) • (qgt P X Y - qgt P Y X)

/-- Projected curvature form `Ω_P(X, Y) = P X (1 - P) Y P - P Y (1 - P) X P`. -/
def qgtCurvature (P X Y : A) : A := qgt P X Y - qgt P Y X

theorem qgt_decomp (P X Y : A) :
    qgt P X Y = qgtSym P X Y + qgtSkew P X Y := by
  unfold qgtSym qgtSkew
  rw [← smul_add]
  have h : (qgt P X Y + qgt P Y X) + (qgt P X Y - qgt P Y X) = (2 : ℝ) • qgt P X Y := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem qgtSkew_self (P X : A) : qgtSkew P X X = 0 := by
  simp [qgtSkew]

theorem qgtSym_comm (P X Y : A) : qgtSym P X Y = qgtSym P Y X := by
  simp only [qgtSym, add_comm]

theorem qgtCurvature_skew (P X Y : A) :
    qgtCurvature P X Y = -qgtCurvature P Y X := by
  unfold qgtCurvature
  noncomm_ring

/-- Polarization recovers the symmetric metric tensor from its diagonal `G_P(v, v)`. -/
theorem qgtSym_eq_polarization (P X Y : A) :
    qgtSym P X Y = (1 / 4 : ℝ) • (qgt P (X + Y) (X + Y) - qgt P (X - Y) (X - Y)) := by
  have h1 : qgt P (X + Y) (X + Y) =
      qgt P X X + qgt P X Y + qgt P Y X + qgt P Y Y := by
    unfold qgt; noncomm_ring
  have h2 : qgt P (X - Y) (X - Y) =
      qgt P X X - qgt P X Y - qgt P Y X + qgt P Y Y := by
    unfold qgt; noncomm_ring
  rw [h1, h2]
  have hdiff :
      (qgt P X X + qgt P X Y + qgt P Y X + qgt P Y Y) -
      (qgt P X X - qgt P X Y - qgt P Y X + qgt P Y Y) =
      (2 : ℝ) • (qgt P X Y + qgt P Y X) := by
    rw [two_smul]; abel
  rw [hdiff, smul_smul]
  unfold qgtSym
  norm_num

theorem qgt_supported (P X Y : A) (hP : P * P = P) :
    P * qgt P X Y * P = qgt P X Y := by
  unfold qgt
  calc
    P * (P * X * (1 - P) * Y * P) * P
      = (P * P) * X * (1 - P) * Y * (P * P) := by noncomm_ring
    _ = P * X * (1 - P) * Y * P := by rw [hP]

/-- Exact bridge to `ProjectorChernWeilBianchi.curvature`: for an idempotent `P`
and Peirce-tangent directions `a, b` (`aP + Pa = a`, `bP + Pb = b`), the
antisymmetric part of the quantum geometric tensor coincides with the
Maurer–Cartan projected curvature. -/
theorem qgtCurvature_eq_curvature (P a b : A) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) :
    qgtCurvature P a b = curvature P a b := by
  have hterm : ∀ x y : A, x * P + P * x = x → y * P + P * y = y →
      qgt P x y = P * x * y * P := by
    intro x y _ hy
    unfold qgt
    calc
      P * x * (1 - P) * y * P
        = P * x * ((1 - P) * y) * P := by noncomm_ring
      _ = P * x * (y * P) * P := by rw [tangent_move_complement P y hy]
      _ = P * x * y * (P * P) := by noncomm_ring
      _ = P * x * y * P := by rw [hP]
  unfold qgtCurvature curvature ProjectorChernWeilBianchi.comm
  rw [hterm a b ha hb, hterm b a hb ha]
  noncomm_ring

end AlgebraicQGT

section MatrixQGT
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real traced Grassmannian quantum metric `g_P(X, Y) = Tr(qgtSym P X Y)`. -/
def qgtMetric (P X Y : Matrix n n ℝ) : ℝ := (qgtSym P X Y).trace

theorem qgtMetric_symm (P X Y : Matrix n n ℝ) :
    qgtMetric P X Y = qgtMetric P Y X := by
  unfold qgtMetric
  rw [qgtSym_comm]

/-- Positive semidefiniteness of the traced Grassmannian metric on symmetric
probes for a symmetric idempotent projector `P`. -/
theorem qgtMetric_diag_eq_sum_sq (P X : Matrix n n ℝ)
    (hP_sym : Pᵀ = P) (hP_idem : P * P = P) (hX_sym : Xᵀ = X) :
    qgtMetric P X X = ∑ i : n, ∑ j : n, (((1 - P) * X * P) i j) ^ 2 := by
  let B : Matrix n n ℝ := (1 - P) * X * P
  have hQ_sym : (1 - P)ᵀ = 1 - P := by
    simp [Matrix.transpose_sub, hP_sym]
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 * (1 - P) - P * (1 - P) := sub_mul 1 P (1 - P)
      _ = (1 - P) - (P - P * P) := by rw [one_mul, mul_sub, mul_one]
      _ = 1 - P := by rw [hP_idem, sub_self, sub_zero]
  have hBtB : Bᵀ * B = qgt P X X := by
    calc
      Bᵀ * B = (Pᵀ * Xᵀ * (1 - P)ᵀ) * ((1 - P) * X * P) := by
          simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P * X * ((1 - P) * (1 - P)) * X * P := by
          rw [hP_sym, hX_sym, hQ_sym]
          noncomm_ring
      _ = P * X * (1 - P) * X * P := by rw [hQ_idem]
      _ = qgt P X X := rfl
  have hsym_eq : qgtSym P X X = qgt P X X := by
    unfold qgtSym
    rw [← two_smul ℝ (qgt P X X), smul_smul]
    norm_num
  rw [qgtMetric, hsym_eq, ← hBtB, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [B]
  simp only [Matrix.mul_apply]
  ring_nf

theorem qgtMetric_nonneg (P X : Matrix n n ℝ)
    (hP_sym : Pᵀ = P) (hP_idem : P * P = P) (hX_sym : Xᵀ = X) :
    0 ≤ qgtMetric P X X := by
  rw [qgtMetric_diag_eq_sum_sq P X hP_sym hP_idem hX_sym]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end MatrixQGT

end InfoGeometry.Canonical.PeirceQuantumGeometricTensor
