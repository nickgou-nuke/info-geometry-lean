/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Homogeneous Quasi-Peirce Corner Curvature, Reflection Identity, and Non-Abelian Bianchi 2-Cocycle

This module formalizes Archetype 1 (from `Mathlib.Algebra.Algebra.Basic`) over an
arbitrary commutative scalar ring `[CommRing R]` and arbitrary associative noncommutative
algebra `[Ring A] [Algebra R A]` with a homogeneous quasi-idempotent `E * E = r • E`
(valid for every `r : R`, including `r = 0`):

1. **Homogeneous Complement & Reflection**:
   `qComp r E := r • 1 - E`, `zRefl r E := 2 • E - r • 1`, `offDiag r E X`, and
   `zRefl_sq : zRefl r E * zRefl r E = r • (r • 1)`.
2. **Homogeneous Corner Curvature Identity**:
   `cornerCurv r E X Y := r • (r • (E * comm X Y * E)) - comm (E * X * E) (E * Y * E)`
   equals `r • (E * X * Q * Y * E - E * Y * Q * X * E)`, with dual law on `Q = qComp r E`,
   and off-diagonal commutator splitting `comm (offDiag r E X) (offDiag r E Y) = c_E + c_Q`.
3. **Connes–Kac–Peterson Homogeneous Reflection Product Identity**:
   `-r² (Z [Z, X] [Z, Y]) = 4 r² (E X Q Y E - Q X E Y Q)` for all `r : R`.
4. **Trace-Free Non-Abelian Bianchi 2-Cocycle**:
   `cornerCurv_nonabelian_bianchi` and its tracial 2-cocycle corollary
   `cornerCurv_cyclic_two_cocycle`.
-/

namespace InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle

section

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Ring commutator `[X, Y] = X * Y - Y * X`. -/
def comm (X Y : A) : A := X * Y - Y * X

/-- Homogeneous complementary quasi-idempotent `Q = r • 1 - E`. -/
def qComp (r : R) (E : A) : A := r • (1 : A) - E

/-- Homogeneous reflection / grading operator `Z = 2 • E - r • 1`. -/
def zRefl (r : R) (E : A) : A := (2 : R) • E - r • (1 : A)

/-- Homogeneous off-diagonal (horizon) projection `X_off = E X Q + Q X E`. -/
def offDiag (r : R) (E X : A) : A :=
  E * X * qComp r E + qComp r E * X * E

/-- Homogeneous corner curvature `c_E(X, Y) = r^2 E[X, Y]E - [E X E, E Y E]`. -/
def cornerCurv (r : R) (E X Y : A) : A :=
  r • (r • (E * comm X Y * E)) - comm (E * X * E) (E * Y * E)

private lemma comm_add_left (X Y W : A) :
    comm (X + Y) W = comm X W + comm Y W := by
  simp only [comm, add_mul, mul_add]
  abel

private lemma comm_smul_left (r : R) (X Y : A) :
    comm (r • X) Y = r • comm X Y := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma comm_jacobi (X Y W : A) :
    comm (comm X Y) W + comm (comm Y W) X + comm (comm W X) Y = 0 := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

theorem qComp_sq {r : R} {E : A} (hE : E * E = r • E) :
    qComp r E * qComp r E = r • qComp r E := by
  simp only [qComp, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hE, smul_sub]
  abel

theorem mul_qComp {r : R} {E : A} (hE : E * E = r • E) :
    E * qComp r E = 0 := by
  simp only [qComp, mul_sub, mul_smul_comm, mul_one, hE, sub_self]

theorem qComp_mul {r : R} {E : A} (hE : E * E = r • E) :
    qComp r E * E = 0 := by
  simp only [qComp, sub_mul, smul_mul_assoc, one_mul, hE, sub_self]

theorem zRefl_eq_sub (r : R) (E : A) :
    zRefl r E = E - qComp r E := by
  simp only [zRefl, qComp, two_smul]
  abel

theorem zRefl_mul_left {r : R} {E : A} (hE : E * E = r • E) :
    zRefl r E * E = r • E := by
  rw [zRefl_eq_sub, sub_mul, hE, qComp_mul hE, sub_zero]

theorem zRefl_mul_qComp {r : R} {E : A} (hE : E * E = r • E) :
    zRefl r E * qComp r E = -(r • qComp r E) := by
  rw [zRefl_eq_sub, sub_mul, mul_qComp hE, qComp_sq hE, zero_sub]

theorem zRefl_sq {r : R} {E : A} (hE : E * E = r • E) :
    zRefl r E * zRefl r E = r • (r • (1 : A)) := by
  rw [zRefl_eq_sub, mul_sub, sub_mul, sub_mul, hE, mul_qComp hE, qComp_mul hE, qComp_sq hE]
  simp only [qComp, smul_sub, sub_zero, zero_sub, sub_neg_eq_add]
  abel

/-- Core homogeneous corner curvature identity, valid for every `r : R` (including `r = 0`). -/
theorem homogeneous_peirce_curvature_id
    {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    cornerCurv r E X Y =
      r • (E * X * qComp r E * Y * E - E * Y * qComp r E * X * E) := by
  have hEE : ∀ U V : A, (E * U * E) * (E * V * E) = r • (E * U * E * V * E) := by
    intro U V
    calc
      (E * U * E) * (E * V * E)
          = E * U * (E * E) * V * E := by simp only [mul_assoc]
      _   = E * U * (r • E) * V * E := by rw [hE]
      _   = r • (E * U * E * V * E) := by
            simp only [mul_smul_comm, smul_mul_assoc]
  simp only [cornerCurv, comm]
  rw [hEE X Y, hEE Y X]
  simp only [qComp, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_sub, mul_assoc]
  abel

/-- Dual corner curvature on `Q = r • 1 - E`. -/
theorem homogeneous_peirce_curvature_qComp_id
    {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    cornerCurv r (qComp r E) X Y =
      r • (qComp r E * X * E * Y * qComp r E - qComp r E * Y * E * X * qComp r E) := by
  have h1 : qComp r (qComp r E) = E := by
    simp only [qComp]
    abel
  have h := homogeneous_peirce_curvature_id (qComp_sq hE) X Y
  rwa [h1] at h

theorem offDiag_mul_offDiag {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    offDiag r E X * offDiag r E Y =
      r • (E * X * qComp r E * Y * E + qComp r E * X * E * Y * qComp r E) := by
  have hEQ : E * qComp r E = 0 := mul_qComp hE
  have hQE : qComp r E * E = 0 := qComp_mul hE
  have hQQ : qComp r E * qComp r E = r • qComp r E := qComp_sq hE
  have h1 : (E * X * qComp r E) * (E * Y * qComp r E) = 0 := by
    simp only [mul_assoc, ← mul_assoc (qComp r E) E, hQE, zero_mul, mul_zero]
  have h2 : (qComp r E * X * E) * (qComp r E * Y * E) = 0 := by
    simp only [mul_assoc, ← mul_assoc E (qComp r E), hEQ, zero_mul, mul_zero]
  have h3 : (E * X * qComp r E) * (qComp r E * Y * E) = r • (E * X * qComp r E * Y * E) := by
    calc
      (E * X * qComp r E) * (qComp r E * Y * E)
          = E * X * (qComp r E * qComp r E) * Y * E := by simp only [mul_assoc]
      _   = E * X * (r • qComp r E) * Y * E := by rw [hQQ]
      _   = r • (E * X * qComp r E * Y * E) := by simp only [smul_mul_assoc, mul_smul_comm]
  have h4 : (qComp r E * X * E) * (E * Y * qComp r E) = r • (qComp r E * X * E * Y * qComp r E) := by
    calc
      (qComp r E * X * E) * (E * Y * qComp r E)
          = qComp r E * X * (E * E) * Y * qComp r E := by simp only [mul_assoc]
      _   = qComp r E * X * (r • E) * Y * qComp r E := by rw [hE]
      _   = r • (qComp r E * X * E * Y * qComp r E) := by simp only [smul_mul_assoc, mul_smul_comm]
  dsimp only [offDiag]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add, smul_add]

/-- Commutator of off-diagonal elements is the sum of the two corner curvatures. -/
theorem comm_offDiag_eq_add_curv
    {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    comm (offDiag r E X) (offDiag r E Y) =
      cornerCurv r E X Y + cornerCurv r (qComp r E) X Y := by
  rw [comm, offDiag_mul_offDiag hE X Y, offDiag_mul_offDiag hE Y X,
    homogeneous_peirce_curvature_id hE, homogeneous_peirce_curvature_qComp_id hE]
  simp only [smul_add, smul_sub]
  abel

/-- `Z * [X_off, Y_off] = r • (c_E(X, Y) - c_Q(X, Y))`. -/
theorem zRefl_mul_comm_offDiag
    {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    zRefl r E * comm (offDiag r E X) (offDiag r E Y) =
      r • (cornerCurv r E X Y - cornerCurv r (qComp r E) X Y) := by
  rw [comm_offDiag_eq_add_curv hE, mul_add,
    homogeneous_peirce_curvature_id hE, homogeneous_peirce_curvature_qComp_id hE]
  have hZE : ∀ U : A, zRefl r E * (E * U) = r • (E * U) := by
    intro U
    rw [← mul_assoc, zRefl_mul_left hE, smul_mul_assoc]
  have hZQ : ∀ U : A, zRefl r E * (qComp r E * U) = -(r • (qComp r E * U)) := by
    intro U
    rw [← mul_assoc, zRefl_mul_qComp hE, neg_mul, smul_mul_assoc]
  simp only [mul_smul_comm, mul_sub, mul_assoc, hZE, hZQ, smul_sub, smul_neg]
  abel

theorem zRefl_mul_comm_zRefl {r : R} {E : A} (hE : E * E = r • E) (X : A) :
    zRefl r E * comm (zRefl r E) X = (2 : R) • offDiag r E X := by
  have hZE_comm : zRefl r E * comm E X = offDiag r E X := by
    rw [zRefl_eq_sub, comm, offDiag, sub_mul, mul_sub, mul_sub, ← mul_assoc E E X, hE,
      ← mul_assoc (qComp r E) E X, qComp_mul hE, zero_mul]
    simp only [qComp, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_assoc, zero_sub]
    abel
  have hcommZ : comm (zRefl r E) X = (2 : R) • comm E X := by
    simp only [zRefl, comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    abel
  rw [hcommZ, mul_smul_comm, hZE_comm]

theorem zRefl_anticomm_comm_zRefl {r : R} {E : A} (hE : E * E = r • E) (X : A) :
    comm (zRefl r E) X * zRefl r E = -(zRefl r E * comm (zRefl r E) X) := by
  have hsq := zRefl_sq hE
  have h1 : zRefl r E * comm (zRefl r E) X + comm (zRefl r E) X * zRefl r E = 0 := by
    calc
      zRefl r E * comm (zRefl r E) X + comm (zRefl r E) X * zRefl r E
          = (zRefl r E * zRefl r E) * X - X * (zRefl r E * zRefl r E) := by
              simp only [comm, mul_sub, sub_mul, mul_assoc]
              abel
      _   = 0 := by
              rw [hsq]
              simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  exact eq_neg_of_add_eq_zero_right h1

/-- Exact algebraic Connes–Kac–Peterson reflection identity for all `r : R`. -/
theorem homogeneous_reflection_product_id
    {r : R} {E : A} (hE : E * E = r • E) (X Y : A) :
    -(r • (r • (zRefl r E * (comm (zRefl r E) X * comm (zRefl r E) Y)))) =
      (4 : R) • (r • (r • (E * X * qComp r E * Y * E - qComp r E * X * E * Y * qComp r E))) := by
  have hprod :
      -(r • (r • (comm (zRefl r E) X * comm (zRefl r E) Y))) =
        (4 : R) • (offDiag r E X * offDiag r E Y) := by
    have h4 : (4 : R) • (offDiag r E X * offDiag r E Y) =
        ((2 : R) • offDiag r E X) * ((2 : R) • offDiag r E Y) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      norm_num
    rw [h4, ← zRefl_mul_comm_zRefl hE X, ← zRefl_mul_comm_zRefl hE Y]
    calc
      -(r • (r • (comm (zRefl r E) X * comm (zRefl r E) Y)))
          = -((zRefl r E * zRefl r E) * (comm (zRefl r E) X * comm (zRefl r E) Y)) := by
              rw [zRefl_sq hE]
              simp only [smul_mul_assoc, one_mul]
      _   = zRefl r E * (-(zRefl r E * comm (zRefl r E) X)) * comm (zRefl r E) Y := by
              simp only [mul_neg, neg_mul, mul_assoc]
      _   = zRefl r E * (comm (zRefl r E) X * zRefl r E) * comm (zRefl r E) Y := by
              rw [← zRefl_anticomm_comm_zRefl hE X]
      _   = (zRefl r E * comm (zRefl r E) X) * (zRefl r E * comm (zRefl r E) Y) := by
              simp only [mul_assoc]
  have hZprod := congrArg (fun T => zRefl r E * T) hprod
  simp only [mul_neg, mul_smul_comm] at hZprod
  rw [hZprod, offDiag_mul_offDiag hE]
  have hZE : zRefl r E * (E * X * qComp r E * Y * E) = r • (E * X * qComp r E * Y * E) := by
    simp only [mul_assoc, ← mul_assoc (zRefl r E) E, zRefl_mul_left hE, smul_mul_assoc]
  have hZQ : zRefl r E * (qComp r E * X * E * Y * qComp r E) =
      -(r • (qComp r E * X * E * Y * qComp r E)) := by
    simp only [mul_assoc, ← mul_assoc (zRefl r E) (qComp r E), zRefl_mul_qComp hE,
      neg_mul, smul_mul_assoc]
  simp only [mul_smul_comm, mul_add, hZE, hZQ, smul_sub, smul_add, smul_neg]
  abel

/-- Nonabelian Bianchi identity: cyclic sum of `c_E([X,Y], W)` equals minus the
    cyclic commutator defect `[c_E(X,Y), EWE]`. -/
theorem cornerCurv_nonabelian_bianchi (r : R) (E X Y W : A) :
    r • (r • (cornerCurv r E (comm X Y) W + cornerCurv r E (comm Y W) X +
        cornerCurv r E (comm W X) Y)) +
      (comm (cornerCurv r E X Y) (E * W * E) +
        comm (cornerCurv r E Y W) (E * X * E) +
        comm (cornerCurv r E W X) (E * Y * E)) = 0 := by
  have hstep : ∀ U V T : A,
      r • (r • cornerCurv r E (comm U V) T) + comm (cornerCurv r E U V) (E * T * E) =
        r • (r • (r • (r • (E * comm (comm U V) T * E)))) -
          comm (comm (E * U * E) (E * V * E)) (E * T * E) := by
    intro U V T
    have hsplit : r • (r • (E * comm U V * E)) =
        cornerCurv r E U V + comm (E * U * E) (E * V * E) := by
      simp only [cornerCurv]
      abel
    calc
      r • (r • cornerCurv r E (comm U V) T) + comm (cornerCurv r E U V) (E * T * E)
          = r • (r • (r • (r • (E * comm (comm U V) T * E)))) -
              comm (r • (r • (E * comm U V * E))) (E * T * E) +
              comm (cornerCurv r E U V) (E * T * E) := by
                simp only [cornerCurv, smul_sub, comm_smul_left]
      _   = r • (r • (r • (r • (E * comm (comm U V) T * E)))) -
              (comm (cornerCurv r E U V) (E * T * E) +
                comm (comm (E * U * E) (E * V * E)) (E * T * E)) +
              comm (cornerCurv r E U V) (E * T * E) := by
                rw [hsplit, comm_add_left]
      _   = r • (r • (r • (r • (E * comm (comm U V) T * E)))) -
              comm (comm (E * U * E) (E * V * E)) (E * T * E) := by
                abel
  have hsum :
      r • (r • (cornerCurv r E (comm X Y) W + cornerCurv r E (comm Y W) X +
          cornerCurv r E (comm W X) Y)) +
        (comm (cornerCurv r E X Y) (E * W * E) +
          comm (cornerCurv r E Y W) (E * X * E) +
          comm (cornerCurv r E W X) (E * Y * E)) =
      r • (r • (r • (r • (E * (comm (comm X Y) W + comm (comm Y W) X + comm (comm W X) Y) * E)))) -
        (comm (comm (E * X * E) (E * Y * E)) (E * W * E) +
          comm (comm (E * Y * E) (E * W * E)) (E * X * E) +
          comm (comm (E * W * E) (E * X * E)) (E * Y * E)) := by
    have h1 := hstep X Y W
    have h2 := hstep Y W X
    have h3 := hstep W X Y
    have hadd := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
    simp only [smul_add, mul_add, add_mul] at hadd ⊢
    calc
      r • r • cornerCurv r E (comm X Y) W + r • r • cornerCurv r E (comm Y W) X +
          r • r • cornerCurv r E (comm W X) Y +
        (comm (cornerCurv r E X Y) (E * W * E) + comm (cornerCurv r E Y W) (E * X * E) +
          comm (cornerCurv r E W X) (E * Y * E))
          = (r • r • cornerCurv r E (comm X Y) W + comm (cornerCurv r E X Y) (E * W * E)) +
            (r • r • cornerCurv r E (comm Y W) X + comm (cornerCurv r E Y W) (E * X * E)) +
            (r • r • cornerCurv r E (comm W X) Y + comm (cornerCurv r E W X) (E * Y * E)) := by
              abel
      _   = _ := by
              rw [hadd]
              abel
  rw [hsum, comm_jacobi X Y W, comm_jacobi (E * X * E) (E * Y * E) (E * W * E)]
  simp only [mul_zero, zero_mul, smul_zero, sub_self]

/-- Cyclic additive functional corollary: `τ(r^2 • ∑_cyc c_E([X,Y], W)) = 0`. -/
theorem cornerCurv_cyclic_two_cocycle
    {M : Type*} [AddCommGroup M] (τ : A →+ M)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (r : R) (E X Y W : A) :
    τ (r • (r • (cornerCurv r E (comm X Y) W + cornerCurv r E (comm Y W) X +
        cornerCurv r E (comm W X) Y))) = 0 := by
  have hτ_comm : ∀ a b : A, τ (comm a b) = 0 := fun a b => by
    simp only [comm, map_sub, hcyc a b, sub_self]
  have h := congrArg τ (cornerCurv_nonabelian_bianchi r E X Y W)
  simp only [map_add, map_zero, hτ_comm, add_zero] at h
  exact h

end

end InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle
