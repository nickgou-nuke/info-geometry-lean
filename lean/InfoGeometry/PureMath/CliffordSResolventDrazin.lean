/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.DrazinCommutant
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Non-Commutative Quadratic Clifford S-Resolvent and Drazin Regularization

Formalizes the quadratic operator polynomial `quadPolyS`, the left and right S-resolvents over
associative `R`-algebras without commutativity `[T, s] = 0`, the bimodule specialization in
`Module.End R A` where left and right multiplications commute automatically, an explicit
`Matrix (Fin 2) (Fin 2) ℝ` counterexample showing failure of the mixed ordering when `[T, s] ≠ 0`,
and the Drazin commutation and `s = 0` regularization theorems with a singular
`Matrix (Fin 4) (Fin 4) ℝ` witness.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.CliffordSResolventDrazin

open InfoGeometry.Canonical.Drazin

section QuadraticPolynomial

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Quadratic operator polynomial `T^2 - (2 * s0) • T + normSq • 1` over an `R`-algebra `A`. -/
def quadPolyS (s0 normSq : R) (T : A) : A :=
  T ^ 2 - (2 * s0) • T + normSq • (1 : A)

/-- At `s0 = 0` and `normSq = 0`, `quadPolyS 0 0 T` reduces to `T ^ 2`. -/
theorem quad_poly_s_zero (T : A) :
    quadPolyS (0 : R) (0 : R) T = T ^ 2 := by
  simp [quadPolyS]

/-- The quadratic operator polynomial `quadPolyS s0 normSq T` commutes with `T`. -/
theorem quad_poly_s_comm_self (s0 normSq : R) (T : A) :
    quadPolyS s0 normSq T * T = T * quadPolyS s0 normSq T := by
  unfold quadPolyS
  calc
    (T ^ 2 - (2 * s0) • T + normSq • (1 : A)) * T
        = T ^ 2 * T - ((2 * s0) • T) * T + (normSq • (1 : A)) * T := by noncomm_ring
    _ = T * T ^ 2 - (2 * s0) • (T * T) + normSq • T := by
          simp [pow_two, mul_assoc]
    _ = T * T ^ 2 - T * ((2 * s0) • T) + T * (normSq • (1 : A)) := by
          simp
    _ = T * (T ^ 2 - (2 * s0) • T + normSq • (1 : A)) := by noncomm_ring

/-- Any element commuting with `T` commutes with `quadPolyS s0 normSq T`. -/
theorem quad_poly_s_comm_of_comm (s0 normSq : R) {T X : A} (hTX : X * T = T * X) :
    X * quadPolyS s0 normSq T = quadPolyS s0 normSq T * X := by
  unfold quadPolyS
  have hT2 : X * T ^ 2 = T ^ 2 * X := by
    calc
      X * T ^ 2 = (X * T) * T := by rw [pow_two, mul_assoc]
      _ = (T * X) * T := by rw [hTX]
      _ = T * (X * T) := by rw [mul_assoc]
      _ = T * (T * X) := by rw [hTX]
      _ = T ^ 2 * X := by rw [pow_two, mul_assoc]
  calc
    X * (T ^ 2 - (2 * s0) • T + normSq • (1 : A))
        = X * T ^ 2 - X * ((2 * s0) • T) + X * (normSq • (1 : A)) := by noncomm_ring
    _ = T ^ 2 * X - (2 * s0) • (X * T) + normSq • X := by
          rw [hT2, mul_smul_comm, mul_smul_comm, mul_one]
    _ = T ^ 2 * X - (2 * s0) • (T * X) + normSq • X := by rw [hTX]
    _ = (T ^ 2 - (2 * s0) • T + normSq • (1 : A)) * X := by
          rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- Any element commuting with `T` also commutes with any two-sided inverse of `quadPolyS s0 normSq T`. -/
theorem qinv_comm_of_comm_self {s0 normSq : R} {T qInv X : A}
    (hq_left : qInv * quadPolyS s0 normSq T = 1)
    (hq_right : quadPolyS s0 normSq T * qInv = 1)
    (hTX : X * T = T * X) :
    X * qInv = qInv * X := by
  have hQ : X * quadPolyS s0 normSq T = quadPolyS s0 normSq T * X :=
    quad_poly_s_comm_of_comm s0 normSq hTX
  calc
    X * qInv = 1 * (X * qInv) := by rw [one_mul]
    _ = (qInv * quadPolyS s0 normSq T) * (X * qInv) := by rw [hq_left]
    _ = qInv * (quadPolyS s0 normSq T * X) * qInv := by noncomm_ring
    _ = qInv * (X * quadPolyS s0 normSq T) * qInv := by rw [hQ]
    _ = (qInv * X) * (quadPolyS s0 normSq T * qInv) := by noncomm_ring
    _ = qInv * X := by rw [hq_right, mul_one]

/-- A two-sided inverse `qInv` of `quadPolyS s0 normSq T` commutes with `T`. -/
theorem qinv_comm_self_of_two_sided_inv {s0 normSq : R} {T qInv : A}
    (hq_left : qInv * quadPolyS s0 normSq T = 1)
    (hq_right : quadPolyS s0 normSq T * qInv = 1) :
    qInv * T = T * qInv :=
  (qinv_comm_of_comm_self hq_left hq_right rfl).symm

end QuadraticPolynomial

section NoncommSResolvent

/-- Left-ordered S-resolvent `-qInv * (T - sBar)`. -/
def leftSResolvent {A : Type*} [Ring A] (sBar T qInv : A) : A :=
  -qInv * (T - sBar)

/-- Right-ordered S-resolvent `-(T - sBar) * qInv`. -/
def rightSResolvent {A : Type*} [Ring A] (sBar T qInv : A) : A :=
  -(T - sBar) * qInv

/-- Left S-resolvent identity without assuming `T * s = s * T`. -/
theorem left_s_resolvent_identity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s0 normSq : R} {s sBar T qInv : A}
    (hs_sum : s + sBar = (2 * s0) • (1 : A))
    (hs_norm : sBar * s = normSq • (1 : A))
    (hq_inv : qInv * quadPolyS s0 normSq T = 1)
    (hq_comm : qInv * T = T * qInv) :
    leftSResolvent sBar T qInv * s - T * leftSResolvent sBar T qInv = 1 := by
  unfold leftSResolvent
  have hT_sum : T * s + T * sBar = (2 * s0) • T := by
    calc
      T * s + T * sBar = T * (s + sBar) := by rw [← mul_add]
      _ = T * ((2 * s0) • (1 : A)) := by rw [hs_sum]
      _ = (2 * s0) • T := by rw [mul_smul_comm, mul_one]
  calc
    (-qInv * (T - sBar)) * s - T * (-qInv * (T - sBar))
        = -qInv * (T * s - sBar * s) + (T * qInv) * (T - sBar) := by noncomm_ring
    _ = qInv * (sBar * s - T * s) + qInv * (T * (T - sBar)) := by
          rw [← hq_comm]
          noncomm_ring
    _ = qInv * (T ^ 2 - (T * s + T * sBar) + sBar * s) := by
          rw [pow_two]
          noncomm_ring
    _ = qInv * quadPolyS s0 normSq T := by
          rw [hT_sum, hs_norm]
          rfl
    _ = 1 := hq_inv

/-- Right S-resolvent identity without assuming `T * s = s * T`. -/
theorem right_s_resolvent_identity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s0 normSq : R} {s sBar T qInv : A}
    (hs_sum : s + sBar = (2 * s0) • (1 : A))
    (hs_norm : s * sBar = normSq • (1 : A))
    (hq_inv : quadPolyS s0 normSq T * qInv = 1)
    (hq_comm : qInv * T = T * qInv) :
    s * rightSResolvent sBar T qInv - rightSResolvent sBar T qInv * T = 1 := by
  unfold rightSResolvent
  have h_sumT : s * T + sBar * T = (2 * s0) • T := by
    calc
      s * T + sBar * T = (s + sBar) * T := by rw [← add_mul]
      _ = ((2 * s0) • (1 : A)) * T := by rw [hs_sum]
      _ = (2 * s0) • T := by rw [smul_mul_assoc, one_mul]
  calc
    s * (-(T - sBar) * qInv) - (-(T - sBar) * qInv) * T
        = (s * sBar - s * T) * qInv + (T - sBar) * (qInv * T) := by noncomm_ring
    _ = (s * sBar - s * T) * qInv + ((T - sBar) * T) * qInv := by
          rw [hq_comm]
          noncomm_ring
    _ = (T ^ 2 - (s * T + sBar * T) + s * sBar) * qInv := by
          rw [pow_two]
          noncomm_ring
    _ = quadPolyS s0 normSq T * qInv := by
          rw [h_sumT, hs_norm]
          rfl
    _ = 1 := hq_inv

/-- Commuting specialization: when `T` commutes with `s` and `sBar` and `qInv` is a two-sided
inverse of `quadPolyS s0 normSq T`, `rightSResolvent` satisfies the left-action identity. -/
theorem right_s_resolvent_comm_identity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s0 normSq : R} {s sBar T qInv : A}
    (hs_sum : s + sBar = (2 * s0) • (1 : A))
    (hs_norm : s * sBar = normSq • (1 : A))
    (hq_left : qInv * quadPolyS s0 normSq T = 1)
    (hq_right : quadPolyS s0 normSq T * qInv = 1)
    (hTs : T * s = s * T)
    (hTsBar : T * sBar = sBar * T) :
    rightSResolvent sBar T qInv * s - T * rightSResolvent sBar T qInv = 1 := by
  have hq_T : qInv * T = T * qInv :=
    qinv_comm_self_of_two_sided_inv hq_left hq_right
  have hq_s : s * qInv = qInv * s :=
    qinv_comm_of_comm_self hq_left hq_right hTs.symm
  have hs_sBar_comm : s * sBar = sBar * s := by
    have hsBar_eq : sBar = (2 * s0) • (1 : A) - s := eq_sub_of_add_eq' hs_sum
    rw [hsBar_eq]
    simp [mul_sub, sub_mul]
  have hs_res :
      rightSResolvent sBar T qInv * s = s * rightSResolvent sBar T qInv := by
    unfold rightSResolvent
    calc
      (-(T - sBar) * qInv) * s = -(T - sBar) * (qInv * s) := by noncomm_ring
      _ = -(T - sBar) * (s * qInv) := by rw [← hq_s]
      _ = -(T * s - sBar * s) * qInv := by noncomm_ring
      _ = -(s * T - s * sBar) * qInv := by rw [hTs, hs_sBar_comm]
      _ = s * (-(T - sBar) * qInv) := by noncomm_ring
  have hT_res :
      T * rightSResolvent sBar T qInv = rightSResolvent sBar T qInv * T := by
    unfold rightSResolvent
    calc
      T * (-(T - sBar) * qInv) = -(T * T - T * sBar) * qInv := by noncomm_ring
      _ = -(T * T - sBar * T) * qInv := by rw [hTsBar]
      _ = -(T - sBar) * (T * qInv) := by noncomm_ring
      _ = -(T - sBar) * (qInv * T) := by rw [← hq_T]
      _ = (-(T - sBar) * qInv) * T := by noncomm_ring
  rw [hs_res, hT_res]
  exact right_s_resolvent_identity hs_sum hs_norm hq_right hq_T

/-- Left multiplication by `T` and right multiplication by `s` automatically commute in
`Module.End R A`. -/
theorem mul_left_comm_mul_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (T s : A) :
    LinearMap.mulLeft R T * LinearMap.mulRight R s =
      LinearMap.mulRight R s * LinearMap.mulLeft R T :=
  (LinearMap.commute_mulLeft_right T s).eq

/-- Bimodule specialization in `Module.End R A`: `L_T := LinearMap.mulLeft R T` and
`R_s := LinearMap.mulRight R s` commute automatically, yielding the right-module S-resolvent
identity. -/
theorem right_s_resolvent_bimodule_identity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s0 normSq : R} {s sBar T : A} {qInv : Module.End R A}
    (hs_sum : s + sBar = (2 * s0) • (1 : A))
    (hs_norm : sBar * s = normSq • (1 : A))
    (hq_left : qInv * quadPolyS s0 normSq (LinearMap.mulLeft R T) = 1)
    (hq_right : quadPolyS s0 normSq (LinearMap.mulLeft R T) * qInv = 1) :
    rightSResolvent (LinearMap.mulRight R sBar) (LinearMap.mulLeft R T) qInv *
        LinearMap.mulRight R s -
      LinearMap.mulLeft R T *
        rightSResolvent (LinearMap.mulRight R sBar) (LinearMap.mulLeft R T) qInv = 1 := by
  have h_sum_end :
      LinearMap.mulRight R s + LinearMap.mulRight R sBar =
        (2 * s0) • (1 : Module.End R A) := by
    ext x
    calc
      (LinearMap.mulRight R s + LinearMap.mulRight R sBar) x
          = x * s + x * sBar := rfl
      _ = x * (s + sBar) := by rw [← mul_add]
      _ = x * ((2 * s0) • (1 : A)) := by rw [hs_sum]
      _ = ((2 * s0) • (1 : Module.End R A)) x := by
            simp
  have h_norm_end :
      LinearMap.mulRight R s * LinearMap.mulRight R sBar =
        normSq • (1 : Module.End R A) := by
    ext x
    calc
      (LinearMap.mulRight R s * LinearMap.mulRight R sBar) x
          = (x * sBar) * s := rfl
      _ = x * (sBar * s) := by rw [mul_assoc]
      _ = x * (normSq • (1 : A)) := by rw [hs_norm]
      _ = (normSq • (1 : Module.End R A)) x := by
            simp
  exact right_s_resolvent_comm_identity h_sum_end h_norm_end hq_left hq_right
    (mul_left_comm_mul_right T s) (mul_left_comm_mul_right T sBar)

end NoncommSResolvent

section MatrixCounterexample

open Matrix

/-- Non-commuting `2 × 2` real operator `T`. -/
def mat2CounterT : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

/-- Non-commuting `2 × 2` real parameter `s` satisfying `s^2 = -1`. -/
def mat2CounterS : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Conjugate parameter `sBar = -s` for `mat2CounterS`. -/
def mat2CounterSBar : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- Exact inverse of `quadPolyS 0 1 mat2CounterT = !![2, 0; 0, 1]`. -/
noncomputable def mat2CounterQInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 0; 0, 1]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨mat2CounterT, mat2CounterS, ?_⟩
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  simp [mat2CounterT, mat2CounterS, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit `Matrix (Fin 2) (Fin 2) ℝ` counterexample showing that when `[T, s] ≠ 0`,
the mixed ordering `rightSResolvent sBar T qInv * s - T * rightSResolvent sBar T qInv` fails to
equal `1`, even though both `left_s_resolvent_identity` and `right_s_resolvent_identity` hold. -/
theorem right_s_resolvent_noncomm_counterexample :
    mat2CounterS + mat2CounterSBar = (2 * (0 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      mat2CounterS * mat2CounterSBar = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      mat2CounterSBar * mat2CounterS = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      mat2CounterQInv * quadPolyS (0 : ℝ) 1 mat2CounterT = 1 ∧
      quadPolyS (0 : ℝ) 1 mat2CounterT * mat2CounterQInv = 1 ∧
      mat2CounterT * mat2CounterS ≠ mat2CounterS * mat2CounterT ∧
      rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv * mat2CounterS -
        mat2CounterT * rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv ≠ 1 ∧
      leftSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv * mat2CounterS -
        mat2CounterT * leftSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv = 1 ∧
      mat2CounterS * rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv -
        rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv * mat2CounterT = 1 := by
  have hsum :
      mat2CounterS + mat2CounterSBar = (2 * (0 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2CounterS, mat2CounterSBar]
  have hs_sbar :
      mat2CounterS * mat2CounterSBar = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2CounterS, mat2CounterSBar, Matrix.mul_apply, Fin.sum_univ_two]
  have hsbar_s :
      mat2CounterSBar * mat2CounterS = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2CounterS, mat2CounterSBar, Matrix.mul_apply, Fin.sum_univ_two]
  have hq_left : mat2CounterQInv * quadPolyS (0 : ℝ) 1 mat2CounterT = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadPolyS, mat2CounterQInv, mat2CounterT, pow_two, Matrix.mul_apply,
        Fin.sum_univ_two]
    norm_num
  have hq_right : quadPolyS (0 : ℝ) 1 mat2CounterT * mat2CounterQInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadPolyS, mat2CounterQInv, mat2CounterT, pow_two, Matrix.mul_apply,
        Fin.sum_univ_two]
    norm_num
  have hq_comm : mat2CounterQInv * mat2CounterT = mat2CounterT * mat2CounterQInv :=
    qinv_comm_self_of_two_sided_inv hq_left hq_right
  have h_noncomm : mat2CounterT * mat2CounterS ≠ mat2CounterS * mat2CounterT := by
    intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
    simp [mat2CounterT, mat2CounterS, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h_fail :
      rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv * mat2CounterS -
        mat2CounterT * rightSResolvent mat2CounterSBar mat2CounterT mat2CounterQInv ≠ 1 := by
    intro h
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) h
    simp [rightSResolvent, mat2CounterSBar, mat2CounterT, mat2CounterQInv, mat2CounterS] at h00
  refine ⟨hsum, hs_sbar, hsbar_s, hq_left, hq_right, h_noncomm, h_fail, ?_, ?_⟩
  · exact left_s_resolvent_identity hsum hsbar_s hq_left hq_comm
  · exact right_s_resolvent_identity hsum hs_sbar hq_right hq_comm

end MatrixCounterexample

section DrazinRegularization

open InfoGeometry.Canonical.DrazinCommutant

/-- In any associative ring, any element commuting with `B` commutes with its Drazin inverse `BD`. -/
theorem drazin_comm_of_comm {A : Type*} [Ring A] {B BD X : A} {k : ℕ}
    (hD : IsDrazinInverse B BD k) (hcomm : X * B = B * X) :
    X * BD = BD * X :=
  (inverse_commutes_of_commutes hD X hcomm.symm).symm

/-- Negation preserves Drazin inversion at the same index `k`. -/
theorem is_drazin_inverse_neg {A : Type*} [Ring A] {a b : A} {k : ℕ}
    (hD : IsDrazinInverse a b k) :
    IsDrazinInverse (-a) (-b) k := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · simp [hD.comm]
  · calc
      (-b) * (-a) * (-b) = -(b * a * b) := by noncomm_ring
      _ = -b := by rw [hD.idempotent]
  · have hneg1_a : Commute (-1 : A) a := Commute.neg_one_left a
    have hpow_succ : (-a) ^ (k + 1) = (-1 : A) ^ (k + 1) * a ^ (k + 1) := by
      rw [← neg_one_mul a, hneg1_a.mul_pow (k + 1)]
    have hpow_k : (-a) ^ k = (-1 : A) ^ k * a ^ k := by
      rw [← neg_one_mul a, hneg1_a.mul_pow k]
    calc
      (-a) ^ (k + 1) * (-b)
          = (-1 : A) ^ (k + 1) * (-(a ^ (k + 1) * b)) := by
              rw [hpow_succ]
              noncomm_ring
      _ = (-1 : A) ^ (k + 1) * (-a ^ k) := by rw [hD.power]
      _ = ((-1 : A) ^ (k + 1) * (-1 : A)) * a ^ k := by noncomm_ring
      _ = (-1 : A) ^ (k + 2) * a ^ k := by rw [← pow_succ (-1 : A) (k + 1)]
      _ = ((-1 : A) ^ k * (-1 : A) ^ 2) * a ^ k := by rw [pow_add]
      _ = (-a) ^ k := by
            rw [hpow_k]
            simp

/-- Drazin commutation theorem for `B = -(T * T)`: `T` commutes with `BD`, `-(T * BD)` is an
index-`2 * k` Drazin inverse of `T`, and `T * BD` is an index-`2 * k` Drazin inverse of `-T`. -/
theorem squared_drazin_comm_self {A : Type*} [Ring A] {T BD : A} {k : ℕ}
    (hD : IsDrazinInverse (-(T * T)) BD k) :
    T * BD = BD * T ∧
      IsDrazinInverse T (-(T * BD)) (2 * k) ∧
      IsDrazinInverse (-T) (T * BD) (2 * k) := by
  have hTB : T * (-(T * T)) = -(T * T) * T := by noncomm_ring
  have hTBD : T * BD = BD * T := drazin_comm_of_comm hD hTB
  have hB_comm : -(T * T) * BD = BD * -(T * T) := hD.comm
  have hTT_BD : T * T * BD = BD * (T * T) := by
    calc
      T * T * BD = -(-(T * T) * BD) := by noncomm_ring
      _ = -(BD * -(T * T)) := by rw [hB_comm]
      _ = BD * (T * T) := by noncomm_ring
  have hD_T : IsDrazinInverse T (-(T * BD)) (2 * k) := by
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · calc
        T * (-(T * BD)) = -(T * T * BD) := by noncomm_ring
        _ = -(BD * (T * T)) := by rw [hTT_BD]
        _ = -((BD * T) * T) := by noncomm_ring
        _ = -((T * BD) * T) := by rw [← hTBD]
        _ = (-(T * BD)) * T := by noncomm_ring
    · calc
        (-(T * BD)) * T * (-(T * BD))
            = T * (BD * (T * T) * BD) := by noncomm_ring
        _ = -(T * (BD * (-(T * T)) * BD)) := by noncomm_ring
        _ = -(T * BD) := by rw [hD.idempotent]
    · have hneg1 : Commute (-1 : A) (-(T * T)) := Commute.neg_one_left (-(T * T))
      have hT2k : T ^ (2 * k) = (-1 : A) ^ k * (-(T * T)) ^ k := by
        calc
          T ^ (2 * k) = (T ^ 2) ^ k := by rw [pow_mul]
          _ = (-(-(T * T))) ^ k := by simp [pow_two]
          _ = ((-1 : A) * -(T * T)) ^ k := by rw [neg_one_mul]
          _ = (-1 : A) ^ k * (-(T * T)) ^ k := hneg1.mul_pow k
      calc
        T ^ (2 * k + 1) * (-(T * BD))
            = -(T ^ (2 * k) * T * T * BD) := by
                rw [pow_succ]
                noncomm_ring
        _ = T ^ (2 * k) * (-(T * T) * BD) := by noncomm_ring
        _ = (-1 : A) ^ k * ((-(T * T)) ^ k * (-(T * T)) * BD) := by
              rw [hT2k]
              noncomm_ring
        _ = (-1 : A) ^ k * ((-(T * T)) ^ (k + 1) * BD) := by
              rw [← pow_succ (-(T * T)) k]
        _ = (-1 : A) ^ k * (-(T * T)) ^ k := by rw [hD.power]
        _ = T ^ (2 * k) := hT2k.symm
  have hD_negT : IsDrazinInverse (-T) (T * BD) (2 * k) := by
    simpa using is_drazin_inverse_neg hD_T
  exact ⟨hTBD, hD_T, hD_negT⟩

/-- Exact match at `s = 0` between the regularized S-resolvents (`sBar = 0`, `qInv = -BD`) and
the Drazin inverse `T * BD` of `-T`, for arbitrary index `k`. -/
theorem s_resolvent_zero_drazin_match {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T BD : A} {k : ℕ} (hD : IsDrazinInverse (-(T * T)) BD k) :
    rightSResolvent 0 T (-BD) = T * BD ∧
      leftSResolvent 0 T (-BD) = T * BD ∧
      IsDrazinInverse (quadPolyS (0 : R) (0 : R) T) (-BD) k ∧
      IsDrazinInverse (-T) (T * BD) (2 * k) := by
  obtain ⟨hTBD, _, hD_negT⟩ := squared_drazin_comm_self hD
  have hR : rightSResolvent 0 T (-BD) = T * BD := by
    simp [rightSResolvent]
  have hL : leftSResolvent 0 T (-BD) = T * BD := by
    simp [leftSResolvent, hTBD]
  have hQ : IsDrazinInverse (quadPolyS (0 : R) (0 : R) T) (-BD) k := by
    rw [quad_poly_s_zero, pow_two]
    have hneg := is_drazin_inverse_neg hD
    simpa using hneg
  exact ⟨hR, hL, hQ, hD_negT⟩

end DrazinRegularization

section Matrix4Witness

open Matrix

/-- Concrete singular `4 × 4` real matrix combining a `1 × 1` invertible block and a `3 × 3`
Jordan nilpotent block. -/
def mat4WitnessT : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Drazin inverse of `-(mat4WitnessT * mat4WitnessT)`. -/
def mat4WitnessBD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let E01 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  refine ⟨mat4WitnessT, E01, ?_⟩
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 0 2) h
  simp [mat4WitnessT, E01, Matrix.mul_apply, Fin.sum_univ_four] at h01

/-- Concrete singular `Matrix (Fin 4) (Fin 4) ℝ` witness for `squared_drazin_comm_self` and
`s_resolvent_zero_drazin_match` with genuine nonzero nilpotent part at index `k = 2 ≥ 1`. -/
theorem mat4_squared_drazin_witness :
    IsDrazinInverse (-(mat4WitnessT * mat4WitnessT)) mat4WitnessBD 2 ∧
      ¬ IsDrazinInverse (-(mat4WitnessT * mat4WitnessT)) mat4WitnessBD 1 ∧
      mat4WitnessT * (1 - (-(mat4WitnessT * mat4WitnessT)) * mat4WitnessBD) ≠ 0 ∧
      mat4WitnessT * mat4WitnessBD = mat4WitnessBD * mat4WitnessT ∧
      rightSResolvent 0 mat4WitnessT (-mat4WitnessBD) = mat4WitnessT * mat4WitnessBD ∧
      leftSResolvent 0 mat4WitnessT (-mat4WitnessBD) = mat4WitnessT * mat4WitnessBD ∧
      IsDrazinInverse (quadPolyS (0 : ℝ) (0 : ℝ) mat4WitnessT) (-mat4WitnessBD) 2 ∧
      IsDrazinInverse (-mat4WitnessT) (mat4WitnessT * mat4WitnessBD) 4 := by
  have hB :
      -(mat4WitnessT * mat4WitnessT) =
        !![-1, 0, 0, 0;
            0, 0, 0, -1;
            0, 0, 0, 0;
            0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4WitnessT]
  have hD2 : IsDrazinInverse (-(mat4WitnessT * mat4WitnessT)) mat4WitnessBD 2 := by
    rw [hB]
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat4WitnessBD, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat4WitnessBD, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat4WitnessBD, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have h_not_1 : ¬ IsDrazinInverse (-(mat4WitnessT * mat4WitnessT)) mat4WitnessBD 1 := by
    intro h1
    have hpow := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 1 3) h1.power
    rw [hB] at hpow
    simp [mat4WitnessBD, pow_succ, Matrix.mul_apply, Fin.sum_univ_four] at hpow
  have h_nil_nonzero :
      mat4WitnessT * (1 - (-(mat4WitnessT * mat4WitnessT)) * mat4WitnessBD) ≠ 0 := by
    intro h
    have h12 := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X 1 2) h
    rw [hB] at h12
    simp [mat4WitnessT, mat4WitnessBD, Matrix.mul_apply, Fin.sum_univ_four] at h12
  obtain ⟨hTBD, _, _⟩ := squared_drazin_comm_self hD2
  obtain ⟨hR, hL, hQ, hNegT⟩ := s_resolvent_zero_drazin_match (R := ℝ) hD2
  exact ⟨hD2, h_not_1, h_nil_nonzero, hTBD, hR, hL, hQ, hNegT⟩

end Matrix4Witness

end InfoGeometry.PureMath.CliffordSResolventDrazin
