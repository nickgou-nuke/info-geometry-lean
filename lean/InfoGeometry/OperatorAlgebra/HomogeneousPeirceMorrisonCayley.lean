/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Homogeneous Peirce, constrained mobility and certified two-involution Cayley maps

Candidate algebraic kernel. No logarithmic modular identification, Krein
positivity, analytic Green-function claim, or normalized density matrix.
Compiler verification is required before promotion.
-/

namespace InfoGeometry.OperatorAlgebra.HomogeneousPeirceMorrisonCayley

section HomogeneousPeirce

variable {A : Type*} [Ring A]

def adOp (E X : A) : A := E * X - X * E

theorem homogeneous_peirce_quadratics (E λ : A)
    (hE : E * E = λ * E) (hλE : E * λ = λ * E) :
    E * (λ - E) = 0 ∧
    (λ - E) * E = 0 ∧
    (λ - E) * (λ - E) = λ * (λ - E) ∧
    (E + E - λ) * (E + E - λ) = λ * λ := by
  constructor
  · noncomm_ring [hE, hλE]
  constructor
  · noncomm_ring [hE, hλE]
  constructor
  · noncomm_ring [hE, hλE]
  · noncomm_ring [hE, hλE]

theorem adOp_square (E λ X : A)
    (hE : E * E = λ * E)
    (hλE : E * λ = λ * E)
    (hλX : X * λ = λ * X) :
    adOp E (adOp E X) = E * X * (λ - E) + (λ - E) * X * E := by
  unfold adOp
  noncomm_ring [hE, hλE, hλX]

theorem adOp_cubic (E λ X : A)
    (hE : E * E = λ * E)
    (hλE : E * λ = λ * E)
    (hλX : X * λ = λ * X) :
    adOp E (adOp E (adOp E X)) = (λ * λ) * adOp E X := by
  unfold adOp
  noncomm_ring [hE, hλE, hλX]

end HomogeneousPeirce

section TwoIdempotents

variable {A : Type*} [Ring A]

def relative (P Q : A) : A := P - Q

def compatibility (P Q : A) : A := 1 - P - Q

def upsilon (P Q : A) : A :=
  compatibility P Q * compatibility P Q

theorem relative_compatibility_laws (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    relative P Q * compatibility P Q +
      compatibility P Q * relative P Q = 0 ∧
    relative P Q * relative P Q + upsilon P Q = 1 := by
  constructor
  · unfold relative compatibility
    noncomm_ring [hP, hQ]
  · unfold relative upsilon compatibility
    noncomm_ring [hP, hQ]

theorem compatibility_relative_eq_commutator (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    compatibility P Q * relative P Q = P * Q - Q * P := by
  unfold compatibility relative
  noncomm_ring [hP, hQ]

theorem relative_cayley_polynomial (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    compatibility P Q *
      (1 - (2 * Q - 1) * (2 * P - 1)) =
      relative P Q * (1 + (2 * Q - 1) * (2 * P - 1)) := by
  unfold compatibility relative
  noncomm_ring [hP, hQ]

theorem relative_cayley_certified (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (bUnit kUnit : Aˣ)
    (hb : (bUnit : A) = compatibility P Q)
    (hk : (kUnit : A) = 1 + (2 * Q - 1) * (2 * P - 1)) :
    (↑bUnit⁻¹ : A) * relative P Q =
      (1 - (2 * Q - 1) * (2 * P - 1)) * (↑kUnit⁻¹ : A) := by
  let B : A := compatibility P Q
  let C : A := relative P Q
  let K : A := (2 * Q - 1) * (2 * P - 1)
  have hpoly : B * (1 - K) = C * (1 + K) := by
    dsimp [B, C, K]
    exact relative_cayley_polynomial P Q hP hQ
  calc
    (↑bUnit⁻¹ : A) * C =
      (↑bUnit⁻¹ : A) * (C * (↑kUnit : A)) * (↑kUnit⁻¹ : A) := by
        simp [mul_assoc]
    _ = (↑bUnit⁻¹ : A) * (B * (1 - K)) * (↑kUnit⁻¹ : A) := by
        rw [hk, ← hpoly]
    _ = (1 - K) * (↑kUnit⁻¹ : A) := by
        dsimp [B]
        rw [← hb]
        simp [mul_assoc]

theorem relative_angular_eq_commutator (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (bUnit : Aˣ) (hb : (bUnit : A) = compatibility P Q) :
    (↑bUnit⁻¹ : A) * relative P Q =
      ((↑bUnit⁻¹ : A) * (↑bUnit⁻¹ : A)) * (P * Q - Q * P) := by
  let a : A := relative P Q
  let b : A := compatibility P Q
  let v : A := (↑bUnit⁻¹ : A)
  have hvb : v * b = 1 := by
    dsimp [v, b]
    rw [← hb]
    simp
  have hcomm : b * a = P * Q - Q * P :=
    compatibility_relative_eq_commutator P Q hP hQ
  change v * a = (v * v) * (P * Q - Q * P)
  calc
    v * a = v * (v * b) * a := by rw [hvb]; simp
    _ = (v * v) * (b * a) := by simp only [mul_assoc]
    _ = (v * v) * (P * Q - Q * P) := by rw [hcomm]

theorem relative_angular_square (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (bUnit : Aˣ) (hb : (bUnit : A) = compatibility P Q) :
    ((↑bUnit⁻¹ : A) * relative P Q) *
      ((↑bUnit⁻¹ : A) * relative P Q) =
      1 - (↑bUnit⁻¹ : A) * (↑bUnit⁻¹ : A) := by
  let a : A := relative P Q
  let b : A := compatibility P Q
  let v : A := (↑bUnit⁻¹ : A)
  have hAB : a * b + b * a = 0 :=
    (relative_compatibility_laws P Q hP hQ).1
  have hA2 : a * a + b * b = 1 :=
    (relative_compatibility_laws P Q hP hQ).2
  have hvb : v * b = 1 := by
    dsimp [v, b]
    rw [← hb]
    simp
  have hbv : b * v = 1 := by
    dsimp [v, b]
    rw [← hb]
    simp
  have hBA : b * a = -(a * b) := by
    noncomm_ring [hAB]
  have hav : a * v = -(v * a) := by
    calc
      a * v = (v * b) * (a * v) := by rw [hvb]; simp
      _ = v * (b * a) * v := by simp only [mul_assoc]
      _ = -(v * (a * b) * v) := by rw [hBA]; noncomm_ring
      _ = -(v * a) := by simp [mul_assoc, hbv]
  have hA_sq : a * a = 1 - b * b := by
    noncomm_ring [hA2]
  have hvb_sq : (v * v) * (b * b) = 1 := by
    calc
      (v * v) * (b * b) = v * (v * b) * b := by simp only [mul_assoc]
      _ = 1 := by rw [hvb, mul_one, hvb]
  have hresult : (v * a) * (v * a) = 1 - v * v := by
    calc
      (v * a) * (v * a) = v * (a * v) * a := by simp only [mul_assoc]
      _ = -((v * v) * (a * a)) := by rw [hav]; noncomm_ring
      _ = -((v * v) * (1 - b * b)) := by rw [hA_sq]
      _ = 1 - v * v := by rw [mul_sub, hvb_sq]; noncomm_ring
  exact hresult

end TwoIdempotents

section Morrison

variable {R : Type*} [CommRing R]
variable {V : Type*} [AddCommGroup V] [Module R V]

def rankOne (u : V) (h : V →ₗ[R] R) : V →ₗ[R] V where
  toFun v := h v • u
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul]

theorem rankOne_quasi_idempotent (u : V) (h : V →ₗ[R] R) (v : V) :
    rankOne u h (rankOne u h v) = (h u) • rankOne u h v := by
  simp [rankOne, smul_smul, mul_comm]

def constrainedMobility
    (G : (V →ₗ[R] R) →ₗ[R] V) (h k : V →ₗ[R] R) : V :=
  (h (G h)) • G k - rankOne (G h) h (G k)

theorem constrainedMobility_conserved
    (G : (V →ₗ[R] R) →ₗ[R] V) (h k : V →ₗ[R] R) :
    h (constrainedMobility G h k) = 0 := by
  simp only [constrainedMobility, rankOne, map_sub, map_smul, smul_eq_mul]
  ring

end Morrison

end InfoGeometry.OperatorAlgebra.HomogeneousPeirceMorrisonCayley
