/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Tomita Modular Automorphism ↔ Operator-Ring Möbius & Cayley Squashing Bridge

This module formalizes the exact interaction between noncommutative operator-ring Möbius /
Cayley squashing and Tomita modular automorphisms, both over abstract unital rings `R`
(with `R ≃+* R` and Connes Radon–Nikodym cocycle twists) and over concrete finite-dimensional
matrix algebras `Matrix (Fin d) (Fin d) ℂ`:

1. **Abstract Operator-Ring Möbius & Real-Cayley Squashing (`[Ring R]`, `σ : R ≃+* R`):**
   * Defines `ringMobius A B C D X := (A * X + B) * ⅟(C * X + D)` and proves exact equivariance
     `ringEquiv_ringMobius`: `σ (ringMobius A B C D X) = ringMobius (σ A) (σ B) (σ C) (σ D) (σ X)`.
   * Proves `ringMobius_comm_of_centralizer`: scalar/centralizer block coefficients
     (`InModularCentralizer σ`) commute with modular automorphisms.
   * Defines `ringCayleySquash Δ := (Δ - 1) * ⅟(Δ + 1)` and inverse
     `ringCayleyUnsquash K := (1 + K) * ⅟(1 - K)`, proving left/right commutation, two-sided
     inversion round-trips (without requiring `2` invertible in `R`), modular-flow invariance, and
     the Tomita conjugation sign flip `ringCayleySquash (⅟Δ) = -ringCayleySquash Δ`.
   * Defines the Connes Radon–Nikodym cocycle twist `cocycleTwistedEquiv σ u t` and proves its
     semigroup law `cocycleTwistedEquiv_add` plus equivariance under Cayley & Möbius squashing.
2. **Complex Operator Upper-Half-Plane `algOpCayley` (`[Ring A] [Algebra ℂ A]`):**
   * Proves `algEquiv_algOpCayley` and modular `S`-inversion flip `algOpCayley (-⅟Z) = -algOpCayley Z`.
3. **Concrete Finite-Dimensional Tomita Modular Flow `Δ^{it} · Δ^{-it}` (`Matrix (Fin d) (Fin d) ℂ`):**
   * Constructs `matDelta lam`, unitary `matModularUnitary lam t`, and `*`-automorphism flow
     `matTomitaEquiv lam t : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ`.
   * Proves `(λ - 1)/(λ + 1) = Real.tanh (Real.log λ / 2)` for `λ > 0` and exact diagonal
     positivity defect `1 - Kᴴ * K = diag(4 λ_i / (λ_i + 1)^2)` with `0 < 4 λ_i / (λ_i + 1)^2`.
4. **Explicit Noncommutative `2 × 2` Centralizer Obstruction & Left/Right Quotient Witnesses:**
   * Exhibits concrete `2 × 2` non-commuting witness `mat2C_noncomm_witness`, modular unitary
     evaluation at `λ = [1, exp π]`, failure of centralizer commutation outside `M^φ`
     (`matMobius_noncentralizer_obstruction`), and simultaneous L/R quotient separation +
     exact Tomita Möbius equivariance (`matMobius_noncomm_lr_and_equivariance_witness`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge

open Complex Matrix
open scoped Matrix

/-! ## 1. Abstract Operator-Ring Möbius & Cayley Squashing under `R ≃+* R` -/

/-- Noncommutative right-quotient Möbius / fractional linear map `(A X + B)(C X + D)⁻¹`
over a unital ring `[Ring R]`. -/
def ringMobius {R : Type*} [Ring R] (A B C D X : R) [Invertible (C * X + D)] : R :=
  (A * X + B) * ⅟(C * X + D)

/-- Noncommutative real-Cayley squashing `(Δ - 1)(Δ + 1)⁻¹` over `[Ring R]`. -/
def ringCayleySquash {R : Type*} [Ring R] (Δ : R) [Invertible (Δ + 1)] : R :=
  (Δ - 1) * ⅟(Δ + 1)

/-- Noncommutative inverse Cayley unsquashing `(1 + K)(1 - K)⁻¹` over `[Ring R]`. -/
def ringCayleyUnsquash {R : Type*} [Ring R] (K : R) [Invertible (1 - K)] : R :=
  (1 + K) * ⅟(1 - K)

/-- Modular centralizer predicate `M^φ = {Y : ∀ t, σ t Y = Y}` for an automorphism flow. -/
def InModularCentralizer {R : Type*} [Ring R] (σ : ℝ → R ≃+* R) (Y : R) : Prop :=
  ∀ t : ℝ, σ t Y = Y

theorem ringEquiv_invOf {R : Type*} [Ring R] (σ : R ≃+* R) (y : R)
    [Invertible y] [Invertible (σ y)] :
    σ (⅟y) = ⅟(σ y) := by
  calc
    σ (⅟y) = (⅟(σ y) * σ y) * σ (⅟y) := by rw [invOf_mul_self, one_mul]
    _ = ⅟(σ y) * (σ y * σ (⅟y)) := by rw [mul_assoc]
    _ = ⅟(σ y) := by rw [← map_mul, mul_invOf_self, map_one, mul_one]

/-- Every unital ring automorphism `σ : R ≃+* R` intertwines operator-ring Möbius transforms
by transporting both `X` and the block coefficients `(A, B, C, D)`. -/
theorem ringEquiv_ringMobius {R : Type*} [Ring R] (σ : R ≃+* R)
    (A B C D X : R) [Invertible (C * X + D)] [Invertible (σ C * σ X + σ D)] :
    σ (ringMobius A B C D X) = ringMobius (σ A) (σ B) (σ C) (σ D) (σ X) := by
  have hden : σ (C * X + D) = σ C * σ X + σ D := by simp
  have h1 : σ (⅟(C * X + D)) * (σ C * σ X + σ D) = 1 := by
    rw [← hden, ← map_mul, invOf_mul_self, map_one]
  have hinv : σ (⅟(C * X + D)) = ⅟(σ C * σ X + σ D) := by
    calc
      σ (⅟(C * X + D))
          = σ (⅟(C * X + D)) * ((σ C * σ X + σ D) * ⅟(σ C * σ X + σ D)) := by
              rw [mul_invOf_self, mul_one]
      _ = (σ (⅟(C * X + D)) * (σ C * σ X + σ D)) * ⅟(σ C * σ X + σ D) := by
            rw [mul_assoc]
      _ = ⅟(σ C * σ X + σ D) := by rw [h1, one_mul]
  simp only [ringMobius, map_mul, map_add, hinv]

/-- When all four Möbius block coefficients lie in the modular centralizer `M^φ`,
the modular flow commutes directly with the Möbius transform. -/
theorem ringMobius_comm_of_centralizer {R : Type*} [Ring R] (σ : ℝ → R ≃+* R)
    {A B C D : R}
    (hA : InModularCentralizer σ A) (hB : InModularCentralizer σ B)
    (hC : InModularCentralizer σ C) (hD : InModularCentralizer σ D)
    (t : ℝ) (X : R) [Invertible (C * X + D)] [Invertible (C * σ t X + D)] :
    σ t (ringMobius A B C D X) = ringMobius A B C D (σ t X) := by
  have hden : σ t (C * X + D) = C * σ t X + D := by
    simp [hC t, hD t]
  have h1 : σ t (⅟(C * X + D)) * (C * σ t X + D) = 1 := by
    rw [← hden, ← map_mul, invOf_mul_self, map_one]
  have hinv : σ t (⅟(C * X + D)) = ⅟(C * σ t X + D) := by
    calc
      σ t (⅟(C * X + D))
          = σ t (⅟(C * X + D)) * ((C * σ t X + D) * ⅟(C * σ t X + D)) := by
              rw [mul_invOf_self, mul_one]
      _ = (σ t (⅟(C * X + D)) * (C * σ t X + D)) * ⅟(C * σ t X + D) := by rw [mul_assoc]
      _ = ⅟(C * σ t X + D) := by rw [h1, one_mul]
  simp only [ringMobius, map_mul, map_add, hA t, hB t, hinv]

/-- For a single operator `Δ`, numerator `Δ - 1` and denominator `(Δ + 1)⁻¹` commute. -/
theorem ringCayleySquash_comm_left_right {R : Type*} [Ring R] (Δ : R) [Invertible (Δ + 1)] :
    (Δ - 1) * ⅟(Δ + 1) = ⅟(Δ + 1) * (Δ - 1) := by
  have hcomm : Commute (Δ - 1) (Δ + 1) := by
    change (Δ - 1) * (Δ + 1) = (Δ + 1) * (Δ - 1)
    noncomm_ring
  exact (hcomm.invOf_right).eq

/-- Any unital ring automorphism commutes with real-Cayley squashing. -/
theorem ringEquiv_ringCayleySquash {R : Type*} [Ring R] (σ : R ≃+* R)
    (Δ : R) [Invertible (Δ + 1)] [Invertible (σ Δ + 1)] :
    σ (ringCayleySquash Δ) = ringCayleySquash (σ Δ) := by
  have hden : σ (Δ + 1) = σ Δ + 1 := by simp
  have h1 : σ (⅟(Δ + 1)) * (σ Δ + 1) = 1 := by
    rw [← hden, ← map_mul, invOf_mul_self, map_one]
  have hinv : σ (⅟(Δ + 1)) = ⅟(σ Δ + 1) := by
    calc
      σ (⅟(Δ + 1)) = σ (⅟(Δ + 1)) * ((σ Δ + 1) * ⅟(σ Δ + 1)) := by rw [mul_invOf_self, mul_one]
      _ = (σ (⅟(Δ + 1)) * (σ Δ + 1)) * ⅟(σ Δ + 1) := by rw [mul_assoc]
      _ = ⅟(σ Δ + 1) := by rw [h1, one_mul]
  simp only [ringCayleySquash, map_mul, map_sub, map_one, hinv]

/-- A modular operator `Δ` fixed by `σ_t` (`σ_t(Δ) = Δ`) yields a modular-invariant squashed
contraction `K_Δ = (Δ - 1)(Δ + 1)⁻¹`. -/
theorem ringCayleySquash_fixed_by_flow {R : Type*} [Ring R] (σ : ℝ → R ≃+* R)
    (Δ : R) [Invertible (Δ + 1)] (hΔ : InModularCentralizer σ Δ) :
    InModularCentralizer σ (ringCayleySquash Δ) := by
  intro t
  have h1 : σ t (⅟(Δ + 1)) * (Δ + 1) = 1 := by
    have hden : σ t (Δ + 1) = Δ + 1 := by simp [hΔ t]
    have hmul : σ t (⅟(Δ + 1)) * σ t (Δ + 1) = 1 := by
      rw [← map_mul, invOf_mul_self, map_one]
    exact (congrArg (σ t (⅟(Δ + 1)) * ·) hden.symm).trans hmul
  have hinv : σ t (⅟(Δ + 1)) = ⅟(Δ + 1) := by
    calc
      σ t (⅟(Δ + 1)) = σ t (⅟(Δ + 1)) * ((Δ + 1) * ⅟(Δ + 1)) := by rw [mul_invOf_self, mul_one]
      _ = (σ t (⅟(Δ + 1)) * (Δ + 1)) * ⅟(Δ + 1) := by rw [mul_assoc]
      _ = ⅟(Δ + 1) := by rw [h1, one_mul]
  simp only [ringCayleySquash, map_mul, map_sub, map_one, hΔ t, hinv]

/-- **Tomita Conjugation Sign Flip:** under modular inversion `Δ ↦ Δ⁻¹` (as in `J Δ J = Δ⁻¹`),
the real-Cayley squashed operator strictly reverses sign: `K_{Δ⁻¹} = -K_Δ`. -/
theorem ringCayleySquash_inv_eq_neg {R : Type*} [Ring R] (Δ : R)
    [Invertible Δ] [Invertible (Δ + 1)] [Invertible (⅟Δ + 1)] :
    ringCayleySquash (⅟Δ) = -ringCayleySquash Δ := by
  unfold ringCayleySquash
  have hden : ⅟Δ + 1 = (Δ + 1) * ⅟Δ := by
    calc
      ⅟Δ + 1 = ⅟Δ + Δ * ⅟Δ := by rw [mul_invOf_self]
      _ = (1 + Δ) * ⅟Δ := by noncomm_ring
      _ = (Δ + 1) * ⅟Δ := by rw [add_comm]
  have hnum : -((Δ - 1) * ⅟(Δ + 1)) * (⅟Δ + 1) = ⅟Δ - 1 := by
    calc
      -((Δ - 1) * ⅟(Δ + 1)) * (⅟Δ + 1)
          = -(Δ - 1) * (⅟(Δ + 1) * (Δ + 1)) * ⅟Δ := by rw [hden]; noncomm_ring
      _ = (1 - Δ) * ⅟Δ := by rw [invOf_mul_self, mul_one]; noncomm_ring
      _ = ⅟Δ - Δ * ⅟Δ := by noncomm_ring
      _ = ⅟Δ - 1 := by rw [mul_invOf_self]
  calc
    (⅟Δ - 1) * ⅟(⅟Δ + 1)
        = (-((Δ - 1) * ⅟(Δ + 1)) * (⅟Δ + 1)) * ⅟(⅟Δ + 1) := by rw [hnum]
    _ = -((Δ - 1) * ⅟(Δ + 1)) * ((⅟Δ + 1) * ⅟(⅟Δ + 1)) := by rw [mul_assoc]
    _ = -((Δ - 1) * ⅟(Δ + 1)) := by rw [mul_invOf_self, mul_one]

/-- Exact left inverse of real-Cayley squashing in any unital ring (no invertibility of `2` needed). -/
theorem ringCayleyUnsquash_ringCayleySquash {R : Type*} [Ring R] (Δ : R)
    [Invertible (Δ + 1)] [Invertible (1 - ringCayleySquash Δ)] :
    ringCayleyUnsquash (ringCayleySquash Δ) = Δ := by
  unfold ringCayleyUnsquash ringCayleySquash at *
  have h1pK : 1 + (Δ - 1) * ⅟(Δ + 1) = (Δ + Δ) * ⅟(Δ + 1) := by
    calc
      1 + (Δ - 1) * ⅟(Δ + 1)
          = (Δ + 1) * ⅟(Δ + 1) + (Δ - 1) * ⅟(Δ + 1) := by rw [mul_invOf_self]
      _ = (Δ + Δ) * ⅟(Δ + 1) := by noncomm_ring
  have h1mK : Δ * (1 - (Δ - 1) * ⅟(Δ + 1)) = (Δ + Δ) * ⅟(Δ + 1) := by
    calc
      Δ * (1 - (Δ - 1) * ⅟(Δ + 1))
          = Δ * ((Δ + 1) * ⅟(Δ + 1) - (Δ - 1) * ⅟(Δ + 1)) := by rw [mul_invOf_self]
      _ = (Δ * ((Δ + 1) - (Δ - 1))) * ⅟(Δ + 1) := by noncomm_ring
      _ = (Δ + Δ) * ⅟(Δ + 1) := by noncomm_ring
  calc
    (1 + (Δ - 1) * ⅟(Δ + 1)) * ⅟(1 - (Δ - 1) * ⅟(Δ + 1))
        = (Δ * (1 - (Δ - 1) * ⅟(Δ + 1))) * ⅟(1 - (Δ - 1) * ⅟(Δ + 1)) := by
            rw [h1pK, ← h1mK]
    _ = Δ * ((1 - (Δ - 1) * ⅟(Δ + 1)) * ⅟(1 - (Δ - 1) * ⅟(Δ + 1))) := by rw [mul_assoc]
    _ = Δ := by rw [mul_invOf_self, mul_one]

/-- Exact right inverse of real-Cayley squashing in any unital ring. -/
theorem ringCayleySquash_ringCayleyUnsquash {R : Type*} [Ring R] (K : R)
    [Invertible (1 - K)] [Invertible (ringCayleyUnsquash K + 1)] :
    ringCayleySquash (ringCayleyUnsquash K) = K := by
  unfold ringCayleySquash ringCayleyUnsquash at *
  have hm : (1 + K) * ⅟(1 - K) - 1 = (K + K) * ⅟(1 - K) := by
    calc
      (1 + K) * ⅟(1 - K) - 1
          = (1 + K) * ⅟(1 - K) - (1 - K) * ⅟(1 - K) := by rw [mul_invOf_self]
      _ = (K + K) * ⅟(1 - K) := by noncomm_ring
  have hp : K * ((1 + K) * ⅟(1 - K) + 1) = (K + K) * ⅟(1 - K) := by
    calc
      K * ((1 + K) * ⅟(1 - K) + 1)
          = K * ((1 + K) * ⅟(1 - K) + (1 - K) * ⅟(1 - K)) := by rw [mul_invOf_self]
      _ = (K * ((1 + K) + (1 - K))) * ⅟(1 - K) := by noncomm_ring
      _ = (K + K) * ⅟(1 - K) := by noncomm_ring
  calc
    ((1 + K) * ⅟(1 - K) - 1) * ⅟((1 + K) * ⅟(1 - K) + 1)
        = (K * ((1 + K) * ⅟(1 - K) + 1)) * ⅟((1 + K) * ⅟(1 - K) + 1) := by
            rw [hm, ← hp]
    _ = K * (((1 + K) * ⅟(1 - K) + 1) * ⅟((1 + K) * ⅟(1 - K) + 1)) := by rw [mul_assoc]
    _ = K := by rw [mul_invOf_self, mul_one]

/-- **Connes Radon–Nikodym Cocycle Twist:** Given a modular flow `σ : ℝ → R ≃+* R` and unit path
`u : ℝ → Rˣ`, define the twisted ring automorphism `σ'_t(X) = u_t * σ_t(X) * u_t⁻¹`. -/
def cocycleTwistedEquiv {R : Type*} [Ring R] (σ : ℝ → R ≃+* R) (u : ℝ → Rˣ) (t : ℝ) : R ≃+* R where
  toFun X := (u t : R) * σ t X * ((u t)⁻¹ : Rˣ)
  invFun Y := (σ t).symm (((u t)⁻¹ : Rˣ) * Y * (u t : R))
  left_inv X := by
    calc
      (σ t).symm (((u t)⁻¹ : Rˣ) * ((u t : R) * σ t X * ((u t)⁻¹ : Rˣ)) * (u t : R))
          = (σ t).symm ((((u t)⁻¹ : Rˣ) * (u t : R)) * σ t X * (((u t)⁻¹ : Rˣ) * (u t : R))) := by
              simp only [mul_assoc]
      _ = (σ t).symm (σ t X) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
      _ = X := (σ t).symm_apply_apply X
  right_inv Y := by
    calc
      (u t : R) * σ t ((σ t).symm (((u t)⁻¹ : Rˣ) * Y * (u t : R))) * ((u t)⁻¹ : Rˣ)
          = (u t : R) * (((u t)⁻¹ : Rˣ) * Y * (u t : R)) * ((u t)⁻¹ : Rˣ) := by
              rw [(σ t).apply_symm_apply]
      _ = ((u t : R) * ((u t)⁻¹ : Rˣ)) * Y * ((u t : R) * ((u t)⁻¹ : Rˣ)) := by
            simp only [mul_assoc]
      _ = Y := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]
  map_mul' X Y := by
    have hmid : (((u t)⁻¹ : Rˣ) : R) * (u t : R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      (u t : R) * σ t (X * Y) * ((u t)⁻¹ : Rˣ)
          = (u t : R) * σ t X * 1 * σ t Y * ((u t)⁻¹ : Rˣ) := by
              simp only [map_mul, mul_one, mul_assoc]
      _ = (u t : R) * σ t X * (((u t)⁻¹ : Rˣ) * (u t : R)) * σ t Y * ((u t)⁻¹ : Rˣ) := by
            rw [hmid]
      _ = ((u t : R) * σ t X * ((u t)⁻¹ : Rˣ)) * ((u t : R) * σ t Y * ((u t)⁻¹ : Rˣ)) := by
            simp only [mul_assoc]
  map_add' X Y := by
    simp only [map_add, mul_add, add_mul]

/-- If `σ` obeys the group law `σ(t₁+t₂) = σ(t₁) ∘ σ(t₂)` and `u` obeys the Connes cocycle
identity `u(t₁+t₂) = u(t₁) * σ_{t₁}(u(t₂))`, then the twisted flow `σ'` is a 1-parameter
group of ring automorphisms. -/
theorem cocycleTwistedEquiv_add {R : Type*} [Ring R] (σ : ℝ → R ≃+* R) (u : ℝ → Rˣ)
    (hflow : ∀ t₁ t₂ : ℝ, ∀ x : R, σ (t₁ + t₂) x = σ t₁ (σ t₂ x))
    (hcoc : ∀ t₁ t₂ : ℝ, (u (t₁ + t₂) : R) = (u t₁ : R) * σ t₁ (u t₂ : R))
    (t₁ t₂ : ℝ) (X : R) :
    cocycleTwistedEquiv σ u (t₁ + t₂) X =
      cocycleTwistedEquiv σ u t₁ (cocycleTwistedEquiv σ u t₂ X) := by
  have hinv_coc : (((u (t₁ + t₂))⁻¹ : Rˣ) : R) = σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ) := by
    have hmul : ((u t₁ : R) * σ t₁ (u t₂ : R)) * (σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ)) = 1 := by
      calc
        ((u t₁ : R) * σ t₁ (u t₂ : R)) * (σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ))
            = (u t₁ : R) * (σ t₁ ((u t₂ : R) * ((u t₂)⁻¹ : Rˣ))) * ((u t₁)⁻¹ : Rˣ) := by
                rw [map_mul]; simp only [mul_assoc]
        _ = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one,
                ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      (((u (t₁ + t₂))⁻¹ : Rˣ) : R)
          = (((u (t₁ + t₂))⁻¹ : Rˣ) : R) * 1 := (mul_one _).symm
      _ = (((u (t₁ + t₂))⁻¹ : Rˣ) : R) * ((u (t₁ + t₂) : R) * (σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ))) := by
            rw [← hmul, ← hcoc t₁ t₂]
      _ = ((((u (t₁ + t₂))⁻¹ : Rˣ) : R) * (u (t₁ + t₂) : R)) * (σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ)) := by
            rw [mul_assoc]
      _ = σ t₁ (((u t₂)⁻¹ : Rˣ) : R) * ((u t₁)⁻¹ : Rˣ) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  dsimp [cocycleTwistedEquiv]
  rw [hcoc t₁ t₂, hflow t₁ t₂ X, hinv_coc, map_mul, map_mul]
  simp only [mul_assoc]

/-- Connes cocycle-twisted modular automorphisms commute with real-Cayley squashing. -/
theorem cocycleTwistedEquiv_ringCayleySquash {R : Type*} [Ring R] (σ : ℝ → R ≃+* R)
    (u : ℝ → Rˣ) (t : ℝ) (Δ : R) [Invertible (Δ + 1)]
    [Invertible (cocycleTwistedEquiv σ u t Δ + 1)] :
    cocycleTwistedEquiv σ u t (ringCayleySquash Δ) =
      ringCayleySquash (cocycleTwistedEquiv σ u t Δ) :=
  ringEquiv_ringCayleySquash (cocycleTwistedEquiv σ u t) Δ

/-- Connes cocycle-twisted modular automorphisms satisfy exact Möbius equivariance. -/
theorem cocycleTwistedEquiv_ringMobius {R : Type*} [Ring R] (σ : ℝ → R ≃+* R)
    (u : ℝ → Rˣ) (t : ℝ) (A B C D X : R)
    [Invertible (C * X + D)]
    [Invertible (cocycleTwistedEquiv σ u t C * cocycleTwistedEquiv σ u t X + cocycleTwistedEquiv σ u t D)] :
    cocycleTwistedEquiv σ u t (ringMobius A B C D X) =
      ringMobius (cocycleTwistedEquiv σ u t A) (cocycleTwistedEquiv σ u t B)
        (cocycleTwistedEquiv σ u t C) (cocycleTwistedEquiv σ u t D)
        (cocycleTwistedEquiv σ u t X) :=
  ringEquiv_ringMobius (cocycleTwistedEquiv σ u t) A B C D X

/-! ## 2. Complex Upper-Half-Plane `algOpCayley` & `S`-Inversion Sign Flip -/

/-- Operator upper-half-plane Cayley transform `(Z - i·1)(Z + i·1)⁻¹` over `[Ring A] [Algebra ℂ A]`. -/
def algOpCayley {A : Type*} [Ring A] [Algebra ℂ A] (Z : A)
    [Invertible (Z + Complex.I • (1 : A))] : A :=
  (Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))

/-- Any complex unital algebra automorphism `σ : A ≃ₐ[ℂ] A` commutes with `algOpCayley`. -/
theorem algEquiv_algOpCayley {A : Type*} [Ring A] [Algebra ℂ A] (σ : A ≃ₐ[ℂ] A)
    (Z : A) [Invertible (Z + Complex.I • (1 : A))]
    [Invertible (σ Z + Complex.I • (1 : A))] :
    σ (algOpCayley Z) = algOpCayley (σ Z) := by
  have hsum : σ (Z + Complex.I • (1 : A)) = σ Z + Complex.I • (1 : A) := by simp
  have hsub : σ (Z - Complex.I • (1 : A)) = σ Z - Complex.I • (1 : A) := by simp
  have h1 : σ (⅟(Z + Complex.I • (1 : A))) * (σ Z + Complex.I • (1 : A)) = 1 := by
    rw [← hsum, ← map_mul, invOf_mul_self, map_one]
  have hinv : σ (⅟(Z + Complex.I • (1 : A))) = ⅟(σ Z + Complex.I • (1 : A)) := by
    calc
      σ (⅟(Z + Complex.I • (1 : A)))
          = σ (⅟(Z + Complex.I • (1 : A))) *
              ((σ Z + Complex.I • (1 : A)) * ⅟(σ Z + Complex.I • (1 : A))) := by
              rw [mul_invOf_self, mul_one]
      _ = (σ (⅟(Z + Complex.I • (1 : A))) * (σ Z + Complex.I • (1 : A))) *
              ⅟(σ Z + Complex.I • (1 : A)) := by rw [mul_assoc]
      _ = ⅟(σ Z + Complex.I • (1 : A)) := by rw [h1, one_mul]
  simp only [algOpCayley, map_mul, hsub, hinv]

/-- Modular `S`-inversion `Z ↦ -Z⁻¹` conjugates to the exact sign flip
`algOpCayley (-⅟Z) = -algOpCayley Z` over any complex unital algebra. -/
theorem algOpCayley_S_inversion {A : Type*} [Ring A] [Algebra ℂ A] (Z : A)
    [Invertible Z] [Invertible (Z + Complex.I • (1 : A))]
    [Invertible (-⅟Z + Complex.I • (1 : A))] :
    algOpCayley (-⅟Z) = -algOpCayley Z := by
  unfold algOpCayley
  have hII : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  have hI_sum : (Complex.I • (Z + Complex.I • (1 : A))) * ⅟Z = -⅟Z + Complex.I • (1 : A) := by
    calc
      (Complex.I • (Z + Complex.I • (1 : A))) * ⅟Z
          = (Complex.I • Z + (Complex.I * Complex.I) • (1 : A)) * ⅟Z := by
              rw [smul_add, smul_smul]
      _ = (Complex.I • Z - (1 : A)) * ⅟Z := by rw [hII, neg_one_smul, sub_eq_add_neg]
      _ = Complex.I • (Z * ⅟Z) - ⅟Z := by rw [sub_mul, one_mul, smul_mul_assoc]
      _ = -⅟Z + Complex.I • (1 : A) := by rw [mul_invOf_self, sub_eq_add_neg, add_comm]
  have hI_sub : -((Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))) *
      (-⅟Z + Complex.I • (1 : A)) = -⅟Z - Complex.I • (1 : A) := by
    rw [← hI_sum]
    have hcancel : ⅟(Z + Complex.I • (1 : A)) * (Complex.I • (Z + Complex.I • (1 : A))) =
        Complex.I • (1 : A) := by
      rw [mul_smul_comm, invOf_mul_self]
    calc
      -((Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))) *
          ((Complex.I • (Z + Complex.I • (1 : A))) * ⅟Z)
          = -((Z - Complex.I • (1 : A)) *
              (⅟(Z + Complex.I • (1 : A)) * (Complex.I • (Z + Complex.I • (1 : A))))) * ⅟Z := by
              simp only [neg_mul, mul_assoc]
      _ = -((Z - Complex.I • (1 : A)) * (Complex.I • (1 : A))) * ⅟Z := by rw [hcancel]
      _ = -(Complex.I • (Z - Complex.I • (1 : A))) * ⅟Z := by rw [mul_smul_comm, mul_one]
      _ = (-(Complex.I • Z) - (1 : A)) * ⅟Z := by
            rw [smul_sub, smul_smul, hII, neg_one_smul, sub_neg_eq_add]
            noncomm_ring
      _ = -⅟Z - Complex.I • (1 : A) := by
            rw [sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_invOf_self]
            noncomm_ring
  calc
    (-⅟Z - Complex.I • (1 : A)) * ⅟(-⅟Z + Complex.I • (1 : A))
        = (-((Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))) *
            (-⅟Z + Complex.I • (1 : A))) * ⅟(-⅟Z + Complex.I • (1 : A)) := by rw [hI_sub]
    _ = -((Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))) *
          ((-⅟Z + Complex.I • (1 : A)) * ⅟(-⅟Z + Complex.I • (1 : A))) := by rw [mul_assoc]
    _ = -((Z - Complex.I • (1 : A)) * ⅟(Z + Complex.I • (1 : A))) := by
          rw [mul_invOf_self, mul_one]

/-! ## 3. Concrete Finite-Dimensional Tomita Modular Flow `Δ^{it} · Δ^{-it}` on `M_d(ℂ)` -/

/-- Positive diagonal modular operator `Δ = diag(λ)` on `ℂ^d`. -/
def matDelta {d : ℕ} (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => (lam i : ℂ))

/-- Unitary Tomita modular propagator `Δ^{it} = diag(exp(i t log λ))`. -/
def matModularUnitary {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => Complex.exp (Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ)))

theorem matModularUnitary_conjTranspose {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    (matModularUnitary lam t)ᴴ = matModularUnitary lam (-t) := by
  ext i j
  simp only [matModularUnitary, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    split_ifs with h1
    · rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · exact absurd rfl h1
  · have hji : i ≠ j := fun h => hij h.symm
    simp [hij, hji]

theorem matModularUnitary_mul_add {d : ℕ} (lam : Fin d → ℝ) (t₁ t₂ : ℝ) :
    matModularUnitary lam t₁ * matModularUnitary lam t₂ = matModularUnitary lam (t₁ + t₂) := by
  unfold matModularUnitary
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem matModularUnitary_zero {d : ℕ} (lam : Fin d → ℝ) :
    matModularUnitary lam 0 = 1 := by
  unfold matModularUnitary
  simp

theorem matModularUnitary_unitary {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    (matModularUnitary lam t)ᴴ * matModularUnitary lam t = 1 ∧
      matModularUnitary lam t * (matModularUnitary lam t)ᴴ = 1 := by
  rw [matModularUnitary_conjTranspose]
  constructor
  · rw [matModularUnitary_mul_add, neg_add_cancel, matModularUnitary_zero]
  · rw [matModularUnitary_mul_add, add_neg_cancel, matModularUnitary_zero]

/-- Concrete Tomita modular automorphism `σ_t(X) = Δ^{it} X Δ^{-it}` as a `ℂ`-algebra
automorphism on `Matrix (Fin d) (Fin d) ℂ`. -/
def matTomitaEquiv {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := matModularUnitary lam t * X * matModularUnitary lam (-t)
  invFun Y := matModularUnitary lam (-t) * Y * matModularUnitary lam t
  left_inv X := by
    have hL : matModularUnitary lam (-t) * matModularUnitary lam t = 1 := by
      rw [matModularUnitary_mul_add, neg_add_cancel, matModularUnitary_zero]
    have hR : matModularUnitary lam t * matModularUnitary lam (-t) = 1 := by
      rw [matModularUnitary_mul_add, add_neg_cancel, matModularUnitary_zero]
    calc
      matModularUnitary lam (-t) * (matModularUnitary lam t * X * matModularUnitary lam (-t)) *
          matModularUnitary lam t
          = (matModularUnitary lam (-t) * matModularUnitary lam t) * X *
              (matModularUnitary lam (-t) * matModularUnitary lam t) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hL, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    have hR : matModularUnitary lam t * matModularUnitary lam (-t) = 1 := by
      rw [matModularUnitary_mul_add, add_neg_cancel, matModularUnitary_zero]
    calc
      matModularUnitary lam t * (matModularUnitary lam (-t) * Y * matModularUnitary lam t) *
          matModularUnitary lam (-t)
          = (matModularUnitary lam t * matModularUnitary lam (-t)) * Y *
              (matModularUnitary lam t * matModularUnitary lam (-t)) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    have hmid : matModularUnitary lam (-t) * matModularUnitary lam t = 1 := by
      rw [matModularUnitary_mul_add, neg_add_cancel, matModularUnitary_zero]
    calc
      matModularUnitary lam t * (X * Y) * matModularUnitary lam (-t)
          = matModularUnitary lam t * X * 1 * Y * matModularUnitary lam (-t) := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = matModularUnitary lam t * X *
            (matModularUnitary lam (-t) * matModularUnitary lam t) * Y *
            matModularUnitary lam (-t) := by rw [hmid]
      _ = (matModularUnitary lam t * X * matModularUnitary lam (-t)) *
            (matModularUnitary lam t * Y * matModularUnitary lam (-t)) := by
              simp only [Matrix.mul_assoc]
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    have hR : matModularUnitary lam t * matModularUnitary lam (-t) = 1 := by
      rw [matModularUnitary_mul_add, add_neg_cancel, matModularUnitary_zero]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR]

theorem matTomitaEquiv_add {d : ℕ} (lam : Fin d → ℝ) (t₁ t₂ : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    matTomitaEquiv lam (t₁ + t₂) X = matTomitaEquiv lam t₁ (matTomitaEquiv lam t₂ X) := by
  dsimp [matTomitaEquiv]
  have hneg : -(t₁ + t₂) = -t₂ + -t₁ := by ring
  rw [← matModularUnitary_mul_add lam t₁ t₂, hneg, ← matModularUnitary_mul_add lam (-t₂) (-t₁)]
  simp only [Matrix.mul_assoc]

theorem matTomitaEquiv_star {d : ℕ} (lam : Fin d → ℝ) (t : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (matTomitaEquiv lam t X)ᴴ = matTomitaEquiv lam t Xᴴ := by
  dsimp [matTomitaEquiv]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, matModularUnitary_conjTranspose,
    matModularUnitary_conjTranspose, neg_neg, Matrix.mul_assoc]

theorem matTomitaEquiv_fixes_matDelta {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    matTomitaEquiv lam t (matDelta lam) = matDelta lam := by
  change matModularUnitary lam t * matDelta lam * matModularUnitary lam (-t) = matDelta lam
  unfold matModularUnitary matDelta
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hadd :
      (fun i : Fin d =>
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ)) * (lam i : ℂ) *
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.log (lam i) : ℂ))) =
      fun i : Fin d => (lam i : ℂ) := by
    ext i
    have hexp :
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ)) *
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.log (lam i) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ) +
          Complex.I * ((-t : ℝ) : ℂ) * (Real.log (lam i) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    calc
      Complex.exp (Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ)) * (lam i : ℂ) *
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.log (lam i) : ℂ))
          = (lam i : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (Real.log (lam i) : ℂ)) *
              Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.log (lam i) : ℂ))) := by ring
      _ = (lam i : ℂ) := by rw [hexp, mul_one]
  rw [hadd]

theorem matTomitaEquiv_comm_ringCayleySquash {d : ℕ} (lam : Fin d → ℝ) (t : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) [Invertible (X + 1)]
    [Invertible (matTomitaEquiv lam t X + 1)] :
    matTomitaEquiv lam t (ringCayleySquash X) = ringCayleySquash (matTomitaEquiv lam t X) :=
  ringEquiv_ringCayleySquash (matTomitaEquiv lam t).toRingEquiv X

theorem matTomitaEquiv_comm_algOpCayley {d : ℕ} (lam : Fin d → ℝ) (t : ℝ)
    (Z : Matrix (Fin d) (Fin d) ℂ)
    [Invertible (Z + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ))]
    [Invertible (matTomitaEquiv lam t Z + Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ))] :
    matTomitaEquiv lam t (algOpCayley Z) = algOpCayley (matTomitaEquiv lam t Z) :=
  algEquiv_algOpCayley (matTomitaEquiv lam t) Z

theorem matTomitaEquiv_ringMobius {d : ℕ} (lam : Fin d → ℝ) (t : ℝ)
    (A B C D X : Matrix (Fin d) (Fin d) ℂ)
    [Invertible (C * X + D)]
    [Invertible (matTomitaEquiv lam t C * matTomitaEquiv lam t X + matTomitaEquiv lam t D)] :
    matTomitaEquiv lam t (ringMobius A B C D X) =
      ringMobius (matTomitaEquiv lam t A) (matTomitaEquiv lam t B)
        (matTomitaEquiv lam t C) (matTomitaEquiv lam t D) (matTomitaEquiv lam t X) :=
  ringEquiv_ringMobius (matTomitaEquiv lam t).toRingEquiv A B C D X

/-- Scalar spectral squashing equivalence for `x > 0`:
`(x - 1) / (x + 1) = Real.tanh (Real.log x / 2)`. -/
theorem real_cayley_eq_tanh_half_log {x : ℝ} (hx : 0 < x) :
    (x - 1) / (x + 1) = Real.tanh (Real.log x / 2) := by
  rw [Real.tanh_eq]
  set e : ℝ := Real.exp (Real.log x / 2)
  have he_pos : 0 < e := Real.exp_pos (Real.log x / 2)
  have he_inv : Real.exp (-(Real.log x / 2)) = e⁻¹ := Real.exp_neg (Real.log x / 2)
  have he_sq : e ^ 2 = x := by
    calc
      e ^ 2 = e * e := sq e
      _ = Real.exp (Real.log x / 2 + Real.log x / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log x) := by ring_nf
      _ = x := Real.exp_log hx
  have hden1 : e + e⁻¹ ≠ 0 := by positivity
  have hden2 : x + 1 ≠ 0 := by linarith [hx]
  rw [he_inv]
  field_simp [he_pos.ne', hden1, hden2]
  rw [he_sq]
  ring

/-- Exact diagonal squashing identity for positive modular eigenvalues `0 < lam i`:
`K_Δ = diag(tanh (log(lam i) / 2))`, and `1 - K_Δᴴ * K_Δ = diag(4 lam_i / (lam_i + 1)^2)` with
strictly positive diagonal defect. -/
theorem matCayleySquash_matDelta_diag {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) :
    let K : Matrix (Fin d) (Fin d) ℂ :=
      (matDelta lam - 1) * Matrix.diagonal (fun i => ((lam i + 1 : ℝ)⁻¹ : ℂ))
    K = Matrix.diagonal (fun i => (Real.tanh (Real.log (lam i) / 2) : ℂ)) ∧
      (1 - Kᴴ * K = Matrix.diagonal (fun i => ((4 * lam i / (lam i + 1) ^ 2 : ℝ) : ℂ))) ∧
      (∀ i, 0 < 4 * lam i / (lam i + 1) ^ 2) := by
  intro K
  have hKd : K = Matrix.diagonal (fun i => (((lam i - 1) / (lam i + 1) : ℝ) : ℂ)) := by
    dsimp [K, matDelta]
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [div_eq_mul_inv]
  have hKtanh : K = Matrix.diagonal (fun i => (Real.tanh (Real.log (lam i) / 2) : ℂ)) := by
    rw [hKd]
    congr 1
    ext i
    rw [← real_cayley_eq_tanh_half_log (hlam i)]
  refine ⟨hKtanh, ?_, fun i => by have hi := hlam i; positivity⟩
  rw [hKd]
  have hconj : (Matrix.diagonal (fun i : Fin d => (((lam i - 1) / (lam i + 1) : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i : Fin d => (((lam i - 1) / (lam i + 1) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := fun h => hij h.symm
      simp [hij, hji]
  rw [hconj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  ext i
  have hi : lam i + 1 ≠ 0 := by linarith [hlam i]
  have hreal : (1 : ℝ) - ((lam i - 1) / (lam i + 1)) * ((lam i - 1) / (lam i + 1)) =
      4 * lam i / (lam i + 1) ^ 2 := by
    field_simp [hi]
    ring
  exact_mod_cast hreal

/-! ## 4. Noncommutative `2 × 2` Centralizer Obstruction & L/R Quotient Witnesses -/

/-- Explicit OpenGauss T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => Complex.im (M 0 0)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

private lemma exp_I_pi_eq_neg_one : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  simpa [mul_comm] using Complex.exp_pi_mul_I

/-- Concrete Tomita unitary `Δ^{i·1} = diag(1, -1)` for eigenvalues `[1, exp π]`. -/
theorem matTomita_unitary_pi_eval :
    let lam : Fin 2 → ℝ := ![1, Real.exp Real.pi]
    matModularUnitary lam 1 = !![(1 : ℂ), 0; 0, -1] ∧
      matModularUnitary lam (-1) = !![(1 : ℂ), 0; 0, -1] := by
  intro lam
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matModularUnitary, lam, Real.log_one, Real.log_exp, exp_I_pi_eq_neg_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matModularUnitary, lam, Real.log_one, Real.log_exp, Complex.exp_neg,
        exp_I_pi_eq_neg_one]

/-- **Centralizer Obstruction Witness:** When `B = !![0, 1; 0, 0]` does NOT lie in the modular
centralizer `M^φ` of `matTomitaEquiv ![1, exp π] 1`, translation `Φ(X) = X + B` (with `C = 0, D = 1`)
strictly fails to commute with the Tomita modular flow (`-1 ≠ 1` at `(0, 1)`). -/
theorem matMobius_noncentralizer_obstruction :
    let lam : Fin 2 → ℝ := ![1, Real.exp Real.pi]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    matTomitaEquiv lam 1 (X + B) ≠ matTomitaEquiv lam 1 X + B := by
  intro lam B X h
  have hU := matTomita_unitary_pi_eval
  have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  dsimp [matTomitaEquiv] at hent
  change (matModularUnitary lam 1 * (X + B) * matModularUnitary lam (-1)) 0 1 =
      (matModularUnitary lam 1 * X * matModularUnitary lam (-1) + B) 0 1 at hent
  rw [hU.1, hU.2] at hent
  simp [X, B, Matrix.mul_apply, Fin.sum_univ_two] at hent
  norm_num at hent

/-- **Noncommutative L/R Quotient Separation + Exact Tomita Equivariance:**
For concrete `2 × 2` matrices `A, B, C, D, X` with `C X + D` invertible (`det = 2`):
1. Left and right Möbius quotients diverge strictly: `(A X + B)(C X + D)⁻¹ ≠ (C X + D)⁻¹(A X + B)`.
2. Every Tomita modular automorphism preserves `ringMobius` covariantly (`σ(Φ(X)) = Φ_{σ(A,B,C,D)}(σ(X))`). -/
theorem matMobius_noncomm_lr_and_equivariance_witness :
    let lam : Fin 2 → ℝ := ![1, Real.exp Real.pi]
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let D : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 1, 3]
    let Winv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -3; 0, 2] * (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (C * X + D) * Winv = 1 ∧
      (A * X + B) * Winv ≠ Winv * (A * X + B) ∧
      (∀ t : ℝ, matTomitaEquiv lam t ((A * X + B) * Winv) =
        (matTomitaEquiv lam t A * matTomitaEquiv lam t X + matTomitaEquiv lam t B) *
          matTomitaEquiv lam t Winv) := by
  intro lam A B C D X Winv
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, X, D, Winv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [A, X, B, Winv, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  · intro t
    simp only [map_mul, map_add]

end InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
