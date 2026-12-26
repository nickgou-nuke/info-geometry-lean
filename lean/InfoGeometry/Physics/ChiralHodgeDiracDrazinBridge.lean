/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chiral–Hodge–Dirac–Drazin–Peirce Bridge

This module links the exterior/codifferential triple `(d, δ, Γ)` (`d² = 0`, `δ² = 0`, `Γ² = 1`,
`Γ d = -d Γ`, `Γ δ = -δ Γ`, `D = d + δ`, `Δ = D² = d δ + δ d`) directly to:
1. **Drazin–Hodge Projectors `(P, Q)`**:
   `P = D * D_D`, `Q = 1 - D * D_D`, nilpotent radical `N = D * Q` (`N^k = 0`),
   and Hodge–Laplacian Drazin compatibility `Δ * D_D² = P`, `1 - Δ * D_D² = Q`.
2. **McKean–Singer Chiral Supertrace `Str(Γ)`**:
   `Tr(Γ * (d δ + δ d)) = 0` and `Tr(Γ * P) = 0`, hence **`Tr(Γ) = Tr(Γ * Q)`**
   (the full chiral supertrace localizes identically to the harmonic/zero-mode Drazin projector `Q`!).
3. **Peirce Curvature Jet**:
   With `Ω_Q(A, B) = Q B (1 - Q) A Q - Q A (1 - Q) B Q`, the curvature-weighted radical
   resolvent jet `∑_{j < k} Tr(Ω_Q * N^j * Q) / z^{j+1}` retains higher-order nilpotent
   harmonic structure (`N = (d + δ) Q`) invisible to the scalar determinant and `Tr(Γ * Q)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge

open scoped BigOperators
open Matrix

/-- Exterior–codifferential–chirality–Drazin package `(d, δ, Γ, D_D)` on `Matrix n n 𝕜`. -/
structure ChiralHodgeDrazinTriple (n : Type*) [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] where
  d : Matrix n n 𝕜
  δ : Matrix n n 𝕜
  Γ : Matrix n n 𝕜
  D_D : Matrix n n 𝕜
  k : ℕ
  d_sq : d * d = 0
  delta_sq : δ * δ = 0
  Γ_sq : Γ * Γ = 1
  Γ_anti_d : Γ * d = -d * Γ
  Γ_anti_delta : Γ * δ = -δ * Γ
  Γ_anti_D_D : Γ * D_D = -D_D * Γ
  comm_D_D : (d + δ) * D_D = D_D * (d + δ)
  reflexive_D_D : D_D * (d + δ) * D_D = D_D
  nilpotent_radical : ((d + δ) * (1 - (d + δ) * D_D)) ^ k = 0

namespace ChiralHodgeDrazinTriple

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  (T : ChiralHodgeDrazinTriple n 𝕜)

/-- Chiral Dirac operator `D = d + δ`. -/
def D : Matrix n n 𝕜 := T.d + T.δ

/-- Hodge–de Rham Laplacian `Δ = D²`. -/
def hodgeLaplacian : Matrix n n 𝕜 := T.D * T.D

/-- Active Drazin projector `P = D * D_D`. -/
def P : Matrix n n 𝕜 := T.D * T.D_D

/-- Harmonic / generalized zero-mode Drazin projector `Q = 1 - D * D_D`. -/
def Q : Matrix n n 𝕜 := 1 - T.D * T.D_D

/-- Nilpotent radical `N = D * Q`. -/
def N : Matrix n n 𝕜 := T.D * T.Q

/-- Peirce curvature of transport directions `A, B` along the harmonic projector `Q`. -/
def peirceCurvature (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  T.Q * B * (1 - T.Q) * A * T.Q - T.Q * A * (1 - T.Q) * B * T.Q

/-- Truncated curvature-weighted radical resolvent `∑_{j < k} Tr(Ω_Q(A, B) * N^j * Q) / z^{j+1}`. -/
def curvatureJetSeries (A B : Matrix n n 𝕜) (z : 𝕜) : 𝕜 :=
  ∑ j ∈ Finset.range T.k,
    Matrix.trace (T.peirceCurvature A B * (T.N ^ j) * T.Q) / z ^ (j + 1)

theorem Γ_anti_D : T.Γ * T.D = -T.D * T.Γ := by
  unfold D
  calc T.Γ * (T.d + T.δ) = T.Γ * T.d + T.Γ * T.δ := by noncomm_ring
    _ = -T.d * T.Γ + -T.δ * T.Γ := by rw [T.Γ_anti_d, T.Γ_anti_delta]
    _ = -(T.d + T.δ) * T.Γ := by noncomm_ring

/-- **Hodge Identity**: `D² = d δ + δ d` because `d² = 0` and `δ² = 0`. -/
theorem hodgeLaplacian_eq_anticommutator :
    T.hodgeLaplacian = T.d * T.δ + T.δ * T.d := by
  unfold hodgeLaplacian D
  calc (T.d + T.δ) * (T.d + T.δ)
      = T.d * T.d + T.d * T.δ + T.δ * T.d + T.δ * T.δ := by noncomm_ring
    _ = 0 + T.d * T.δ + T.δ * T.d + 0 := by rw [T.d_sq, T.delta_sq]
    _ = T.d * T.δ + T.δ * T.d := by simp only [zero_add, add_zero]

theorem P_add_Q : T.P + T.Q = 1 := by
  unfold P Q
  abel

theorem P_idem : T.P * T.P = T.P := by
  unfold P D
  calc (T.d + T.δ) * T.D_D * ((T.d + T.δ) * T.D_D)
      = (T.d + T.δ) * (T.D_D * (T.d + T.δ) * T.D_D) := by noncomm_ring
    _ = (T.d + T.δ) * T.D_D := by rw [T.reflexive_D_D]

theorem Q_idem : T.Q * T.Q = T.Q := by
  unfold Q
  calc (1 - T.D * T.D_D) * (1 - T.D * T.D_D)
      = 1 - 2 • (T.D * T.D_D) + (T.D * T.D_D) * (T.D * T.D_D) := by noncomm_ring
    _ = 1 - 2 • (T.D * T.D_D) + T.D * T.D_D := by
        rw [show (T.D * T.D_D) * (T.D * T.D_D) = T.D * T.D_D from T.P_idem]
    _ = 1 - T.D * T.D_D := by noncomm_ring

theorem hodgeLaplacian_drazin_split :
    T.hodgeLaplacian * (T.D_D * T.D_D) = T.P ∧
      1 - T.hodgeLaplacian * (T.D_D * T.D_D) = T.Q := by
  have h1 : T.hodgeLaplacian * (T.D_D * T.D_D) = T.P := by
    unfold hodgeLaplacian P D
    calc (T.d + T.δ) * (T.d + T.δ) * (T.D_D * T.D_D)
        = (T.d + T.δ) * ((T.d + T.δ) * T.D_D) * T.D_D := by noncomm_ring
      _ = (T.d + T.δ) * (T.D_D * (T.d + T.δ)) * T.D_D := by rw [T.comm_D_D]
      _ = (T.d + T.δ) * (T.D_D * (T.d + T.δ) * T.D_D) := by noncomm_ring
      _ = (T.d + T.δ) * T.D_D := by rw [T.reflexive_D_D]
  exact ⟨h1, by rw [h1]; rfl⟩

/-- Both `P` and `Q` commute with chirality `Γ`. -/
theorem Γ_comm_P : T.Γ * T.P = T.P * T.Γ := by
  unfold P
  calc T.Γ * (T.D * T.D_D) = (T.Γ * T.D) * T.D_D := by rw [Matrix.mul_assoc]
    _ = (-T.D * T.Γ) * T.D_D := by rw [T.Γ_anti_D]
    _ = -T.D * (T.Γ * T.D_D) := by rw [Matrix.mul_assoc]
    _ = -T.D * (-T.D_D * T.Γ) := by rw [T.Γ_anti_D_D]
    _ = (T.D * T.D_D) * T.Γ := by noncomm_ring

theorem Γ_comm_Q : T.Γ * T.Q = T.Q * T.Γ := by
  unfold Q
  calc T.Γ * (1 - T.D * T.D_D) = T.Γ - T.Γ * (T.D * T.D_D) := by noncomm_ring
    _ = T.Γ - (T.D * T.D_D) * T.Γ := by rw [show T.Γ * (T.D * T.D_D) = (T.D * T.D_D) * T.Γ from T.Γ_comm_P]
    _ = (1 - T.D * T.D_D) * T.Γ := by noncomm_ring

/-- **McKean–Singer Active Sector Vanishing**: `Tr(Γ * P) = 0` because `P = D * D_D`
    with `Γ D = -D Γ` and `Γ D_D = -D_D Γ`? Wait: `Γ` *anti*commutes with `D` and `D_D`!
    Specifically `Tr(Γ D D_D) = -Tr(D Γ D_D) = -Tr(Γ D_D D) = -Tr(Γ D D_D)`! -/
theorem supertrace_active_P_zero : Matrix.trace (T.Γ * T.P) = 0 := by
  unfold P
  have h1 : Matrix.trace (T.Γ * (T.D * T.D_D)) = -Matrix.trace (T.Γ * (T.D * T.D_D)) := by
    calc Matrix.trace (T.Γ * (T.D * T.D_D))
        = Matrix.trace ((T.Γ * T.D) * T.D_D) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((-T.D * T.Γ) * T.D_D) := by rw [T.Γ_anti_D]
      _ = -Matrix.trace (T.D * (T.Γ * T.D_D)) := by
          simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -Matrix.trace ((T.Γ * T.D_D) * T.D) := by rw [Matrix.trace_mul_comm T.D (T.Γ * T.D_D)]
      _ = -Matrix.trace (T.Γ * (T.D_D * T.D)) := by rw [Matrix.mul_assoc]
      _ = -Matrix.trace (T.Γ * (T.D * T.D_D)) := by rw [show T.D_D * T.D = T.D * T.D_D from T.comm_D_D.symm]
  have h2 : (2 : 𝕜) * Matrix.trace (T.Γ * (T.D * T.D_D)) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **McKean–Singer Hodge–Laplacian Supertrace Vanishing**: `Tr(Γ * (d δ + δ d)) = 0`. -/
theorem supertrace_hodgeLaplacian_zero : Matrix.trace (T.Γ * T.hodgeLaplacian) = 0 := by
  unfold hodgeLaplacian
  have h1 : Matrix.trace (T.Γ * (T.D * T.D)) = -Matrix.trace (T.Γ * (T.D * T.D)) := by
    calc Matrix.trace (T.Γ * (T.D * T.D))
        = Matrix.trace ((T.Γ * T.D) * T.D) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((-T.D * T.Γ) * T.D) := by rw [T.Γ_anti_D]
      _ = -Matrix.trace (T.D * (T.Γ * T.D)) := by
          simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -Matrix.trace ((T.Γ * T.D) * T.D) := by rw [Matrix.trace_mul_comm T.D (T.Γ * T.D)]
      _ = -Matrix.trace (T.Γ * (T.D * T.D)) := by rw [Matrix.mul_assoc]
  have h2 : (2 : 𝕜) * Matrix.trace (T.Γ * (T.D * T.D)) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Chiral–Hodge–Dirac–Drazin–Peirce Bridge Theorem**:
linking `(d, δ, Γ)` directly to `(P, Q)`, `Str(Γ)`, and the Peirce curvature jet:
1. `D² = d δ + δ d` and `Δ * D_D² = P`, `1 - Δ * D_D² = Q`.
2. `Tr(Γ * (d δ + δ d)) = 0` and `Tr(Γ) = Tr(Γ * Q)` (index localization onto the harmonic Drazin sector `Q`).
3. The Peirce curvature jet `∑_{j < k} Tr(Ω_Q(A, B) * N^j * Q) / z^{j+1}` vanishes at `j ≥ k` because `N^k = 0`. -/
theorem chiral_hodge_dirac_drazin_peirce_bridge (A B : Matrix n n 𝕜) :
    T.hodgeLaplacian = T.d * T.δ + T.δ * T.d ∧
    T.hodgeLaplacian * (T.D_D * T.D_D) = T.P ∧
    1 - T.hodgeLaplacian * (T.D_D * T.D_D) = T.Q ∧
    Matrix.trace (T.Γ * (T.d * T.δ + T.δ * T.d)) = 0 ∧
    Matrix.trace T.Γ = Matrix.trace (T.Γ * T.Q) ∧
    (∀ j : ℕ, T.k ≤ j → Matrix.trace (T.peirceCurvature A B * (T.N ^ j) * T.Q) = 0) := by
  refine ⟨T.hodgeLaplacian_eq_anticommutator, T.hodgeLaplacian_drazin_split.1,
    T.hodgeLaplacian_drazin_split.2, ?_, ?_, ?_⟩
  · rw [← T.hodgeLaplacian_eq_anticommutator]
    exact T.supertrace_hodgeLaplacian_zero
  · have hsum : T.Γ = T.Γ * T.P + T.Γ * T.Q := by
      calc T.Γ = T.Γ * 1 := (Matrix.mul_one T.Γ).symm
        _ = T.Γ * (T.P + T.Q) := by rw [T.P_add_Q]
        _ = T.Γ * T.P + T.Γ * T.Q := Matrix.mul_add _ _ _
    conv_lhs => rw [hsum]
    rw [Matrix.trace_add, T.supertrace_active_P_zero, zero_add]
  · intro j hj
    have hNk : T.N ^ T.k = 0 := T.nilpotent_radical
    have hNj : T.N ^ j = 0 := by
      rw [← Nat.add_sub_of_le hj, pow_add, hNk, Matrix.zero_mul]
    rw [hNj, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]

end ChiralHodgeDrazinTriple

end InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge
