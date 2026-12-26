/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.BismutQuillenExprelFamilyIndex

open scoped BigOperators
open Matrix

/-! ## 1. Chiral Dirac–Drazin Triple & Canonical Bridge -/

/-- Exterior–codifferential–chirality–Drazin package `(d, δ, Γ, D_D)` on `Matrix n n 𝕜`
    with arbitrary nilpotency index `k : ℕ`. -/
structure ChiralDiracDrazinTriple (n : Type*) [Fintype n] [DecidableEq n]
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

namespace ChiralDiracDrazinTriple

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  (T : ChiralDiracDrazinTriple n 𝕜)

/-- Chiral Dirac operator `D = d + δ`. -/
def D : Matrix n n 𝕜 := T.d + T.δ

/-- Hodge–de Rham Laplacian `Δ = D²`. -/
def Δ : Matrix n n 𝕜 := T.D * T.D

/-- Active Drazin projector `P = D * D_D`. -/
def P : Matrix n n 𝕜 := T.D * T.D_D

/-- Harmonic / generalized zero-mode Drazin projector `Q = 1 - D * D_D`. -/
def Q : Matrix n n 𝕜 := 1 - T.D * T.D_D

/-- Nilpotent Dirac radical `N = D * Q` (`N^k = 0`). -/
def N : Matrix n n 𝕜 := T.D * T.Q

/-- Nilpotent Laplacian radical `N_Δ = Δ * Q` (`N_Δ^k = 0`). -/
def N_Δ : Matrix n n 𝕜 := T.Δ * T.Q

theorem Γ_anti_D : T.Γ * T.D = -T.D * T.Γ := by
  unfold D
  calc
    T.Γ * (T.d + T.δ) = T.Γ * T.d + T.Γ * T.δ := by noncomm_ring
    _ = -T.d * T.Γ + -T.δ * T.Γ := by rw [T.Γ_anti_d, T.Γ_anti_delta]
    _ = -(T.d + T.δ) * T.Γ := by noncomm_ring

theorem Δ_eq_anticommutator : T.Δ = T.d * T.δ + T.δ * T.d := by
  unfold Δ D
  calc
    (T.d + T.δ) * (T.d + T.δ)
        = T.d * T.d + T.d * T.δ + T.δ * T.d + T.δ * T.δ := by noncomm_ring
    _ = 0 + T.d * T.δ + T.δ * T.d + 0 := by rw [T.d_sq, T.delta_sq]
    _ = T.d * T.δ + T.δ * T.d := by rw [zero_add, add_zero]

theorem D_comm_Δ : T.D * T.Δ = T.Δ * T.D := by
  unfold Δ
  rw [mul_assoc]

theorem Γ_comm_Δ : T.Γ * T.Δ = T.Δ * T.Γ := by
  unfold Δ
  calc
    T.Γ * (T.D * T.D) = (T.Γ * T.D) * T.D := (mul_assoc _ _ _).symm
    _ = (-T.D * T.Γ) * T.D := by rw [T.Γ_anti_D]
    _ = -T.D * (T.Γ * T.D) := by noncomm_ring
    _ = -T.D * (-T.D * T.Γ) := by rw [T.Γ_anti_D]
    _ = (T.D * T.D) * T.Γ := by noncomm_ring

theorem P_add_Q : T.P + T.Q = 1 := by
  unfold P Q
  abel

theorem P_idem : T.P * T.P = T.P := by
  unfold P D
  calc
    (T.d + T.δ) * T.D_D * ((T.d + T.δ) * T.D_D)
        = (T.d + T.δ) * (T.D_D * (T.d + T.δ) * T.D_D) := by noncomm_ring
    _ = (T.d + T.δ) * T.D_D := by rw [T.reflexive_D_D]

theorem Q_idem : T.Q * T.Q = T.Q := by
  unfold Q
  calc
    (1 - T.D * T.D_D) * (1 - T.D * T.D_D)
        = 1 - 2 • (T.D * T.D_D) + (T.D * T.D_D) * (T.D * T.D_D) := by noncomm_ring
    _ = 1 - 2 • (T.D * T.D_D) + T.D * T.D_D := by
        rw [show (T.D * T.D_D) * (T.D * T.D_D) = T.D * T.D_D from T.P_idem]
    _ = 1 - T.D * T.D_D := by noncomm_ring

theorem P_mul_Q : T.P * T.Q = 0 := by
  unfold Q
  calc
    T.P * (1 - T.D * T.D_D) = T.P - T.P * T.P := by rw [mul_sub, mul_one]; rfl
    _ = 0 := by rw [T.P_idem, sub_self]

theorem Q_mul_P : T.Q * T.P = 0 := by
  unfold Q
  calc
    (1 - T.D * T.D_D) * T.P = T.P - T.P * T.P := by rw [sub_mul, one_mul]; rfl
    _ = 0 := by rw [T.P_idem, sub_self]

theorem Γ_comm_P : T.Γ * T.P = T.P * T.Γ := by
  unfold P
  calc
    T.Γ * (T.D * T.D_D) = (T.Γ * T.D) * T.D_D := (mul_assoc _ _ _).symm
    _ = (-T.D * T.Γ) * T.D_D := by rw [T.Γ_anti_D]
    _ = -T.D * (T.Γ * T.D_D) := by noncomm_ring
    _ = -T.D * (-T.D_D * T.Γ) := by rw [T.Γ_anti_D_D]
    _ = (T.D * T.D_D) * T.Γ := by noncomm_ring

theorem Γ_comm_Q : T.Γ * T.Q = T.Q * T.Γ := by
  unfold Q
  calc
    T.Γ * (1 - T.D * T.D_D) = T.Γ - T.Γ * (T.D * T.D_D) := by noncomm_ring
    _ = T.Γ - (T.D * T.D_D) * T.Γ := by
        rw [show T.Γ * (T.D * T.D_D) = (T.D * T.D_D) * T.Γ from T.Γ_comm_P]
    _ = (1 - T.D * T.D_D) * T.Γ := by noncomm_ring

theorem D_comm_Q : T.D * T.Q = T.Q * T.D := by
  unfold Q D
  calc
    (T.d + T.δ) * (1 - (T.d + T.δ) * T.D_D)
        = (T.d + T.δ) - (T.d + T.δ) * ((T.d + T.δ) * T.D_D) := by noncomm_ring
    _ = (T.d + T.δ) - (T.d + T.δ) * (T.D_D * (T.d + T.δ)) := by rw [T.comm_D_D]
    _ = (1 - (T.d + T.δ) * T.D_D) * (T.d + T.δ) := by noncomm_ring

theorem D_mul_D_D : T.D * T.D_D = 1 - T.Q := by
  unfold Q
  abel

theorem D_D_mul_D : T.D_D * T.D = 1 - T.Q := by
  unfold D
  rw [← T.comm_D_D]
  exact T.D_mul_D_D

theorem N_mul_Q : T.N * T.Q = T.N := by
  unfold N
  rw [mul_assoc, T.Q_idem]

theorem Q_mul_N : T.Q * T.N = T.N := by
  unfold N
  rw [← mul_assoc, ← T.D_comm_Q, mul_assoc, T.Q_idem]

theorem N_comm_D : T.N * T.D = T.D * T.N := by
  unfold N
  calc
    (T.D * T.Q) * T.D = T.D * (T.Q * T.D) := mul_assoc _ _ _
    _ = T.D * (T.D * T.Q) := by rw [T.D_comm_Q]

theorem N_sq_eq_N_Δ : T.N * T.N = T.N_Δ := by
  unfold N N_Δ Δ
  calc
    (T.D * T.Q) * (T.D * T.Q) = T.D * (T.Q * T.D) * T.Q := by noncomm_ring
    _ = T.D * (T.D * T.Q) * T.Q := by rw [T.D_comm_Q]
    _ = (T.D * T.D) * (T.Q * T.Q) := by noncomm_ring
    _ = (T.D * T.D) * T.Q := by rw [T.Q_idem]

theorem nilpotent_N : T.N ^ T.k = 0 := T.nilpotent_radical

theorem nilpotent_N_Δ : T.N_Δ ^ T.k = 0 := by
  rw [← T.N_sq_eq_N_Δ, (Commute.refl T.N).mul_pow, T.nilpotent_N, zero_mul]

/-- Bridge constructor from the tracked canonical `ChiralHodgeDrazin (Matrix n n ℝ)` carrier. -/
def ofCanonical
    (C : InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazin (Matrix n n ℝ)) :
    ChiralDiracDrazinTriple n ℝ where
  d := C.d
  δ := C.δ
  Γ := C.Γ
  D_D := C.dirac * C.ΔD
  k := 2 * C.k
  d_sq := C.d_sq
  delta_sq := C.delta_sq
  Γ_sq := C.gamma_sq
  Γ_anti_d := by simpa only [neg_mul] using C.gamma_anticomm_d
  Γ_anti_delta := by simpa only [neg_mul] using C.gamma_anticomm_delta
  Γ_anti_D_D := by
    calc
      C.Γ * (C.dirac * C.ΔD) = (C.Γ * C.dirac) * C.ΔD := (mul_assoc _ _ _).symm
      _ = (-(C.dirac * C.Γ)) * C.ΔD := by rw [C.gamma_anticomm_dirac]
      _ = -C.dirac * (C.Γ * C.ΔD) := by noncomm_ring
      _ = -C.dirac * (C.ΔD * C.Γ) := by rw [C.comm_gamma_ΔD]
      _ = -(C.dirac * C.ΔD) * C.Γ := by noncomm_ring
  comm_D_D := by
    change C.dirac * (C.dirac * C.ΔD) = (C.dirac * C.ΔD) * C.dirac
    calc
      C.dirac * (C.dirac * C.ΔD) = C.dirac * (C.ΔD * C.dirac) := by rw [C.comm_dirac_ΔD]
      _ = (C.dirac * C.ΔD) * C.dirac := (mul_assoc _ _ _).symm
  reflexive_D_D := by
    change (C.dirac * C.ΔD) * C.dirac * (C.dirac * C.ΔD) = C.dirac * C.ΔD
    calc
      (C.dirac * C.ΔD) * C.dirac * (C.dirac * C.ΔD)
          = (C.ΔD * C.dirac) * C.dirac * (C.ΔD * C.dirac) := by rw [C.comm_dirac_ΔD]
      _ = C.ΔD * (C.dirac * C.dirac) * C.ΔD * C.dirac := by noncomm_ring
      _ = (C.ΔD * C.laplacian * C.ΔD) * C.dirac := by
          rw [C.dirac_sq_eq_laplacian]
      _ = C.ΔD * C.dirac := by rw [C.drazin_ΔD]
      _ = C.dirac * C.ΔD := C.comm_dirac_ΔD.symm
  nilpotent_radical := by
    have hproj :
        (C.d + C.δ) * (1 - (C.d + C.δ) * (C.dirac * C.ΔD)) = C.dirac * C.harmonicProj := by
      change C.dirac * (1 - C.dirac * (C.dirac * C.ΔD)) = C.dirac * C.harmonicProj
      rw [← mul_assoc, C.dirac_sq_eq_laplacian]
      rfl
    rw [hproj]
    exact C.diracRad_nilpotent

end ChiralDiracDrazinTriple

/-! ## 2. Requirement R1: Universal Odd-Anticommutator Supertrace & Nilpotent Jet Vanishing -/

/-- Universal odd-anticommutator supertrace vanishing:
    for any commutative ring `𝕜` and `Γ, A, B : Matrix n n 𝕜` with `Γ * A = -A * Γ`,
    `Tr(Γ * (A * B + B * A)) = 0`. -/
theorem supertrace_anticommutator_zero
    {n : Type*} [Fintype n] {𝕜 : Type*} [CommRing 𝕜]
    (Γ A B : Matrix n n 𝕜) (hA : Γ * A = -A * Γ) :
    Matrix.trace (Γ * (A * B + B * A)) = 0 := by
  rw [mul_add, Matrix.trace_add]
  have h1 : Matrix.trace (Γ * (A * B)) = -Matrix.trace (Γ * (B * A)) := by
    calc
      Matrix.trace (Γ * (A * B))
          = Matrix.trace ((Γ * A) * B) := by rw [mul_assoc]
      _ = -Matrix.trace (A * (Γ * B)) := by
          rw [hA, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((Γ * B) * A) := by rw [Matrix.trace_mul_comm A (Γ * B)]
      _ = -Matrix.trace (Γ * (B * A)) := by rw [mul_assoc]
  rw [h1, neg_add_cancel]

/-- Right-handed corollary of `supertrace_anticommutator_zero` when `Γ * B = -B * Γ`. -/
theorem supertrace_anticommutator_zero_right
    {n : Type*} [Fintype n] {𝕜 : Type*} [CommRing 𝕜]
    (Γ A B : Matrix n n 𝕜) (hB : Γ * B = -B * Γ) :
    Matrix.trace (Γ * (A * B + B * A)) = 0 := by
  rw [add_comm (A * B) (B * A)]
  exact supertrace_anticommutator_zero Γ B A hB

/-- Odd-even supertrace vanishing: if `Γ * A = -A * Γ` and `Γ * B = B * Γ`,
    then `Tr(Γ * (A * B)) = 0`. -/
theorem supertrace_odd_even_mul_zero
    {n : Type*} [Fintype n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (Γ A B : Matrix n n 𝕜) (hA : Γ * A = -A * Γ) (hB : Γ * B = B * Γ) :
    Matrix.trace (Γ * (A * B)) = 0 := by
  have h1 : Matrix.trace (Γ * (A * B)) = -Matrix.trace (Γ * (A * B)) := by
    calc
      Matrix.trace (Γ * (A * B))
          = Matrix.trace ((Γ * A) * B) := by rw [mul_assoc]
      _ = -Matrix.trace (A * (Γ * B)) := by
          rw [hA, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace (A * (B * Γ)) := by rw [hB]
      _ = -Matrix.trace ((A * B) * Γ) := by rw [mul_assoc]
      _ = -Matrix.trace (Γ * (A * B)) := by rw [Matrix.trace_mul_comm (A * B) Γ]
  have h2 : (2 : 𝕜) * Matrix.trace (Γ * (A * B)) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma comm_pow_of_comm {R : Type*} [Ring R] {A B : R}
    (h : A * B = B * A) (m : ℕ) :
    A ^ m * B = B * A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      A ^ (m + 1) * B = A ^ m * (A * B) := by rw [pow_succ, mul_assoc]
      _ = A ^ m * (B * A) := by rw [h]
      _ = (A ^ m * B) * A := (mul_assoc _ _ _).symm
      _ = (B * A ^ m) * A := by rw [ih]
      _ = B * A ^ (m + 1) := by rw [mul_assoc, ← pow_succ]

namespace ChiralDiracDrazinTriple

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  (T : ChiralDiracDrazinTriple n 𝕜)

/-- Active-sector McKean–Singer cancellation: `Tr(Γ * P) = 0`. -/
theorem supertrace_active_P_zero : Matrix.trace (T.Γ * T.P) = 0 := by
  have hanti : T.P + T.P = T.D * T.D_D + T.D_D * T.D := by
    have hDD : T.D_D * T.D = T.P := by
      unfold P D
      rw [← T.comm_D_D]
    rw [hDD]
    rfl
  have htr : Matrix.trace (T.Γ * (T.P + T.P)) = 0 := by
    rw [hanti]
    exact supertrace_anticommutator_zero T.Γ T.D T.D_D T.Γ_anti_D
  rw [mul_add, Matrix.trace_add, ← two_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_left two_ne_zero

/-- Harmonic localization of the chiral supertrace: `Tr(Γ * Q) = Tr(Γ)`. -/
theorem supertrace_harmonic_eq_supertrace :
    Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ := by
  unfold Q
  rw [mul_sub, mul_one, Matrix.trace_sub]
  change Matrix.trace T.Γ - Matrix.trace (T.Γ * T.P) = Matrix.trace T.Γ
  rw [T.supertrace_active_P_zero, sub_zero]

/-- Arbitrary-index nilpotent Dirac jet vanishing:
    for all `m : ℕ` (both odd and even powers), `Tr(Γ * (N^(m+1) * Q)) = 0`. -/
theorem supertrace_radical_succ_pow_zero (m : ℕ) :
    Matrix.trace (T.Γ * (T.N ^ (m + 1) * T.Q)) = 0 := by
  have hNQ : T.N ^ (m + 1) * T.Q = T.N ^ (m + 1) := by
    rw [pow_succ, mul_assoc, T.N_mul_Q, ← pow_succ]
  have hDN : T.D * (T.N ^ m * T.Q) = T.N ^ (m + 1) := by
    calc
      T.D * (T.N ^ m * T.Q)
          = (T.D * T.N ^ m) * T.Q := (mul_assoc _ _ _).symm
      _ = (T.N ^ m * T.D) * T.Q := by rw [comm_pow_of_comm T.N_comm_D m]
      _ = T.N ^ m * T.N := by rw [mul_assoc]; rfl
      _ = T.N ^ (m + 1) := (pow_succ T.N m).symm
  have hND : (T.N ^ m * T.Q) * T.D = T.N ^ (m + 1) := by
    calc
      (T.N ^ m * T.Q) * T.D
          = T.N ^ m * (T.Q * T.D) := mul_assoc _ _ _
      _ = T.N ^ m * T.N := by rw [← T.D_comm_Q]; rfl
      _ = T.N ^ (m + 1) := (pow_succ T.N m).symm
  have hsum :
      T.N ^ (m + 1) * T.Q + T.N ^ (m + 1) * T.Q =
        T.D * (T.N ^ m * T.Q) + (T.N ^ m * T.Q) * T.D := by
    rw [hNQ, hDN, hND]
  have htr : Matrix.trace (T.Γ * (T.N ^ (m + 1) * T.Q + T.N ^ (m + 1) * T.Q)) = 0 := by
    rw [hsum]
    exact supertrace_anticommutator_zero T.Γ T.D (T.N ^ m * T.Q) T.Γ_anti_D
  rw [mul_add, Matrix.trace_add, ← two_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_left two_ne_zero

/-- Arbitrary-index nilpotent Laplacian jet vanishing:
    for all `m : ℕ`, `Tr(Γ * (N_Δ^(m+1) * Q)) = 0`. -/
theorem supertrace_laplacian_radical_succ_pow_zero (m : ℕ) :
    Matrix.trace (T.Γ * (T.N_Δ ^ (m + 1) * T.Q)) = 0 := by
  have hpow : T.N_Δ ^ (m + 1) = T.N ^ ((2 * m + 1) + 1) := by
    rw [← T.N_sq_eq_N_Δ, ← sq, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  rw [hpow]
  exact T.supertrace_radical_succ_pow_zero (2 * m + 1)

end ChiralDiracDrazinTriple

/-! ## 3. Requirement R2: Arbitrary-Index `exprel` McKean–Singer Homotopy & Index Preservation -/

section ExprelAnalytic

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- Analytic matrix `exprel` series `∑' m : ℕ, ((m + 1)!⁻¹ : ℚ) • X^m`. -/
def matExprel (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  ∑' m : ℕ, (((m + 1).factorial : ℚ)⁻¹) • X ^ m

/-- McKean–Singer finite-time chain homotopy `H_t = (t / 2) • (D * matExprel (-t • Δ))`. -/
def ChiralDiracDrazinTriple.mckeanSingerHomotopy
    (T : ChiralDiracDrazinTriple n 𝕜) (t : 𝕜) : Matrix n n 𝕜 :=
  (t / 2 : 𝕜) • (T.D * matExprel ((-t) • T.Δ))

/-- The `matExprel` series is summable for every matrix `X : Matrix n n 𝕜` (`[RCLike 𝕜]`). -/
theorem summable_matExprel_series (X : Matrix n n 𝕜) :
    Summable fun m : ℕ => (((m + 1).factorial : ℚ)⁻¹) • X ^ m := by
  have hnorm_op : ∀ i j : n,
      Summable fun m : ℕ => ((((m + 1).factorial : ℚ)⁻¹) • X ^ m) i j := by
    open scoped Matrix.Norms.Operator in
    have hexp : Summable fun m : ℕ => ‖(m.factorial⁻¹ : ℝ) • X ^ m‖ :=
      NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := Matrix n n 𝕜) X
    have hnorm : Summable fun m : ℕ => ‖(((m + 1).factorial : ℚ)⁻¹) • X ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hexp
      have hq : (((m + 1).factorial : ℚ)⁻¹) • X ^ m =
          (((m + 1).factorial : ℝ)⁻¹) • X ^ m := by
        simpa only [Nat.cast_succ] using (inv_natCast_smul_eq ℝ ℚ ((m + 1).factorial) (X ^ m)).symm
      rw [hq, norm_smul, norm_smul]
      have hpos1 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hle_fac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      have hle : ‖(((m + 1).factorial : ℝ)⁻¹)‖ ≤ ‖(m.factorial : ℝ)⁻¹‖ := by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ hpos1 hle_fac
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    intro i j
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hnorm
    exact Matrix.norm_apply_le_linfty_opNorm ((((m + 1).factorial : ℚ)⁻¹) • X ^ m) i j
  exact Pi.summable.mpr fun i => Pi.summable.mpr fun j => hnorm_op i j

@[simp]
theorem matExprel_zero : matExprel (0 : Matrix n n 𝕜) = 1 := by
  unfold matExprel
  rw [tsum_eq_single 0]
  · simp [Nat.factorial_one]
  · intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [zero_pow (Nat.succ_ne_zero r)]

private lemma exp_eq_one_add_shifted (X : Matrix n n 𝕜) :
    NormedSpace.exp X = 1 + ∑' m : ℕ, (((m + 1).factorial : ℚ)⁻¹) • X ^ (m + 1) := by
  have hs : Summable fun m : ℕ => ((m.factorial : ℚ)⁻¹) • X ^ m := by
    have hcoord : ∀ i j : n, Summable fun m : ℕ => (((m.factorial : ℚ)⁻¹) • X ^ m) i j := by
      open scoped Matrix.Norms.Operator in
      have hexp : Summable fun m : ℕ => ‖(m.factorial⁻¹ : ℝ) • X ^ m‖ :=
        NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := Matrix n n 𝕜) X
      intro i j
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hexp
      have hq : ((m.factorial : ℚ)⁻¹) • X ^ m = (m.factorial⁻¹ : ℝ) • X ^ m :=
        (inv_natCast_smul_eq ℝ ℚ m.factorial (X ^ m)).symm
      rw [hq]
      exact Matrix.norm_apply_le_linfty_opNorm ((m.factorial⁻¹ : ℝ) • X ^ m) i j
    exact Pi.summable.mpr fun i => Pi.summable.mpr fun j => hcoord i j
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [hs.tsum_eq_zero_add]
  simp [Nat.factorial_zero]

/-- Fundamental `exprel` left-multiplication identity: `X * matExprel X = exp X - 1`. -/
theorem mul_matExprel (X : Matrix n n 𝕜) :
    X * matExprel X = NormedSpace.exp X - 1 := by
  have hs := summable_matExprel_series X
  have hmul :
      X * matExprel X = ∑' m : ℕ, (((m + 1).factorial : ℚ)⁻¹) • X ^ (m + 1) := by
    unfold matExprel
    have hmap := (hs.hasSum.map (AddMonoidHom.mulLeft X)
      (continuous_const.mul continuous_id)).tsum_eq
    refine hmap.symm.trans ?_
    refine tsum_congr fun m => ?_
    dsimp only [Function.comp_def, AddMonoidHom.coe_mulLeft]
    rw [Matrix.mul_smul, ← pow_succ']
  rw [hmul, exp_eq_one_add_shifted X, add_sub_cancel_left]

/-- Fundamental `exprel` right-multiplication identity: `matExprel X * X = exp X - 1`. -/
theorem matExprel_mul (X : Matrix n n 𝕜) :
    matExprel X * X = NormedSpace.exp X - 1 := by
  have hs := summable_matExprel_series X
  have hmul :
      matExprel X * X = ∑' m : ℕ, (((m + 1).factorial : ℚ)⁻¹) • X ^ (m + 1) := by
    unfold matExprel
    have hmap := (hs.hasSum.map (AddMonoidHom.mulRight X)
      (continuous_id.mul continuous_const)).tsum_eq
    refine hmap.symm.trans ?_
    refine tsum_congr fun m => ?_
    dsimp only [Function.comp_def, AddMonoidHom.coe_mulRight]
    rw [Matrix.smul_mul, ← pow_succ]
  rw [hmul, exp_eq_one_add_shifted X, add_sub_cancel_left]

/-- Commutativity transport through `matExprel`. -/
theorem commute_matExprel_of_commute {A X : Matrix n n 𝕜} (h : A * X = X * A) :
    A * matExprel X = matExprel X * A := by
  have hs := summable_matExprel_series X
  have hL := (hs.hasSum.map (AddMonoidHom.mulLeft A)
    (continuous_const.mul continuous_id)).tsum_eq
  have hR := (hs.hasSum.map (AddMonoidHom.mulRight A)
    (continuous_id.mul continuous_const)).tsum_eq
  dsimp only [Function.comp_def, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight] at hL hR
  unfold matExprel
  rw [← hL, ← hR]
  refine tsum_congr fun m => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, comm_pow_of_comm h.symm m]

/-- The McKean–Singer homotopy `H_t` anticommutes with chirality `Γ`. -/
theorem Γ_anti_mckeanSingerHomotopy (T : ChiralDiracDrazinTriple n 𝕜) (t : 𝕜) :
    T.Γ * T.mckeanSingerHomotopy t = -T.mckeanSingerHomotopy t * T.Γ := by
  have hΓ_tΔ : T.Γ * ((-t) • T.Δ) = ((-t) • T.Δ) * T.Γ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, T.Γ_comm_Δ]
  have hΓ_exprel : T.Γ * matExprel ((-t) • T.Δ) = matExprel ((-t) • T.Δ) * T.Γ :=
    commute_matExprel_of_commute hΓ_tΔ
  unfold ChiralDiracDrazinTriple.mckeanSingerHomotopy
  rw [Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul, ← smul_neg]
  congr 1
  calc
    T.Γ * (T.D * matExprel ((-t) • T.Δ))
        = (T.Γ * T.D) * matExprel ((-t) • T.Δ) := (mul_assoc _ _ _).symm
    _ = (-T.D * T.Γ) * matExprel ((-t) • T.Δ) := by rw [T.Γ_anti_D]
    _ = -(T.D * (T.Γ * matExprel ((-t) • T.Δ))) := by noncomm_ring
    _ = -(T.D * (matExprel ((-t) • T.Δ) * T.Γ)) := by rw [hΓ_exprel]
    _ = -(T.D * matExprel ((-t) • T.Δ) * T.Γ) := by rw [mul_assoc]

/-- Arbitrary-index finite-time `exprel` McKean–Singer chain homotopy:
    `I - e^{-t Δ} = {D, H_t}` for all `t : 𝕜` and any Drazin index `T.k`. -/
theorem mckean_singer_exprel_chain_homotopy (T : ChiralDiracDrazinTriple n 𝕜) (t : 𝕜) :
    1 - NormedSpace.exp ((-t) • T.Δ) =
      T.D * T.mckeanSingerHomotopy t + T.mckeanSingerHomotopy t * T.D := by
  have hD_tΔ : T.D * ((-t) • T.Δ) = ((-t) • T.Δ) * T.D := by
    rw [Matrix.mul_smul, Matrix.smul_mul, T.D_comm_Δ]
  have hD_exprel : T.D * matExprel ((-t) • T.Δ) = matExprel ((-t) • T.Δ) * T.D :=
    commute_matExprel_of_commute hD_tΔ
  have h1 : T.D * (T.D * matExprel ((-t) • T.Δ)) = T.Δ * matExprel ((-t) • T.Δ) := by
    unfold ChiralDiracDrazinTriple.Δ
    rw [← mul_assoc]
  have h2 : (T.D * matExprel ((-t) • T.Δ)) * T.D = T.Δ * matExprel ((-t) • T.Δ) := by
    calc
      (T.D * matExprel ((-t) • T.Δ)) * T.D
          = T.D * (matExprel ((-t) • T.Δ) * T.D) := mul_assoc _ _ _
      _ = T.D * (T.D * matExprel ((-t) • T.Δ)) := by rw [← hD_exprel]
      _ = T.Δ * matExprel ((-t) • T.Δ) := h1
  unfold ChiralDiracDrazinTriple.mckeanSingerHomotopy
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h1, h2, ← two_smul 𝕜, smul_smul]
  have ht : (t / 2 : 𝕜) * 2 = t := div_mul_cancel₀ t two_ne_zero
  rw [ht]
  symm
  calc
    t • (T.Δ * matExprel ((-t) • T.Δ))
        = -((-t) • (T.Δ * matExprel ((-t) • T.Δ))) := by
            rw [← neg_smul, neg_neg]
    _ = -(((-t) • T.Δ) * matExprel ((-t) • T.Δ)) := by rw [Matrix.smul_mul]
    _ = -(NormedSpace.exp ((-t) • T.Δ) - 1) := by rw [mul_matExprel]
    _ = 1 - NormedSpace.exp ((-t) • T.Δ) := by abel

/-- Arbitrary-index McKean–Singer heat supertrace preservation:
    `Tr(Γ e^{-t Δ}) = Tr(Γ Q) = Tr(Γ)` for all `t : 𝕜`. -/
theorem mckean_singer_heat_supertrace_eq (T : ChiralDiracDrazinTriple n 𝕜) (t : 𝕜) :
    Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ := by
  have hQ := T.supertrace_harmonic_eq_supertrace
  have hdiff : Matrix.trace (T.Γ * (1 - NormedSpace.exp ((-t) • T.Δ))) = 0 := by
    rw [mckean_singer_exprel_chain_homotopy T t]
    exact supertrace_anticommutator_zero T.Γ T.D (T.mckeanSingerHomotopy t) T.Γ_anti_D
  rw [mul_sub, mul_one, Matrix.trace_sub] at hdiff
  have hexp : Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace T.Γ :=
    (sub_eq_zero.mp hdiff).symm
  exact ⟨hexp.trans hQ.symm, hQ⟩

/-- Direct equality `Tr(Γ e^{-t Δ}) = Tr(Γ)` for all `t : 𝕜`. -/
theorem supertrace_heat_eq_supertrace (T : ChiralDiracDrazinTriple n 𝕜) (t : 𝕜) :
    Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace T.Γ :=
  (mckean_singer_heat_supertrace_eq T t).1.trans (mckean_singer_heat_supertrace_eq T t).2

end ExprelAnalytic

/-! ## 4. Requirement R3: Kato–Drazin Variation & Bismut–Peirce Berezinian Curvature -/

section KatoDrazinVariation

/-- General Kato–Drazin projector variation identity (including non-zero radical variations
    `dN_L = d(D Q)` and `dN_R = d(Q D)`):
    `dQ = -D_D dD Q - Q dD D_D + D_D dN_L Q + Q dN_R D_D`. -/
theorem kato_drazin_harmonic_variation_general
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Ring 𝕜]
    (Q D D_D dQ dD dN_L dN_R : Matrix n n 𝕜)
    (hQ : Q * Q = Q)
    (hP_L : D * D_D = 1 - Q)
    (hP_R : D_D * D = 1 - Q)
    (hdQ : dQ = dQ * Q + Q * dQ)
    (hvarL : dD * Q + D * dQ = dN_L)
    (hvarR : dQ * D + Q * dD = dN_R) :
    dQ = -D_D * dD * Q - Q * dD * D_D + D_D * dN_L * Q + Q * dN_R * D_D := by
  have hQ_dQ_Q : Q * dQ * Q = 0 := by
    have h2 : Q * dQ * Q = Q * dQ * Q + Q * dQ * Q := by
      calc
        Q * dQ * Q = Q * (dQ * Q + Q * dQ) * Q := by rw [← hdQ]
        _ = Q * (dQ * Q) * Q + Q * (Q * dQ) * Q := by
            rw [mul_add, add_mul]
        _ = Q * (dQ * (Q * Q)) + (Q * Q) * (dQ * Q) := by simp only [mul_assoc]
        _ = Q * dQ * Q + Q * dQ * Q := by rw [hQ]; simp only [mul_assoc]
    exact left_eq_add.mp h2
  have hD_dQ : D * dQ = dN_L - dD * Q := eq_sub_of_add_eq' hvarL
  have hdQ_D : dQ * D = dN_R - Q * dD := eq_sub_of_add_eq hvarR
  have hdQ_Q : dQ * Q = D_D * dN_L * Q - D_D * dD * Q := by
    calc
      dQ * Q = (1 - Q + Q) * dQ * Q := by simp
      _ = (D_D * D) * dQ * Q + Q * dQ * Q := by rw [← hP_R]; noncomm_ring
      _ = D_D * (D * dQ) * Q := by rw [hQ_dQ_Q, add_zero]; noncomm_ring
      _ = D_D * (dN_L - dD * Q) * Q := by rw [hD_dQ]
      _ = D_D * dN_L * Q - D_D * dD * (Q * Q) := by noncomm_ring
      _ = D_D * dN_L * Q - D_D * dD * Q := by rw [hQ]
  have hQ_dQ : Q * dQ = Q * dN_R * D_D - Q * dD * D_D := by
    calc
      Q * dQ = Q * dQ * (1 - Q + Q) := by simp
      _ = Q * dQ * (D * D_D) + Q * dQ * Q := by rw [← hP_L]; noncomm_ring
      _ = Q * (dQ * D) * D_D := by rw [hQ_dQ_Q, add_zero]; noncomm_ring
      _ = Q * (dN_R - Q * dD) * D_D := by rw [hdQ_D]
      _ = Q * dN_R * D_D - (Q * Q) * dD * D_D := by noncomm_ring
      _ = Q * dN_R * D_D - Q * dD * D_D := by rw [hQ]
  calc
    dQ = dQ * Q + Q * dQ := hdQ
    _ = (D_D * dN_L * Q - D_D * dD * Q) + (Q * dN_R * D_D - Q * dD * D_D) := by
        rw [hdQ_Q, hQ_dQ]
    _ = -D_D * dD * Q - Q * dD * D_D + D_D * dN_L * Q + Q * dN_R * D_D := by
        noncomm_ring

/-- Kato–Drazin harmonic projector variation: when `d(D Q) = 0` and `d(Q D) = 0`,
    `dQ = -D_D dD Q - Q dD D_D`. -/
theorem kato_drazin_harmonic_variation
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Ring 𝕜]
    (Q D D_D dQ dD : Matrix n n 𝕜)
    (hQ : Q * Q = Q)
    (hP_L : D * D_D = 1 - Q)
    (hP_R : D_D * D = 1 - Q)
    (hdQ : dQ = dQ * Q + Q * dQ)
    (hvarL : dD * Q + D * dQ = 0)
    (hvarR : dQ * D + Q * dD = 0) :
    dQ = -D_D * dD * Q - Q * dD * D_D := by
  have h := kato_drazin_harmonic_variation_general Q D D_D dQ dD 0 0
    hQ hP_L hP_R hdQ hvarL hvarR
  simpa only [mul_zero, zero_mul, add_zero] using h

private lemma matrix_hasDerivAt_iff
    {n : Type*} [Fintype n] {𝕜 : Type*} [RCLike 𝕜]
    {f : 𝕜 → Matrix n n 𝕜} {f' : Matrix n n 𝕜} {t₀ : 𝕜} :
    HasDerivAt f f' t₀ ↔ ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) t₀ := by
  change HasFDerivAt f (ContinuousLinearMap.toSpanSingleton 𝕜 f') t₀ ↔
    ∀ i j, HasFDerivAt (fun t => f t i j) (ContinuousLinearMap.toSpanSingleton 𝕜 (f' i j)) t₀
  simp only [hasFDerivAt_iff_isLittleOTVS, ContinuousLinearMap.toSpanSingleton_apply]
  change (fun x' : 𝕜 => (fun i j => f x' i j - f t₀ i j - (x' - t₀) • f' i j)) =o[𝕜; nhds t₀]
      (fun x' => x' - t₀) ↔ _
  rw [Asymptotics.isLittleOTVS_pi]
  refine forall_congr' fun i => ?_
  rw [Asymptotics.isLittleOTVS_pi]

private lemma matrix_hasDerivAt_unique
    {n : Type*} [Fintype n] {𝕜 : Type*} [RCLike 𝕜]
    {f : 𝕜 → Matrix n n 𝕜} {d₁ d₂ : Matrix n n 𝕜} {t₀ : 𝕜}
    (h₁ : HasDerivAt f d₁ t₀) (h₂ : HasDerivAt f d₂ t₀) : d₁ = d₂ := by
  ext i j
  exact (matrix_hasDerivAt_iff.mp h₁ i j).unique (matrix_hasDerivAt_iff.mp h₂ i j)

private lemma matrix_hasDerivAt_const
    {n : Type*} [Fintype n] {𝕜 : Type*} [RCLike 𝕜]
    (c : Matrix n n 𝕜) (t₀ : 𝕜) :
    HasDerivAt (fun _ : 𝕜 => c) 0 t₀ :=
  matrix_hasDerivAt_iff.mpr fun i j => hasDerivAt_const t₀ (c i j)

private lemma hasDerivAt_matrix_mul
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A B : 𝕜 → Matrix n n 𝕜} {dA dB : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : HasDerivAt A dA t₀) (hB : HasDerivAt B dB t₀) :
    HasDerivAt (fun t => A t * B t) (dA * B t₀ + A t₀ * dB) t₀ := by
  rw [matrix_hasDerivAt_iff]
  intro i j
  have hA' : ∀ k, HasDerivAt (fun t => A t i k) (dA i k) t₀ :=
    fun k => matrix_hasDerivAt_iff.mp hA i k
  have hB' : ∀ k, HasDerivAt (fun t => B t k j) (dB k j) t₀ :=
    fun k => matrix_hasDerivAt_iff.mp hB k j
  have hsum : HasDerivAt (fun t => ∑ k : n, A t i k * B t k j)
      (∑ k : n, (dA i k * B t₀ k j + A t₀ i k * dB k j)) t₀ :=
    HasDerivAt.fun_sum fun k _ => (hA' k).mul (hB' k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Analytic curve theorem for the Kato–Drazin harmonic projector variation over `[RCLike 𝕜]`:
    differentiating `Q² = Q`, `D Q = 0`, `Q D = 0` at `t₀` yields
    `dQ = -D_D(t₀) dD Q(t₀) - Q(t₀) dD D_D(t₀)`. -/
theorem hasDerivAt_kato_drazin_harmonic_projector
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (D D_D Q : 𝕜 → Matrix n n 𝕜) (t₀ : 𝕜) (dD dQ : Matrix n n 𝕜)
    (hD : HasDerivAt D dD t₀)
    (hQ_deriv : HasDerivAt Q dQ t₀)
    (hQ_idem : ∀ t, Q t * Q t = Q t)
    (hP_L : D t₀ * D_D t₀ = 1 - Q t₀)
    (hP_R : D_D t₀ * D t₀ = 1 - Q t₀)
    (hDQ : ∀ t, D t * Q t = 0)
    (hQD : ∀ t, Q t * D t = 0) :
    dQ = -D_D t₀ * dD * Q t₀ - Q t₀ * dD * D_D t₀ := by
  have hQQ_deriv : HasDerivAt (fun t => Q t * Q t) (dQ * Q t₀ + Q t₀ * dQ) t₀ :=
    hasDerivAt_matrix_mul hQ_deriv hQ_deriv
  have hQQ_deriv' : HasDerivAt (fun t => Q t * Q t) dQ t₀ := by
    simpa only [hQ_idem] using hQ_deriv
  have hdQ : dQ = dQ * Q t₀ + Q t₀ * dQ := matrix_hasDerivAt_unique hQQ_deriv' hQQ_deriv
  have hDQ_deriv : HasDerivAt (fun t => D t * Q t) (dD * Q t₀ + D t₀ * dQ) t₀ :=
    hasDerivAt_matrix_mul hD hQ_deriv
  have hDQ_zero : HasDerivAt (fun t => D t * Q t) 0 t₀ := by
    simpa only [hDQ] using matrix_hasDerivAt_const (0 : Matrix n n 𝕜) t₀
  have hvarL : dD * Q t₀ + D t₀ * dQ = 0 := matrix_hasDerivAt_unique hDQ_deriv hDQ_zero
  have hQD_deriv : HasDerivAt (fun t => Q t * D t) (dQ * D t₀ + Q t₀ * dD) t₀ :=
    hasDerivAt_matrix_mul hQ_deriv hD
  have hQD_zero : HasDerivAt (fun t => Q t * D t) 0 t₀ := by
    simpa only [hQD] using matrix_hasDerivAt_const (0 : Matrix n n 𝕜) t₀
  have hvarR : dQ * D t₀ + Q t₀ * dD = 0 := matrix_hasDerivAt_unique hQD_deriv hQD_zero
  exact kato_drazin_harmonic_variation (Q t₀) (D t₀) (D_D t₀) dQ dD
    (hQ_idem t₀) hP_L hP_R hdQ hvarL hvarR

/-- Odd Dirac deformations `Γ dD = -dD Γ` induce chirally even harmonic variations `dQ`. -/
theorem kato_drazin_variation_even_of_odd_dD
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Ring 𝕜]
    (Γ Q D_D dD : Matrix n n 𝕜)
    (hΓD_D : Γ * D_D = -D_D * Γ)
    (hΓQ : Γ * Q = Q * Γ)
    (hΓdD : Γ * dD = -dD * Γ) :
    Γ * (-D_D * dD * Q - Q * dD * D_D) = (-D_D * dD * Q - Q * dD * D_D) * Γ := by
  have h1 : Γ * (-D_D * dD * Q) = (-D_D * dD * Q) * Γ := by
    calc
      Γ * (-D_D * dD * Q) = -(Γ * D_D) * dD * Q := by noncomm_ring
      _ = -(-D_D * Γ) * dD * Q := by rw [hΓD_D]
      _ = D_D * (Γ * dD) * Q := by noncomm_ring
      _ = D_D * (-dD * Γ) * Q := by rw [hΓdD]
      _ = -D_D * dD * (Γ * Q) := by noncomm_ring
      _ = (-D_D * dD * Q) * Γ := by rw [hΓQ]; noncomm_ring
  have h2 : Γ * (Q * dD * D_D) = (Q * dD * D_D) * Γ := by
    calc
      Γ * (Q * dD * D_D) = (Γ * Q) * dD * D_D := by noncomm_ring
      _ = Q * (Γ * dD) * D_D := by rw [hΓQ]; noncomm_ring
      _ = Q * (-dD * Γ) * D_D := by rw [hΓdD]
      _ = -Q * dD * (Γ * D_D) := by noncomm_ring
      _ = -Q * dD * (-D_D * Γ) := by rw [hΓD_D]
      _ = (Q * dD * D_D) * Γ := by noncomm_ring
  rw [mul_sub, sub_mul, h1, h2]

end KatoDrazinVariation

section BismutPeirceCurvature

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Positive chiral projector `Π₊ = (1 + Γ) / 2`. -/
def chiralPlus (Γ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 / 2 : 𝕜) • (1 + Γ)

/-- Negative chiral projector `Π₋ = (1 - Γ) / 2`. -/
def chiralMinus (Γ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (1 / 2 : 𝕜) • (1 - Γ)

/-- Positive-chirality projection `X⁺ = Π₊ X Π₊`. -/
def plusSector (Γ X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  chiralPlus Γ * X * chiralPlus Γ

/-- Negative-chirality projection `X⁻ = Π₋ X Π₋`. -/
def minusSector (Γ X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  chiralMinus Γ * X * chiralMinus Γ

/-- Bismut–Peirce harmonic curvature `Ω_Q(A, B) = Q A (1 - Q) B Q - Q B (1 - Q) A Q`. -/
def bismutPeirceCurvature (Q A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Q * A * (1 - Q) * B * Q - Q * B * (1 - Q) * A * Q

/-- Sign relation connecting `bismutPeirceCurvature` to the tracked canonical
    `peirceHarmonicCurvature`. -/
theorem bismutPeirceCurvature_eq_peirceHarmonicCurvature_swap
    (Q A B : Matrix n n ℝ) :
    bismutPeirceCurvature Q A B =
      InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.peirceHarmonicCurvature Q B A :=
  rfl

theorem bismutPeirceCurvature_eq_neg_peirceHarmonicCurvature
    (Q A B : Matrix n n ℝ) :
    bismutPeirceCurvature Q A B =
      -InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.peirceHarmonicCurvature Q A B := by
  unfold bismutPeirceCurvature
    InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.peirceHarmonicCurvature
  noncomm_ring

omit [Fintype n] in
theorem chiralPlus_sub_chiralMinus (Γ : Matrix n n 𝕜) :
    chiralPlus Γ - chiralMinus Γ = Γ := by
  unfold chiralPlus chiralMinus
  have h : (1 + Γ) - (1 - Γ) = (2 : 𝕜) • Γ := by
    rw [two_smul]
    abel
  rw [← smul_sub, h, smul_smul, one_div_mul_cancel two_ne_zero, one_smul]

omit [Fintype n] in
theorem chiralPlus_add_chiralMinus (Γ : Matrix n n 𝕜) :
    chiralPlus Γ + chiralMinus Γ = 1 := by
  unfold chiralPlus chiralMinus
  have h : (1 + Γ) + (1 - Γ) = (2 : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [two_smul]
    abel
  rw [← smul_add, h, smul_smul, one_div_mul_cancel two_ne_zero, one_smul]

theorem chiralPlus_idem (Γ : Matrix n n 𝕜) (hΓ : Γ * Γ = 1) :
    chiralPlus Γ * chiralPlus Γ = chiralPlus Γ := by
  unfold chiralPlus
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (1 + Γ) * (1 + Γ) = (2 : 𝕜) • (1 + Γ) := by
    calc
      (1 + Γ) * (1 + Γ) = 1 + (Γ + Γ) + Γ * Γ := by noncomm_ring
      _ = 1 + (Γ + Γ) + 1 := by rw [hΓ]
      _ = (2 : 𝕜) • (1 + Γ) := by rw [two_smul]; abel
  rw [h1, smul_smul]
  have hcoeff : ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 2 = 1 / 2 := by ring
  rw [hcoeff]

theorem chiralMinus_idem (Γ : Matrix n n 𝕜) (hΓ : Γ * Γ = 1) :
    chiralMinus Γ * chiralMinus Γ = chiralMinus Γ := by
  unfold chiralMinus
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (1 - Γ) * (1 - Γ) = (2 : 𝕜) • (1 - Γ) := by
    calc
      (1 - Γ) * (1 - Γ) = 1 - (Γ + Γ) + Γ * Γ := by noncomm_ring
      _ = 1 - (Γ + Γ) + 1 := by rw [hΓ]
      _ = (2 : 𝕜) • (1 - Γ) := by rw [two_smul]; abel
  rw [h1, smul_smul]
  have hcoeff : ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 2 = 1 / 2 := by ring
  rw [hcoeff]

omit [CharZero 𝕜] in
theorem chiralPlus_mul_chiralMinus (Γ : Matrix n n 𝕜) (hΓ : Γ * Γ = 1) :
    chiralPlus Γ * chiralMinus Γ = 0 := by
  unfold chiralPlus chiralMinus
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (1 + Γ) * (1 - Γ) = 0 := by
    calc
      (1 + Γ) * (1 - Γ) = 1 - Γ * Γ := by noncomm_ring
      _ = 0 := by rw [hΓ, sub_self]
  rw [h1, smul_zero]

omit [CharZero 𝕜] in
theorem chiralMinus_mul_chiralPlus (Γ : Matrix n n 𝕜) (hΓ : Γ * Γ = 1) :
    chiralMinus Γ * chiralPlus Γ = 0 := by
  unfold chiralPlus chiralMinus
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (1 - Γ) * (1 + Γ) = 0 := by
    calc
      (1 - Γ) * (1 + Γ) = 1 - Γ * Γ := by noncomm_ring
      _ = 0 := by rw [hΓ, sub_self]
  rw [h1, smul_zero]

omit [CharZero 𝕜] in
private lemma comm_chiralPlus {Γ X : Matrix n n 𝕜} (h : Γ * X = X * Γ) :
    chiralPlus Γ * X = X * chiralPlus Γ := by
  unfold chiralPlus
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, h]

omit [CharZero 𝕜] in
private lemma comm_chiralMinus {Γ X : Matrix n n 𝕜} (h : Γ * X = X * Γ) :
    chiralMinus Γ * X = X * chiralMinus Γ := by
  unfold chiralMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, h]

omit [CharZero 𝕜] in
/-- For tangent variations `dQ_X, dQ_Y` of an idempotent `Q` (`dQ = dQ Q + Q dQ`),
    `Ω_Q(dQ_X, dQ_Y) = Q [dQ_X, dQ_Y] Q`. -/
theorem bismutPeirceCurvature_eq_commutator_of_tangent
    (Q dQ_X dQ_Y : Matrix n n 𝕜)
    (hQ : Q * Q = Q)
    (hdX : dQ_X = dQ_X * Q + Q * dQ_X)
    (hdY : dQ_Y = dQ_Y * Q + Q * dQ_Y) :
    bismutPeirceCurvature Q dQ_X dQ_Y = Q * (dQ_X * dQ_Y - dQ_Y * dQ_X) * Q := by
  have hQ_dX_Q : Q * dQ_X * Q = 0 := by
    have h2 : Q * dQ_X * Q = Q * dQ_X * Q + Q * dQ_X * Q := by
      calc
        Q * dQ_X * Q = Q * (dQ_X * Q + Q * dQ_X) * Q := by rw [← hdX]
        _ = Q * (dQ_X * Q) * Q + Q * (Q * dQ_X) * Q := by rw [mul_add, add_mul]
        _ = Q * (dQ_X * (Q * Q)) + (Q * Q) * (dQ_X * Q) := by simp only [mul_assoc]
        _ = Q * dQ_X * Q + Q * dQ_X * Q := by rw [hQ]; simp only [mul_assoc]
    exact left_eq_add.mp h2
  have hQ_dY_Q : Q * dQ_Y * Q = 0 := by
    have h2 : Q * dQ_Y * Q = Q * dQ_Y * Q + Q * dQ_Y * Q := by
      calc
        Q * dQ_Y * Q = Q * (dQ_Y * Q + Q * dQ_Y) * Q := by rw [← hdY]
        _ = Q * (dQ_Y * Q) * Q + Q * (Q * dQ_Y) * Q := by rw [mul_add, add_mul]
        _ = Q * (dQ_Y * (Q * Q)) + (Q * Q) * (dQ_Y * Q) := by simp only [mul_assoc]
        _ = Q * dQ_Y * Q + Q * dQ_Y * Q := by rw [hQ]; simp only [mul_assoc]
    exact left_eq_add.mp h2
  unfold bismutPeirceCurvature
  have hXY : Q * dQ_X * (1 - Q) * dQ_Y * Q = Q * dQ_X * dQ_Y * Q := by
    calc
      Q * dQ_X * (1 - Q) * dQ_Y * Q
          = Q * dQ_X * dQ_Y * Q - (Q * dQ_X * Q) * dQ_Y * Q := by noncomm_ring
      _ = Q * dQ_X * dQ_Y * Q := by rw [hQ_dX_Q, zero_mul, zero_mul, sub_zero]
  have hYX : Q * dQ_Y * (1 - Q) * dQ_X * Q = Q * dQ_Y * dQ_X * Q := by
    calc
      Q * dQ_Y * (1 - Q) * dQ_X * Q
          = Q * dQ_Y * dQ_X * Q - (Q * dQ_Y * Q) * dQ_X * Q := by noncomm_ring
      _ = Q * dQ_Y * dQ_X * Q := by rw [hQ_dY_Q, zero_mul, zero_mul, sub_zero]
  rw [hXY, hYX]
  noncomm_ring

omit [CharZero 𝕜] in
private lemma sector_commutator_proj
    (Pproj Q A B : Matrix n n 𝕜)
    (hPproj : Pproj * Pproj = Pproj)
    (hQ : Pproj * Q = Q * Pproj)
    (hA : Pproj * A = A * Pproj)
    (hB : Pproj * B = B * Pproj) :
    (Pproj * Q * Pproj) *
        ((Pproj * A * Pproj) * (Pproj * B * Pproj) -
          (Pproj * B * Pproj) * (Pproj * A * Pproj)) *
        (Pproj * Q * Pproj) =
      Pproj * (Q * (A * B - B * A) * Q) := by
  have hXQ : Pproj * Q * Pproj = Pproj * Q := by rw [hQ, mul_assoc, hPproj]
  have hXA : Pproj * A * Pproj = Pproj * A := by rw [hA, mul_assoc, hPproj]
  have hXB : Pproj * B * Pproj = Pproj * B := by rw [hB, mul_assoc, hPproj]
  rw [hXQ, hXA, hXB]
  have hAB : (Pproj * A) * (Pproj * B) = Pproj * (A * B) := by
    calc
      (Pproj * A) * (Pproj * B) = (Pproj * A * Pproj) * B := by noncomm_ring
      _ = (Pproj * A) * B := by rw [hXA]
      _ = Pproj * (A * B) := mul_assoc _ _ _
  have hBA : (Pproj * B) * (Pproj * A) = Pproj * (B * A) := by
    calc
      (Pproj * B) * (Pproj * A) = (Pproj * B * Pproj) * A := by noncomm_ring
      _ = (Pproj * B) * A := by rw [hXB]
      _ = Pproj * (B * A) := mul_assoc _ _ _
  rw [hAB, hBA, ← mul_sub]
  have hcomm_diff : Pproj * (A * B - B * A) = (A * B - B * A) * Pproj := by
    calc
      Pproj * (A * B - B * A) = (Pproj * A) * B - (Pproj * B) * A := by noncomm_ring
      _ = (A * Pproj) * B - (B * Pproj) * A := by rw [hA, hB]
      _ = A * (Pproj * B) - B * (Pproj * A) := by noncomm_ring
      _ = A * (B * Pproj) - B * (A * Pproj) := by rw [hA, hB]
      _ = (A * B - B * A) * Pproj := by noncomm_ring
  calc
    (Pproj * Q) * (Pproj * (A * B - B * A)) * (Pproj * Q)
        = (Pproj * Q * Pproj) * ((A * B - B * A) * Pproj) * Q := by noncomm_ring
    _ = (Pproj * Q) * (Pproj * (A * B - B * A)) * Q := by rw [hXQ, ← hcomm_diff]
    _ = (Pproj * Q * Pproj) * (A * B - B * A) * Q := by noncomm_ring
    _ = Pproj * (Q * (A * B - B * A) * Q) := by rw [hXQ]; noncomm_ring

/-- Operator-level Bismut–Peirce chiral decomposition:
    `Γ Ω_Q(dQ_X, dQ_Y) = Q⁺ [dQ_X⁺, dQ_Y⁺] Q⁺ - Q⁻ [dQ_X⁻, dQ_Y⁻] Q⁻`. -/
theorem bismut_peirce_operator_decomp
    (Γ Q dQ_X dQ_Y : Matrix n n 𝕜)
    (hΓ : Γ * Γ = 1)
    (hQ : Q * Q = Q)
    (hΓQ : Γ * Q = Q * Γ)
    (hΓX : Γ * dQ_X = dQ_X * Γ)
    (hΓY : Γ * dQ_Y = dQ_Y * Γ)
    (hdX : dQ_X = dQ_X * Q + Q * dQ_X)
    (hdY : dQ_Y = dQ_Y * Q + Q * dQ_Y) :
    Γ * bismutPeirceCurvature Q dQ_X dQ_Y =
      plusSector Γ Q *
          (plusSector Γ dQ_X * plusSector Γ dQ_Y - plusSector Γ dQ_Y * plusSector Γ dQ_X) *
          plusSector Γ Q -
        minusSector Γ Q *
          (minusSector Γ dQ_X * minusSector Γ dQ_Y - minusSector Γ dQ_Y * minusSector Γ dQ_X) *
          minusSector Γ Q := by
  rw [bismutPeirceCurvature_eq_commutator_of_tangent Q dQ_X dQ_Y hQ hdX hdY]
  unfold plusSector minusSector
  rw [sector_commutator_proj (chiralPlus Γ) Q dQ_X dQ_Y (chiralPlus_idem Γ hΓ)
        (comm_chiralPlus hΓQ) (comm_chiralPlus hΓX) (comm_chiralPlus hΓY),
      sector_commutator_proj (chiralMinus Γ) Q dQ_X dQ_Y (chiralMinus_idem Γ hΓ)
        (comm_chiralMinus hΓQ) (comm_chiralMinus hΓX) (comm_chiralMinus hΓY),
      ← sub_mul, chiralPlus_sub_chiralMinus]

/-- Bismut–Peirce Berezinian family index curvature supertrace decomposition:
    `Tr(Γ Ω_Q(dQ_X, dQ_Y)) = Tr(Q⁺ [dQ_X⁺, dQ_Y⁺] Q⁺) - Tr(Q⁻ [dQ_X⁻, dQ_Y⁻] Q⁻)`. -/
theorem bismut_peirce_supertrace_curvature_decomp
    (Γ Q dQ_X dQ_Y : Matrix n n 𝕜)
    (hΓ : Γ * Γ = 1)
    (hQ : Q * Q = Q)
    (hΓQ : Γ * Q = Q * Γ)
    (hΓX : Γ * dQ_X = dQ_X * Γ)
    (hΓY : Γ * dQ_Y = dQ_Y * Γ)
    (hdX : dQ_X = dQ_X * Q + Q * dQ_X)
    (hdY : dQ_Y = dQ_Y * Q + Q * dQ_Y) :
    Matrix.trace (Γ * bismutPeirceCurvature Q dQ_X dQ_Y) =
      Matrix.trace
          (plusSector Γ Q *
            (plusSector Γ dQ_X * plusSector Γ dQ_Y - plusSector Γ dQ_Y * plusSector Γ dQ_X) *
            plusSector Γ Q) -
        Matrix.trace
          (minusSector Γ Q *
            (minusSector Γ dQ_X * minusSector Γ dQ_Y - minusSector Γ dQ_Y * minusSector Γ dQ_X) *
            minusSector Γ Q) := by
  rw [bismut_peirce_operator_decomp Γ Q dQ_X dQ_Y hΓ hQ hΓQ hΓX hΓY hdX hdY, Matrix.trace_sub]

/-- End-to-end synthesis of Kato–Drazin harmonic variation and Bismut–Peirce Berezinian
    family index curvature decomposition on a `ChiralDiracDrazinTriple`. -/
theorem kato_drazin_bismut_peirce_family_index_curvature
    (T : ChiralDiracDrazinTriple n 𝕜)
    (dQ_X dQ_Y dD_X dD_Y : Matrix n n 𝕜)
    (hdQX : dQ_X = dQ_X * T.Q + T.Q * dQ_X)
    (hdQY : dQ_Y = dQ_Y * T.Q + T.Q * dQ_Y)
    (hvarLX : dD_X * T.Q + T.D * dQ_X = 0)
    (hvarRX : dQ_X * T.D + T.Q * dD_X = 0)
    (hvarLY : dD_Y * T.Q + T.D * dQ_Y = 0)
    (hvarRY : dQ_Y * T.D + T.Q * dD_Y = 0)
    (hΓdDX : T.Γ * dD_X = -dD_X * T.Γ)
    (hΓdDY : T.Γ * dD_Y = -dD_Y * T.Γ) :
    dQ_X = -T.D_D * dD_X * T.Q - T.Q * dD_X * T.D_D ∧
      dQ_Y = -T.D_D * dD_Y * T.Q - T.Q * dD_Y * T.D_D ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) =
        Matrix.trace
            (plusSector T.Γ T.Q *
              (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
                plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
              plusSector T.Γ T.Q) -
          Matrix.trace
            (minusSector T.Γ T.Q *
              (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
                minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
              minusSector T.Γ T.Q) := by
  have hkX : dQ_X = -T.D_D * dD_X * T.Q - T.Q * dD_X * T.D_D :=
    kato_drazin_harmonic_variation T.Q T.D T.D_D dQ_X dD_X
      T.Q_idem T.D_mul_D_D T.D_D_mul_D hdQX hvarLX hvarRX
  have hkY : dQ_Y = -T.D_D * dD_Y * T.Q - T.Q * dD_Y * T.D_D :=
    kato_drazin_harmonic_variation T.Q T.D T.D_D dQ_Y dD_Y
      T.Q_idem T.D_mul_D_D T.D_D_mul_D hdQY hvarLY hvarRY
  have hΓX : T.Γ * dQ_X = dQ_X * T.Γ := by
    rw [hkX]
    exact kato_drazin_variation_even_of_odd_dD T.Γ T.Q T.D_D dD_X
      T.Γ_anti_D_D T.Γ_comm_Q hΓdDX
  have hΓY : T.Γ * dQ_Y = dQ_Y * T.Γ := by
    rw [hkY]
    exact kato_drazin_variation_even_of_odd_dD T.Γ T.Q T.D_D dD_Y
      T.Γ_anti_D_D T.Γ_comm_Q hΓdDY
  exact ⟨hkX, hkY, bismut_peirce_supertrace_curvature_decomp T.Γ T.Q dQ_X dQ_Y
    T.Γ_sq T.Q_idem T.Γ_comm_Q hΓX hΓY hdQX hdQY⟩

end BismutPeirceCurvature

/-! ## 5. Constructive `3 × 3` Witnesses, Non-Commutativity & Nonzero Curvature -/

section Witnesses

private def d3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     1, 0, 0;
     0, 0, 0]

private def delta3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 0;
     0, 1, 0]

private def gamma3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![1, 0, 0;
     0, -1, 0;
     0, 0, 1]

/-- Concrete `3 × 3` nonsemisimple chiral Dirac–Drazin triple of index `k = 3` (`N^2 = Δ = E₂₀ ≠ 0`). -/
def witnessTriple3 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralDiracDrazinTriple (Fin 3) 𝕜 where
  d := d3 𝕜
  δ := delta3 𝕜
  Γ := gamma3 𝕜
  D_D := 0
  k := 3
  d_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d3, Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma3, d3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_D_D := by simp
  comm_D_D := by simp
  reflexive_D_D := by simp
  nilpotent_radical := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d3, delta3, pow_three, Matrix.mul_apply, Fin.sum_univ_three]

instance (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Inhabited (ChiralDiracDrazinTriple (Fin 3) 𝕜) :=
  ⟨witnessTriple3 𝕜⟩

/-- Concrete real `3 × 3` witness inhabitant (`k = 3`, `Δ = E₂₀ ≠ 0`). -/
def witnessTriple3Real : ChiralDiracDrazinTriple (Fin 3) ℝ :=
  witnessTriple3 ℝ

/-- Concrete complex `3 × 3` witness inhabitant (`k = 3`, `Δ = E₂₀ ≠ 0`). -/
def witnessTriple3Complex : ChiralDiracDrazinTriple (Fin 3) ℂ :=
  witnessTriple3 ℂ

/-- Non-vacuity and non-commutativity of `witnessTriple3 𝕜`:
    `Tr(Γ) = 1`, `Δ ≠ 0`, `N² ≠ 0`, `Tr(Γ N^0 Q) = 1 ≠ 0`, and `d * δ ≠ δ * d`. -/
theorem witnessTriple3_nonvacuous (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Matrix.trace (witnessTriple3 𝕜).Γ = 1 ∧
      (witnessTriple3 𝕜).Δ ≠ 0 ∧
      (witnessTriple3 𝕜).N ^ 2 ≠ 0 ∧
      Matrix.trace ((witnessTriple3 𝕜).Γ * (witnessTriple3 𝕜).N ^ 0 * (witnessTriple3 𝕜).Q) = 1 ∧
      (witnessTriple3 𝕜).d * (witnessTriple3 𝕜).δ ≠
        (witnessTriple3 𝕜).δ * (witnessTriple3 𝕜).d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessTriple3, gamma3, Matrix.trace, Fin.sum_univ_three]
  · intro h0
    have h20 := congr_fun (congr_fun h0 2) 0
    simp [ChiralDiracDrazinTriple.Δ, ChiralDiracDrazinTriple.D, witnessTriple3,
      d3, delta3, Matrix.mul_apply, Fin.sum_univ_three] at h20
  · intro h0
    have h20 := congr_fun (congr_fun h0 2) 0
    simp [ChiralDiracDrazinTriple.N, ChiralDiracDrazinTriple.Q,
      ChiralDiracDrazinTriple.D, witnessTriple3, d3, delta3,
      sq, Matrix.mul_apply, Fin.sum_univ_three] at h20
  · simp [witnessTriple3, ChiralDiracDrazinTriple.Q, gamma3,
      Matrix.trace, Fin.sum_univ_three]
  · intro hcomm
    have h20 := congr_fun (congr_fun hcomm 2) 0
    simp [witnessTriple3, d3, delta3, Matrix.mul_apply, Fin.sum_univ_three] at h20

/-- Non-commutativity witness over any `[Field 𝕜] [CharZero 𝕜]`. -/
theorem noncomm_witness_field (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ∃ A B : Matrix (Fin 3) (Fin 3) 𝕜, A * B ≠ B * A :=
  ⟨(witnessTriple3 𝕜).d, (witnessTriple3 𝕜).δ, (witnessTriple3_nonvacuous 𝕜).2.2.2.2⟩

/-- Explicit non-commutativity witness over `ℝ`. -/
theorem noncomm_witness_real :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  noncomm_witness_field ℝ

/-- Explicit non-commutativity witness over `ℂ`. -/
theorem noncomm_witness_complex :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  noncomm_witness_field ℂ

/-- When `X^2 = 0`, the matrix exponential truncates exactly to `1 + X`. -/
theorem exp_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix n n 𝕜} (hX : X * X = 0) :
    NormedSpace.exp X = 1 + X := by
  rw [exp_eq_one_add_shifted X]
  congr 1
  rw [tsum_eq_single 0]
  · simp [Nat.factorial_one]
  · intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hpow : X ^ (r + 2) = 0 := by
      rw [pow_add, sq, hX, mul_zero]
    simp [hpow]

/-- For `t ≠ 0`, `exp ((-t) • Δ) ≠ 1` on `witnessTriple3 𝕜` (`[RCLike 𝕜]`). -/
theorem witnessTriple3_exp_ne_one {𝕜 : Type*} [RCLike 𝕜] {t : 𝕜} (ht : t ≠ 0) :
    NormedSpace.exp ((-t) • (witnessTriple3 𝕜).Δ) ≠ 1 := by
  have hΔ2 : (witnessTriple3 𝕜).Δ * (witnessTriple3 𝕜).Δ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ChiralDiracDrazinTriple.Δ, ChiralDiracDrazinTriple.D, witnessTriple3,
        d3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  have hsq : ((-t) • (witnessTriple3 𝕜).Δ) * ((-t) • (witnessTriple3 𝕜).Δ) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hΔ2, smul_zero, smul_zero]
  rw [exp_of_sq_eq_zero hsq]
  intro hexp
  have hsmul0 : (-t) • (witnessTriple3 𝕜).Δ = 0 :=
    add_eq_left.mp hexp
  have hΔ0 : (witnessTriple3 𝕜).Δ = 0 := by
    calc
      (witnessTriple3 𝕜).Δ = ((-t)⁻¹ * (-t)) • (witnessTriple3 𝕜).Δ := by
        rw [inv_mul_cancel₀ (neg_ne_zero.mpr ht), one_smul]
      _ = (-t)⁻¹ • ((-t) • (witnessTriple3 𝕜).Δ) := by rw [smul_smul]
      _ = 0 := by rw [hsmul0, smul_zero]
  exact (witnessTriple3_nonvacuous 𝕜).2.1 hΔ0

private def e3 (𝕜 : Type*) [Field 𝕜] (a b : Fin 3) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma e3_mul (𝕜 : Type*) [Field 𝕜] (a b c d : Fin 3) :
    e3 𝕜 a b * e3 𝕜 c d = if b = c then e3 𝕜 a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, e3, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
    · intro k _ hk; simp [hk]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkb : k = b
    · subst hkb; simp [hbc]
    · simp [hkb]

private lemma one_fin3_eq_e3 (𝕜 : Type*) [Field 𝕜] :
    (1 : Matrix (Fin 3) (Fin 3) 𝕜) = e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e3]

private lemma trace_e3 (𝕜 : Type*) [Field 𝕜] (a b : Fin 3) :
    Matrix.trace (e3 𝕜 a b) = if a = b then 1 else 0 := by
  unfold Matrix.trace Matrix.diag e3
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]

private def deltaSemisimple3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  e3 𝕜 0 1

private def ddSemisimple3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  e3 𝕜 0 1 + e3 𝕜 1 0

/-- Concrete `3 × 3` semisimple (`D Q = 0`, `k = 1`) chiral Dirac–Drazin triple with
    harmonic projector `Q = E₂₂` and active sector `P = E₀₀ + E₁₁`. -/
def semisimpleTriple3 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralDiracDrazinTriple (Fin 3) 𝕜 where
  d := e3 𝕜 1 0
  δ := deltaSemisimple3 𝕜
  Γ := e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2
  D_D := ddSemisimple3 𝕜
  k := 1
  d_sq := by simp [e3_mul]
  delta_sq := by simp [deltaSemisimple3, e3_mul]
  Γ_sq := by
    rw [one_fin3_eq_e3 𝕜]
    simp only [mul_add, add_mul, mul_sub, sub_mul, e3_mul, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  Γ_anti_d := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e3_mul,
      ↓reduceIte, Fin.reduceEq, add_zero]
    abel
  Γ_anti_delta := by
    simp only [deltaSemisimple3, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      e3_mul, ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
    abel
  Γ_anti_D_D := by
    simp only [ddSemisimple3, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      e3_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  comm_D_D := by
    simp only [deltaSemisimple3, ddSemisimple3, mul_add, add_mul, e3_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    abel
  reflexive_D_D := by
    simp only [deltaSemisimple3, ddSemisimple3, mul_add, add_mul, e3_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  nilpotent_radical := by
    rw [pow_one, one_fin3_eq_e3 𝕜]
    have hP : (e3 𝕜 1 0 + deltaSemisimple3 𝕜) * ddSemisimple3 𝕜 = e3 𝕜 0 0 + e3 𝕜 1 1 := by
      simp only [deltaSemisimple3, ddSemisimple3, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
      abel
    rw [hP]
    have hQ : (e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) - (e3 𝕜 0 0 + e3 𝕜 1 1) = e3 𝕜 2 2 := by abel
    rw [hQ]
    simp only [deltaSemisimple3, add_mul, e3_mul, Fin.reduceEq, ↓reduceIte, add_zero]

private def varDX3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  e3 𝕜 1 2 + e3 𝕜 2 1

private def varDY3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  e3 𝕜 1 2 - e3 𝕜 2 1

private def varQX3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  -(e3 𝕜 0 2 + e3 𝕜 2 0)

private def varQY3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  -(e3 𝕜 0 2) + e3 𝕜 2 0

private lemma semisimpleTriple3_Q_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (semisimpleTriple3 𝕜).Q = e3 𝕜 2 2 := by
  unfold ChiralDiracDrazinTriple.Q ChiralDiracDrazinTriple.D semisimpleTriple3
  dsimp only
  rw [one_fin3_eq_e3 𝕜]
  have hP : (e3 𝕜 1 0 + deltaSemisimple3 𝕜) * ddSemisimple3 𝕜 = e3 𝕜 0 0 + e3 𝕜 1 1 := by
    simp only [deltaSemisimple3, ddSemisimple3, mul_add, add_mul, e3_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    abel
  rw [hP]
  abel

/-- Nonzero noncommutative R3 Bismut–Peirce curvature witness on `semisimpleTriple3 𝕜`:
    `D Q = 0`, `dQ_X * dQ_Y ≠ dQ_Y * dQ_X`, `Tr(Γ Ω_Q(dQ_X, dQ_Y)) = 2 ≠ 0`,
    and the chiral Berezinian decomposition holds with `Q⁺` curvature `2` and `Q⁻` curvature `0`. -/
theorem semisimpleTriple3_nonzero_curvature (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (semisimpleTriple3 𝕜).D * (semisimpleTriple3 𝕜).Q = 0 ∧
      varQX3 𝕜 * varQY3 𝕜 ≠ varQY3 𝕜 * varQX3 𝕜 ∧
      Matrix.trace ((semisimpleTriple3 𝕜).Γ *
        bismutPeirceCurvature (semisimpleTriple3 𝕜).Q (varQX3 𝕜) (varQY3 𝕜)) = 2 ∧
      Matrix.trace ((semisimpleTriple3 𝕜).Γ *
        bismutPeirceCurvature (semisimpleTriple3 𝕜).Q (varQX3 𝕜) (varQY3 𝕜)) ≠ 0 := by
  have hQeq := semisimpleTriple3_Q_eq 𝕜
  have hDeq : (semisimpleTriple3 𝕜).D = e3 𝕜 1 0 + e3 𝕜 0 1 := rfl
  have hΓeq : (semisimpleTriple3 𝕜).Γ = e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2 := rfl
  have hcurv :
      Matrix.trace ((semisimpleTriple3 𝕜).Γ *
        bismutPeirceCurvature (semisimpleTriple3 𝕜).Q (varQX3 𝕜) (varQY3 𝕜)) = 2 := by
    have hK := kato_drazin_bismut_peirce_family_index_curvature (semisimpleTriple3 𝕜)
      (varQX3 𝕜) (varQY3 𝕜) (varDX3 𝕜) (varDY3 𝕜)
      (by rw [hQeq]; simp only [varQX3, mul_neg, neg_mul, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add]; abel)
      (by rw [hQeq]; simp only [varQY3, mul_neg, neg_mul, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero]; abel)
      (by rw [hQeq, hDeq]; simp only [varDX3, varQX3, mul_neg, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero]; abel)
      (by rw [hQeq, hDeq]; simp only [varDX3, varQX3, neg_mul, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add]; abel)
      (by rw [hQeq, hDeq]; simp only [varDY3, varQY3, mul_neg, mul_add, add_mul, sub_mul,
        e3_mul, ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]; abel)
      (by rw [hQeq, hDeq]; simp only [varDY3, varQY3, neg_mul, mul_add, add_mul, mul_sub,
        e3_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_sub]; abel)
      (by rw [hΓeq]; simp only [varDX3, mul_add, add_mul, mul_sub, sub_mul, neg_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]; abel)
      (by rw [hΓeq]; simp only [varDY3, mul_add, add_mul, mul_sub, sub_mul, neg_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]; abel)
    rw [hK.2.2]
    have hplusQ : plusSector (semisimpleTriple3 𝕜).Γ (semisimpleTriple3 𝕜).Q = e3 𝕜 2 2 := by
      unfold plusSector chiralPlus
      rw [hQeq, hΓeq, one_fin3_eq_e3 𝕜, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
      have hprod :
          ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) * e3 𝕜 2 2 *
            ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) =
            (4 : 𝕜) • e3 𝕜 2 2 := by
        simp only [mul_add, add_mul, mul_sub, sub_mul, e3_mul, ↓reduceIte, Fin.reduceEq,
          add_zero, zero_add, sub_zero]
        have h4 : (4 : 𝕜) • e3 𝕜 2 2 = e3 𝕜 2 2 + e3 𝕜 2 2 + (e3 𝕜 2 2 + e3 𝕜 2 2) := by
          rw [show (4 : 𝕜) = 2 + 2 by norm_num, add_smul, two_smul]
        rw [h4]
      rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
    have hminusQ : minusSector (semisimpleTriple3 𝕜).Γ (semisimpleTriple3 𝕜).Q = 0 := by
      unfold minusSector chiralMinus
      rw [hQeq, hΓeq, one_fin3_eq_e3 𝕜, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
      simp only [mul_add, add_mul, mul_sub, sub_mul, e3_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_self, zero_mul, smul_zero]
    have hplusX : plusSector (semisimpleTriple3 𝕜).Γ (varQX3 𝕜) = varQX3 𝕜 := by
      unfold plusSector chiralPlus
      rw [hΓeq, one_fin3_eq_e3 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hprod :
          ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) * varQX3 𝕜 *
            ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) =
            (4 : 𝕜) • varQX3 𝕜 := by
        simp only [varQX3, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, e3_mul,
          ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero]
        rw [show (4 : 𝕜) = 2 + 2 by norm_num, add_smul, two_smul]
        abel
      rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
    have hplusY : plusSector (semisimpleTriple3 𝕜).Γ (varQY3 𝕜) = varQY3 𝕜 := by
      unfold plusSector chiralPlus
      rw [hΓeq, one_fin3_eq_e3 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hprod :
          ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) * varQY3 𝕜 *
            ((e3 𝕜 0 0 + e3 𝕜 1 1 + e3 𝕜 2 2) + (e3 𝕜 0 0 - e3 𝕜 1 1 + e3 𝕜 2 2)) =
            (4 : 𝕜) • varQY3 𝕜 := by
        simp only [varQY3, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul, e3_mul,
          ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero]
        rw [show (4 : 𝕜) = 2 + 2 by norm_num, add_smul, two_smul]
        abel
      rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
    rw [hplusQ, hminusQ, hplusX, hplusY, zero_mul, zero_mul, Matrix.trace_zero, sub_zero]
    have hdiff : varQX3 𝕜 * varQY3 𝕜 - varQY3 𝕜 * varQX3 𝕜 =
        (2 : 𝕜) • e3 𝕜 2 2 - (2 : 𝕜) • e3 𝕜 0 0 := by
      simp only [varQX3, varQY3, mul_neg, neg_mul, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
      rw [two_smul, two_smul]
      abel
    have hval :
        e3 𝕜 2 2 * (varQX3 𝕜 * varQY3 𝕜 - varQY3 𝕜 * varQX3 𝕜) * e3 𝕜 2 2 =
          (2 : 𝕜) • e3 𝕜 2 2 := by
      rw [hdiff, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      simp only [e3_mul, Fin.reduceEq, ↓reduceIte, zero_mul, smul_zero, sub_zero]
    rw [hval, Matrix.trace_smul, trace_e3]
    simp only [↓reduceIte, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, hcurv, ?_⟩
  · rw [hDeq, hQeq]
    simp only [add_mul, e3_mul, Fin.reduceEq, ↓reduceIte, add_zero]
  · intro hcomm
    have hdiff : varQX3 𝕜 * varQY3 𝕜 - varQY3 𝕜 * varQX3 𝕜 =
        -(2 : 𝕜) • e3 𝕜 0 0 + (2 : 𝕜) • e3 𝕜 2 2 := by
      simp only [varQX3, varQY3, mul_neg, neg_mul, mul_add, add_mul, e3_mul,
        ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
      rw [neg_smul, two_smul, two_smul]
      abel
    have h0 : (varQX3 𝕜 * varQY3 𝕜 - varQY3 𝕜 * varQX3 𝕜) 0 0 = 0 := by
      rw [sub_eq_zero.mpr hcomm, Matrix.zero_apply]
    rw [hdiff] at h0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e3,
      Matrix.of_apply, and_self, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero,
      mul_one] at h0
    exact two_ne_zero (neg_eq_zero.mp h0)
  · rw [hcurv]
    exact two_ne_zero

end Witnesses

end InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
