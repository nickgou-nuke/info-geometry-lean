/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.HacklBianchiKahlerGaussian

section KahlerStructureTriple

variable {n : ℕ}

structure KahlerTriple (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℝ
  g : Matrix (Fin n) (Fin n) ℝ
  Ω : Matrix (Fin n) (Fin n) ℝ
  ω : Matrix (Fin n) (Fin n) ℝ
  J : Matrix (Fin n) (Fin n) ℝ
  G_symm : G.transpose = G
  g_symm : g.transpose = g
  Ω_skew : Ω.transpose = -Ω
  ω_skew : ω.transpose = -ω
  Gg : G * g = 1
  gG : g * G = 1
  Ωω : Ω * ω = 1
  ωΩ : ω * Ω = 1
  J_eq_neg_Gω : J = -(G * ω)
  J_eq_Ωg : J = Ω * g
  J_sq : J * J = -1

namespace KahlerTriple

variable (K : KahlerTriple n)

theorem J_inv_eq_neg : K.J * (-K.J) = 1 ∧ (-K.J) * K.J = 1 := by
  constructor
  · rw [mul_neg, K.J_sq, neg_neg]
  · rw [neg_mul, K.J_sq, neg_neg]

theorem J_transpose_eq_ωG : K.J.transpose = K.ω * K.G := by
  rw [K.J_eq_neg_Gω, Matrix.transpose_neg, Matrix.transpose_mul, K.ω_skew, K.G_symm]
  noncomm_ring

theorem J_transpose_eq_neg_gΩ : K.J.transpose = -(K.g * K.Ω) := by
  rw [K.J_eq_Ωg, Matrix.transpose_mul, K.g_symm, K.Ω_skew]
  noncomm_ring

theorem J_transpose_sq : K.J.transpose * K.J.transpose = -1 := by
  rw [← Matrix.transpose_mul, K.J_sq, Matrix.transpose_neg, Matrix.transpose_one]

theorem Ω_mul_J_transpose : K.Ω * K.J.transpose = K.G := by
  rw [K.J_transpose_eq_ωG, ← Matrix.mul_assoc, K.Ωω, one_mul]

theorem neg_J_mul_Ω : -(K.J * K.Ω) = K.G := by
  rw [K.J_eq_neg_Gω]
  calc -((-(K.G * K.ω)) * K.Ω) = K.G * (K.ω * K.Ω) := by noncomm_ring
    _ = K.G := by rw [K.ωΩ, mul_one]

theorem neg_Ω_mul_J_transpose : -(K.Ω * K.J.transpose) = K.J * K.Ω := by
  rw [K.Ω_mul_J_transpose]
  calc -K.G = -(-(K.J * K.Ω)) := by rw [K.neg_J_mul_Ω]
    _ = K.J * K.Ω := neg_neg _

theorem J_mul_Ω_mul_J_transpose : K.J * K.Ω * K.J.transpose = K.Ω := by
  calc K.J * K.Ω * K.J.transpose = K.J * (K.Ω * K.J.transpose) := by noncomm_ring
    _ = K.J * K.G := by rw [K.Ω_mul_J_transpose]
    _ = (K.Ω * K.g) * K.G := by rw [K.J_eq_Ωg]
    _ = K.Ω * (K.g * K.G) := by noncomm_ring
    _ = K.Ω := by rw [K.gG, mul_one]

theorem neg_G_mul_J_transpose : -(K.G * K.J.transpose) = K.J * K.G := by
  rw [K.J_transpose_eq_neg_gΩ]
  calc -(K.G * -(K.g * K.Ω)) = (K.G * K.g) * K.Ω := by noncomm_ring
    _ = K.Ω := by rw [K.Gg, one_mul]
    _ = K.J * (K.Ω * K.J.transpose) := by
          rw [← Matrix.mul_assoc, K.J_mul_Ω_mul_J_transpose]
    _ = K.J * K.G := by rw [K.Ω_mul_J_transpose]

theorem J_mul_G_mul_J_transpose : K.J * K.G * K.J.transpose = K.G := by
  calc K.J * K.G * K.J.transpose = (K.J * K.G) * K.J.transpose := rfl
    _ = (-(K.G * K.J.transpose)) * K.J.transpose := by rw [← K.neg_G_mul_J_transpose]
    _ = -(K.G * (K.J.transpose * K.J.transpose)) := by noncomm_ring
    _ = -(K.G * (-1)) := by rw [K.J_transpose_sq]
    _ = K.G := by noncomm_ring

theorem neg_ω_G_ω_eq_g : -(K.ω * K.G * K.ω) = K.g := by
  calc -(K.ω * K.G * K.ω) = K.ω * (-(K.G * K.ω)) := by noncomm_ring
    _ = K.ω * K.J := by rw [← K.J_eq_neg_Gω]
    _ = (K.ω * K.Ω) * K.g := by rw [K.J_eq_Ωg]; noncomm_ring
    _ = K.g := by rw [K.ωΩ, one_mul]

theorem neg_g_Ω_g_eq_ω : -(K.g * K.Ω * K.g) = K.ω := by
  calc -(K.g * K.Ω * K.g) = -(K.g * K.J) := by rw [K.J_eq_Ωg]; noncomm_ring
    _ = -(K.g * (-(K.G * K.ω))) := by rw [K.J_eq_neg_Gω]
    _ = (K.g * K.G) * K.ω := by noncomm_ring
    _ = K.ω := by rw [K.gG, one_mul]

def IsOrth (M : Matrix (Fin n) (Fin n) ℝ) : Prop := M * K.G * M.transpose = K.G
def IsSymp (M : Matrix (Fin n) (Fin n) ℝ) : Prop := M * K.Ω * M.transpose = K.Ω
def IsCplx (M : Matrix (Fin n) (Fin n) ℝ) : Prop := M * K.J = K.J * M

def IsSo (X : Matrix (Fin n) (Fin n) ℝ) : Prop := X * K.G + K.G * X.transpose = 0
def IsSp (X : Matrix (Fin n) (Fin n) ℝ) : Prop := X * K.Ω + K.Ω * X.transpose = 0

theorem isSp_iff_symm_h (X : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSp X ↔ (K.ω * X).transpose = K.ω * X := by
  unfold IsSp
  constructor
  · intro h
    have h0 : K.ω * (X * K.Ω + K.Ω * X.transpose) * K.ω = 0 := by
      rw [h, mul_zero, zero_mul]
    have h1 : K.ω * X + X.transpose * K.ω = 0 := by
      calc K.ω * X + X.transpose * K.ω
          = K.ω * X * (K.Ω * K.ω) + (K.ω * K.Ω) * X.transpose * K.ω := by
              rw [K.Ωω, K.ωΩ, mul_one, one_mul]
        _ = K.ω * (X * K.Ω + K.Ω * X.transpose) * K.ω := by noncomm_ring
        _ = 0 := h0
    rw [Matrix.transpose_mul, K.ω_skew, mul_neg]
    exact eq_of_sub_eq_zero (by
      calc -(X.transpose * K.ω) - K.ω * X = -(K.ω * X + X.transpose * K.ω) := by noncomm_ring
        _ = 0 := by rw [h1, neg_zero])
  · intro hsym
    rw [Matrix.transpose_mul, K.ω_skew, mul_neg] at hsym
    have h1 : K.ω * X + X.transpose * K.ω = 0 := by
      calc K.ω * X + X.transpose * K.ω
          = -(X.transpose * K.ω) + X.transpose * K.ω := by rw [← hsym]
        _ = 0 := neg_add_cancel _
    calc X * K.Ω + K.Ω * X.transpose
        = (K.Ω * K.ω) * X * K.Ω + K.Ω * X.transpose * (K.ω * K.Ω) := by
            rw [K.Ωω, K.ωΩ, one_mul, mul_one]
      _ = K.Ω * (K.ω * X + X.transpose * K.ω) * K.Ω := by noncomm_ring
      _ = 0 := by rw [h1, mul_zero, zero_mul]

theorem isSo_iff_skew_h (X : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSo X ↔ (K.g * X).transpose = -(K.g * X) := by
  unfold IsSo
  constructor
  · intro h
    have h0 : K.g * (X * K.G + K.G * X.transpose) * K.g = 0 := by
      rw [h, mul_zero, zero_mul]
    have h1 : K.g * X + X.transpose * K.g = 0 := by
      calc K.g * X + X.transpose * K.g
          = K.g * X * (K.G * K.g) + (K.g * K.G) * X.transpose * K.g := by
              rw [K.Gg, K.gG, mul_one, one_mul]
        _ = K.g * (X * K.G + K.G * X.transpose) * K.g := by noncomm_ring
        _ = 0 := h0
    rw [Matrix.transpose_mul, K.g_symm]
    exact eq_neg_of_add_eq_zero_right h1
  · intro hskew
    rw [Matrix.transpose_mul, K.g_symm] at hskew
    have h1 : K.g * X + X.transpose * K.g = 0 := by
      calc K.g * X + X.transpose * K.g
          = K.g * X + -(K.g * X) := by rw [hskew]
        _ = 0 := add_neg_cancel _
    calc X * K.G + K.G * X.transpose
        = (K.G * K.g) * X * K.G + K.G * X.transpose * (K.g * K.G) := by
            rw [K.Gg, K.gG, one_mul, mul_one]
      _ = K.G * (K.g * X + X.transpose * K.g) * K.G := by noncomm_ring
      _ = 0 := by rw [h1, mul_zero, zero_mul]

theorem two_out_of_three_orth_symp
    {M : Matrix (Fin n) (Fin n) ℝ} (hO : K.IsOrth M) (hS : K.IsSymp M) :
    K.IsCplx M := by
  unfold IsCplx
  have hMt : M.transpose * K.ω * M = K.ω := by
    have hL : (K.ω * M) * (K.Ω * M.transpose) = 1 := by
      calc (K.ω * M) * (K.Ω * M.transpose)
          = K.ω * (M * K.Ω * M.transpose) := by noncomm_ring
        _ = K.ω * K.Ω := by rw [hS]
        _ = 1 := K.ωΩ
    have hR : (K.Ω * M.transpose) * (K.ω * M) = 1 :=
      mul_eq_one_comm.mp hL
    calc M.transpose * K.ω * M
        = (1 * M.transpose) * (K.ω * M) := by noncomm_ring
      _ = ((K.ω * K.Ω) * M.transpose) * (K.ω * M) := by rw [K.ωΩ]
      _ = K.ω * ((K.Ω * M.transpose) * (K.ω * M)) := by noncomm_ring
      _ = K.ω := by rw [hR, mul_one]
  calc M * K.J = -(M * K.G * K.ω) := by rw [K.J_eq_neg_Gω]; noncomm_ring
    _ = -(M * K.G * (M.transpose * K.ω * M)) := by rw [hMt]
    _ = -((M * K.G * M.transpose) * K.ω * M) := by noncomm_ring
    _ = -(K.G * K.ω * M) := by rw [hO]
    _ = (-(K.G * K.ω)) * M := by noncomm_ring
    _ = K.J * M := by rw [← K.J_eq_neg_Gω]

theorem two_out_of_three_orth_cplx
    {M : Matrix (Fin n) (Fin n) ℝ} (hO : K.IsOrth M) (hC : K.IsCplx M) :
    K.IsSymp M := by
  unfold IsSymp
  have hω : K.Ω = K.J * K.G := by
    calc K.Ω = K.J * K.Ω * K.J.transpose := K.J_mul_Ω_mul_J_transpose.symm
      _ = K.J * (K.Ω * K.J.transpose) := by noncomm_ring
      _ = K.J * K.G := by rw [K.Ω_mul_J_transpose]
  calc M * K.Ω * M.transpose
      = M * (K.J * K.G) * M.transpose := by rw [hω]
    _ = (M * K.J) * K.G * M.transpose := by noncomm_ring
    _ = (K.J * M) * K.G * M.transpose := by rw [hC]
    _ = K.J * (M * K.G * M.transpose) := by noncomm_ring
    _ = K.J * K.G := by rw [hO]
    _ = K.Ω := hω.symm

theorem two_out_of_three_symp_cplx
    {M : Matrix (Fin n) (Fin n) ℝ} (hS : K.IsSymp M) (hC : K.IsCplx M) :
    K.IsOrth M := by
  unfold IsOrth
  calc M * K.G * M.transpose
      = M * (-(K.J * K.Ω)) * M.transpose := by rw [K.neg_J_mul_Ω]
    _ = -((M * K.J) * K.Ω * M.transpose) := by noncomm_ring
    _ = -((K.J * M) * K.Ω * M.transpose) := by rw [hC]
    _ = -(K.J * (M * K.Ω * M.transpose)) := by noncomm_ring
    _ = -(K.J * K.Ω) := by rw [hS]
    _ = K.G := K.neg_J_mul_Ω

def cartanU (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X - K.J * X * K.J)

def cartanUPerp (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X + K.J * X * K.J)

theorem cartan_split_and_killing_orth (X : Matrix (Fin n) (Fin n) ℝ) :
    K.cartanUPerp X + K.cartanU X = X ∧
    K.cartanU X * K.J = K.J * K.cartanU X ∧
    K.cartanUPerp X * K.J + K.J * K.cartanUPerp X = 0 ∧
    Matrix.trace (K.cartanUPerp X * K.cartanU X) = 0 := by
  have hsum : K.cartanUPerp X + K.cartanU X = X := by
    unfold cartanUPerp cartanU
    rw [← smul_add]
    have : (X + K.J * X * K.J) + (X - K.J * X * K.J) = (2 : ℝ) • X := by
      rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]; abel
    rw [this, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
  have hcomm : K.cartanU X * K.J = K.J * K.cartanU X := by
    unfold cartanU
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc (X - K.J * X * K.J) * K.J
        = X * K.J - K.J * X * (K.J * K.J) := by noncomm_ring
      _ = X * K.J - K.J * X * (-1) := by rw [K.J_sq]
      _ = K.J * X + X * K.J := by noncomm_ring
      _ = -(K.J * K.J) * X * K.J + K.J * X := by rw [K.J_sq]; noncomm_ring
      _ = K.J * (X - K.J * X * K.J) := by noncomm_ring
  have hanti : K.cartanUPerp X * K.J + K.J * K.cartanUPerp X = 0 := by
    unfold cartanUPerp
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have hz : (X + K.J * X * K.J) * K.J + K.J * (X + K.J * X * K.J) = 0 := by
      calc (X + K.J * X * K.J) * K.J + K.J * (X + K.J * X * K.J)
          = X * K.J + K.J * X * (K.J * K.J) + K.J * X + (K.J * K.J) * X * K.J := by
              noncomm_ring
        _ = X * K.J + K.J * X * (-1) + K.J * X + (-1) * X * K.J := by rw [K.J_sq]
        _ = 0 := by noncomm_ring
    rw [hz, smul_zero]
  have horth : Matrix.trace (K.cartanUPerp X * K.cartanU X) = 0 := by
    have htr : Matrix.trace (K.cartanUPerp X * K.cartanU X) =
        -Matrix.trace (K.cartanUPerp X * K.cartanU X) := by
      calc Matrix.trace (K.cartanUPerp X * K.cartanU X)
          = Matrix.trace ((K.cartanUPerp X * K.cartanU X) * (-(K.J * K.J))) := by
              rw [K.J_sq]; simp
        _ = -Matrix.trace (K.J * (K.cartanUPerp X * K.cartanU X * K.J)) := by
              rw [Matrix.mul_neg, Matrix.trace_neg,
                  show K.cartanUPerp X * K.cartanU X * (K.J * K.J) =
                       (K.cartanUPerp X * K.cartanU X * K.J) * K.J by noncomm_ring,
                  Matrix.trace_mul_comm]
        _ = -Matrix.trace ((K.J * K.cartanUPerp X) * (K.cartanU X * K.J)) := by
              congr 2; noncomm_ring
        _ = -Matrix.trace ((-(K.cartanUPerp X * K.J)) * (K.J * K.cartanU X)) := by
              have hJ : K.J * K.cartanUPerp X = -(K.cartanUPerp X * K.J) :=
                eq_neg_of_add_eq_zero_right hanti
              rw [hJ, hcomm]
        _ = Matrix.trace (K.cartanUPerp X * (K.J * K.J) * K.cartanU X) := by
              rw [neg_mul, Matrix.trace_neg, neg_neg]
              congr 1; noncomm_ring
        _ = -Matrix.trace (K.cartanUPerp X * K.cartanU X) := by
              rw [K.J_sq]; simp [Matrix.trace_neg]
    exact eq_zero_of_neg_eq htr.symm
  exact ⟨hsum, hcomm, hanti, horth⟩

end KahlerTriple

end KahlerStructureTriple

section SymmetricSpaceAndRelativeComplex

variable {A : Type*} [Ring A]

theorem symmetric_space_brackets (J X Y : A) :
    (X * J = J * X → Y * J = J * Y → (X * Y - Y * X) * J = J * (X * Y - Y * X)) ∧
    (X * J = J * X → Y * J + J * Y = 0 →
      (X * Y - Y * X) * J + J * (X * Y - Y * X) = 0) ∧
    (X * J + J * X = 0 → Y * J + J * Y = 0 →
      (X * Y - Y * X) * J = J * (X * Y - Y * X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hX hY
    calc (X * Y - Y * X) * J = X * (Y * J) - Y * (X * J) := by noncomm_ring
      _ = X * (J * Y) - Y * (J * X) := by rw [hY, hX]
      _ = (X * J) * Y - (Y * J) * X := by noncomm_ring
      _ = (J * X) * Y - (J * Y) * X := by rw [hX, hY]
      _ = J * (X * Y - Y * X) := by noncomm_ring
  · intro hX hY
    have hYJ : Y * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
    calc (X * Y - Y * X) * J + J * (X * Y - Y * X)
        = X * (Y * J) - Y * (X * J) + J * X * Y - J * Y * X := by noncomm_ring
      _ = X * (-(J * Y)) - Y * (J * X) + J * X * Y - J * Y * X := by rw [hYJ, hX]
      _ = -(X * J) * Y - (Y * J) * X + J * X * Y - J * Y * X := by noncomm_ring
      _ = -(J * X) * Y - (-(J * Y)) * X + J * X * Y - J * Y * X := by rw [hX, hYJ]
      _ = 0 := by noncomm_ring
  · intro hX hY
    have hXJ : X * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
    have hYJ : Y * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
    calc (X * Y - Y * X) * J = X * (Y * J) - Y * (X * J) := by noncomm_ring
      _ = X * (-(J * Y)) - Y * (-(J * X)) := by rw [hYJ, hXJ]
      _ = -(X * J) * Y + (Y * J) * X := by noncomm_ring
      _ = -(-(J * X)) * Y + (-(J * Y)) * X := by rw [hXJ, hYJ]
      _ = J * (X * Y - Y * X) := by noncomm_ring

def relativeJ (J_M J : A) : A := -(J_M * J)

theorem relativeJ_self (J : A) (hJ : J * J = -1) : relativeJ J J = 1 := by
  unfold relativeJ; rw [hJ, neg_neg]

theorem relativeJ_of_TJ_eq_JTinv (J T T_inv : A)
    (hJ : J * J = -1) (hTJ : T * J = J * T_inv) :
    T * J * T_inv = T * T * J ∧ relativeJ (T * J * T_inv) J = T * T := by
  have h1 : T * J * T_inv = T * T * J := by
    calc T * J * T_inv = T * (J * T_inv) := by noncomm_ring
      _ = T * (T * J) := by rw [← hTJ]
      _ = T * T * J := by noncomm_ring
  refine ⟨h1, ?_⟩
  unfold relativeJ
  rw [h1]
  calc -(T * T * J * J) = -(T * T * (J * J)) := by noncomm_ring
    _ = -(T * T * (-1)) := by rw [hJ]
    _ = T * T := by noncomm_ring

theorem relativeJ_cartan_eq_sq (J T T_inv : A)
    (hJ : J * J = -1) (hTJT : T * J * T = J) (hR : T * T_inv = 1) :
    relativeJ (T * J * T_inv) J = T * T := by
  have hTJ : T * J = J * T_inv := by
    calc T * J = (T * J) * (T * T_inv) := by rw [hR, mul_one]
      _ = (T * J * T) * T_inv := by noncomm_ring
      _ = J * T_inv := by rw [hTJT]
  exact (relativeJ_of_TJ_eq_JTinv J T T_inv hJ hTJ).2

theorem relativeJ_anticomm_eq_neg_one (J T T_inv : A)
    (hJ : J * J = -1) (hanti : T * J + J * T = 0) (hR : T * T_inv = 1) :
    T * J * T_inv = -J ∧ relativeJ (T * J * T_inv) J = -1 := by
  have hTJ : T * J = -(J * T) := eq_neg_of_add_eq_zero_left hanti
  have h1 : T * J * T_inv = -J := by
    calc T * J * T_inv = (-(J * T)) * T_inv := by rw [hTJ]
      _ = -(J * (T * T_inv)) := by noncomm_ring
      _ = -J := by rw [hR, mul_one]
  refine ⟨h1, ?_⟩
  unfold relativeJ
  rw [h1, neg_mul, neg_neg, hJ]

theorem stabilizer_action_invariant (M u u_inv M_inv J : A)
    (hU : u * J = J * u) (huR : u * u_inv = 1) :
    (M * u) * J * (u_inv * M_inv) = M * J * M_inv := by
  calc (M * u) * J * (u_inv * M_inv)
      = M * (u * J) * u_inv * M_inv := by noncomm_ring
    _ = M * (J * u) * u_inv * M_inv := by rw [hU]
    _ = M * J * (u * u_inv) * M_inv := by noncomm_ring
    _ = M * J * M_inv := by rw [huR, mul_one]

theorem liouville_lax_preserves_tangent (K J : A) (hJ : J * J = -1) :
    let dJ := K * J - J * K
    J * dJ + dJ * J = 0 := by
  intro dJ
  dsimp [dJ]
  calc J * (K * J - J * K) + (K * J - J * K) * J
      = J * K * J - (J * J) * K + K * (J * J) - J * K * J := by noncomm_ring
    _ = J * K * J - (-1) * K + K * (-1) - J * K * J := by rw [hJ]
    _ = 0 := by noncomm_ring

theorem adiabatic_vacuum_order2_defect (B0 B1 B2 : A)
    (h0 : B0 * B0 = -1)
    (h1 : B0 * B1 + B1 * B0 = 0)
    (h2 : B0 * B2 + B2 * B0 = -(B1 * B1)) :
    (B0 + B1 + B2) * (B0 + B1 + B2) =
      -1 + (B1 * B2 + B2 * B1) + B2 * B2 := by
  calc (B0 + B1 + B2) * (B0 + B1 + B2)
      = B0 * B0 + (B0 * B1 + B1 * B0) + (B0 * B2 + B2 * B0) + B1 * B1 +
        (B1 * B2 + B2 * B1) + B2 * B2 := by noncomm_ring
    _ = -1 + 0 + -(B1 * B1) + B1 * B1 + (B1 * B2 + B2 * B1) + B2 * B2 := by
          rw [h0, h1, h2]
    _ = -1 + (B1 * B2 + B2 * B1) + B2 * B2 := by abel

end SymmetricSpaceAndRelativeComplex

section MixedDualityAndEntanglementEntropy

theorem mixed_spectrum_duality_iff {x : ℝ} (hx : 0 < x) :
    x ≤ 1 ↔ 1 ≤ x⁻¹ := by
  constructor
  · intro h; exact (one_le_inv₀ hx).mpr h
  · intro h; exact (one_le_inv₀ hx).mp h

def fermEntanglement (lam : ℝ) : ℝ :=
  -(((1 + lam) / 2) * Real.log ((1 + lam) / 2) +
    ((1 - lam) / 2) * Real.log ((1 - lam) / 2))

theorem fermEntanglement_even (lam : ℝ) :
    fermEntanglement (-lam) = fermEntanglement lam := by
  unfold fermEntanglement
  have h1 : (1 + -lam) / 2 = (1 - lam) / 2 := by ring
  have h2 : (1 - -lam) / 2 = (1 + lam) / 2 := by ring
  rw [h1, h2, add_comm]

theorem fermEntanglement_zero : fermEntanglement 0 = Real.log 2 := by
  unfold fermEntanglement
  simp only [add_zero, sub_zero]
  rw [Real.log_div one_ne_zero (by linarith : (2 : ℝ) ≠ 0), Real.log_one]
  ring

theorem fermEntanglement_one : fermEntanglement 1 = 0 := by
  unfold fermEntanglement
  simp only [show (1 + 1 : ℝ) / 2 = 1 by ring, show (1 - 1 : ℝ) / 2 = 0 by ring,
    Real.log_one, Real.log_zero, mul_zero, add_zero, neg_zero]

theorem fermEntanglement_le_log_two {lam : ℝ} (hlo : -1 ≤ lam) (hhi : lam ≤ 1) :
    fermEntanglement lam ≤ Real.log 2 := by
  by_cases h1 : lam = 1
  · subst h1; rw [fermEntanglement_one]
    exact le_of_lt (Real.log_pos (by linarith))
  by_cases hm1 : lam = -1
  · subst hm1; rw [fermEntanglement_even, fermEntanglement_one]
    exact le_of_lt (Real.log_pos (by linarith))
  have hlt1 : lam < 1 := lt_of_le_of_ne hhi h1
  have hgt1 : -1 < lam := lt_of_le_of_ne hlo (Ne.symm hm1)
  let x : ℝ := (1 + lam) / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hmx : 0 < 1 - x := by dsimp [x]; linarith
  have h1x : 1 - x = (1 - lam) / 2 := by dsimp [x]; ring
  have b1 : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith))
  have b2 : Real.log (1 / (2 * (1 - x))) ≤ 1 / (2 * (1 - x)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith))
  have log1 : Real.log (1 / (2 * x)) = -(Real.log 2 + Real.log x) := by
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub,
        Real.log_mul (by linarith) (ne_of_gt hx)]
  have log2 : Real.log (1 / (2 * (1 - x))) = -(Real.log 2 + Real.log (1 - x)) := by
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub,
        Real.log_mul (by linarith) (ne_of_gt hmx)]
  rw [log1] at b1
  rw [log2] at b2
  have m1 : x * -(Real.log 2 + Real.log x) ≤ x * (1 / (2 * x) - 1) :=
    mul_le_mul_of_nonneg_left b1 (le_of_lt hx)
  have m2 : (1 - x) * -(Real.log 2 + Real.log (1 - x)) ≤ (1 - x) * (1 / (2 * (1 - x)) - 1) :=
    mul_le_mul_of_nonneg_left b2 (le_of_lt hmx)
  have rhs1 : x * (1 / (2 * x) - 1) = 1 / 2 - x := by field_simp [ne_of_gt hx]
  have rhs2 : (1 - x) * (1 / (2 * (1 - x)) - 1) = 1 / 2 - (1 - x) := by
    field_simp [ne_of_gt hmx]
  rw [rhs1] at m1
  rw [rhs2] at m2
  unfold fermEntanglement
  rw [show (1 + lam) / 2 = x from rfl, ← h1x]
  linarith

theorem fermion_renyi2_identity (r : ℝ) :
    (1 + (Real.cos r ^ 2 - Real.sin r ^ 2) ^ 2) / 2 = Real.cos r ^ 4 + Real.sin r ^ 4 := by
  have h := Real.sin_sq_add_cos_sq r
  have hsq : (Real.sin r ^ 2 + Real.cos r ^ 2) ^ 2 = 1 := by rw [h]; ring
  linarith

theorem boson_renyi2_identity (r : ℝ) :
    Real.cosh r ^ 4 - Real.sinh r ^ 4 = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
  have h : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  calc Real.cosh r ^ 4 - Real.sinh r ^ 4
      = (Real.cosh r ^ 2 - Real.sinh r ^ 2) * (Real.cosh r ^ 2 + Real.sinh r ^ 2) := by ring
    _ = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by rw [h, one_mul]

theorem mixed_mode_coth_tanh_duality (β : ℝ) (hβ : 0 < β) :
    let cothβ : ℝ := Real.cosh β / Real.sinh β
    let tanhβ : ℝ := Real.sinh β / Real.cosh β
    1 < cothβ ∧ 0 < tanhβ ∧ tanhβ < 1 ∧ cothβ * tanhβ = 1 := by
  intro cothβ tanhβ
  have hs : 0 < Real.sinh β := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (neg_lt_self hβ)
    linarith
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  have hsq : Real.cosh β ^ 2 - Real.sinh β ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
  have hslt : Real.sinh β < Real.cosh β := by nlinarith
  refine ⟨?_, div_pos hs hc, ?_, ?_⟩
  · dsimp [cothβ]; exact (one_lt_div hs).mpr hslt
  · dsimp [tanhβ]; exact (div_lt_one hc).mpr hslt
  · dsimp [cothβ, tanhβ]; field_simp [ne_of_gt hs, ne_of_gt hc]

end MixedDualityAndEntanglementEntropy

section StandardTwoByTwoWitness

def stdG2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
def stdΩ2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

def stdKahler2 : KahlerTriple 2 where
  G := stdG2
  g := stdG2
  Ω := stdΩ2
  ω := -stdΩ2
  J := stdΩ2
  G_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdG2]
  g_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdG2]
  Ω_skew := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdΩ2]
  ω_skew := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdΩ2]
  Gg := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdG2, Matrix.mul_apply, Fin.sum_univ_two]
  gG := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdG2, Matrix.mul_apply, Fin.sum_univ_two]
  Ωω := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdΩ2, Matrix.mul_apply, Fin.sum_univ_two]
  ωΩ := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdΩ2, Matrix.mul_apply, Fin.sum_univ_two]
  J_eq_neg_Gω := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdG2, stdΩ2]
  J_eq_Ωg := by ext i j; fin_cases i <;> fin_cases j <;> simp [stdG2, stdΩ2]
  J_sq := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdΩ2, Matrix.mul_apply, Fin.sum_univ_two]

instance : Inhabited (KahlerTriple 2) := ⟨stdKahler2⟩

end StandardTwoByTwoWitness


section GroupsAlgebrasAndTransport

variable {n : ℕ}

namespace KahlerTriple

variable (K : KahlerTriple n)

theorem symp_inv_eq {M : Matrix (Fin n) (Fin n) ℝ} (hS : K.IsSymp M) :
    M * (K.Ω * M.transpose * K.ω) = 1 ∧ (K.Ω * M.transpose * K.ω) * M = 1 := by
  have hR : M * (K.Ω * M.transpose * K.ω) = 1 := by
    calc M * (K.Ω * M.transpose * K.ω)
        = (M * K.Ω * M.transpose) * K.ω := by noncomm_ring
      _ = K.Ω * K.ω := by rw [hS]
      _ = 1 := K.Ωω
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

theorem orth_inv_eq {M : Matrix (Fin n) (Fin n) ℝ} (hO : K.IsOrth M) :
    M * (K.G * M.transpose * K.g) = 1 ∧ (K.G * M.transpose * K.g) * M = 1 := by
  have hR : M * (K.G * M.transpose * K.g) = 1 := by
    calc M * (K.G * M.transpose * K.g)
        = (M * K.G * M.transpose) * K.g := by noncomm_ring
      _ = K.G * K.g := by rw [hO]
      _ = 1 := K.Gg
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

def IsSpAlg (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L * K.Ω + K.Ω * L.transpose = 0

def IsSoAlg (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L * K.G + K.G * L.transpose = 0

theorem spAlg_iff_symm_form (L : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSpAlg L ↔ (K.ω * L).transpose = K.ω * L := by
  constructor
  · intro h
    have hneg : K.Ω * L.transpose = -(L * K.Ω) := eq_neg_of_add_eq_zero_right h
    calc (K.ω * L).transpose
        = L.transpose * K.ω.transpose := Matrix.transpose_mul _ _
      _ = -(L.transpose * K.ω) := by rw [K.ω_skew]; noncomm_ring
      _ = -((K.ω * K.Ω) * L.transpose * K.ω) := by rw [K.ωΩ, one_mul]
      _ = -(K.ω * (K.Ω * L.transpose) * K.ω) := by noncomm_ring
      _ = -(K.ω * (-(L * K.Ω)) * K.ω) := by rw [hneg]
      _ = K.ω * L * (K.Ω * K.ω) := by noncomm_ring
      _ = K.ω * L := by rw [K.Ωω, mul_one]
  · intro hsymm
    unfold IsSpAlg
    have hL : L = K.Ω * (K.ω * L) := by rw [← Matrix.mul_assoc, K.Ωω, one_mul]
    have hLt : L.transpose = -(K.ω * L * K.Ω) := by
      calc L.transpose = (K.Ω * (K.ω * L)).transpose := by rw [← hL]
        _ = (K.ω * L).transpose * K.Ω.transpose := Matrix.transpose_mul _ _
        _ = (K.ω * L) * (-K.Ω) := by rw [hsymm, K.Ω_skew]
        _ = -(K.ω * L * K.Ω) := by noncomm_ring
    calc L * K.Ω + K.Ω * L.transpose
        = L * K.Ω + K.Ω * (-(K.ω * L * K.Ω)) := by rw [hLt]
      _ = L * K.Ω - (K.Ω * K.ω) * L * K.Ω := by noncomm_ring
      _ = 0 := by rw [K.Ωω, one_mul]; noncomm_ring

theorem soAlg_iff_skew_form (L : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSoAlg L ↔ (K.g * L).transpose = -(K.g * L) := by
  constructor
  · intro h
    have hneg : K.G * L.transpose = -(L * K.G) := eq_neg_of_add_eq_zero_right h
    calc (K.g * L).transpose
        = L.transpose * K.g.transpose := Matrix.transpose_mul _ _
      _ = L.transpose * K.g := by rw [K.g_symm]
      _ = (K.g * K.G) * L.transpose * K.g := by rw [K.gG, one_mul]
      _ = K.g * (K.G * L.transpose) * K.g := by noncomm_ring
      _ = K.g * (-(L * K.G)) * K.g := by rw [hneg]
      _ = -(K.g * L * (K.G * K.g)) := by noncomm_ring
      _ = -(K.g * L) := by rw [K.Gg, mul_one]
  · intro hskew
    unfold IsSoAlg
    have hL : L = K.G * (K.g * L) := by rw [← Matrix.mul_assoc, K.Gg, one_mul]
    have hLt : L.transpose = -(K.g * L * K.G) := by
      calc L.transpose = (K.G * (K.g * L)).transpose := by rw [← hL]
        _ = (K.g * L).transpose * K.G.transpose := Matrix.transpose_mul _ _
        _ = (-(K.g * L)) * K.G := by rw [hskew, K.G_symm]
        _ = -(K.g * L * K.G) := by noncomm_ring
    calc L * K.G + K.G * L.transpose
        = L * K.G + K.G * (-(K.g * L * K.G)) := by rw [hLt]
      _ = L * K.G - (K.G * K.g) * L * K.G := by noncomm_ring
      _ = 0 := by rw [K.Gg, one_mul]; noncomm_ring

theorem J_in_groups_and_algebras :
    K.IsOrth K.J ∧ K.IsSymp K.J ∧ K.IsCplx K.J ∧ K.IsSoAlg K.J ∧ K.IsSpAlg K.J := by
  refine ⟨K.J_mul_G_mul_J_transpose, K.J_mul_Ω_mul_J_transpose, rfl, ?_, ?_⟩
  · unfold IsSoAlg
    rw [← K.neg_G_mul_J_transpose]; abel
  · unfold IsSpAlg
    rw [← K.neg_Ω_mul_J_transpose]; abel

def conj (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) : KahlerTriple n where
  G := M * K.G * M.transpose
  g := M_inv.transpose * K.g * M_inv
  Ω := M * K.Ω * M.transpose
  ω := M_inv.transpose * K.ω * M_inv
  J := M * K.J * M_inv
  G_symm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, K.G_symm]
    noncomm_ring
  g_symm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, K.g_symm]
    noncomm_ring
  Ω_skew := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, K.Ω_skew]
    noncomm_ring
  ω_skew := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, K.ω_skew]
    noncomm_ring
  Gg := by
    have hMt : M.transpose * M_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    calc (M * K.G * M.transpose) * (M_inv.transpose * K.g * M_inv)
        = M * K.G * (M.transpose * M_inv.transpose) * K.g * M_inv := by noncomm_ring
      _ = M * (K.G * K.g) * M_inv := by rw [hMt]; noncomm_ring
      _ = M * M_inv := by rw [K.Gg, mul_one]
      _ = 1 := hR
  gG := by
    have hMt : M_inv.transpose * M.transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    calc (M_inv.transpose * K.g * M_inv) * (M * K.G * M.transpose)
        = M_inv.transpose * K.g * (M_inv * M) * K.G * M.transpose := by noncomm_ring
      _ = M_inv.transpose * (K.g * K.G) * M.transpose := by rw [hL]; noncomm_ring
      _ = M_inv.transpose * M.transpose := by rw [K.gG, mul_one]
      _ = 1 := hMt
  Ωω := by
    have hMt : M.transpose * M_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    calc (M * K.Ω * M.transpose) * (M_inv.transpose * K.ω * M_inv)
        = M * K.Ω * (M.transpose * M_inv.transpose) * K.ω * M_inv := by noncomm_ring
      _ = M * (K.Ω * K.ω) * M_inv := by rw [hMt]; noncomm_ring
      _ = M * M_inv := by rw [K.Ωω, mul_one]
      _ = 1 := hR
  ωΩ := by
    have hMt : M_inv.transpose * M.transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    calc (M_inv.transpose * K.ω * M_inv) * (M * K.Ω * M.transpose)
        = M_inv.transpose * K.ω * (M_inv * M) * K.Ω * M.transpose := by noncomm_ring
      _ = M_inv.transpose * (K.ω * K.Ω) * M.transpose := by rw [hL]; noncomm_ring
      _ = M_inv.transpose * M.transpose := by rw [K.ωΩ, mul_one]
      _ = 1 := hMt
  J_eq_neg_Gω := by
    have hMt : M.transpose * M_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    calc M * K.J * M_inv
        = M * (-(K.G * K.ω)) * M_inv := by rw [K.J_eq_neg_Gω]
      _ = -(M * K.G * (M.transpose * M_inv.transpose) * K.ω * M_inv) := by
            rw [hMt]; noncomm_ring
      _ = -((M * K.G * M.transpose) * (M_inv.transpose * K.ω * M_inv)) := by noncomm_ring
  J_eq_Ωg := by
    have hMt : M.transpose * M_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    calc M * K.J * M_inv
        = M * (K.Ω * K.g) * M_inv := by rw [K.J_eq_Ωg]
      _ = M * K.Ω * (M.transpose * M_inv.transpose) * K.g * M_inv := by
            rw [hMt]; noncomm_ring
      _ = (M * K.Ω * M.transpose) * (M_inv.transpose * K.g * M_inv) := by noncomm_ring
  J_sq := by
    calc (M * K.J * M_inv) * (M * K.J * M_inv)
        = M * K.J * (M_inv * M) * K.J * M_inv := by noncomm_ring
      _ = M * (K.J * K.J) * M_inv := by rw [hL]; noncomm_ring
      _ = -(M * M_inv) := by rw [K.J_sq]; noncomm_ring
      _ = -1 := by rw [hR]

theorem conj_Ω_of_symp (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) (hS : K.IsSymp M) :
    (K.conj M M_inv hL hR).Ω = K.Ω := hS

theorem conj_G_of_orth (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) (hO : K.IsOrth M) :
    (K.conj M M_inv hL hR).G = K.G := hO

theorem conj_J_of_cplx (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) (hC : K.IsCplx M) :
    (K.conj M M_inv hL hR).J = K.J := by
  change M * K.J * M_inv = K.J
  rw [hC]
  calc K.J * M * M_inv = K.J * (M * M_inv) := by noncomm_ring
    _ = K.J := by rw [hR, mul_one]

end KahlerTriple

end GroupsAlgebrasAndTransport

section ComplexProjectorsAndTwoPoint

variable {n : ℕ}

def toComplex (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map Complex.ofReal

theorem toComplex_one : toComplex (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toComplex, Matrix.one_apply, h]

theorem toComplex_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    toComplex (A + B) = toComplex A + toComplex B := by
  ext i j; simp [toComplex]

theorem toComplex_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    toComplex (-A) = -toComplex A := by
  ext i j; simp [toComplex]

theorem toComplex_sub (A B : Matrix (Fin n) (Fin n) ℝ) :
    toComplex (A - B) = toComplex A - toComplex B := by
  ext i j; simp [toComplex]

theorem toComplex_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    toComplex (A * B) = toComplex A * toComplex B := by
  ext i j; simp [toComplex, Matrix.mul_apply]

theorem toComplex_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    toComplex A.transpose = (toComplex A).transpose := by
  ext i j; simp [toComplex]

theorem toComplex_trace (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (toComplex A) = Complex.ofReal (Matrix.trace A) := by
  simp [Matrix.trace, Matrix.diag, toComplex, Complex.ofReal_sum]

theorem toComplex_add_I_eq_zero_iff (A B : Matrix (Fin n) (Fin n) ℝ) :
    toComplex A + Complex.I • toComplex B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    constructor <;> ext i j <;>
      have hij := congr_fun (congr_fun h i) j <;>
      simp [toComplex, Complex.ext_iff] at hij ⊢
    · exact hij.1
    · exact hij.2
  · rintro ⟨rfl, rfl⟩
    ext i j; simp [toComplex]

def projPlus (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (1 - Complex.I • toComplex J)

def projMinus (J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (1 + Complex.I • toComplex J)

theorem projPlus_add_projMinus (J : Matrix (Fin n) (Fin n) ℝ) :
    projPlus J + projMinus J = 1 := by
  unfold projPlus projMinus
  rw [← smul_add]
  have h : (1 - Complex.I • toComplex J) + (1 + Complex.I • toComplex J) =
      (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_smul]; abel
  rw [h, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

theorem projPlus_sq {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    projPlus J * projPlus J = projPlus J := by
  unfold projPlus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hinner : (1 - Complex.I • toComplex J) * (1 - Complex.I • toComplex J) =
      (2 : ℂ) • (1 - Complex.I • toComplex J) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, hJc, neg_smul, smul_neg, neg_neg, one_smul]
    rw [two_smul]
    abel
  rw [hinner, smul_smul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) * 2 = 1 / 2 by norm_num]

theorem projMinus_sq {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    projMinus J * projMinus J = projMinus J := by
  unfold projMinus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hinner : (1 + Complex.I • toComplex J) * (1 + Complex.I • toComplex J) =
      (2 : ℂ) • (1 + Complex.I • toComplex J) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, hJc, neg_smul, smul_neg, neg_neg, one_smul]
    rw [two_smul]
    abel
  rw [hinner, smul_smul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) * 2 = 1 / 2 by norm_num]

theorem projPlus_mul_projMinus {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    projPlus J * projMinus J = 0 := by
  unfold projPlus projMinus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hinner : (1 - Complex.I • toComplex J) * (1 + Complex.I • toComplex J) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, hJc, neg_smul, smul_neg, neg_neg, one_smul]
    abel
  rw [hinner, smul_zero, smul_zero]

theorem projMinus_mul_projPlus {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    projMinus J * projPlus J = 0 := by
  unfold projPlus projMinus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hinner : (1 + Complex.I • toComplex J) * (1 - Complex.I • toComplex J) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, hJc, neg_smul, smul_neg, neg_neg, one_smul]
    abel
  rw [hinner, smul_zero, smul_zero]

theorem J_mul_projPlus {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    toComplex J * projPlus J = Complex.I • projPlus J := by
  unfold projPlus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.mul_smul, smul_comm]
  congr 1
  simp only [mul_sub, mul_one, Matrix.mul_smul, hJc, smul_neg, smul_sub, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem J_mul_projMinus {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    toComplex J * projMinus J = -(Complex.I • projMinus J) := by
  unfold projMinus
  have hJc : toComplex J * toComplex J = -1 := by
    rw [← toComplex_mul, hJ, toComplex_neg, toComplex_one]
  rw [Matrix.mul_smul, smul_comm, ← smul_neg]
  congr 1
  simp only [mul_add, mul_one, Matrix.mul_smul, hJc, smul_neg, smul_add, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

def C2 (K : KahlerTriple n) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (toComplex K.G + Complex.I • toComplex K.Ω)

theorem C2_eq_boson_proj (K : KahlerTriple n) :
    (Complex.I / 4 : ℂ) •
      ((1 + Complex.I • toComplex K.J) * toComplex K.Ω *
        (1 - Complex.I • (toComplex K.J).transpose)) = C2 K := by
  have hJΩJt : K.J * K.Ω * K.J.transpose = K.Ω := K.J_mul_Ω_mul_J_transpose
  have hJΩ : K.J * K.Ω = -K.G := by rw [← K.neg_J_mul_Ω, neg_neg]
  have hΩJt : K.Ω * K.J.transpose = K.G := K.Ω_mul_J_transpose
  have h1 : toComplex K.J * toComplex K.Ω * (toComplex K.J).transpose = toComplex K.Ω := by
    rw [← toComplex_transpose, ← toComplex_mul, ← toComplex_mul, hJΩJt]
  have h2 : toComplex K.J * toComplex K.Ω = -toComplex K.G := by
    rw [← toComplex_mul, hJΩ, toComplex_neg]
  have h3 : toComplex K.Ω * (toComplex K.J).transpose = toComplex K.G := by
    rw [← toComplex_transpose, ← toComplex_mul, hΩJt]
  have hexp : (1 + Complex.I • toComplex K.J) * toComplex K.Ω *
      (1 - Complex.I • (toComplex K.J).transpose) =
      (2 : ℂ) • (toComplex K.Ω - Complex.I • toComplex K.G) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, h2, h3, Complex.I_mul_I, neg_smul, smul_neg, one_smul, show (2 : ℂ) = 1 + 1 by ring,
      add_smul, one_smul]
    abel
  rw [hexp, smul_smul, show (Complex.I / 4 : ℂ) * 2 = Complex.I / 2 by ring]
  unfold C2
  have hcoef : (Complex.I / 2 : ℂ) * Complex.I = -(1 / 2 : ℂ) := by
    calc (Complex.I / 2 : ℂ) * Complex.I = (Complex.I * Complex.I) / 2 := by ring
      _ = -1 / 2 := by rw [Complex.I_mul_I]
      _ = -(1 / 2 : ℂ) := by ring
  have hcoef2 : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
  rw [smul_sub, smul_smul, hcoef, neg_smul, sub_neg_eq_add, add_comm, smul_add, smul_smul, hcoef2]

theorem C2_eq_fermion_proj (K : KahlerTriple n) :
    (1 / 4 : ℂ) •
      ((1 + Complex.I • toComplex K.J) * toComplex K.G *
        (1 - Complex.I • (toComplex K.J).transpose)) = C2 K := by
  have hJGJt : K.J * K.G * K.J.transpose = K.G := K.J_mul_G_mul_J_transpose
  have hJG : K.J * K.G = K.Ω := by
    calc K.J * K.G = K.J * (-(K.J * K.Ω)) := by rw [K.neg_J_mul_Ω]
      _ = -((K.J * K.J) * K.Ω) := by noncomm_ring
      _ = K.Ω := by rw [K.J_sq]; noncomm_ring
  have hGJt : K.G * K.J.transpose = -K.Ω := by
    rw [← neg_neg (K.G * K.J.transpose), K.neg_G_mul_J_transpose, hJG]
  have h1 : toComplex K.J * toComplex K.G * (toComplex K.J).transpose = toComplex K.G := by
    rw [← toComplex_transpose, ← toComplex_mul, ← toComplex_mul, hJGJt]
  have h2 : toComplex K.J * toComplex K.G = toComplex K.Ω := by
    rw [← toComplex_mul, hJG]
  have h3 : toComplex K.G * (toComplex K.J).transpose = -toComplex K.Ω := by
    rw [← toComplex_transpose, ← toComplex_mul, hGJt, toComplex_neg]
  have hexp : (1 + Complex.I • toComplex K.J) * toComplex K.G *
      (1 - Complex.I • (toComplex K.J).transpose) =
      (2 : ℂ) • (toComplex K.G + Complex.I • toComplex K.Ω) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, h2, h3, Complex.I_mul_I, neg_smul, smul_neg, one_smul, show (2 : ℂ) = 1 + 1 by ring,
      add_smul, one_smul]
    abel
  rw [hexp, smul_smul, show (1 / 4 : ℂ) * 2 = 1 / 2 by ring]
  rfl

theorem projPlus_mul_C2_eq_zero (K : KahlerTriple n) :
    projPlus K.J * C2 K = 0 := by
  unfold projPlus C2
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hJΩ : toComplex K.J * toComplex K.Ω = -toComplex K.G := by
    rw [← toComplex_mul, show K.J * K.Ω = -K.G by rw [← K.neg_J_mul_Ω, neg_neg], toComplex_neg]
  have hJG : toComplex K.J * toComplex K.G = toComplex K.Ω := by
    have : K.J * K.G = K.Ω := by
      calc K.J * K.G = K.J * (-(K.J * K.Ω)) := by rw [K.neg_J_mul_Ω]
        _ = -((K.J * K.J) * K.Ω) := by noncomm_ring
        _ = K.Ω := by rw [K.J_sq]; noncomm_ring
    rw [← toComplex_mul, this]
  have h0 : (1 - Complex.I • toComplex K.J) * (toComplex K.G + Complex.I • toComplex K.Ω) = 0 := by
    simp only [sub_mul, mul_add, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hJG, hJΩ, Complex.I_mul_I, neg_smul, smul_neg, neg_neg, one_smul]
    abel
  rw [h0, smul_zero, smul_zero]

theorem covariant_two_point_iff_kahler_compat (G Ω J : Matrix (Fin n) (Fin n) ℝ) :
    (1 - Complex.I • toComplex J) * (toComplex G + Complex.I • toComplex Ω) = 0 ↔
      G + J * Ω = 0 ∧ Ω - J * G = 0 := by
  have hsplit : (1 - Complex.I • toComplex J) * (toComplex G + Complex.I • toComplex Ω) =
      toComplex (G + J * Ω) + Complex.I • toComplex (Ω - J * G) := by
    simp only [sub_mul, mul_add, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul, ← toComplex_mul, toComplex_add, toComplex_sub, smul_sub]
    abel
  rw [hsplit, toComplex_add_I_eq_zero_iff]

theorem compat_implies_J_sq_add_one_G {G Ω J : Matrix (Fin n) (Fin n) ℝ}
    (h1 : G + J * Ω = 0) (h2 : Ω - J * G = 0) :
    (1 + J * J) * G = 0 := by
  have hΩ : Ω = J * G := sub_eq_zero.mp h2
  calc (1 + J * J) * G = G + J * (J * G) := by noncomm_ring
    _ = G + J * Ω := by rw [← hΩ]
    _ = 0 := h1

end ComplexProjectorsAndTwoPoint

section NumberOperatorAndHilbertSchmidt

variable {n : ℕ}

theorem trace_symm_mul_skew {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = A) (hB : B.transpose = -B) :
    Matrix.trace (A * B) = 0 := by
  have h : Matrix.trace (A * B) = -Matrix.trace (A * B) := by
    calc Matrix.trace (A * B)
        = Matrix.trace ((A * B).transpose) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (B.transpose * A.transpose) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-B) * A) := by rw [hB, hA]
      _ = -Matrix.trace (B * A) := by rw [neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (A * B) := by rw [Matrix.trace_mul_comm]
  exact eq_zero_of_neg_eq h.symm

def numberPairing (K Ktilde : KahlerTriple n) : ℂ :=
  (1 / 4 : ℂ) • Matrix.trace
    ((toComplex K.g - Complex.I • toComplex K.ω) *
      (toComplex Ktilde.G + Complex.I • toComplex Ktilde.Ω).transpose)

theorem numberPairing_eq_real_trace (K Ktilde : KahlerTriple n) :
    numberPairing K Ktilde =
      ((1 / 4 : ℝ) * Matrix.trace (K.g * Ktilde.G - K.ω * Ktilde.Ω) : ℂ) := by
  have hBt : (toComplex Ktilde.G + Complex.I • toComplex Ktilde.Ω).transpose =
      toComplex Ktilde.G - Complex.I • toComplex Ktilde.Ω := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, ← toComplex_transpose, ← toComplex_transpose,
        Ktilde.G_symm, Ktilde.Ω_skew, toComplex_neg, smul_neg, ← sub_eq_add_neg]
  have hprod : (toComplex K.g - Complex.I • toComplex K.ω) *
      (toComplex Ktilde.G + Complex.I • toComplex Ktilde.Ω).transpose =
      toComplex (K.g * Ktilde.G - K.ω * Ktilde.Ω) -
        Complex.I • toComplex (K.g * Ktilde.Ω + K.ω * Ktilde.G) := by
    rw [hBt]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, ← toComplex_mul, toComplex_sub, toComplex_add, smul_add]
    abel
  have him1 : Matrix.trace (K.g * Ktilde.Ω) = 0 :=
    trace_symm_mul_skew K.g_symm Ktilde.Ω_skew
  have him2 : Matrix.trace (K.ω * Ktilde.G) = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_symm_mul_skew Ktilde.G_symm K.ω_skew
  have him : Matrix.trace (K.g * Ktilde.Ω + K.ω * Ktilde.G) = 0 := by
    rw [Matrix.trace_add, him1, him2, add_zero]
  unfold numberPairing
  rw [hprod, Matrix.trace_sub, Matrix.trace_smul, toComplex_trace, toComplex_trace, him]
  simp [smul_eq_mul]

theorem boson_numberPairing (K Ktilde : KahlerTriple n) (hΩ : Ktilde.Ω = K.Ω) :
    numberPairing K Ktilde =
      Complex.ofReal (-(1 / 4 : ℝ) * Matrix.trace (1 - relativeJ Ktilde.J K.J)) := by
  rw [numberPairing_eq_real_trace]
  have hg : K.g = K.ω * K.J := by
    rw [K.J_eq_Ωg, ← Matrix.mul_assoc, K.ωΩ, one_mul]
  have hGt : Ktilde.G = -(Ktilde.J * Ktilde.Ω) := Ktilde.neg_J_mul_Ω.symm
  have h1 : Matrix.trace (K.g * Ktilde.G) = Matrix.trace (relativeJ Ktilde.J K.J) := by
    rw [hg, hGt, hΩ]
    calc Matrix.trace ((K.ω * K.J) * (-(Ktilde.J * K.Ω)))
        = -Matrix.trace ((K.ω * (K.J * Ktilde.J)) * K.Ω) := by
            rw [Matrix.mul_neg, Matrix.trace_neg]; congr 2; noncomm_ring
      _ = -Matrix.trace (K.Ω * (K.ω * (K.J * Ktilde.J))) := by
            rw [Matrix.trace_mul_comm]
      _ = -Matrix.trace (K.J * Ktilde.J) := by
            rw [← Matrix.mul_assoc, K.Ωω, one_mul]
      _ = Matrix.trace (-(K.J * Ktilde.J)) := by rw [Matrix.trace_neg]
      _ = Matrix.trace (-(Ktilde.J * K.J)) := by
            rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
      _ = Matrix.trace (relativeJ Ktilde.J K.J) := rfl
  have h2 : Matrix.trace (K.ω * Ktilde.Ω) = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hΩ, K.ωΩ]
  rw [Matrix.trace_sub, h1, h2]
  have hsub : Matrix.trace (relativeJ Ktilde.J K.J) -
      Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) =
      -Matrix.trace (1 - relativeJ Ktilde.J K.J) := by
    rw [Matrix.trace_sub]; ring
  rw [hsub]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

theorem fermion_numberPairing (K Ktilde : KahlerTriple n) (hG : Ktilde.G = K.G) :
    numberPairing K Ktilde =
      Complex.ofReal ((1 / 4 : ℝ) * Matrix.trace (1 - relativeJ Ktilde.J K.J)) := by
  rw [numberPairing_eq_real_trace]
  have hω : K.ω = -(K.g * K.J) := by
    rw [K.J_eq_neg_Gω, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, K.gG, one_mul]
  have hΩt : Ktilde.Ω = Ktilde.J * Ktilde.G := by
    calc Ktilde.Ω = -(Ktilde.J * Ktilde.J) * Ktilde.Ω := by rw [Ktilde.J_sq, neg_neg, one_mul]
      _ = Ktilde.J * (-(Ktilde.J * Ktilde.Ω)) := by noncomm_ring
      _ = Ktilde.J * Ktilde.G := by rw [Ktilde.neg_J_mul_Ω]
  have h1 : Matrix.trace (K.g * Ktilde.G) = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hG, K.gG]
  have h2 : Matrix.trace (K.ω * Ktilde.Ω) = Matrix.trace (relativeJ Ktilde.J K.J) := by
    rw [hω, hΩt, hG]
    calc Matrix.trace ((-(K.g * K.J)) * (Ktilde.J * K.G))
        = -Matrix.trace ((K.g * (K.J * Ktilde.J)) * K.G) := by
            rw [neg_mul, Matrix.trace_neg]; congr 2; noncomm_ring
      _ = -Matrix.trace (K.G * (K.g * (K.J * Ktilde.J))) := by
            rw [Matrix.trace_mul_comm]
      _ = -Matrix.trace (K.J * Ktilde.J) := by
            rw [← Matrix.mul_assoc, K.Gg, one_mul]
      _ = Matrix.trace (-(K.J * Ktilde.J)) := by rw [Matrix.trace_neg]
      _ = Matrix.trace (-(Ktilde.J * K.J)) := by
            rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
      _ = Matrix.trace (relativeJ Ktilde.J K.J) := rfl
  rw [Matrix.trace_sub, h1, h2, ← Matrix.trace_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

def hsNormSq (K : KahlerTriple n) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (L * K.G * L.transpose * K.g)

theorem fermion_hsNormSq_eq (K : KahlerTriple n) (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) (hO : K.IsOrth M) :
    (1 / 8 : ℝ) * hsNormSq K (M * K.J - K.J * M) =
      (1 / 4 : ℝ) * Matrix.trace (1 - relativeJ (M * K.J * M_inv) K.J) := by
  let Ktilde := K.conj M M_inv hL hR
  let J_M := M * K.J * M_inv
  let Δ := relativeJ J_M K.J
  let Δinv := relativeJ K.J J_M
  have hKtildeG : Ktilde.G = K.G := K.conj_G_of_orth M M_inv hL hR hO
  have hJMsq : J_M * J_M = -1 := Ktilde.J_sq
  have hm : M * K.J - K.J * M = (J_M - K.J) * M := by
    calc M * K.J - K.J * M
        = M * K.J * (M_inv * M) - K.J * M := by rw [hL, mul_one]
      _ = (J_M - K.J) * M := by dsimp [J_M]; noncomm_ring
  have hGJM : K.G * J_M.transpose * K.g = -J_M := by
    have hneg : -(Ktilde.G * Ktilde.J.transpose) = Ktilde.J * Ktilde.G :=
      Ktilde.neg_G_mul_J_transpose
    rw [hKtildeG] at hneg
    change -(K.G * J_M.transpose) = J_M * K.G at hneg
    calc K.G * J_M.transpose * K.g = (-( -(K.G * J_M.transpose) )) * K.g := by noncomm_ring
      _ = (-(J_M * K.G)) * K.g := by rw [hneg]
      _ = -(J_M * (K.G * K.g)) := by noncomm_ring
      _ = -J_M := by rw [K.Gg, mul_one]
  have hGKJ : K.G * K.J.transpose * K.g = -K.J := by
    calc K.G * K.J.transpose * K.g = (-( -(K.G * K.J.transpose) )) * K.g := by noncomm_ring
      _ = (-(K.J * K.G)) * K.g := by rw [K.neg_G_mul_J_transpose]
      _ = -(K.J * (K.G * K.g)) := by noncomm_ring
      _ = -K.J := by rw [K.Gg, mul_one]
  have hexp : (M * K.J - K.J * M) * K.G * (M * K.J - K.J * M).transpose * K.g =
      (1 : Matrix (Fin n) (Fin n) ℝ) + 1 - Δ - Δinv := by
    calc (M * K.J - K.J * M) * K.G * (M * K.J - K.J * M).transpose * K.g
        = (J_M - K.J) * (M * K.G * M.transpose) * (J_M.transpose - K.J.transpose) * K.g := by
            rw [hm, Matrix.transpose_mul, Matrix.transpose_sub]; noncomm_ring
      _ = (J_M - K.J) * (K.G * J_M.transpose * K.g - K.G * K.J.transpose * K.g) := by
            rw [hO]; noncomm_ring
      _ = (J_M - K.J) * (-J_M - (-K.J)) := by rw [hGJM, hGKJ]
      _ = -(J_M * J_M) + J_M * K.J + K.J * J_M - K.J * K.J := by noncomm_ring
      _ = 1 + 1 - Δ - Δinv := by
            rw [hJMsq, K.J_sq]
            change -(-1) + J_M * K.J + K.J * J_M - (-1) = 1 + 1 - -(J_M * K.J) - -(K.J * J_M)
            noncomm_ring
  have htr_inv : Matrix.trace Δinv = Matrix.trace Δ := by
    change Matrix.trace (-(K.J * J_M)) = Matrix.trace (-(J_M * K.J))
    rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  unfold hsNormSq
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr_inv]
  change (1 / 8 : ℝ) * (Matrix.trace 1 + Matrix.trace 1 - Matrix.trace Δ - Matrix.trace Δ) =
    (1 / 4 : ℝ) * Matrix.trace (1 - Δ)
  rw [Matrix.trace_sub]
  ring

theorem boson_hsNormSq_eq (K : KahlerTriple n) (M M_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1) (hS : K.IsSymp M) :
    (1 / 8 : ℝ) * hsNormSq K (M * K.J - K.J * M) =
      -(1 / 4 : ℝ) * Matrix.trace (1 - relativeJ (M * K.J * M_inv) K.J) := by
  let Ktilde := K.conj M M_inv hL hR
  let J_M := M * K.J * M_inv
  let Δ := relativeJ J_M K.J
  let Δinv := relativeJ K.J J_M
  have hKtildeΩ : Ktilde.Ω = K.Ω := K.conj_Ω_of_symp M M_inv hL hR hS
  have hJMsq : J_M * J_M = -1 := Ktilde.J_sq
  have hm : M * K.J - K.J * M = (J_M - K.J) * M := by
    calc M * K.J - K.J * M
        = M * K.J * (M_inv * M) - K.J * M := by rw [hL, mul_one]
      _ = (J_M - K.J) * M := by dsimp [J_M]; noncomm_ring
  have hGtJMt : Ktilde.G * J_M.transpose = -(J_M * Ktilde.G) := by
    have hneg : -(Ktilde.G * Ktilde.J.transpose) = Ktilde.J * Ktilde.G :=
      Ktilde.neg_G_mul_J_transpose
    change -(Ktilde.G * J_M.transpose) = J_M * Ktilde.G at hneg
    calc Ktilde.G * J_M.transpose = -(-(Ktilde.G * J_M.transpose)) := (neg_neg _).symm
      _ = -(J_M * Ktilde.G) := by rw [hneg]
  have hGtKJt : Ktilde.G * K.J.transpose = -(J_M * K.G) := by
    have hGt : Ktilde.G = -(J_M * K.Ω) := by
      rw [← hKtildeΩ]; exact Ktilde.neg_J_mul_Ω.symm
    calc Ktilde.G * K.J.transpose = (-(J_M * K.Ω)) * (K.ω * K.G) := by
            rw [hGt, K.J_transpose_eq_ωG]
      _ = -(J_M * (K.Ω * K.ω) * K.G) := by noncomm_ring
      _ = -(J_M * K.G) := by rw [K.Ωω, mul_one]
  have hGtg : Ktilde.G * K.g = Δ := by
    have hGt : Ktilde.G = -(J_M * K.Ω) := by
      rw [← hKtildeΩ]; exact Ktilde.neg_J_mul_Ω.symm
    have hg : K.g = K.ω * K.J := by
      rw [K.J_eq_Ωg, ← Matrix.mul_assoc, K.ωΩ, one_mul]
    calc Ktilde.G * K.g = (-(J_M * K.Ω)) * (K.ω * K.J) := by rw [hGt, hg]
      _ = -(J_M * (K.Ω * K.ω) * K.J) := by noncomm_ring
      _ = -(J_M * K.J) := by rw [K.Ωω, mul_one]
  have hΔmul : Δinv * Δ = 1 := by
    change (-(K.J * J_M)) * (-(J_M * K.J)) = 1
    calc (-(K.J * J_M)) * (-(J_M * K.J))
        = K.J * (J_M * J_M) * K.J := by noncomm_ring
      _ = -(K.J * K.J) := by rw [hJMsq]; noncomm_ring
      _ = 1 := by rw [K.J_sq, neg_neg]
  have hexp : (M * K.J - K.J * M) * K.G * (M * K.J - K.J * M).transpose * K.g =
      Δinv + Δ - 1 - 1 := by
    calc (M * K.J - K.J * M) * K.G * (M * K.J - K.J * M).transpose * K.g
        = (J_M - K.J) * (M * K.G * M.transpose) * (J_M.transpose - K.J.transpose) * K.g := by
            rw [hm, Matrix.transpose_mul, Matrix.transpose_sub]; noncomm_ring
      _ = (J_M - K.J) * (Ktilde.G * J_M.transpose - Ktilde.G * K.J.transpose) * K.g := by
            change (J_M - K.J) * Ktilde.G * (J_M.transpose - K.J.transpose) * K.g = _
            noncomm_ring
      _ = (J_M - K.J) * (-(J_M * Ktilde.G) + J_M * K.G) * K.g := by
            rw [hGtJMt, hGtKJt]; noncomm_ring
      _ = (J_M - K.J) * J_M * (K.G * K.g - Ktilde.G * K.g) := by noncomm_ring
      _ = (J_M * J_M - K.J * J_M) * (1 - Δ) := by
            rw [K.Gg, hGtg]; noncomm_ring
      _ = (-1 + Δinv) * (1 - Δ) := by
            rw [hJMsq]; dsimp [Δinv]; unfold relativeJ
            rw [show -(K.J * J_M) = -(K.J * J_M) from rfl]; noncomm_ring
      _ = Δinv - Δinv * Δ - 1 + Δ := by noncomm_ring
      _ = Δinv + Δ - 1 - 1 := by rw [hΔmul]; noncomm_ring
  have htr_inv : Matrix.trace Δinv = Matrix.trace Δ := by
    change Matrix.trace (-(K.J * J_M)) = Matrix.trace (-(J_M * K.J))
    rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  unfold hsNormSq
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr_inv]
  change (1 / 8 : ℝ) * (Matrix.trace Δ + Matrix.trace Δ - Matrix.trace 1 - Matrix.trace 1) =
    -(1 / 4 : ℝ) * Matrix.trace (1 - Δ)
  rw [Matrix.trace_sub]
  ring

end NumberOperatorAndHilbertSchmidt

section QuadraticHamiltoniansAndGroundState

variable {n : ℕ}

def bosonHamGen (K : KahlerTriple n) (h : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (K.Ω * (h + h.transpose))

def fermionHamGen (K : KahlerTriple n) (h : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (K.G * (h - h.transpose))

theorem bosonHamGen_in_spAlg (K : KahlerTriple n) (h : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSpAlg (bosonHamGen K h) := by
  rw [K.spAlg_iff_symm_form]
  unfold bosonHamGen
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, K.ωΩ, one_mul, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem fermionHamGen_in_soAlg (K : KahlerTriple n) (h : Matrix (Fin n) (Fin n) ℝ) :
    K.IsSoAlg (fermionHamGen K h) := by
  rw [K.soAlg_iff_skew_form]
  unfold fermionHamGen
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, K.gG, one_mul, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg]
  congr 1; abel

theorem groundStateJ_properties {A : Type*} [Ring A]
    (K_ham K_abs K_abs_inv : A)
    (hinvL : K_abs_inv * K_abs = 1) (hinvR : K_abs * K_abs_inv = 1)
    (hcomm : K_ham * K_abs = K_abs * K_ham)
    (hsq : K_abs * K_abs = -(K_ham * K_ham)) :
    let J0 := K_abs_inv * K_ham
    J0 * J0 = -1 ∧ K_ham * J0 = J0 * K_ham ∧ -(K_ham * J0) = K_abs := by
  intro J0
  have hcomm_inv : K_ham * K_abs_inv = K_abs_inv * K_ham := by
    calc K_ham * K_abs_inv
        = (K_abs_inv * K_abs) * K_ham * K_abs_inv := by rw [hinvL, one_mul]
      _ = K_abs_inv * (K_abs * K_ham) * K_abs_inv := by noncomm_ring
      _ = K_abs_inv * (K_ham * K_abs) * K_abs_inv := by rw [← hcomm]
      _ = K_abs_inv * K_ham * (K_abs * K_abs_inv) := by noncomm_ring
      _ = K_abs_inv * K_ham := by rw [hinvR, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · calc J0 * J0 = (K_abs_inv * K_ham) * (K_abs_inv * K_ham) := rfl
      _ = K_abs_inv * (K_ham * K_abs_inv) * K_ham := by noncomm_ring
      _ = K_abs_inv * (K_abs_inv * K_ham) * K_ham := by rw [hcomm_inv]
      _ = K_abs_inv * K_abs_inv * (K_ham * K_ham) := by noncomm_ring
      _ = K_abs_inv * K_abs_inv * (-(K_abs * K_abs)) := by
            have hK2 : K_ham * K_ham = -(K_abs * K_abs) := by
              rw [hsq, neg_neg]
            rw [hK2]
      _ = -(K_abs_inv * (K_abs_inv * K_abs) * K_abs) := by noncomm_ring
      _ = -1 := by simp only [hinvL, mul_one]
  · calc K_ham * J0 = K_ham * (K_abs_inv * K_ham) := rfl
      _ = (K_ham * K_abs_inv) * K_ham := by noncomm_ring
      _ = (K_abs_inv * K_ham) * K_ham := by rw [hcomm_inv]
      _ = J0 * K_ham := rfl
  · calc -(K_ham * J0) = -(K_ham * (K_abs_inv * K_ham)) := rfl
      _ = -((K_ham * K_abs_inv) * K_ham) := by noncomm_ring
      _ = -(K_abs_inv * (K_ham * K_ham)) := by rw [hcomm_inv]; noncomm_ring
      _ = -(K_abs_inv * (-(K_abs * K_abs))) := by
            have hK2 : K_ham * K_ham = -(K_abs * K_abs) := by
              rw [hsq, neg_neg]
            rw [hK2]
      _ = (K_abs_inv * K_abs) * K_abs := by noncomm_ring
      _ = K_abs := by rw [hinvL, one_mul]

theorem boson_ground_shift_stationary (K : KahlerTriple n)
    (h h_inv : Matrix (Fin n) (Fin n) ℝ) (f : Matrix (Fin n) (Fin 1) ℝ)
    (hh : h * h_inv = 1) :
    (K.Ω * h) * (-(h_inv * f)) + K.Ω * f = 0 := by
  rw [Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc h h_inv f, hh, Matrix.one_mul,
      neg_add_cancel]

theorem vacuum_subtraction_trace (K_ham J J0 : Matrix (Fin n) (Fin n) ℝ) :
    (-(1 / 4 : ℝ) * Matrix.trace (K_ham * J)) -
      (-(1 / 4 : ℝ) * Matrix.trace (K_ham * J0)) =
      -(1 / 4 : ℝ) * Matrix.trace (K_ham * (J - J0)) := by
  rw [mul_sub, Matrix.trace_sub]; ring

end QuadraticHamiltoniansAndGroundState

section MixedStatesAndBosonEntanglement

theorem mixed_duality_inv {A : Type*} [Ring A] [Algebra ℝ A]
    (J0 : A) (hJ0 : J0 * J0 = -1) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • J0) * (-(lam⁻¹ • J0)) = 1 ∧ (-(lam⁻¹ • J0)) * (lam • J0) = 1 := by
  constructor
  · rw [mul_neg, smul_mul_smul_comm, mul_inv_cancel₀ hlam, one_smul, hJ0, neg_neg]
  · rw [neg_mul, smul_mul_smul_comm, inv_mul_cancel₀ hlam, one_smul, hJ0, neg_neg]

theorem mixed_boson_J_sq_bound (β : ℝ) (hsinh : Real.sinh β ≠ 0) :
    let J := (Real.cosh β / Real.sinh β) • stdΩ2
    J * J = -(((Real.cosh β / Real.sinh β) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      1 ≤ (Real.cosh β / Real.sinh β) ^ 2 := by
  intro J
  have hJsq : stdΩ2 * stdΩ2 = -1 := stdKahler2.J_sq
  constructor
  · dsimp [J]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJsq, smul_neg, sq]
  · have hcs : Real.cosh β ^ 2 - Real.sinh β ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
    have hdiff : (Real.cosh β / Real.sinh β) ^ 2 - 1 = 1 / Real.sinh β ^ 2 := by
      field_simp [hsinh]
      exact hcs
    have hpos : 0 ≤ 1 / Real.sinh β ^ 2 := by positivity
    exact sub_nonneg.mp (hdiff.symm ▸ hpos)

theorem mixed_fermion_J_sq_bound (β : ℝ) :
    let J := (Real.sinh β / Real.cosh β) • stdΩ2
    J * J = -(((Real.sinh β / Real.cosh β) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (Real.sinh β / Real.cosh β) ^ 2 ≤ 1 := by
  intro J
  have hJsq : stdΩ2 * stdΩ2 = -1 := stdKahler2.J_sq
  have hcs : Real.cosh β ^ 2 - Real.sinh β ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
  have hcosh_eq : Real.cosh β ^ 2 = 1 + Real.sinh β ^ 2 := eq_add_of_sub_eq hcs
  have hcosh_sq : 1 ≤ Real.cosh β ^ 2 := by
    rw [hcosh_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hcosh_ne : Real.cosh β ≠ 0 := by
    intro h; rw [h] at hcosh_sq; norm_num at hcosh_sq
  constructor
  · dsimp [J]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJsq, smul_neg, sq]
  · have hdiff : 1 - (Real.sinh β / Real.cosh β) ^ 2 = 1 / Real.cosh β ^ 2 := by
      field_simp [hcosh_ne]
      exact hcs
    have hpos : 0 ≤ 1 / Real.cosh β ^ 2 := by positivity
    exact sub_nonneg.mp (hdiff.symm ▸ hpos)

def bosonEntanglement (r : ℝ) : ℝ :=
  Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) - Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)

theorem bosonEntanglement_zero : bosonEntanglement 0 = 0 := by
  unfold bosonEntanglement
  simp

theorem bosonEntanglement_nonneg (r : ℝ) : 0 ≤ bosonEntanglement r := by
  unfold bosonEntanglement
  by_cases hs : Real.sinh r = 0
  · have hcs : Real.cosh r ^ 2 = 1 := by
      have := Real.cosh_sq_sub_sinh_sq r
      rw [hs] at this; linarith
    rw [hs, hcs]
    simp
  · let u := Real.sinh r ^ 2
    have hu_pos : 0 < u := sq_pos_of_ne_zero hs
    have hcs : Real.cosh r ^ 2 = 1 + u := by
      have := Real.cosh_sq_sub_sinh_sq r
      dsimp [u]; linarith
    rw [hcs]
    have hlog1 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hge1 : 1 ≤ (1 + u) / u := by
      rw [le_div_iff₀ hu_pos]; linarith
    have hlog2 : 0 ≤ Real.log ((1 + u) / u) := Real.log_nonneg hge1
    have hdiv : Real.log ((1 + u) / u) = Real.log (1 + u) - Real.log u :=
      Real.log_div (by linarith) (ne_of_gt hu_pos)
    have hid : (1 + u) * Real.log (1 + u) - u * Real.log u =
        Real.log (1 + u) + u * Real.log ((1 + u) / u) := by
      rw [hdiv]; ring
    rw [hid]
    have hprod : 0 ≤ u * Real.log ((1 + u) / u) :=
      mul_nonneg (le_of_lt hu_pos) hlog2
    linarith

end MixedStatesAndBosonEntanglement

section FermionicPauliBarrier

variable {n : ℕ}

/-- Mixed fermionic 1-body density matrix `R = (1 + i J) / 2` from the Hackl–Bianchi
    covariance / complex-structure generator `J`. -/
def fermionicDensityFromJ (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / 2 : ℂ)) • (1 + Complex.I • J)

/-- **Pauli-Barrier / Hackl–Bianchi Normalization Correspondence:**
    `R * (1 - R) = (1 + J^2) / 4`. Diverges at the pure-state boundary `J^2 = -1` (`R^2 = R`)
    and equals `(1/4) • 1` at the maximally mixed center `J = 0` (`R = (1/2) • 1`). -/
theorem fermionicBarrierArg_eq (J : Matrix (Fin n) (Fin n) ℂ) :
    let R := fermionicDensityFromJ J
    R * (1 - R) = ((1 / 4 : ℂ)) • (1 + J * J) := by
  intro R
  have h1m : 1 - R = ((1 / 2 : ℂ)) • (1 - Complex.I • J) := by
    dsimp [R, fermionicDensityFromJ]
    rw [smul_add, smul_sub, sub_add_eq_sub_sub]
    have hhalf : (1 : Matrix (Fin n) (Fin n) ℂ) - ((1 / 2 : ℂ)) • 1 = ((1 / 2 : ℂ)) • 1 := by
      nth_rw 1 [← one_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)]
      rw [← sub_smul]
      norm_num
    rw [hhalf]
  rw [h1m]
  dsimp [R, fermionicDensityFromJ]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul : (1 + Complex.I • J) * (1 - Complex.I • J) = 1 + J * J := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    simp only [one_mul, neg_one_smul, sub_neg_eq_add]
    abel
  rw [hmul]
  norm_num

/-- **Pure-State Boundary Equivalence:** `R^2 = R ↔ J^2 = -1`. -/
theorem fermionicDensity_idempotent_iff (J : Matrix (Fin n) (Fin n) ℂ) :
    let R := fermionicDensityFromJ J
    R * R = R ↔ J * J = -1 := by
  intro R
  have hbar := fermionicBarrierArg_eq J
  have hsub : R - R * R = R * (1 - R) := by noncomm_ring
  constructor
  · intro hid
    have h0 : R * (1 - R) = 0 := by rw [← hsub, hid, sub_self]
    rw [hbar] at h0
    have h4 : (1 + J * J) = 0 := by
      have hscaled : (4 : ℂ) • (((1 / 4 : ℂ)) • (1 + J * J)) = (4 : ℂ) • (0 : Matrix (Fin n) (Fin n) ℂ) :=
        congrArg (fun M => (4 : ℂ) • M) h0
      rw [smul_smul, smul_zero] at hscaled
      norm_num at hscaled
      exact hscaled
    exact eq_neg_of_add_eq_zero_right h4
  · intro hJsq
    have h0 : R * (1 - R) = 0 := by
      rw [hbar, hJsq, add_neg_cancel, smul_zero]
    rw [← hsub] at h0
    exact (sub_eq_zero.mp h0).symm

/-- At the maximally mixed center `J = 0`, `R(1 - R) = (1/4) • 1`. -/
theorem fermionicBarrierArg_center :
    fermionicDensityFromJ (0 : Matrix (Fin n) (Fin n) ℂ) *
      (1 - fermionicDensityFromJ (0 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 / 4 : ℂ)) • 1 := by
  rw [fermionicBarrierArg_eq]
  simp

end FermionicPauliBarrier

end InfoGeometry.Analysis.HacklBianchiKahlerGaussian

#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.relativeJ_cartan_eq_sq
#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.KahlerTriple.symp_inv_eq
#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.C2_eq_boson_proj
#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.fermion_hsNormSq_eq
#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.groundStateJ_properties
#print axioms InfoGeometry.Analysis.HacklBianchiKahlerGaussian.bosonEntanglement_nonneg
