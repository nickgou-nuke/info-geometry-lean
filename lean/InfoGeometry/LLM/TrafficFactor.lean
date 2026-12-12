/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficPartialIsometry

/-!
# Frobenius Pairing Factorization and Strict Positivity on Gram Support

Implements the factor operator `F(X) = Pᵀ * X * R⁺ * Pᵀ` for `Δ_P(X) = L * X * R⁺`
with `L = P * Pᵀ`, `R = Pᵀ * P`, and any certified Moore–Penrose inverse `R⁺` of `R`:

1. `modularOp_frobInner_symm`: `Δ_P` is Frobenius-symmetric (`⟨Δ_P X, Y⟩_F = ⟨X, Δ_P Y⟩_F`).
2. `frobInner_modularOp_eq_frobInner_factorOp`: `⟨X, Δ_P Y⟩_F = ⟨F X, F Y⟩_F` identically.
3. `factorOp_eq_zero_imp_eq_zero` / `factorOp_injOn_support`: `F` is injective on the
   Gram support `S_P = {L * Y * R}`.
4. `frobInner_modularOp_self_pos`: strict positivity `0 < ⟨X, Δ_P X⟩_F` for every
   nonzero `X ∈ S_P`.
-/

namespace InfoGeometry.LLM.TrafficFactor

open scoped Matrix
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.LLM.TrafficPartialIsometry

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Linear factorization operator `F(X) = Pᵀ * X * R⁺ * Pᵀ`. -/
def factorOp (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ) (X : Matrix I J ℝ) : Matrix J I ℝ :=
  Pᵀ * X * Rpinv * Pᵀ

theorem factorOp_sub (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ) (X Y : Matrix I J ℝ) :
    factorOp P Rpinv (X - Y) = factorOp P Rpinv X - factorOp P Rpinv Y := by
  simp only [factorOp, Matrix.mul_sub, Matrix.sub_mul]

theorem inSupport_sub {P X Y : Matrix I J ℝ} (hX : InSupport P X) (hY : InSupport P Y) :
    InSupport P (X - Y) := by
  rcases hX with ⟨A, rfl⟩
  rcases hY with ⟨B, rfl⟩
  refine ⟨A - B, ?_⟩
  simp only [Matrix.mul_sub, Matrix.sub_mul]

/-- `Δ_P` is symmetric with respect to the Frobenius inner product whenever `R⁺`
is a Moore–Penrose inverse of `R = Pᵀ * P`. -/
theorem modularOp_frobInner_symm [DecidableEq J] (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv) (X Y : Matrix I J ℝ) :
    frobInner (modularOp P Rpinv X) Y = frobInner X (modularOp P Rpinv Y) := by
  have hRpinv_sym : Rpinvᵀ = Rpinv := moorePenrose_transpose_eq (rightGram_transpose P) hmp
  unfold frobInner modularOp
  rw [Matrix.transpose_mul, Matrix.transpose_mul, leftGram_transpose, hRpinv_sym]
  rw [Matrix.mul_assoc Rpinv (Xᵀ * leftGram P) Y,
    Matrix.trace_mul_comm Rpinv ((Xᵀ * leftGram P) * Y)]
  simp only [Matrix.mul_assoc]

/-- Frobenius pairing factorization identity `⟨X, Δ_P Y⟩_F = ⟨F X, F Y⟩_F`. -/
theorem frobInner_modularOp_eq_frobInner_factorOp [DecidableEq J]
    (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv) (X Y : Matrix I J ℝ) :
    frobInner X (modularOp P Rpinv Y) =
      frobInner (factorOp P Rpinv X) (factorOp P Rpinv Y) := by
  have hRpinv_sym : Rpinvᵀ = Rpinv := moorePenrose_transpose_eq (rightGram_transpose P) hmp
  unfold frobInner modularOp factorOp
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hRpinv_sym]
  have h1 :
      Xᵀ * (leftGram P * Y * Rpinv) =
        (Xᵀ * P * (Pᵀ * Y * Rpinv * Pᵀ)) * (P * Rpinv) := by
    calc
      Xᵀ * (leftGram P * Y * Rpinv)
          = Xᵀ * leftGram P * Y * (Rpinv * rightGram P * Rpinv) := by
              rw [hmp.2.1]
              simp only [Matrix.mul_assoc]
      _ = (Xᵀ * P * (Pᵀ * Y * Rpinv * Pᵀ)) * (P * Rpinv) := by
            simp only [leftGram, rightGram, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Kernel triviality of `F` on `S_P`: `X ∈ S_P` and `F X = 0` imply `X = 0`. -/
theorem factorOp_eq_zero_imp_eq_zero [DecidableEq J]
    (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv)
    {X : Matrix I J ℝ} (hX : InSupport P X) (hF : factorOp P Rpinv X = 0) :
    X = 0 := by
  rcases hX with ⟨Y, rfl⟩
  have hprod : leftGram P * leftGram P * (Y * rightGram P) = 0 := by
    calc
      leftGram P * leftGram P * (Y * rightGram P)
          = leftGram P * (leftGram P * Y * (rightGram P * Rpinv * rightGram P)) := by
              rw [hmp.1]
              simp only [Matrix.mul_assoc]
      _ = P * (factorOp P Rpinv (leftGram P * Y * rightGram P)) * P := by
            simp only [factorOp, leftGram, rightGram, Matrix.mul_assoc]
      _ = P * (0 : Matrix J I ℝ) * P := by rw [hF]
      _ = 0 := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  have hkill : leftGram P * (Y * rightGram P) = 0 :=
    eq_zero_of_symm_sq_mul_eq_zero (leftGram_transpose P) hprod
  simpa only [Matrix.mul_assoc] using hkill

/-- Injectivity of `F` on the operator support `S_P`. -/
theorem factorOp_injOn_support [DecidableEq J]
    (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv)
    {X Y : Matrix I J ℝ} (hX : InSupport P X) (hY : InSupport P Y)
    (hF : factorOp P Rpinv X = factorOp P Rpinv Y) :
    X = Y := by
  have hsub : factorOp P Rpinv (X - Y) = 0 := by
    rw [factorOp_sub, hF, sub_self]
  exact sub_eq_zero.mp (factorOp_eq_zero_imp_eq_zero P Rpinv hmp (inSupport_sub hX hY) hsub)

/-- Strict positivity of `Δ_P` on nonzero elements of `S_P`. -/
theorem frobInner_modularOp_self_pos [DecidableEq J]
    (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv)
    {X : Matrix I J ℝ} (hX : InSupport P X) (hne : X ≠ 0) :
    0 < frobInner X (modularOp P Rpinv X) := by
  rw [frobInner_modularOp_eq_frobInner_factorOp P Rpinv hmp X X]
  refine lt_of_le_of_ne (frobInner_self_nonneg _) ?_
  intro hzero
  have hF : factorOp P Rpinv X = 0 := (frobInner_self_eq_zero_iff _).mp hzero.symm
  exact hne (factorOp_eq_zero_imp_eq_zero P Rpinv hmp hX hF)

end InfoGeometry.LLM.TrafficFactor
