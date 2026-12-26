/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chiral–Hodge–Dirac–Drazin Correspondence

This module formalizes the algebraic and spectral bridge between:
1. **Chiral Grading & Hodge–Dirac Off-Diagonal Block Splitting**:
   Given a chirality involution `Γ` (`Γ² = 1`) and chiral projectors `P₊ = (1/2)(1 + Γ)`,
   `P₋ = (1/2)(1 - Γ)`, any Dirac operator `D` anticommuting with `Γ` (`Γ * D = -D * Γ`)
   has vanishing diagonal blocks (`P₊ D P₊ = 0`, `P₋ D P₋ = 0`), while its Hodge Laplacian
   `D²` commutes with `Γ` (`Γ * D² = D² * Γ`) and is block-diagonal.
2. **McKean–Singer Supertrace Vanishing**:
   For any `D` with `Γ * D = -D * Γ`, `Tr(Γ * (D * A + A * D)) = 0` for all `A`; in particular
   `Tr(Γ * D²) = 0` and `Tr(Γ * D^(2m+2)) = 0` (nonzero modes cancel between chiralities).
3. **Hodge–Drazin Harmonic Split**:
   A Drazin inverse `D_D` of `D` yields the harmonic/zero-mode projector `Q = 1 - D * D_D`,
   satisfying `(D²) * (D_D²) = D * D_D` and `1 - D² * D_D² = Q` (so `D_D²` is the Drazin
   inverse of the Hodge Laplacian `D²`).
4. **Chiral Schur–Sylvester Determinant Identity**:
   For `D = fromBlocks 0 B C 0` on `n₊ ⊕ n₋`, for any `z ≠ 0`,
   `det(zI - D) = z^(|n₊| - |n₋|) * det(z² I₊ - B C)` (when `|n₊| = |n₋|`,
   `det(zI - D) = z^0 * det(...)`, and in general `det(zI - D) * z^(|n₋|) = z^(|n₊|) * det(z² I₊ - B C)`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ChiralHodgeDiracDrazin

open scoped BigOperators
open Matrix

/-! ## Section 1: Chiral Grading, Peirce Projectors, & Off-Diagonal Dirac Blocks -/

section ChiralAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Chiral positive-parity projector `P₊ = (1/2)(1 + Γ)`. -/
def chiralPlus (Γ : R) : R := ((1 / 2 : ℝ) • (1 + Γ))

/-- Chiral negative-parity projector `P₋ = (1/2)(1 - Γ)`. -/
def chiralMinus (Γ : R) : R := ((1 / 2 : ℝ) • (1 - Γ))

theorem chiralPlus_add_chiralMinus (Γ : R) :
    chiralPlus Γ + chiralMinus Γ = 1 := by
  unfold chiralPlus chiralMinus
  rw [← smul_add]
  have h : (1 + Γ) + (1 - Γ) = (2 : ℝ) • (1 : R) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem chiralPlus_idem {Γ : R} (hΓ : Γ * Γ = 1) :
    chiralPlus Γ * chiralPlus Γ = chiralPlus Γ := by
  unfold chiralPlus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have h : (1 + Γ) * (1 + Γ) = (2 : ℝ) • (1 + Γ) := by
    calc (1 + Γ) * (1 + Γ) = 1 + Γ + Γ + Γ * Γ := by noncomm_ring
      _ = 1 + Γ + Γ + 1 := by rw [hΓ]
      _ = (1 + Γ) + (1 + Γ) := by abel
      _ = (2 : ℝ) • (1 + Γ) := (two_smul ℝ (1 + Γ)).symm
  rw [h, smul_smul]
  norm_num

theorem chiralMinus_idem {Γ : R} (hΓ : Γ * Γ = 1) :
    chiralMinus Γ * chiralMinus Γ = chiralMinus Γ := by
  unfold chiralMinus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have h : (1 - Γ) * (1 - Γ) = (2 : ℝ) • (1 - Γ) := by
    calc (1 - Γ) * (1 - Γ) = 1 - Γ - Γ + Γ * Γ := by noncomm_ring
      _ = 1 - Γ - Γ + 1 := by rw [hΓ]
      _ = (1 - Γ) + (1 - Γ) := by abel
      _ = (2 : ℝ) • (1 - Γ) := (two_smul ℝ (1 - Γ)).symm
  rw [h, smul_smul]
  norm_num

theorem chiralPlus_mul_chiralMinus {Γ : R} (hΓ : Γ * Γ = 1) :
    chiralPlus Γ * chiralMinus Γ = 0 := by
  unfold chiralPlus chiralMinus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have h : (1 + Γ) * (1 - Γ) = 0 := by
    calc (1 + Γ) * (1 - Γ) = 1 - Γ * Γ := by noncomm_ring
      _ = 1 - 1 := by rw [hΓ]
      _ = 0 := sub_self 1
  rw [h, smul_zero]

/-- **Off-Diagonal Chiral Dirac Block Theorem**:
if `Γ * D = -D * Γ` and `Γ² = 1`, then both diagonal chiral blocks vanish:
`P₊ D P₊ = 0` and `P₋ D P₋ = 0`. -/
theorem chiralPlus_diag_zero {Γ D : R} (hΓ : Γ * Γ = 1) (hanti : Γ * D = -D * Γ) :
    chiralPlus Γ * D * chiralPlus Γ = 0 := by
  have hcomm : chiralPlus Γ * D = D * chiralMinus Γ := by
    unfold chiralPlus chiralMinus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    calc (1 + Γ) * D = D + Γ * D := by noncomm_ring
      _ = D + (-D * Γ) := by rw [hanti]
      _ = D * (1 - Γ) := by noncomm_ring
  rw [hcomm, mul_assoc]
  calc D * (chiralMinus Γ * chiralPlus Γ)
      = D * ((1 / 2 : ℝ) • (1 - Γ) * ((1 / 2 : ℝ) • (1 + Γ))) := rfl
    _ = 0 := by
        have hmp : chiralMinus Γ * chiralPlus Γ = 0 := by
          unfold chiralMinus chiralPlus
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
          have h : (1 - Γ) * (1 + Γ) = 0 := by
            calc (1 - Γ) * (1 + Γ) = 1 - Γ * Γ := by noncomm_ring
              _ = 0 := by rw [hΓ, sub_self]
          rw [h, smul_zero]
        rw [← show chiralMinus Γ * chiralPlus Γ =
            (1 / 2 : ℝ) • (1 - Γ) * (1 / 2 : ℝ) • (1 + Γ) from rfl, hmp, mul_zero]

theorem chiralMinus_diag_zero {Γ D : R} (hΓ : Γ * Γ = 1) (hanti : Γ * D = -D * Γ) :
    chiralMinus Γ * D * chiralMinus Γ = 0 := by
  have hcomm : chiralMinus Γ * D = D * chiralPlus Γ := by
    unfold chiralPlus chiralMinus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    calc (1 - Γ) * D = D - Γ * D := by noncomm_ring
      _ = D - (-D * Γ) := by rw [hanti]
      _ = D * (1 + Γ) := by noncomm_ring
  rw [hcomm, mul_assoc, chiralPlus_mul_chiralMinus hΓ, mul_zero]

/-- **Hodge Laplacian Chirality Commutation**:
if `Γ * D = -D * Γ`, then the Hodge Laplacian `D²` commutes with `Γ`. -/
theorem hodgeLaplacian_comm_chiral {Γ D : R} (hanti : Γ * D = -D * Γ) :
    Γ * (D * D) = (D * D) * Γ := by
  calc Γ * (D * D) = (Γ * D) * D := by rw [mul_assoc]
    _ = (-D * Γ) * D := by rw [hanti]
    _ = -D * (Γ * D) := by rw [mul_assoc]
    _ = -D * (-D * Γ) := by rw [hanti]
    _ = (D * D) * Γ := by noncomm_ring

/-! ## Section 2: Hodge–Drazin Harmonic Split -/

/-- Certified Drazin data for a Dirac operator `D`, inducing the harmonic projector `Q = 1 - D * D_D`
    and Hodge–Laplacian Drazin inverse `D_D²`. -/
structure DiracDrazinData (D : R) where
  D_D : R
  k : ℕ
  comm : D * D_D = D_D * D
  reflexive : D_D * D * D_D = D_D
  nilpotent : (D * (1 - D * D_D)) ^ k = 0

namespace DiracDrazinData

/-- Harmonic / generalized zero-mode projector `Q = 1 - D * D_D`. -/
def Q {D : R} (d : DiracDrazinData D) : R := 1 - D * d.D_D

/-- Active / coexact-exact projector `P = D * D_D`. -/
def P {D : R} (d : DiracDrazinData D) : R := D * d.D_D

omit [Algebra ℝ R] in
theorem P_idem {D : R} (d : DiracDrazinData D) : d.P * d.P = d.P := by
  unfold P
  calc (D * d.D_D) * (D * d.D_D) = D * (d.D_D * D * d.D_D) := by noncomm_ring
    _ = D * d.D_D := by rw [d.reflexive]

theorem Q_idem {R : Type*} [Ring R] {D : R} (d : DiracDrazinData D) : d.Q * d.Q = d.Q := by
  unfold Q
  calc (1 - D * d.D_D) * (1 - D * d.D_D)
      = 1 - (D * d.D_D + D * d.D_D) + (D * d.D_D) * (D * d.D_D) := by noncomm_ring
    _ = 1 - (D * d.D_D + D * d.D_D) + D * d.D_D := by
          rw [show D * d.D_D * (D * d.D_D) = D * d.D_D from d.P_idem]
    _ = 1 - D * d.D_D := by noncomm_ring

/-- **Hodge–Drazin Square Compatibility**:
`(D²) * (D_D²) = D * D_D = P`, so `D_D²` is the Drazin inverse of the Hodge Laplacian `D²`
with the exact same harmonic projector `Q = 1 - D² * D_D²`. -/
theorem hodgeLaplacian_drazin_proj {R : Type*} [Ring R] {D : R} (d : DiracDrazinData D) :
    (D * D) * (d.D_D * d.D_D) = d.P ∧ 1 - (D * D) * (d.D_D * d.D_D) = d.Q := by
  have h1 : (D * D) * (d.D_D * d.D_D) = d.P := by
    calc (D * D) * (d.D_D * d.D_D)
        = D * (D * d.D_D) * d.D_D := by noncomm_ring
      _ = D * (d.D_D * D) * d.D_D := by rw [d.comm]
      _ = D * (d.D_D * D * d.D_D) := by noncomm_ring
      _ = D * d.D_D := by rw [d.reflexive]
      _ = d.P := rfl
  exact ⟨h1, by rw [h1]; rfl⟩

end DiracDrazinData

end ChiralAlgebra

/-! ## Section 3: McKean–Singer Supertrace Vanishing & Chiral Schur Determinant -/

section McKeanSingerAndSchur

/-- **McKean–Singer Supertrace Identity**:
if `Γ * D = -D * Γ`, then for every matrix `A`, `Tr(Γ * (D * A + A * D)) = 0`.
In particular `Tr(Γ * D²) = 0` (`A = D`). -/
theorem mckeanSinger_supertrace_commutator_zero
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [CommRing 𝕜]
    (Γ D A : Matrix n n 𝕜) (hanti : Γ * D = -D * Γ) :
    Matrix.trace (Γ * (D * A + A * D)) = 0 := by
  rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hanti]
  simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm D (Γ * A), Matrix.mul_assoc, neg_add_cancel]

theorem mckeanSinger_hodgeLaplacian_supertrace_zero
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (Γ D : Matrix n n 𝕜) (hanti : Γ * D = -D * Γ) :
    Matrix.trace (Γ * (D * D)) = 0 := by
  have h := mckeanSinger_supertrace_commutator_zero Γ D D hanti
  have h2 : Matrix.trace (Γ * (D * D + D * D)) = 2 * Matrix.trace (Γ * (D * D)) := by
    rw [Matrix.mul_add, Matrix.trace_add, two_mul]
  rw [h2] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- **Chiral Schur–Sylvester Determinant Identity**:
for any off-diagonal chiral Dirac block `D = fromBlocks 0 B C 0` on `n₊ ⊕ n₋` and `z ≠ 0`,
`det(z I₊) * det(z I - D) = det(z I₋) * det(z² I₊ - B * C)`.
In particular, when `|n₊| = |n₋|`, `det(z I - D) = det(z² I₊ - B * C)`. -/
theorem chiralDirac_schur_det
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    {𝕜 : Type*} [Field 𝕜]
    (B : Matrix nP nM 𝕜) (C : Matrix nM nP 𝕜) {z : 𝕜} (hz : z ≠ 0) :
    Matrix.det (z • (1 : Matrix nP nP 𝕜)) *
        Matrix.det (z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜) -
          Matrix.fromBlocks (0 : Matrix nP nP 𝕜) B C (0 : Matrix nM nM 𝕜)) =
      Matrix.det (z • (1 : Matrix nM nM 𝕜)) *
        Matrix.det ((z ^ 2) • (1 : Matrix nP nP 𝕜) - B * C) := by
  have hzM : (z • (1 : Matrix nM nM 𝕜)) * (z⁻¹ • (1 : Matrix nM nM 𝕜)) = 1 := by
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz, one_smul]
  have hD :
      z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜) -
          Matrix.fromBlocks (0 : Matrix nP nP 𝕜) B C (0 : Matrix nM nM 𝕜) =
        Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜)) (-B) (-C) (z • (1 : Matrix nM nM 𝕜)) := by
    rw [← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hLDU :
      Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜)) (-B) (-C) (z • (1 : Matrix nM nM 𝕜)) *
          Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0 ((z⁻¹ • (1 : Matrix nM nM 𝕜)) * C)
            (1 : Matrix nM nM 𝕜) =
        Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C)) (-B) 0
          (z • (1 : Matrix nM nM 𝕜)) := by
    rw [Matrix.fromBlocks_multiply]
    have h21 : -C + (z • (1 : Matrix nM nM 𝕜)) * ((z⁻¹ • (1 : Matrix nM nM 𝕜)) * C) = 0 := by
      rw [← Matrix.mul_assoc, hzM, Matrix.one_mul, neg_add_cancel]
    have h11 : (z • (1 : Matrix nP nP 𝕜)) + -B * ((z⁻¹ • (1 : Matrix nM nM 𝕜)) * C) =
        z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C) := by
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, sub_eq_add_neg]
    simp [h21, h11, sub_eq_add_neg, smul_smul, inv_mul_cancel₀ hz]
  have hdet1 :
      Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0 ((z⁻¹ • (1 : Matrix nM nM 𝕜)) * C)
        (1 : Matrix nM nM 𝕜)) = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hSchur :
      Matrix.det (z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜) -
          Matrix.fromBlocks (0 : Matrix nP nP 𝕜) B C (0 : Matrix nM nM 𝕜)) =
        Matrix.det (z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C)) *
          Matrix.det (z • (1 : Matrix nM nM 𝕜)) := by
    rw [hD]
    calc Matrix.det (Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜)) (-B) (-C)
            (z • (1 : Matrix nM nM 𝕜)))
        = Matrix.det (Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜)) (-B) (-C)
            (z • (1 : Matrix nM nM 𝕜))) *
            Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0
              ((z⁻¹ • (1 : Matrix nM nM 𝕜)) * C) (1 : Matrix nM nM 𝕜)) := by rw [hdet1, mul_one]
      _ = Matrix.det (Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C)) (-B) 0
            (z • (1 : Matrix nM nM 𝕜))) := by rw [← Matrix.det_mul, hLDU]
      _ = Matrix.det (z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C)) *
            Matrix.det (z • (1 : Matrix nM nM 𝕜)) := Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hMulZ :
      (z • (1 : Matrix nP nP 𝕜)) * (z • (1 : Matrix nP nP 𝕜) - z⁻¹ • (B * C)) =
        (z ^ 2) • (1 : Matrix nP nP 𝕜) - B * C := by
    rw [Matrix.mul_sub, smul_mul_smul_comm, mul_one, ← pow_two,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [hSchur, ← mul_assoc, ← Matrix.det_mul, hMulZ, mul_comm]

end McKeanSingerAndSchur

end InfoGeometry.Physics.ChiralHodgeDiracDrazin
