/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite real binary weak measurement core

This module keeps the operator carrier as native finite real matrices. It
formalizes the explicit two-outcome instrument and its algebraic nonselective
channel.  It makes no claim here about general positive effects, analytic
measurement trajectories, or an infinite-dimensional limit.
-/

noncomputable section

namespace InfoGeometry.Quantum.RealWeakMeasurement

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive scalar normalization used by the symmetric two-outcome
instrument. -/
def scale (t : ℝ) : ℝ := 1 / Real.sqrt (2 * (1 + t ^ 2))

/-- Positive branch Kraus operator, with the scalar acting on the matrix. -/
def krausPlus (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  scale t • (1 + t • A)

/-- Negative branch Kraus operator. -/
def krausMinus (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  scale t • (1 - t • A)

/-- The channel obtained by forgetting the binary outcome. -/
def nonselective (A : Matrix ι ι ℝ) (t : ℝ) (ρ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  krausPlus A t * ρ * (krausPlus A t)ᵀ +
    krausMinus A t * ρ * (krausMinus A t)ᵀ

/-- Scalar square identity for the normalization. -/
theorem scale_sq_mul_denominator (t : ℝ) :
    (scale t) ^ 2 * (2 * (1 + t ^ 2)) = 1 := by
  have hd : 0 < 2 * (1 + t ^ 2) := by positivity
  have hs : (Real.sqrt (2 * (1 + t ^ 2))) ^ 2 = 2 * (1 + t ^ 2) :=
    Real.sq_sqrt (le_of_lt hd)
  have hn : Real.sqrt (2 * (1 + t ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  simp only [scale]
  field_simp
  nlinarith [hs]

/-- The chosen normalization is positive, so each branch is well-defined. -/
theorem scale_pos (t : ℝ) : 0 < scale t := by
  apply div_pos (by norm_num)
  exact Real.sqrt_pos.2 (by positivity)

/-- Completeness of the two Kraus branches for a symmetric involution. -/
theorem kraus_complete (A : Matrix ι ι ℝ) (t : ℝ)
    (hA : A.IsSymm) (hA2 : A * A = 1) :
    (krausPlus A t)ᵀ * krausPlus A t +
      (krausMinus A t)ᵀ * krausMinus A t = 1 := by
  have hs := scale_sq_mul_denominator t
  have hplusT : (krausPlus A t)ᵀ = krausPlus A t := by
    simp [krausPlus, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_one, hA.eq]
  have hminusT : (krausMinus A t)ᵀ = krausMinus A t := by
    simp [krausMinus, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, hA.eq]
  rw [hplusT, hminusT, krausPlus, krausMinus]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hpoly :
      (1 + t • A) * (1 + t • A) + (1 - t • A) * (1 - t • A) =
        (2 : ℝ) • (1 + t ^ 2 • (A * A)) := by
    calc
      _ = (2 : ℝ) • 1 + (2 * t ^ 2) • (A * A) := by
        noncomm_ring;
          (ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
      _ = (2 : ℝ) • (1 + t ^ 2 • (A * A)) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  rw [← smul_add, hpoly, hA2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
    nlinarith [hs]
  · simp [hij]

/-- Exact expansion of the nonselective channel for arbitrary real matrices;
the involution hypotheses are not needed for this identity. -/
theorem nonselective_eq (A ρ : Matrix ι ι ℝ) (t : ℝ) :
    nonselective A t ρ =
      (1 / (1 + t ^ 2)) • (ρ + t ^ 2 • (A * ρ * Aᵀ)) := by
  have hd : 0 < 2 * (1 + t ^ 2) := by positivity
  have hs : (Real.sqrt (2 * (1 + t ^ 2))) ^ 2 = 2 * (1 + t ^ 2) :=
    Real.sq_sqrt (le_of_lt hd)
  have hn : Real.sqrt (2 * (1 + t ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hc : scale t ^ 2 * 2 * (1 + t ^ 2) = 1 := by
    have hscale := scale_sq_mul_denominator t
    nlinarith [hscale]
  unfold nonselective krausPlus krausMinus
  have hplusT : (scale t • (1 + t • A))ᵀ = scale t • (1 + t • Aᵀ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul]
  have hminusT : (scale t • (1 - t • A))ᵀ = scale t • (1 - t • Aᵀ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul]
  rw [hplusT, hminusT]
  have hpoly :
      (1 + t • A) * ρ * (1 + t • Aᵀ) +
        (1 - t • A) * ρ * (1 - t • Aᵀ) =
      (2 : ℝ) • ρ + (2 * t ^ 2 : ℝ) • (A * ρ * Aᵀ) := by
    noncomm_ring;
      (ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
  have hcoeff : scale t ^ 2 * 2 = 1 / (1 + t ^ 2) := by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    nlinarith [hc]
  have hcoeff' :
      scale t ^ 2 * (2 * t ^ 2) = (1 / (1 + t ^ 2)) * t ^ 2 := by
    rw [← mul_assoc, hcoeff]
  have hfirst :
      (scale t ^ 2 * 2) • ρ =
        (1 / (1 + t ^ 2)) • ρ := by
    rw [hcoeff]
  have hsecond :
      scale t ^ 2 • ((2 * t ^ 2 : ℝ) • (A * ρ * Aᵀ)) =
        (1 / (1 + t ^ 2)) • (t ^ 2 • (A * ρ * Aᵀ)) := by
    rw [smul_smul, hcoeff', ← smul_smul]
  calc
    _ = scale t • (scale t •
          ((1 + t • A) * ρ * (1 + t • Aᵀ) +
            (1 - t • A) * ρ * (1 - t • Aᵀ))) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
          simpa only [smul_eq_mul, smul_smul] using
            (smul_add (scale t • scale t)
              ((1 + t • A) * ρ * (1 + t • Aᵀ))
              ((1 - t • A) * ρ * (1 - t • Aᵀ))).symm
    _ = (scale t ^ 2) •
          ((1 + t • A) * ρ * (1 + t • Aᵀ) +
            (1 - t • A) * ρ * (1 - t • Aᵀ)) := by
          rw [smul_smul]
          congr 1
          ring
    _ = (scale t ^ 2) • ((2 : ℝ) • ρ + (2 * t ^ 2 : ℝ) • (A * ρ * Aᵀ)) := by
      rw [hpoly]
    _ = (1 / (1 + t ^ 2)) • (ρ + t ^ 2 • (A * ρ * Aᵀ)) := by
      calc
        scale t ^ 2 • ((2 : ℝ) • ρ + (2 * t ^ 2 : ℝ) • (A * ρ * Aᵀ)) =
            scale t ^ 2 • ((2 : ℝ) • ρ) +
              scale t ^ 2 • ((2 * t ^ 2 : ℝ) • (A * ρ * Aᵀ)) := by
                rw [smul_add]
        _ = (1 / (1 + t ^ 2)) • ρ +
              (1 / (1 + t ^ 2)) • (t ^ 2 • (A * ρ * Aᵀ)) := by
                calc
                  _ = (scale t ^ 2 * 2) • ρ +
                      (scale t ^ 2 * (2 * t ^ 2)) • (A * ρ * Aᵀ) := by
                        exact congrArg₂ (fun x y => x + y)
                          (smul_smul (scale t ^ 2) (2 : ℝ) ρ)
                          (smul_smul (scale t ^ 2) (2 * t ^ 2 : ℝ)
                            (A * ρ * Aᵀ))
                  _ = (1 / (1 + t ^ 2)) • ρ +
                      (1 / (1 + t ^ 2)) • (t ^ 2 • (A * ρ * Aᵀ)) := by
                        rw [hfirst, hcoeff', ← smul_smul]
        _ = (1 / (1 + t ^ 2)) • (ρ + t ^ 2 • (A * ρ * Aᵀ)) := by
                rw [smul_add]

/-- The conjugation-even component of an operator relative to an involution. -/
def evenPart (A ρ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (ρ + A * ρ * A)

/-- The conjugation-odd component of an operator relative to an involution. -/
def oddPart (A ρ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (ρ - A * ρ * A)

/-- The Peirce even and odd components reconstruct the input. -/
theorem evenPart_add_oddPart (A ρ : Matrix ι ι ℝ) :
    evenPart A ρ + oddPart A ρ = ρ := by
  unfold evenPart oddPart
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  simp only [smul_eq_mul, Matrix.sub_apply]
  ring

/-- Conjugation by an involution fixes the even component. -/
theorem conj_evenPart (A ρ : Matrix ι ι ℝ) (hA2 : A * A = 1) :
    A * evenPart A ρ * A = evenPart A ρ := by
  unfold evenPart
  have hconj : A * (ρ + A * ρ * A) * A = ρ + A * ρ * A := by
    calc
      A * (ρ + A * ρ * A) * A = A * ρ * A + (A * A) * ρ * (A * A) := by
        noncomm_ring
      _ = A * ρ * A + ρ := by rw [hA2]; noncomm_ring
      _ = ρ + A * ρ * A := by abel
  calc
    A * ((1 / 2 : ℝ) • (ρ + A * ρ * A)) * A =
        (1 / 2 : ℝ) • (A * (ρ + A * ρ * A) * A) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (1 / 2 : ℝ) • (ρ + A * ρ * A) := by rw [hconj]

/-- Conjugation by an involution negates the odd component. -/
theorem conj_oddPart (A ρ : Matrix ι ι ℝ) (hA2 : A * A = 1) :
    A * oddPart A ρ * A = -oddPart A ρ := by
  unfold oddPart
  have hconj : A * (ρ - A * ρ * A) * A = -(ρ - A * ρ * A) := by
    calc
      A * (ρ - A * ρ * A) * A = A * ρ * A - (A * A) * ρ * (A * A) := by
        noncomm_ring
      _ = A * ρ * A - ρ := by rw [hA2]; noncomm_ring
      _ = -(ρ - A * ρ * A) := by abel
  calc
    A * ((1 / 2 : ℝ) • (ρ - A * ρ * A)) * A =
        (1 / 2 : ℝ) • (A * (ρ - A * ρ * A) * A) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = -((1 / 2 : ℝ) • (ρ - A * ρ * A)) := by rw [hconj, smul_neg]

/-- The channel is identity on the even Peirce component and attenuates the
odd component by `(1-t²)/(1+t²)`. -/
theorem nonselective_even_odd (A ρ : Matrix ι ι ℝ) (t : ℝ)
    (hA : A.IsSymm) :
    nonselective A t ρ =
      evenPart A ρ + ((1 - t ^ 2) / (1 + t ^ 2)) • oddPart A ρ := by
  rw [nonselective_eq, hA.eq]
  unfold evenPart oddPart
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end InfoGeometry.Quantum.RealWeakMeasurement
