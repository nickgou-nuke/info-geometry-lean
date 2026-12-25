/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PeirceSchurRelativeDeterminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace InfoGeometry.Canonical.BirmanKreinWignerSmithDelay

open GradedSpectralResolvent

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_norm_conj_div_self {z : ℂ} (hz : z ≠ 0) :
    ‖star z / z‖ = 1 := by
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private lemma scalar_cayley_unitary_check (η : ℝ) :
    star (-(2 * Complex.I * (η : ℂ))) + (-(2 * Complex.I * (η : ℂ))) = 0 := by
  simp

/-- Concrete 2×2 complex matrix witness confirming non-commutativity of the carrier. -/
def birmanKreinWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 complex matrix witness. -/
def birmanKreinWitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem birmanKrein_mat2_noncomm_witness :
    birmanKreinWitnessA * birmanKreinWitnessB ≠ birmanKreinWitnessB * birmanKreinWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [birmanKreinWitnessA, birmanKreinWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Hermitian Schwarz Reflection & Birman–Krein Relative Scattering Determinant -/

section HermitianScattering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- For Hermitian `H`, `(zI - H)ᴴ = z̄I - H`. -/
theorem pencil_conjTranspose_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (pencil H z)ᴴ = pencil H (star z) := by
  unfold pencil
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]

/-- Schwarz reflection for the spectral determinant of a Hermitian matrix:
    `det(z̄I - H) = conj(det(zI - H))`. -/
theorem spectralDet_conj_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    spectralDet H (star z) = star (spectralDet H z) := by
  unfold spectralDet
  rw [← pencil_conjTranspose_of_isHermitian hH z, Matrix.det_conjTranspose]

/-- Schwarz reflection for the relative determinant `D_rel(z) = det(zI - H) / det(zI - H₀)`. -/
theorem relativeDet_conj_of_isHermitian {H H0 : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hH0 : H0.IsHermitian) (z : ℂ) :
    spectralBerezinian H H0 (star z) = star (spectralBerezinian H H0 z) := by
  unfold spectralBerezinian
  rw [spectralDet_conj_of_isHermitian hH z, spectralDet_conj_of_isHermitian hH0 z, star_div₀]

/-- Birman–Krein relative scattering determinant `s_rel(E, η) = D_rel(E - iη) / D_rel(E + iη)`. -/
def birmanKreinDet (H H0 : Matrix ι ι ℂ) (E η : ℝ) : ℂ :=
  spectralBerezinian H H0 ((E : ℂ) - Complex.I * (η : ℂ)) /
    spectralBerezinian H H0 ((E : ℂ) + Complex.I * (η : ℂ))

/-- Unconditional unit-circle unitarity `‖birmanKreinDet H H0 E η‖ = 1` for Hermitian `(H, H₀)`. -/
theorem birmanKreinDet_norm_eq_one {H H0 : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hH0 : H0.IsHermitian) (E η : ℝ)
    (hpos : spectralBerezinian H H0 ((E : ℂ) + Complex.I * (η : ℂ)) ≠ 0) :
    ‖birmanKreinDet H H0 E η‖ = 1 := by
  unfold birmanKreinDet
  have hconj :
      star ((E : ℂ) + Complex.I * (η : ℂ)) = (E : ℂ) - Complex.I * (η : ℂ) := by
    simp [sub_eq_add_neg]
  rw [← hconj, relativeDet_conj_of_isHermitian hH hH0]
  exact scalar_norm_conj_div_self hpos

end HermitianScattering

/-! ## 2. Open-Channel Livšic Scattering Matrix Unitarity -/

section Livsic

variable {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

/-- Effective non-Hermitian cavity operator `L(E, η) = E I_Q - D + iη Wᴴ W`. -/
def livsicPencil (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (E η : ℝ) : Matrix ιQ ιQ ℂ :=
  pencil D (E : ℂ) + (Complex.I * (η : ℂ)) • (Wᴴ * W)

/-- Open-channel Livšic scattering matrix `S(E, η) = I_P - 2iη W L(E, η)⁻¹ Wᴴ`. -/
def livsicSMatrix (W : Matrix ιP ιQ ℂ) {D : Matrix ιQ ιQ ℂ} {E η : ℝ}
    (CL : InverseCertificate (livsicPencil D W E η)) : Matrix ιP ιP ℂ :=
  1 - (2 * Complex.I * (η : ℂ)) • (W * CL.inverse * Wᴴ)

/-- Exact unitarity `S(E, η)ᴴ * S(E, η) = I_P` of the open-channel Livšic scattering matrix
    for any Hermitian cavity Hamiltonian `D` and coupling `W`. -/
theorem livsicSMatrix_unitary {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    (livsicSMatrix W CL)ᴴ * livsicSMatrix W CL = 1 := by
  let L := livsicPencil D W E η
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hstar_c : star c = -c := by simp [c]
  have hL_diff : L - Lᴴ = c • (Wᴴ * W) := by
    have hLconj : Lᴴ = pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W) := by
      dsimp only [L, livsicPencil]
      rw [Matrix.conjTranspose_add, pencil_conjTranspose_of_isHermitian hD (E : ℂ)]
      have hE : star (E : ℂ) = (E : ℂ) := by simp
      rw [hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      have hIη : star (Complex.I * (η : ℂ)) = -(Complex.I * (η : ℂ)) := by simp
      rw [hIη, neg_smul, sub_eq_add_neg]
    rw [hLconj]
    dsimp only [L, livsicPencil, c]
    have hsub : (pencil D (E : ℂ) + (Complex.I * (η : ℂ)) • (Wᴴ * W)) -
        (pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W)) =
        ((Complex.I * (η : ℂ)) + (Complex.I * (η : ℂ))) • (Wᴴ * W) := by
      rw [add_smul]
      abel
    rw [hsub]
    congr 1
    ring
  have hSconj : (livsicSMatrix W CL)ᴴ = 1 + c • (W * CL.inverseᴴ * Wᴴ) := by
    unfold livsicSMatrix
    change (1 - c • (W * CL.inverse * Wᴴ))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_c,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        neg_smul, sub_neg_eq_add, Matrix.mul_assoc]
  have hcross :
      CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse = CL.inverseᴴ - CL.inverse := by
    rw [← hL_diff, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : CL.inverseᴴ * L * CL.inverse = CL.inverseᴴ := by
      rw [Matrix.mul_assoc, CL.right, Matrix.mul_one]
    have h2 : CL.inverseᴴ * Lᴴ * CL.inverse = CL.inverse := by
      have hLH : CL.inverseᴴ * Lᴴ = 1 := by
        have := congrArg Matrix.conjTranspose CL.right
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using this
      rw [hLH, Matrix.one_mul]
    rw [h1, h2]
  rw [hSconj]
  unfold livsicSMatrix
  change (1 + c • (W * CL.inverseᴴ * Wᴴ)) * (1 - c • (W * CL.inverse * Wᴴ)) = 1
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hquad :
      (c • (W * CL.inverseᴴ * Wᴴ)) * (c • (W * CL.inverse * Wᴴ)) =
        c • (W * (CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse) * Wᴴ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hquad, hcross, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  abel

end Livsic

end

end InfoGeometry.Canonical.BirmanKreinWignerSmithDelay
