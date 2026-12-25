/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GradedSpectralResolvent
import InfoGeometry.Canonical.GradedPeirceModularIndex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Canonical.PeirceSchurRelativeDeterminant

open GradedSpectralResolvent GradedPeirceModularIndex

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_div_mul_cancel_right {𝕜 : Type*} [Field 𝕜] {a b c : 𝕜} (hc : c ≠ 0) :
    (c * a) / (b * c) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb, hc]

private lemma scalar_add_sub_cancel_trace {𝕜 : Type*} [Ring 𝕜] (a b c d : 𝕜) :
    (a + (b + c)) - (d + b) = (a - d) + c := by
  abel

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def peirceSchurWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def peirceSchurWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem peirceSchur_mat2_noncomm_witness :
    peirceSchurWitnessA * peirceSchurWitnessB ≠ peirceSchurWitnessB * peirceSchurWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [peirceSchurWitnessA, peirceSchurWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Coupled Block Operator, Self-Energy, & Cavity Echo Operators -/

section Blocks

variable {𝕜 ιP ιQ : Type*} [NontriviallyNormedField 𝕜]
  [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

/-- Coupled Peirce block Hamiltonian `H = [[A, B], [C, D]]`. -/
abbrev coupledBlock (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) : Matrix (ιP ⊕ ιQ) (ιP ⊕ ιQ) 𝕜 :=
  Matrix.fromBlocks A B C D

/-- Decoupled diagonal Peirce Hamiltonian `H₀ = [[A, 0], [0, D]]`. -/
abbrev decoupledBlock (A : Matrix ιP ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    Matrix (ιP ⊕ ιQ) (ιP ⊕ ιQ) 𝕜 :=
  block A D

/-- Discarded-sector self-energy correction `Σ_P(z) = B (zI_Q - D)⁻¹ C`. -/
def selfEnergy (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜) {D : Matrix ιQ ιQ 𝕜} {z : 𝕜}
    (CD : InverseCertificate (pencil D z)) : Matrix ιP ιP 𝕜 :=
  B * CD.inverse * C

/-- Kept-sector round-trip cavity echo operator `K_P(z) = (zI_P - A)⁻¹ B (zI_Q - D)⁻¹ C`. -/
def cavityEchoP (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜)
    {A : Matrix ιP ιP 𝕜} {D : Matrix ιQ ιQ 𝕜} {z : 𝕜}
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z)) : Matrix ιP ιP 𝕜 :=
  CA.inverse * B * CD.inverse * C

/-- Discarded-sector round-trip cavity echo operator `K_Q(z) = (zI_Q - D)⁻¹ C (zI_P - A)⁻¹ B`. -/
def cavityEchoQ (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜)
    {A : Matrix ιP ιP 𝕜} {D : Matrix ιQ ιQ 𝕜} {z : 𝕜}
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z)) : Matrix ιQ ιQ 𝕜 :=
  CD.inverse * C * CA.inverse * B

omit [Fintype ιP] [Fintype ιQ] in
/-- Spectral pencil of a coupled Peirce block operator. -/
theorem coupledBlock_pencil (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜) :
    pencil (coupledBlock A B C D) z =
      Matrix.fromBlocks (pencil A z) (-B) (-C) (pencil D z) := by
  ext i j
  cases i <;> cases j <;> simp [pencil, coupledBlock, Matrix.one_apply]

/-- Certified full block resolvent of `zI - H` built from `CD` and the effective Schur
    resolvent `CEff : InverseCertificate (pencil A z - B * CD.inverse * C)`. -/
def coupledBlockCertificate (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CD : InverseCertificate (pencil D z))
    (CEff : InverseCertificate (pencil A z - B * CD.inverse * C)) :
    InverseCertificate (pencil (coupledBlock A B C D) z) where
  inverse := Matrix.fromBlocks
    CEff.inverse
    (CEff.inverse * B * CD.inverse)
    (CD.inverse * C * CEff.inverse)
    (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse)
  left := by
    rw [coupledBlock_pencil, Matrix.fromBlocks_multiply]
    have h11 :
        CEff.inverse * pencil A z + (CEff.inverse * B * CD.inverse) * (-C) = 1 := by
      have hsub : CEff.inverse * (pencil A z - B * CD.inverse * C) = 1 := CEff.left
      rw [Matrix.mul_sub] at hsub
      simpa only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg] using hsub
    have h12 :
        CEff.inverse * (-B) + (CEff.inverse * B * CD.inverse) * pencil D z = 0 := by
      rw [Matrix.mul_assoc (CEff.inverse * B) CD.inverse (pencil D z), CD.left,
          Matrix.mul_one, Matrix.mul_neg, neg_add_cancel]
    have h21 :
        (CD.inverse * C * CEff.inverse) * pencil A z +
          (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) * (-C) = 0 := by
      have hsub :
          (CD.inverse * C * CEff.inverse) * pencil A z +
            (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) * (-C) =
            CD.inverse * C * (CEff.inverse * (pencil A z - B * CD.inverse * C)) -
              CD.inverse * C := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        abel
      rw [hsub, CEff.left, Matrix.mul_one, sub_self]
    have h22 :
        (CD.inverse * C * CEff.inverse) * (-B) +
          (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) * pencil D z = 1 := by
      calc
        (CD.inverse * C * CEff.inverse) * (-B) +
            (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) * pencil D z
            = -(CD.inverse * C * CEff.inverse * B) + CD.inverse * pencil D z +
                CD.inverse * C * CEff.inverse * B * (CD.inverse * pencil D z) := by
              rw [Matrix.add_mul]
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
              abel
        _ = 1 := by rw [CD.left, Matrix.mul_one]; abel
    rw [h11, h12, h21, h22]
    exact Matrix.fromBlocks_one
  right := by
    rw [coupledBlock_pencil, Matrix.fromBlocks_multiply]
    have h11 :
        pencil A z * CEff.inverse + (-B) * (CD.inverse * C * CEff.inverse) = 1 := by
      have hsub : (pencil A z - B * CD.inverse * C) * CEff.inverse = 1 := CEff.right
      rw [Matrix.sub_mul] at hsub
      simpa only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg] using hsub
    have h12 :
        pencil A z * (CEff.inverse * B * CD.inverse) +
          (-B) * (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) = 0 := by
      have hsub :
          pencil A z * (CEff.inverse * B * CD.inverse) +
            (-B) * (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) =
            ((pencil A z - B * CD.inverse * C) * CEff.inverse) * (B * CD.inverse) -
              B * CD.inverse := by
        rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul]
        simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
        abel
      rw [hsub, CEff.right, Matrix.one_mul, sub_self]
    have h21 :
        (-C) * CEff.inverse + pencil D z * (CD.inverse * C * CEff.inverse) = 0 := by
      have hrew : pencil D z * (CD.inverse * C * CEff.inverse) =
          (pencil D z * CD.inverse) * (C * CEff.inverse) := by simp only [Matrix.mul_assoc]
      rw [hrew, CD.right, Matrix.one_mul, Matrix.neg_mul, neg_add_cancel]
    have h22 :
        (-C) * (CEff.inverse * B * CD.inverse) +
          pencil D z * (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse) = 1 := by
      calc
        (-C) * (CEff.inverse * B * CD.inverse) +
            pencil D z * (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse)
            = -(C * CEff.inverse * B * CD.inverse) + pencil D z * CD.inverse +
                (pencil D z * CD.inverse) * (C * CEff.inverse * B * CD.inverse) := by
              rw [Matrix.mul_add]
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
              abel
        _ = 1 := by rw [CD.right, Matrix.one_mul]; abel
    rw [h11, h12, h21, h22]
    exact Matrix.fromBlocks_one

/-- Schur complement factorization for the coupled block pencil (no `Invertible` class needed). -/
theorem coupledBlock_spectralDet_eq_schur (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CD : InverseCertificate (pencil D z)) :
    spectralDet (coupledBlock A B C D) z =
      spectralDet D z * (pencil A z - selfEnergy B C CD).det := by
  unfold spectralDet selfEnergy
  have hfac :
      pencil (coupledBlock A B C D) z =
        Matrix.fromBlocks 1 (-B * CD.inverse) 0 1 *
          Matrix.fromBlocks (pencil A z - B * CD.inverse * C) 0 (-C) (pencil D z) := by
    rw [coupledBlock_pencil, Matrix.fromBlocks_multiply]
    have h11 : 1 * (pencil A z - B * CD.inverse * C) + (-B * CD.inverse) * (-C) = pencil A z := by
      simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      abel
    have h12 : (1 : Matrix ιP ιP 𝕜) * (0 : Matrix ιP ιQ 𝕜) + (-B * CD.inverse) * pencil D z = -B := by
      rw [Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, CD.left, Matrix.mul_one]
    have h21 : (0 : Matrix ιQ ιP 𝕜) * (pencil A z - B * CD.inverse * C) + (1 : Matrix ιQ ιQ 𝕜) * (-C) = -C := by
      simp
    have h22 : (0 : Matrix ιQ ιP 𝕜) * (0 : Matrix ιP ιQ 𝕜) + (1 : Matrix ιQ ιQ 𝕜) * pencil D z = pencil D z := by
      simp
    rw [h11, h12, h21, h22]
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
      mul_one, one_mul, Matrix.det_fromBlocks_zero₁₂, mul_comm]

/-- Bulk `Q`-determinant cancels: `D_rel(z) = det(zI_P - H_eff(z)) / det(zI_P - A)`. -/
theorem relativeDet_eq_schur_ratio (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CD : InverseCertificate (pencil D z)) :
    spectralBerezinian (coupledBlock A B C D) (decoupledBlock A D) z =
      (pencil A z - selfEnergy B C CD).det / spectralDet A z := by
  unfold spectralBerezinian
  rw [coupledBlock_spectralDet_eq_schur A B C D z CD]
  have hdec : spectralDet (decoupledBlock A D) z = spectralDet A z * spectralDet D z := by
    unfold spectralDet decoupledBlock
    rw [block_pencil]
    exact Matrix.det_fromBlocks_zero₁₂ (pencil A z) 0 (pencil D z)
  rw [hdec]
  exact scalar_div_mul_cancel_right CD.det_ne_zero

/-- Kept-sector cavity echo determinant: `D_rel(z) = det(I_P - K_P(z))`. -/
theorem relativeDet_eq_cavity_det_P (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z)) :
    spectralBerezinian (coupledBlock A B C D) (decoupledBlock A D) z =
      (1 - cavityEchoP B C CA CD).det := by
  rw [relativeDet_eq_schur_ratio A B C D z CD]
  have hfac :
      pencil A z - selfEnergy B C CD = pencil A z * (1 - cavityEchoP B C CA CD) := by
    unfold selfEnergy cavityEchoP
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pencil A z) CA.inverse, CA.right, Matrix.one_mul]
  rw [hfac, Matrix.det_mul]
  unfold spectralDet
  exact mul_div_cancel_left₀ _ CA.det_ne_zero

/-- Sylvester reciprocity: kept `P`-sector and discarded `Q`-sector cavity echoes have the
    exact same relative determinant even when `|ιP| ≠ |ιQ|`. -/
theorem cavity_det_P_eq_cavity_det_Q (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z)) :
    (1 - cavityEchoP B C CA CD).det = (1 - cavityEchoQ B C CA CD).det := by
  unfold cavityEchoP cavityEchoQ
  have hP : CA.inverse * B * CD.inverse * C = (CA.inverse * B) * (CD.inverse * C) := by
    simp only [Matrix.mul_assoc]
  have hQ : CD.inverse * C * CA.inverse * B = (CD.inverse * C) * (CA.inverse * B) := by
    simp only [Matrix.mul_assoc]
  rw [hP, hQ]
  exact Matrix.det_one_sub_mul_comm (CA.inverse * B) (CD.inverse * C)

/-- Dwell-time recovery: the relative logarithmic derivative equals the polarized `P`-sector
    shift plus the self-energy dwell-time trace `Tr_P(G_PP B (zI_Q - D)⁻² C)`. -/
theorem relative_logDeriv_eq_polarized_plus_dwell
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z))
    (CEff : InverseCertificate (pencil A z - B * CD.inverse * C)) :
    deriv (fun w => spectralBerezinian (coupledBlock A B C D) (decoupledBlock A D) w) z /
      spectralBerezinian (coupledBlock A B C D) (decoupledBlock A D) z =
        (CEff.inverse - CA.inverse).trace +
          (CEff.inverse * B * (CD.inverse ^ 2) * C).trace := by
  let CH := coupledBlockCertificate A B C D z CD CEff
  let CH0 := blockCertificate A D z CA CD
  rw [spectral_log_derivative (coupledBlock A B C D) (decoupledBlock A D) z CH CH0]
  unfold supertrace
  change (Matrix.fromBlocks CEff.inverse (CEff.inverse * B * CD.inverse)
      (CD.inverse * C * CEff.inverse)
      (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse)).trace -
    (block CA.inverse CD.inverse).trace = _
  have htr_fb :
      (Matrix.fromBlocks CEff.inverse (CEff.inverse * B * CD.inverse)
        (CD.inverse * C * CEff.inverse)
        (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse)).trace =
      CEff.inverse.trace + (CD.inverse + CD.inverse * C * CEff.inverse * B * CD.inverse).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr_fb, block_trace, Matrix.trace_add]
  have hcyc :
      (CD.inverse * C * CEff.inverse * B * CD.inverse).trace =
        (CEff.inverse * B * (CD.inverse ^ 2) * C).trace := by
    have hsq : CD.inverse ^ 2 = CD.inverse * CD.inverse := pow_two CD.inverse
    rw [hsq]
    have h1 : (CD.inverse * C * CEff.inverse * B * CD.inverse) =
        (CD.inverse * C) * (CEff.inverse * B * CD.inverse) := by simp only [Matrix.mul_assoc]
    have h2 : (CEff.inverse * B * (CD.inverse * CD.inverse) * C) =
        (CEff.inverse * B * CD.inverse) * (CD.inverse * C) := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
    exact Matrix.trace_mul_comm (CD.inverse * C) (CEff.inverse * B * CD.inverse)
  rw [hcyc, Matrix.trace_sub]
  exact scalar_add_sub_cancel_trace CEff.inverse.trace CD.inverse.trace
    (CEff.inverse * B * CD.inverse ^ 2 * C).trace CA.inverse.trace

/-- **Master Theorem — Relative Spectral Shift–Schur Complement–Cavity Echo Correspondence.** -/
theorem relative_schur_cavity_krein_correspondence
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (CA : InverseCertificate (pencil A z))
    (CD : InverseCertificate (pencil D z))
    (CEff : InverseCertificate (pencil A z - B * CD.inverse * C)) :
    let H := coupledBlock A B C D
    let H0 := decoupledBlock A D
    let KP := cavityEchoP B C CA CD
    let KQ := cavityEchoQ B C CA CD
    spectralBerezinian H H0 z = (1 - KP).det ∧
    (1 - KP).det = (1 - KQ).det ∧
    deriv (fun w => spectralBerezinian H H0 w) z / spectralBerezinian H H0 z =
      (CEff.inverse - CA.inverse).trace +
        (CEff.inverse * B * (CD.inverse ^ 2) * C).trace :=
  ⟨relativeDet_eq_cavity_det_P A B C D z CA CD,
   cavity_det_P_eq_cavity_det_Q A B C D z CA CD,
   relative_logDeriv_eq_polarized_plus_dwell A B C D z CA CD CEff⟩

end Blocks

end

end InfoGeometry.Canonical.PeirceSchurRelativeDeterminant
