/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Spectral.RelativeBirmanKrein

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_div_mul_cancel_pair {𝕜 : Type*} [Field 𝕜] {a b c : 𝕜}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    ((b * a) * c) / (b * c) = a := by
  field_simp [hb, hc]

private lemma scalar_div_mul_cancel_left_pair {𝕜 : Type*} [Field 𝕜] {a b c : 𝕜}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (b * (c * a)) / (b * c) = a := by
  field_simp [hb, hc]

private lemma scalar_log_div_rule {𝕜 : Type*} [Field 𝕜] {a b c d : 𝕜} (hb : b ≠ 0) :
    (a * c * b - a * (b * d)) / b ^ 2 = (a / b) * (c - d) := by
  field_simp [hb]

private lemma scalar_trace_shift_step {𝕜 : Type*} [CommRing 𝕜] (a b c d : 𝕜) :
    (a + (b + c)) - (d + b) = a + c - d := by
  ring

private lemma scalar_add_sub_cancel_pair {𝕜 : Type*} [Ring 𝕜] (a b : 𝕜) :
    a + (b - a) = b := by
  abel

private lemma scalar_prod_insert_step {𝕜 : Type*} [CommRing 𝕜] (a b c : 𝕜) :
    a * (b * c) = b * (a * c) := by
  ring

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def relativeBKWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def relativeBKWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem relativeBK_mat2_noncomm_witness :
    relativeBKWitnessA * relativeBKWitnessB ≠ relativeBKWitnessB * relativeBKWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [relativeBKWitnessA, relativeBKWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Certified Peirce Block Coupling, Schur Relative Determinant, & `P ↔ Q` Duality -/

/-- Coupled Peirce Hamiltonian `H = H₀ + PHQ + QHP` in block coordinates `nP ⊕ nQ`. -/
def coupledPeirceH {𝕜 nP nQ : Type*}
    (A : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D : Matrix nQ nQ 𝕜) :
    Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜 :=
  Matrix.fromBlocks A B C D

/-- Decoupled reference Peirce Hamiltonian `H₀ = PHP + QHQ`. -/
def decoupledPeirceH {𝕜 nP nQ : Type*} [Zero 𝕜]
    (A : Matrix nP nP 𝕜) (D : Matrix nQ nQ 𝕜) :
    Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜 :=
  Matrix.fromBlocks A 0 0 D

/-- Polarized `P`-sector self-energy `Σ_P = B R_Q⁽⁰⁾ C`. -/
def selfEnergyP {𝕜 nP nQ : Type*} [Fintype nQ] [Mul 𝕜] [AddCommMonoid 𝕜]
    (B : Matrix nP nQ 𝕜) (RQ0 : Matrix nQ nQ 𝕜) (C : Matrix nQ nP 𝕜) :
    Matrix nP nP 𝕜 :=
  B * RQ0 * C

/-- Complementary `Q`-sector self-energy `Σ_Q = C R_P⁽⁰⁾ B`. -/
def selfEnergyQ {𝕜 nP nQ : Type*} [Fintype nP] [Mul 𝕜] [AddCommMonoid 𝕜]
    (C : Matrix nQ nP 𝕜) (RP0 : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜) :
    Matrix nQ nQ 𝕜 :=
  C * RP0 * B

/-- Finite relative determinant `D_rel(z) = det(zI - H) / det(zI - H₀)`. -/
def relativeDet {𝕜 nP nQ : Type*} [Field 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D : Matrix nQ nQ 𝕜) (z : 𝕜) : 𝕜 :=
  Matrix.det (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - coupledPeirceH A B C D) /
    Matrix.det (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - decoupledPeirceH A D)

lemma det_ne_zero_of_right_inv
    {𝕜 n : Type*} [CommRing 𝕜] [Nontrivial 𝕜] [Fintype n] [DecidableEq n]
    {M R : Matrix n n 𝕜} (hMR : M * R = 1) :
    Matrix.det M ≠ 0 := by
  intro hzero
  have h1 : Matrix.det M * Matrix.det R = 1 := by
    rw [← Matrix.det_mul, hMR, Matrix.det_one]
  rw [hzero, zero_mul] at h1
  exact zero_ne_one h1

lemma z_sub_fromBlocks {𝕜 nP nQ : Type*} [Ring 𝕜] [DecidableEq nP] [DecidableEq nQ]
    (A : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D : Matrix nQ nQ 𝕜) (z : 𝕜) :
    z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (z • 1 - A) (-B) (-C) (z • 1 - D) := by
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

lemma trace_fromBlocks_eq {R nP nQ : Type*} [AddCommMonoid R] [Fintype nP] [Fintype nQ]
    (A : Matrix nP nP R) (B : Matrix nP nQ R)
    (C : Matrix nQ nP R) (D : Matrix nQ nQ R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks]

/-- Certified Schur determinant factorization `det(zI - H) = det(zI_P - A - Σ_P) * det(zI_Q - D)`. -/
theorem det_coupledPeirceH_schur
    {𝕜 nP nQ : Type*} [CommRing 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D RQ0 : Matrix nQ nQ 𝕜) (z : 𝕜)
    (hRQ : (z • (1 : Matrix nQ nQ 𝕜) - D) * RQ0 = 1) :
    Matrix.det (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - coupledPeirceH A B C D) =
      Matrix.det ((z • (1 : Matrix nP nP 𝕜) - A) - selfEnergyP B RQ0 C) *
        Matrix.det (z • (1 : Matrix nQ nQ 𝕜) - D) := by
  unfold coupledPeirceH selfEnergyP
  rw [z_sub_fromBlocks]
  let MP := z • (1 : Matrix nP nP 𝕜) - A
  let MQ := z • (1 : Matrix nQ nQ 𝕜) - D
  have hLDU :
      Matrix.fromBlocks MP (-B) (-C) MQ *
        Matrix.fromBlocks (1 : Matrix nP nP 𝕜) (0 : Matrix nP nQ 𝕜) (RQ0 * C) (1 : Matrix nQ nQ 𝕜) =
        Matrix.fromBlocks (MP - B * RQ0 * C) (-B) (0 : Matrix nQ nP 𝕜) MQ := by
    rw [Matrix.fromBlocks_multiply]
    have h21 : -C * (1 : Matrix nP nP 𝕜) + MQ * (RQ0 * C) = 0 := by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, hRQ, Matrix.one_mul, neg_add_cancel]
    have h11 : MP * (1 : Matrix nP nP 𝕜) + -B * (RQ0 * C) = MP - B * RQ0 * C := by
      rw [Matrix.mul_one, Matrix.neg_mul, ← Matrix.mul_assoc, sub_eq_add_neg]
    have h12 : MP * (0 : Matrix nP nQ 𝕜) + -B * (1 : Matrix nQ nQ 𝕜) = -B := by
      rw [Matrix.mul_zero, zero_add, Matrix.mul_one]
    have h22 : -C * (0 : Matrix nP nQ 𝕜) + MQ * (1 : Matrix nQ nQ 𝕜) = MQ := by
      rw [Matrix.mul_zero, zero_add, Matrix.mul_one]
    rw [h11, h12, h21, h22]
  have hdet1 :
      Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) (0 : Matrix nP nQ 𝕜) (RQ0 * C)
        (1 : Matrix nQ nQ 𝕜)) = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  calc
    Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ)
        = Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ) *
            Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0 (RQ0 * C) (1 : Matrix nQ nQ 𝕜)) := by
          rw [hdet1, mul_one]
    _ = Matrix.det (Matrix.fromBlocks (MP - B * RQ0 * C) (-B) 0 MQ) := by
          rw [← Matrix.det_mul, hLDU]
    _ = Matrix.det (MP - B * RQ0 * C) * Matrix.det MQ := Matrix.det_fromBlocks_zero₂₁ _ _ _

/-- Exact reduction of `D_rel(z)` to the polarized `P`-sector determinant `det(I_P - R_P⁽⁰⁾ Σ_P)`
    and Weinstein–Aronszajn `P ↔ Q` reciprocity `det(I_P - R_P⁽⁰⁾ Σ_P) = det(I_Q - R_Q⁽⁰⁾ Σ_Q)`. -/
theorem relativeDet_eq_schur_and_duality
    {𝕜 nP nQ : Type*} [Field 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A RP0 : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D RQ0 : Matrix nQ nQ 𝕜) (z : 𝕜)
    (hRP : (z • (1 : Matrix nP nP 𝕜) - A) * RP0 = 1)
    (hRQ : (z • (1 : Matrix nQ nQ 𝕜) - D) * RQ0 = 1) :
    relativeDet A B C D z =
        Matrix.det ((1 : Matrix nP nP 𝕜) - RP0 * selfEnergyP B RQ0 C) ∧
      Matrix.det ((1 : Matrix nP nP 𝕜) - RP0 * selfEnergyP B RQ0 C) =
        Matrix.det ((1 : Matrix nQ nQ 𝕜) - RQ0 * selfEnergyQ C RP0 B) := by
  let MP := z • (1 : Matrix nP nP 𝕜) - A
  let MQ := z • (1 : Matrix nQ nQ 𝕜) - D
  have hMP_ne : Matrix.det MP ≠ 0 := det_ne_zero_of_right_inv hRP
  have hMQ_ne : Matrix.det MQ ≠ 0 := det_ne_zero_of_right_inv hRQ
  have hdec :
      Matrix.det (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - decoupledPeirceH A D) =
        Matrix.det MP * Matrix.det MQ := by
    unfold decoupledPeirceH
    rw [z_sub_fromBlocks, neg_zero, neg_zero]
    exact Matrix.det_fromBlocks_zero₂₁ MP 0 MQ
  have hfacP : MP - selfEnergyP B RQ0 C = MP * (1 - RP0 * selfEnergyP B RQ0 C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hRP, Matrix.one_mul]
  have hrelP : relativeDet A B C D z = Matrix.det (1 - RP0 * selfEnergyP B RQ0 C) := by
    unfold relativeDet
    rw [det_coupledPeirceH_schur A B C D RQ0 z hRQ, hdec, hfacP, Matrix.det_mul]
    exact scalar_div_mul_cancel_pair hMP_ne hMQ_ne
  have hLDU_Q :
      Matrix.fromBlocks MP (-B) (-C) MQ *
        Matrix.fromBlocks (1 : Matrix nP nP 𝕜) (RP0 * B) (0 : Matrix nQ nP 𝕜) (1 : Matrix nQ nQ 𝕜) =
        Matrix.fromBlocks MP (0 : Matrix nP nQ 𝕜) (-C) (MQ - selfEnergyQ C RP0 B) := by
    unfold selfEnergyQ
    rw [Matrix.fromBlocks_multiply]
    have h12 : MP * (RP0 * B) + -B * (1 : Matrix nQ nQ 𝕜) = 0 := by
      rw [← Matrix.mul_assoc, hRP, Matrix.one_mul, Matrix.mul_one, add_neg_cancel]
    have h22 : -C * (RP0 * B) + MQ * (1 : Matrix nQ nQ 𝕜) = MQ - C * RP0 * B := by
      rw [Matrix.mul_one, Matrix.neg_mul, ← Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    have h11 : MP * (1 : Matrix nP nP 𝕜) + -B * (0 : Matrix nQ nP 𝕜) = MP := by
      rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    have h21 : -C * (1 : Matrix nP nP 𝕜) + MQ * (0 : Matrix nQ nP 𝕜) = -C := by
      rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    rw [h11, h12, h21, h22]
  have hdetQ :
      Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ) =
        Matrix.det MP * Matrix.det (MQ - selfEnergyQ C RP0 B) := by
    have h1 :
        Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) (RP0 * B) 0 (1 : Matrix nQ nQ 𝕜)) = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    calc
      Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ)
          = Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ) *
              Matrix.det (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) (RP0 * B) 0 (1 : Matrix nQ nQ 𝕜)) := by
            rw [h1, mul_one]
      _ = Matrix.det (Matrix.fromBlocks MP 0 (-C) (MQ - selfEnergyQ C RP0 B)) := by
            rw [← Matrix.det_mul, hLDU_Q]
      _ = Matrix.det MP * Matrix.det (MQ - selfEnergyQ C RP0 B) :=
            Matrix.det_fromBlocks_zero₁₂ _ _ _
  have hfacQ : MQ - selfEnergyQ C RP0 B = MQ * (1 - RQ0 * selfEnergyQ C RP0 B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hRQ, Matrix.one_mul]
  have hrelQ : relativeDet A B C D z = Matrix.det (1 - RQ0 * selfEnergyQ C RP0 B) := by
    unfold relativeDet coupledPeirceH
    rw [z_sub_fromBlocks, hdetQ, hdec, hfacQ, Matrix.det_mul]
    exact scalar_div_mul_cancel_left_pair hMP_ne hMQ_ne
  exact ⟨hrelP, hrelP.symm.trans hrelQ⟩

/-! ## 2. Feshbach–Woodbury Block Resolvent, Dwell-Time Trace Shift, & Relative Berezinian -/

/-- Full coupled block resolvent `(zI - H)⁻¹` reconstructed from `R_Q⁽⁰⁾` and `R_eff`. -/
def coupledBlockResolvent {𝕜 nP nQ : Type*}
    [Fintype nP] [Fintype nQ] [Ring 𝕜]
    (B : Matrix nP nQ 𝕜) (C : Matrix nQ nP 𝕜)
    (RQ0 : Matrix nQ nQ 𝕜) (Reff : Matrix nP nP 𝕜) :
    Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜 :=
  Matrix.fromBlocks Reff (Reff * B * RQ0) (RQ0 * C * Reff) (RQ0 + RQ0 * C * Reff * B * RQ0)

/-- Decoupled block resolvent `(zI - H₀)⁻¹ = R_P⁽⁰⁾ ⊕ R_Q⁽⁰⁾`. -/
def decoupledBlockResolvent {𝕜 nP nQ : Type*} [Zero 𝕜]
    (RP0 : Matrix nP nP 𝕜) (RQ0 : Matrix nQ nQ 𝕜) :
    Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜 :=
  Matrix.fromBlocks RP0 0 0 RQ0

/-- Certified block inversion `(zI - H) * coupledBlockResolvent = I`. -/
theorem coupledBlockResolvent_certified
    {𝕜 nP nQ : Type*} [Ring 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D RQ0 : Matrix nQ nQ 𝕜) (Reff : Matrix nP nP 𝕜) (z : 𝕜)
    (hRQ : (z • (1 : Matrix nQ nQ 𝕜) - D) * RQ0 = 1)
    (hReff : ((z • (1 : Matrix nP nP 𝕜) - A) - selfEnergyP B RQ0 C) * Reff = 1) :
    (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - coupledPeirceH A B C D) *
      coupledBlockResolvent B C RQ0 Reff = 1 := by
  unfold coupledPeirceH coupledBlockResolvent
  rw [z_sub_fromBlocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      (z • (1 : Matrix nP nP 𝕜) - A) * Reff + -B * (RQ0 * C * Reff)
          = ((z • (1 : Matrix nP nP 𝕜) - A) - selfEnergyP B RQ0 C) * Reff := by
              unfold selfEnergyP
              simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 1 := hReff
  · calc
      (z • (1 : Matrix nP nP 𝕜) - A) * (Reff * B * RQ0) +
          -B * (RQ0 + RQ0 * C * Reff * B * RQ0)
          = (((z • (1 : Matrix nP nP 𝕜) - A) - selfEnergyP B RQ0 C) * Reff) * B * RQ0 -
              B * RQ0 := by
                unfold selfEnergyP
                simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
                  Matrix.mul_assoc]
                abel
      _ = 0 := by rw [hReff, Matrix.one_mul, sub_self]
  · rw [Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRQ, Matrix.one_mul,
        neg_add_cancel]
  · have hstep :
        (z • (1 : Matrix nQ nQ 𝕜) - D) * (RQ0 + RQ0 * C * Reff * B * RQ0) =
          1 + C * Reff * B * RQ0 := by
      rw [Matrix.mul_add, hRQ]
      congr 1
      calc
        (z • (1 : Matrix nQ nQ 𝕜) - D) * (RQ0 * C * Reff * B * RQ0)
            = ((z • (1 : Matrix nQ nQ 𝕜) - D) * RQ0) * (C * Reff * B * RQ0) := by
                simp only [Matrix.mul_assoc]
        _ = C * Reff * B * RQ0 := by rw [hRQ, Matrix.one_mul]
    rw [Matrix.neg_mul, hstep]
    have hassoc : C * (Reff * B * RQ0) = C * Reff * B * RQ0 := by simp only [Matrix.mul_assoc]
    rw [hassoc]
    abel

theorem decoupledBlockResolvent_certified
    {𝕜 nP nQ : Type*} [Ring 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A RP0 : Matrix nP nP 𝕜) (D RQ0 : Matrix nQ nQ 𝕜) (z : 𝕜)
    (hRP : (z • (1 : Matrix nP nP 𝕜) - A) * RP0 = 1)
    (hRQ : (z • (1 : Matrix nQ nQ 𝕜) - D) * RQ0 = 1) :
    (z • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - decoupledPeirceH A D) *
      decoupledBlockResolvent RP0 RQ0 = 1 := by
  unfold decoupledPeirceH decoupledBlockResolvent
  rw [z_sub_fromBlocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [hRP, hRQ]

/-- Exact polarized Feshbach trace-shift formula including the discarded-sector dwell-time
    correction `B (R_Q⁽⁰⁾)² C = -Σ_P'(z)`. -/
theorem feshbach_trace_shift_eq_polarized
    {𝕜 nP nQ : Type*} [CommRing 𝕜] [Fintype nP] [DecidableEq nP] [Fintype nQ]
    (B : Matrix nP nQ 𝕜) (C : Matrix nQ nP 𝕜)
    (RP0 Reff : Matrix nP nP 𝕜) (RQ0 : Matrix nQ nQ 𝕜) :
    Matrix.trace (coupledBlockResolvent B C RQ0 Reff - decoupledBlockResolvent RP0 RQ0) =
      Matrix.trace (Reff * (1 + B * (RQ0 * RQ0) * C) - RP0) := by
  rw [Matrix.trace_sub]
  unfold coupledBlockResolvent decoupledBlockResolvent
  rw [trace_fromBlocks_eq, trace_fromBlocks_eq]
  have hcyc :
      Matrix.trace (RQ0 * C * Reff * B * RQ0) =
        Matrix.trace (Reff * (B * (RQ0 * RQ0) * C)) := by
    have hassoc1 : RQ0 * C * Reff * B * RQ0 = (RQ0 * C) * (Reff * B * RQ0) := by
      simp only [Matrix.mul_assoc]
    have hassoc2 : (Reff * B * RQ0) * (RQ0 * C) = Reff * (B * (RQ0 * RQ0) * C) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.trace_mul_comm (RQ0 * C) (Reff * B * RQ0), hassoc2]
  rw [Matrix.trace_add, hcyc, Matrix.trace_sub, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add]
  exact scalar_trace_shift_step Reff.trace RQ0.trace (Reff * (B * (RQ0 * RQ0) * C)).trace RP0.trace

private lemma hasDerivAt_finset_prod_aux {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]
    (s : Finset ι) (f : ι → 𝕜 → 𝕜) (f' : ι → 𝕜) (x₀ : 𝕜)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x₀) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x₀) x₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x₀ (1 : 𝕜)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    have hsum :
        (∑ i ∈ s, f' i * ∏ j ∈ (insert a s).erase i, f j x₀) =
          f a x₀ * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hxi, h⟩ => h.elim Or.inl fun hxs => Or.inr ⟨hxi, hxs⟩,
          fun h => h.elim (fun hx => by subst hx; exact ⟨hne.symm, Or.inl rfl⟩)
            fun ⟨hxi, hxs⟩ => ⟨hxi, Or.inr hxs⟩⟩
      have hnotmem : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [herase, Finset.prod_insert hnotmem]
      exact scalar_prod_insert_step (f' i) (f a x₀) (∏ j ∈ s.erase i, f j x₀)
    have hderiv_eq :
        f' a * (∏ i ∈ s, f i x₀) + f a x₀ * (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x₀) =
          ∑ i ∈ insert a s, f' i * ∏ j ∈ (insert a s).erase i, f j x₀ := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, hsum]
    exact (hfa.mul hfs).congr_deriv hderiv_eq

private lemma exists_ne_of_perm_ne_one_aux {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Equiv.Perm n} (hσ : σ ≠ 1) (i : n) :
    ∃ j ∈ (Finset.univ : Finset n).erase i, σ j ≠ j := by
  by_contra h
  have hfix : ∀ j ∈ (Finset.univ : Finset n).erase i, σ j = j :=
    fun j hj => by_contra fun hne => h ⟨j, hj, hne⟩
  apply hσ
  ext x
  simp only [Equiv.Perm.one_apply]
  by_cases hxi : x = i
  · subst hxi
    by_contra hne
    exact hne (σ.injective (hfix (σ x) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
  · exact hfix x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)

private lemma hasDerivAt_det_resolvent_aux
    {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (H R : Matrix n n 𝕜) (z₀ : 𝕜)
    (hR : (z₀ • (1 : Matrix n n 𝕜) - H) * R = 1) :
    HasDerivAt (fun z : 𝕜 => Matrix.det (z • (1 : Matrix n n 𝕜) - H))
      (Matrix.det (z₀ • (1 : Matrix n n 𝕜) - H) * Matrix.trace R) z₀ := by
  have hd0 : HasDerivAt (fun t : 𝕜 => Matrix.det (1 + t • R)) (Matrix.trace R) 0 := by
    have hfun :
        (fun t : 𝕜 => Matrix.det (1 + t • R)) =
          fun t : 𝕜 => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
            ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
              ∏ i ∈ (Finset.univ : Finset n), ((1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i) := by
      ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    have hterm :
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
          HasDerivAt
            (fun t : 𝕜 => ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
              ∏ i ∈ (Finset.univ : Finset n), ((1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i))
            (((Equiv.Perm.sign σ : ℤ) : 𝕜) *
              ∑ i ∈ (Finset.univ : Finset n),
                R (σ i) i * ∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ j) j)
            0 := by
      intro σ _
      refine HasDerivAt.const_mul _ ?_
      simpa using hasDerivAt_finset_prod_aux (Finset.univ : Finset n)
        (fun i t => (1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i) (fun i => R (σ i) i) 0
        (fun i _ => by
          simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (R (σ i) i)).const_add
            ((1 : Matrix n n 𝕜) (σ i) i))
    have hsum_eq :
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
          ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
            ∑ i ∈ (Finset.univ : Finset n),
              R (σ i) i * ∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ j) j) =
        Matrix.trace R := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
      · have hdiag : ∀ i : n, (∏ j ∈ (Finset.univ : Finset n).erase i,
            (1 : Matrix n n 𝕜) ((1 : Equiv.Perm n) j) j) = 1 :=
          fun i => Finset.prod_eq_one fun j _ => by
            rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]
        simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
          Equiv.Perm.one_apply, hdiag, mul_one]
        rfl
      · intro σ _ hσ
        suffices hz :
            (∑ i ∈ (Finset.univ : Finset n),
              R (σ i) i * ∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ j) j) = 0 by
          rw [hz, mul_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨j, hjmem, hjne⟩ := exists_ne_of_perm_ne_one_aux hσ i
        have hp0 : (∏ k ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ k) k) = 0 :=
          Finset.prod_eq_zero hjmem (Matrix.one_apply_ne hjne)
        rw [hp0, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    exact (HasDerivAt.fun_sum hterm).congr_deriv hsum_eq
  have hfac :
      (fun z : 𝕜 => Matrix.det (z • (1 : Matrix n n 𝕜) - H)) =
        fun z : 𝕜 => Matrix.det (z₀ • (1 : Matrix n n 𝕜) - H) *
          Matrix.det (1 + (z - z₀) • R) := by
    ext z
    rw [← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hR]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfac]
  have hsub : HasDerivAt (fun z : 𝕜 => z - z₀) 1 z₀ := by
    simpa using (hasDerivAt_id z₀).sub_const z₀
  exact ((hd0.comp_of_eq z₀ hsub (sub_self z₀).symm).congr_deriv (mul_one _)).const_mul _

/-- §9 Boxed Theorem (Certified Relative Determinant–Resolvent–Schur Identity):
    `D_rel'(z₀) / D_rel(z₀) = Tr((z₀I - H)⁻¹ - (z₀I - H₀)⁻¹) = Tr_P(R_eff(I + B(R_Q⁽⁰⁾)²C) - R_P⁽⁰⁾)`. -/
theorem logDeriv_relativeDet_eq_trace_shift
    {𝕜 nP nQ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (A RP0 Reff : Matrix nP nP 𝕜) (B : Matrix nP nQ 𝕜)
    (C : Matrix nQ nP 𝕜) (D RQ0 : Matrix nQ nQ 𝕜) (z₀ : 𝕜)
    (hRP : (z₀ • (1 : Matrix nP nP 𝕜) - A) * RP0 = 1)
    (hRQ : (z₀ • (1 : Matrix nQ nQ 𝕜) - D) * RQ0 = 1)
    (hReff : ((z₀ • (1 : Matrix nP nP 𝕜) - A) - selfEnergyP B RQ0 C) * Reff = 1) :
    let R := coupledBlockResolvent B C RQ0 Reff
    let R0 := decoupledBlockResolvent RP0 RQ0
    deriv (relativeDet A B C D) z₀ / relativeDet A B C D z₀ = Matrix.trace (R - R0) ∧
      Matrix.trace (R - R0) = Matrix.trace (Reff * (1 + B * (RQ0 * RQ0) * C) - RP0) := by
  dsimp only
  let R := coupledBlockResolvent B C RQ0 Reff
  let R0 := decoupledBlockResolvent RP0 RQ0
  have hcertH := coupledBlockResolvent_certified A B C D RQ0 Reff z₀ hRQ hReff
  have hcertH0 := decoupledBlockResolvent_certified A RP0 D RQ0 z₀ hRP hRQ
  have hdH := hasDerivAt_det_resolvent_aux (coupledPeirceH A B C D) R z₀ hcertH
  have hdH0 := hasDerivAt_det_resolvent_aux (decoupledPeirceH A D) R0 z₀ hcertH0
  have hneH : Matrix.det (z₀ • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - coupledPeirceH A B C D) ≠ 0 :=
    det_ne_zero_of_right_inv hcertH
  have hneH0 :
      Matrix.det (z₀ • (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - decoupledPeirceH A D) ≠ 0 :=
    det_ne_zero_of_right_inv hcertH0
  have hdiv :
      HasDerivAt (relativeDet A B C D)
        (relativeDet A B C D z₀ * Matrix.trace (R - R0)) z₀ := by
    unfold relativeDet
    refine (hdH.div hdH0 hneH0).congr_deriv ?_
    rw [Matrix.trace_sub]
    exact scalar_log_div_rule hneH0
  have hrel_ne : relativeDet A B C D z₀ ≠ 0 := div_ne_zero hneH hneH0
  refine ⟨?_, feshbach_trace_shift_eq_polarized B C RP0 Reff RQ0⟩
  rw [hdiv.deriv]
  exact mul_div_cancel_left₀ _ hrel_ne

/-- Graded Relative Spectral Berezinian `B_rel(z) = D_rel⁺(z) / D_rel⁻(z)`. -/
def relativeBerezinian {𝕜 nP0 nQ0 nP1 nQ1 : Type*} [Field 𝕜]
    [Fintype nP0] [DecidableEq nP0] [Fintype nQ0] [DecidableEq nQ0]
    [Fintype nP1] [DecidableEq nP1] [Fintype nQ1] [DecidableEq nQ1]
    (A0 : Matrix nP0 nP0 𝕜) (B0 : Matrix nP0 nQ0 𝕜)
    (C0 : Matrix nQ0 nP0 𝕜) (D0 : Matrix nQ0 nQ0 𝕜)
    (A1 : Matrix nP1 nP1 𝕜) (B1 : Matrix nP1 nQ1 𝕜)
    (C1 : Matrix nQ1 nP1 𝕜) (D1 : Matrix nQ1 nQ1 𝕜) (z : 𝕜) : 𝕜 :=
  relativeDet A0 B0 C0 D0 z / relativeDet A1 B1 C1 D1 z

/-- Graded Relative Spectral Berezinian Trace-Shift Theorem. -/
theorem logDeriv_relativeBerezinian_eq_supertrace_shift
    {𝕜 nP0 nQ0 nP1 nQ1 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype nP0] [DecidableEq nP0] [Fintype nQ0] [DecidableEq nQ0]
    [Fintype nP1] [DecidableEq nP1] [Fintype nQ1] [DecidableEq nQ1]
    (A0 RP0_0 Reff0 : Matrix nP0 nP0 𝕜) (B0 : Matrix nP0 nQ0 𝕜)
    (C0 : Matrix nQ0 nP0 𝕜) (D0 RQ0_0 : Matrix nQ0 nQ0 𝕜)
    (A1 RP0_1 Reff1 : Matrix nP1 nP1 𝕜) (B1 : Matrix nP1 nQ1 𝕜)
    (C1 : Matrix nQ1 nP1 𝕜) (D1 RQ0_1 : Matrix nQ1 nQ1 𝕜) (z₀ : 𝕜)
    (hRP0 : (z₀ • 1 - A0) * RP0_0 = 1) (hRQ0 : (z₀ • 1 - D0) * RQ0_0 = 1)
    (hReff0 : ((z₀ • 1 - A0) - selfEnergyP B0 RQ0_0 C0) * Reff0 = 1)
    (hRP1 : (z₀ • 1 - A1) * RP0_1 = 1) (hRQ1 : (z₀ • 1 - D1) * RQ0_1 = 1)
    (hReff1 : ((z₀ • 1 - A1) - selfEnergyP B1 RQ0_1 C1) * Reff1 = 1) :
    deriv (relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1) z₀ /
        relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 z₀ =
      Matrix.trace (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0) -
        Matrix.trace (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1) := by
  have hcertH0 := coupledBlockResolvent_certified A0 B0 C0 D0 RQ0_0 Reff0 z₀ hRQ0 hReff0
  have hcertD0 := decoupledBlockResolvent_certified A0 RP0_0 D0 RQ0_0 z₀ hRP0 hRQ0
  have hcertH1 := coupledBlockResolvent_certified A1 B1 C1 D1 RQ0_1 Reff1 z₀ hRQ1 hReff1
  have hcertD1 := decoupledBlockResolvent_certified A1 RP0_1 D1 RQ0_1 z₀ hRP1 hRQ1
  have hne0 : relativeDet A0 B0 C0 D0 z₀ ≠ 0 :=
    div_ne_zero (det_ne_zero_of_right_inv hcertH0) (det_ne_zero_of_right_inv hcertD0)
  have hne1 : relativeDet A1 B1 C1 D1 z₀ ≠ 0 :=
    div_ne_zero (det_ne_zero_of_right_inv hcertH1) (det_ne_zero_of_right_inv hcertD1)
  have hd0 :
      HasDerivAt (relativeDet A0 B0 C0 D0)
        (relativeDet A0 B0 C0 D0 z₀ *
          Matrix.trace (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0)) z₀ := by
    have hdiff0 : DifferentiableAt 𝕜 (relativeDet A0 B0 C0 D0) z₀ :=
      ((hasDerivAt_det_resolvent_aux _ _ z₀ hcertH0).div
        (hasDerivAt_det_resolvent_aux _ _ z₀ hcertD0)
        (det_ne_zero_of_right_inv hcertD0)).differentiableAt
    have hlog0 := logDeriv_relativeDet_eq_trace_shift A0 RP0_0 Reff0 B0 C0 D0 RQ0_0 z₀
      hRP0 hRQ0 hReff0
    have heq : deriv (relativeDet A0 B0 C0 D0) z₀ =
        relativeDet A0 B0 C0 D0 z₀ *
          Matrix.trace (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0) := by
      rw [← hlog0.2, ← hlog0.1, mul_div_cancel₀ _ hne0]
    exact heq ▸ hdiff0.hasDerivAt
  have hd1 :
      HasDerivAt (relativeDet A1 B1 C1 D1)
        (relativeDet A1 B1 C1 D1 z₀ *
          Matrix.trace (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1)) z₀ := by
    have hdiff1 : DifferentiableAt 𝕜 (relativeDet A1 B1 C1 D1) z₀ :=
      ((hasDerivAt_det_resolvent_aux _ _ z₀ hcertH1).div
        (hasDerivAt_det_resolvent_aux _ _ z₀ hcertD1)
        (det_ne_zero_of_right_inv hcertD1)).differentiableAt
    have hlog1 := logDeriv_relativeDet_eq_trace_shift A1 RP0_1 Reff1 B1 C1 D1 RQ0_1 z₀
      hRP1 hRQ1 hReff1
    have heq : deriv (relativeDet A1 B1 C1 D1) z₀ =
        relativeDet A1 B1 C1 D1 z₀ *
          Matrix.trace (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1) := by
      rw [← hlog1.2, ← hlog1.1, mul_div_cancel₀ _ hne1]
    exact heq ▸ hdiff1.hasDerivAt
  have hB :
      HasDerivAt (relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1)
        (relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 z₀ *
          (Matrix.trace (Reff0 * (1 + B0 * (RQ0_0 * RQ0_0) * C0) - RP0_0) -
            Matrix.trace (Reff1 * (1 + B1 * (RQ0_1 * RQ0_1) * C1) - RP0_1))) z₀ := by
    unfold relativeBerezinian
    exact (hd0.div hd1 hne1).congr_deriv (scalar_log_div_rule hne1)
  rw [hB.deriv]
  exact mul_div_cancel_left₀ _ (div_ne_zero hne0 hne1)

/-! ## 3. Graded Krein Spectral Shift Function `ξ`, Lifshitz–Krein Trace Formula, & Parity Positivity -/

private lemma intervalIntegral_finset_sum_rbk {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      have hsum : (∑ j ∈ s, f j) = fun t => ∑ j ∈ s, f j t := funext fun t => Finset.sum_apply t s f
      rw [← hsum]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hcongr :
        (∫ t in a..b, ∑ j ∈ insert i s, f j t) =
          ∫ t in a..b, f i t + ∑ j ∈ s, f j t :=
      intervalIntegral.integral_congr fun t _ => Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add h1 h2,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Total virtual charge `∫ 1 d(δw)` of a finitely supported spectral shift measure `δw : ℝ →₀ ℝ`. -/
def totalVirtualCharge (δw : ℝ →₀ ℝ) : ℝ :=
  ∑ μ ∈ δw.support, δw μ

/-- Graded Krein spectral shift function `ξ(δw, λ) = -∑_{μ < λ} δw(μ)`. -/
def kreinShift (δw : ℝ →₀ ℝ) (lam : ℝ) : ℝ :=
  -∑ μ ∈ δw.support, if μ < lam then δw μ else 0

/-- Compact support of `ξ(δw, ·)` outside `[a, b]` whenever `totalVirtualCharge δw = 0`. -/
theorem kreinShift_compact_support {δw : ℝ →₀ ℝ} {a b : ℝ}
    (hcharge : totalVirtualCharge δw = 0)
    (hsupp : ∀ μ ∈ δw.support, a ≤ μ ∧ μ ≤ b) :
    (∀ lam ≤ a, kreinShift δw lam = 0) ∧ (∀ lam > b, kreinShift δw lam = 0) := by
  refine ⟨fun lam hlam => ?_, fun lam hlam => ?_⟩
  · unfold kreinShift
    suffices hz : (∑ μ ∈ δw.support, if μ < lam then δw μ else 0) = 0 by rw [hz, neg_zero]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have haμ := (hsupp μ hμ).1
    exact ite_eq_right (by linarith)
  · unfold kreinShift
    have heq :
        (∑ μ ∈ δw.support, if μ < lam then δw μ else 0) = totalVirtualCharge δw := by
      unfold totalVirtualCharge
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμb := (hsupp μ hμ).2
      exact ite_eq_left (lt_of_le_of_lt hμb hlam)
    rw [heq, hcharge, neg_zero]

/-- Graded Lifshitz–Krein Trace Formula: for any `C¹` observable `f` and zero-net-charge
    spectral shift measure `δw = ν_H - ν_{H₀}` supported in `[a, b]`,
    `∑_μ δw(μ) f(μ) = ∫_a^b f'(λ) ξ(δw, λ) dλ`. -/
theorem lifshitz_krein_trace_formula
    {δw : ℝ →₀ ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (hcharge : totalVirtualCharge δw = 0)
    (hsupp : ∀ μ ∈ δw.support, a ≤ μ ∧ μ ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f') :
    (∑ μ ∈ δw.support, δw μ * f μ) =
      ∫ lam in a..b, f' lam * kreinShift δw lam := by
  have hstep :
      ∀ μ ∈ δw.support,
        IntervalIntegrable (fun lam : ℝ => if μ < lam then f' lam else 0)
            MeasureTheory.volume a b ∧
          (∫ lam in a..b, (if μ < lam then f' lam else 0)) = f b - f μ := by
    intro μ hμ
    obtain ⟨haμ, hμb⟩ := hsupp μ hμ
    have hintL :
        IntervalIntegrable (fun lam : ℝ => if μ < lam then f' lam else 0)
          MeasureTheory.volume a μ := by
      have haeL :
          (fun _ : ℝ => (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a μ)]
            (fun lam : ℝ => if μ < lam then f' lam else 0) := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        exact Filter.Eventually.of_forall fun lam hlam => by
          rw [Set.uIoc_of_le haμ] at hlam
          exact (ite_eq_right (not_lt.mpr hlam.2)).symm
      exact (continuous_const.intervalIntegrable a μ).congr_ae haeL
    have hintR :
        IntervalIntegrable (fun lam : ℝ => if μ < lam then f' lam else 0)
          MeasureTheory.volume μ b := by
      have haeR :
          f' =ᵐ[MeasureTheory.volume.restrict (Set.uIoc μ b)]
            (fun lam : ℝ => if μ < lam then f' lam else 0) := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        exact Filter.Eventually.of_forall fun lam hlam => by
          rw [Set.uIoc_of_le hμb] at hlam
          exact (ite_eq_left hlam.1).symm
      exact (hf'_cont.intervalIntegrable μ b).congr_ae haeR
    refine ⟨hintL.trans hintR, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
    have hvalL : (∫ lam in a..μ, (if μ < lam then f' lam else 0)) = 0 := by
      have hcL :
          (∫ lam in a..μ, (if μ < lam then f' lam else 0)) = ∫ _lam in a..μ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun lam hlam => ?_
        rw [Set.uIcc_of_le haμ] at hlam
        exact ite_eq_right (not_lt.mpr hlam.2)
      rw [hcL]; simp
    have hvalR : (∫ lam in μ..b, (if μ < lam then f' lam else 0)) = f b - f μ := by
      have hcR :
          (∫ lam in μ..b, (if μ < lam then f' lam else 0)) = ∫ lam in μ..b, f' lam := by
        refine intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun lam hlam => ?_)
        rw [Set.uIoc_of_le hμb] at hlam
        exact ite_eq_left hlam.1
      rw [hcR,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
            (hf'_cont.intervalIntegrable μ b)]
    rw [hvalL, hvalR, zero_add]
  have hrew :
      (∫ lam in a..b, f' lam * kreinShift δw lam) =
        ∫ lam in a..b,
          ∑ μ ∈ δw.support, (-δw μ) * (if μ < lam then f' lam else 0) := by
    refine intervalIntegral.integral_congr fun lam _ => ?_
    unfold kreinShift
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hlt : μ < lam <;> simp [hlt, mul_comm]
  rw [hrew, intervalIntegral_finset_sum_rbk]
  · have hcalc :
        (∑ μ ∈ δw.support, ∫ lam in a..b, (-δw μ) * (if μ < lam then f' lam else 0)) =
          -(f b * totalVirtualCharge δw) + ∑ μ ∈ δw.support, δw μ * f μ := by
      have h1 :
          (∑ μ ∈ δw.support, ∫ lam in a..b, (-δw μ) * (if μ < lam then f' lam else 0)) =
            ∑ μ ∈ δw.support, (-(δw μ * f b) + δw μ * f μ) := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [intervalIntegral.integral_const_mul, (hstep μ hμ).2]
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      unfold totalVirtualCharge
      rw [Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcalc, hcharge, mul_zero, neg_zero, zero_add]
  · intro μ hμ
    exact (hstep μ hμ).1.const_mul (-δw μ)

/-- Orientation-odd reflection symmetry `r_* δw = -δw` (§3). -/
def isOrientationOdd (δw : ℝ →₀ ℝ) : Prop :=
  ∀ x : ℝ, δw (-x) = -δw x

/-- Every orientation-odd finitely supported measure automatically has `δw(0) = 0`
    and `totalVirtualCharge δw = 0`. -/
theorem orientationOdd_zero_and_charge_zero {δw : ℝ →₀ ℝ} (hodd : isOrientationOdd δw) :
    δw 0 = 0 ∧ totalVirtualCharge δw = 0 := by
  have h0 : δw 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  refine ⟨h0, ?_⟩
  unfold totalVirtualCharge
  have hbij :
      (∑ x ∈ δw.support, δw x) = ∑ y ∈ δw.support, (-δw y) := by
    refine Finset.sum_bij (fun x _ => -x) (fun x hx => ?_) (fun _ _ _ _ h => neg_inj.mp h)
      (fun y hy => ⟨-y, ?_, neg_neg y⟩) (fun x _ => ?_)
    · rw [Finsupp.mem_support_iff] at hx ⊢
      rw [hodd x]; exact neg_ne_zero.mpr hx
    · rw [Finsupp.mem_support_iff] at hy ⊢
      rw [hodd y]; exact neg_ne_zero.mpr hy
    · rw [hodd x, neg_neg]
  rw [Finset.sum_neg_distrib] at hbij
  linarith

/-- Parity-Positivity Resolution (§3, §4, §6): if `δw` is orientation-odd and nonnegative on the
    positive-frequency chamber `(0, ∞)`, then its Krein spectral shift `ξ(δw, λ)` is globally
    nonnegative at every real frequency `λ ∈ ℝ`. -/
theorem kreinShift_nonneg_of_orientationOdd_posChamber
    {δw : ℝ →₀ ℝ} (hodd : isOrientationOdd δw)
    (hpos : ∀ x : ℝ, 0 < x → 0 ≤ δw x) (lam : ℝ) :
    0 ≤ kreinShift δw lam := by
  obtain ⟨h0, hcharge⟩ := orientationOdd_zero_and_charge_zero hodd
  rcases le_or_gt 0 lam with hlam | hlam
  · have htail :
        kreinShift δw lam = ∑ μ ∈ δw.support, if lam ≤ μ then δw μ else 0 := by
      have hsum :
          totalVirtualCharge δw + kreinShift δw lam =
            ∑ μ ∈ δw.support, if lam ≤ μ then δw μ else 0 := by
        unfold totalVirtualCharge kreinShift
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        by_cases hlt : μ < lam
        · have hnot : ¬lam ≤ μ := not_le.mpr hlt
          simp [hlt, hnot]
        · have hle : lam ≤ μ := not_lt.mp hlt
          simp [hlt, hle]
      linarith
    rw [htail]
    refine Finset.sum_nonneg fun μ _ => ?_
    by_cases hle : lam ≤ μ
    · rw [ite_eq_left hle]
      rcases eq_or_lt_of_le (le_trans hlam hle) with heq | hgt
      · rw [← heq, h0]
      · exact hpos μ hgt
    · rw [ite_eq_right hle]
  · unfold kreinShift
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun μ _ => ?_
    by_cases hlt : μ < lam
    · rw [ite_eq_left hlt, ← hodd μ]
      exact hpos (-μ) (by linarith)
    · rw [ite_eq_right hlt, neg_zero]

/-! ## 4. Birman–Krein Scattering Phase-Delay & Arithmetic / Galois Realizations -/

/-- Regularized Birman–Krein Wigner–Smith time-delay density at height `ε > 0` matches the
    Poisson-kernel derivative integrated against Krein's spectral shift `ξ(δw, λ)`. -/
theorem birmanKrein_wignerSmith_eq_kreinShift_integral
    {δw : ℝ →₀ ℝ} {a b E ε : ℝ}
    (hcharge : totalVirtualCharge δw = 0)
    (hsupp : ∀ μ ∈ δw.support, a ≤ μ ∧ μ ≤ b)
    (hε : 0 < ε) :
    (∑ μ ∈ δw.support, δw μ * ((2 * ε) / ((E - μ) ^ 2 + ε ^ 2))) =
      ∫ lam in a..b,
        ((4 * ε * (E - lam)) / ((E - lam) ^ 2 + ε ^ 2) ^ 2) * kreinShift δw lam := by
  have hden_ne : ∀ x : ℝ, (E - x) ^ 2 + ε ^ 2 ≠ 0 :=
    fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  refine lifshitz_krein_trace_formula hcharge hsupp (fun x => ?_) ?_
  · have hsub : HasDerivAt (fun t : ℝ => E - t) (-1) x :=
      ((hasDerivAt_const x E).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun t : ℝ => (E - t) ^ 2 + ε ^ 2) (-2 * (E - x)) x :=
      ((hsub.pow 2).add_const (ε ^ 2)).congr_deriv (by push_cast; ring)
    exact ((hasDerivAt_const x (2 * ε)).div hsq (hden_ne x)).congr_deriv (by ring)
  · refine Continuous.div ?_ ?_ (fun x => pow_ne_zero 2 (hden_ne x))
    · exact continuous_const.mul (continuous_const.sub continuous_id)
    · exact (((continuous_const.sub continuous_id).pow 2).add continuous_const).pow 2

/-- §4 Exact Prime-Oscillator Bernoulli–Todd Susceptibility Factorization:
    `B(β log p) · T(β log p) = β² g_p(β)` where `g_p(β) = (log p)² p^{-β} / (1 - p^{-β})²`. -/
theorem prime_oscillator_bernoulli_mul_todd {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    let x := β * Real.log p
    let B := x / (Real.exp x - 1)
    let T := Real.exp x * B
    let gp := ((Real.log p) ^ 2 * p ^ (-β)) / (1 - p ^ (-β)) ^ 2
    B * T = β ^ 2 * gp := by
  dsimp only
  let x := β * Real.log p
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hx : 0 < x := mul_pos hβ (Real.log_pos hp)
  have hexp_gt : 1 < Real.exp x := by
    simpa only [Real.exp_zero] using Real.exp_strictMono hx
  have hexp_sub_ne : Real.exp x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hexp_gt)
  have hrpow : p ^ (-β) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hp0 (-β)]
    congr 1; dsimp only [x]; ring
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hone_sub_ne : 1 - Real.exp (-x) ≠ 0 := by
    intro h0
    have heq : Real.exp (-x) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, mul_one] at hprod
    exact hexp_sub_ne (sub_eq_zero.mpr hprod)
  rw [hrpow]
  have hnum :
      (x / (Real.exp x - 1)) * (Real.exp x * (x / (Real.exp x - 1))) =
        (x ^ 2 * Real.exp x) / (Real.exp x - 1) ^ 2 := by
    field_simp [hexp_sub_ne]
  have hrhs :
      β ^ 2 * (((Real.log p) ^ 2 * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) =
        (β ^ 2 * (Real.log p) ^ 2 * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by ring
  rw [hnum, hrhs, div_eq_div_iff (pow_ne_zero 2 hexp_sub_ne) (pow_ne_zero 2 hone_sub_ne)]
  calc
    (x ^ 2 * Real.exp x) * (1 - Real.exp (-x)) ^ 2
        = x ^ 2 * (Real.exp x - 2 * (Real.exp x * Real.exp (-x)) +
            (Real.exp x * Real.exp (-x)) * Real.exp (-x)) := by ring
    _ = x ^ 2 * ((Real.exp x * Real.exp (-x)) * Real.exp x -
            2 * (Real.exp x * Real.exp (-x)) + Real.exp (-x)) := by rw [hprod]; ring
    _ = (β ^ 2 * (Real.log p) ^ 2 * Real.exp (-x)) * (Real.exp x - 1) ^ 2 := by
          dsimp only [x]; ring

/-- Local Galois–Artin Euler factor `L_p(s, ρ)⁻¹ = det(I_d - α ρ(Frob_p))` realized as the
    Peirce relative determinant `D_rel(z)` of a `2d × 2d` guide-cavity coupling (`α ≠ 0`). -/
theorem galois_artin_eulerFactor_as_relativeDet
    {G 𝕜 d : Type*} [Monoid G] [Field 𝕜] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix d d 𝕜) (frob : G) (α z : 𝕜) (hα : α ≠ 0) :
    relativeDet
      ((z - 1) • (1 : Matrix d d 𝕜))
      (1 : Matrix d d 𝕜)
      (ρ frob)
      ((z - α⁻¹) • (1 : Matrix d d 𝕜)) z =
        Matrix.det ((1 : Matrix d d 𝕜) - α • ρ frob) := by
  have hMP :
      z • (1 : Matrix d d 𝕜) - (z - 1) • (1 : Matrix d d 𝕜) = 1 := by
    rw [← sub_smul]; simp
  have hMQ :
      (z • (1 : Matrix d d 𝕜) - (z - α⁻¹) • (1 : Matrix d d 𝕜)) *
        (α • (1 : Matrix d d 𝕜)) = 1 := by
    rw [← sub_smul, sub_sub_cancel, smul_mul_smul_comm, Matrix.mul_one, inv_mul_cancel₀ hα, one_smul]
  have hRP :
      (z • (1 : Matrix d d 𝕜) - (z - 1) • (1 : Matrix d d 𝕜)) * (1 : Matrix d d 𝕜) = 1 := by
    rw [hMP, Matrix.mul_one]
  rw [(relativeDet_eq_schur_and_duality _ 1 _ _ _ (α • 1) z hRP hMQ).1]
  unfold selfEnergyP
  simp

end

end InfoGeometry.Spectral.RelativeBirmanKrein
