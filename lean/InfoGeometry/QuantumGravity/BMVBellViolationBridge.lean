/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Quantum.BellCHSHNonlocality
import InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

/-!
# Device-Independent Bell Violation of Newtonian BMV Gravitational Entanglement

Bridges `BMVGravitationalEntanglement` and `BellCHSHNonlocality`:

1. **Local Hadamard equivalence to Bell `|Φ⁺⟩`:**
   `(pauliId ⊗ₖ hadamard2) *ᵥ bmvEvolvedState 0 0 0 Real.pi = bellPhiPlusVec`.
2. **Hadamard conjugation of Tsirelson observables:**
   `hadamard2 * tsirelsonB₀ * hadamard2 = tsirelsonB₀` and
   `hadamard2 * tsirelsonB₁ * hadamard2 = -tsirelsonB₁`.
3. **Device-Independent BMV CHSH Theorem:**
   the unmodified BMV state at cross-phase `Δφ = π` attains exact CHSH value
   `2√2 > 2` under `(pauliZ, pauliX)` and `(tsirelsonB₀, -tsirelsonB₁)`,
   and rules out every finite local hidden-variable model (`no_lhv_model_for_bmv`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.BMVBellViolationBridge

open Matrix
open scoped Kronecker
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Quantum.BellCHSHNonlocality
open InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

local notation "QubitPair" => Fin 2 × Fin 2
local notation "Mat4Bell" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ## 1. Pure scalar helpers (isolated from `Mat2C` / `Mat4Bell`) -/

private lemma scalar_inv_sqrt2_real_sq :
    ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith [hsq]

private lemma invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
  unfold invSqrt2C
  rw [← Complex.ofReal_mul, scalar_inv_sqrt2_real_sq]
  push_cast
  norm_num

private lemma invSqrt2C_triple :
    invSqrt2C * (invSqrt2C * invSqrt2C) + invSqrt2C * (invSqrt2C * invSqrt2C) = invSqrt2C := by
  rw [← mul_assoc, invSqrt2C_mul_self]
  unfold invSqrt2C
  ring

private lemma invSqrt2C_triple_neg :
    -(invSqrt2C * (invSqrt2C * invSqrt2C)) + -(invSqrt2C * (invSqrt2C * invSqrt2C)) = -invSqrt2C := by
  rw [← mul_assoc, invSqrt2C_mul_self]
  unfold invSqrt2C
  ring

private lemma invSqrt2C_half_add_half :
    invSqrt2C * (2 : ℂ)⁻¹ + invSqrt2C * (2 : ℂ)⁻¹ = invSqrt2C := by
  ring

private lemma scalar_corr_flip_pos :
    (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) +
      -((2 : ℂ)⁻¹ * (-((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) +
        -((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹))) = (Real.sqrt 2 : ℂ)⁻¹ := by
  ring

private lemma scalar_corr_same_pos :
    (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) +
      (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  ring

private lemma scalar_corr_flip_neg :
    (2 : ℂ)⁻¹ * (-((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) + -((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) +
      -((2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) = -(Real.sqrt 2 : ℂ)⁻¹ := by
  ring

private lemma exp_neg_I_pi_eq_neg_one :
    Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
  rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma scalar_four_inv_sqrt2 :
    (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹ =
      2 * Real.sqrt 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith [hsq]

/-! ## 2. Local Hadamard unitary & Bell `|Φ⁺⟩` equivalence for BMV -/

/-- Single-qubit Hadamard gate `H = invSqrt2C • !![1, 1; 1, -1]` on `Mat2C`. -/
def hadamard2 : Mat2C :=
  invSqrt2C • !![(1 : ℂ), 1; 1, -1]

/-- Closed non-commutativity witness for `Mat2C`. -/
theorem mat2C_hadamard_noncomm_witness :
    hadamard2 * pauliZ ≠ pauliZ * hadamard2 := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [hadamard2, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, invSqrt2C] at h01
  have him := congrArg Complex.re h01
  simp at him
  have hpos : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

/-- Closed non-commutativity witness for `Mat4Bell`. -/
theorem mat4Bell_hadamard_noncomm_witness :
    (pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ hadamard2) ≠
      (pauliId ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliId) := by
  intro hEq
  have h00 := congrArg (fun M : Mat4Bell => M (0, 0) (0, 0)) hEq
  simp [pauliZ, pauliId, hadamard2, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C] at h00

theorem hadamard2_sq : hadamard2 * hadamard2 = (1 : Mat2C) := by
  unfold hadamard2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2C_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      simp <;> norm_num

theorem hadamard2_conj_pauliZ : hadamard2 * pauliZ * hadamard2 = pauliX := by
  unfold hadamard2 pauliZ pauliX
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2C_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      simp <;> norm_num

theorem hadamard2_conj_pauliX : hadamard2 * pauliX * hadamard2 = pauliZ := by
  unfold hadamard2 pauliZ pauliX
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrt2C_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      simp <;> norm_num

theorem hadamard2_conj_tsirelsonB0 :
    hadamard2 * tsirelsonB₀ * hadamard2 = tsirelsonB₀ := by
  unfold tsirelsonB₀
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hadamard2_conj_pauliZ,
    hadamard2_conj_pauliX, add_comm]

theorem hadamard2_conj_tsirelsonB1 :
    hadamard2 * tsirelsonB₁ * hadamard2 = -tsirelsonB₁ := by
  unfold tsirelsonB₁
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hadamard2_conj_pauliZ,
    hadamard2_conj_pauliX]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rw [← mul_neg]
  congr 1
  exact neg_sub _ _ |>.symm

private lemma bmvClusterState_values (p : QubitPair) :
    bmvEvolvedState 0 0 0 Real.pi p =
      if p = (1, 1) then -(1 / 2 : ℂ) else (1 / 2 : ℂ) := by
  dsimp [bmvEvolvedState, bmvUnitary, bmvInitialState, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [exp_neg_I_pi_eq_neg_one]

/-- **BMV-to-Bell Equivalence:** applying a local Hadamard `I ⊗ H` to the BMV
gravitational cluster state at cross-phase `Δφ = π` produces `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
theorem bmvCluster_hadamard_eq_bellPhiPlus :
    (pauliId ⊗ₖ hadamard2) *ᵥ bmvEvolvedState 0 0 0 Real.pi = bellPhiPlusVec := by
  ext p
  rcases p with ⟨a, b⟩
  rw [Matrix.mulVec]
  simp only [dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pauliId, hadamard2, bmvClusterState_values]
  fin_cases a <;> fin_cases b <;>
    simp [bellPhiPlusVec, invSqrt2C_half_add_half]

/-! ## 3. Direct CHSH violation (`2√2`) & no-LHV theorem on BMV gravity -/

theorem bmvCluster_corr_A0B0 :
    expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
      (bmvEvolvedState 0 0 0 Real.pi) = invSqrt2C := by
  simp [expectation, pauliZ, pauliId, pauliX, tsirelsonB₀,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  rw [bmvClusterState_values (0, 0), bmvClusterState_values (0, 1),
    bmvClusterState_values (1, 0), bmvClusterState_values (1, 1)]
  simp [invSqrt2C]
  have h12 : (starRingEnd ℂ (2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by rw [map_ofNat]
  rw [h12]
  exact scalar_corr_flip_pos

theorem bmvCluster_corr_A0_negB1 :
    expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
      (bmvEvolvedState 0 0 0 Real.pi) = invSqrt2C := by
  simp [expectation, pauliZ, pauliId, pauliX, tsirelsonB₁,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  rw [bmvClusterState_values (0, 0), bmvClusterState_values (0, 1),
    bmvClusterState_values (1, 0), bmvClusterState_values (1, 1)]
  simp [invSqrt2C]
  have h12 : (starRingEnd ℂ (2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by rw [map_ofNat]
  rw [h12]
  exact scalar_corr_same_pos

theorem bmvCluster_corr_A1B0 :
    expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
      (bmvEvolvedState 0 0 0 Real.pi) = invSqrt2C := by
  simp [expectation, pauliZ, pauliId, pauliX, tsirelsonB₀,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  rw [bmvClusterState_values (0, 0), bmvClusterState_values (0, 1),
    bmvClusterState_values (1, 0), bmvClusterState_values (1, 1)]
  simp [invSqrt2C]
  have h12 : (starRingEnd ℂ (2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by rw [map_ofNat]
  rw [h12]
  exact scalar_corr_same_pos

theorem bmvCluster_corr_A1_negB1 :
    expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
      (bmvEvolvedState 0 0 0 Real.pi) = -invSqrt2C := by
  simp [expectation, pauliZ, pauliId, pauliX, tsirelsonB₁,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, invSqrt2C]
  rw [bmvClusterState_values (0, 0), bmvClusterState_values (0, 1),
    bmvClusterState_values (1, 0), bmvClusterState_values (1, 1)]
  simp [invSqrt2C]
  have h12 : (starRingEnd ℂ (2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by rw [map_ofNat]
  rw [h12]
  exact scalar_corr_flip_neg

/-- **BMV CHSH Violation (`2√2 > 2`):**
the unmodified Newtonian BMV gravitational state at cross-phase `Δφ = π` attains exact
Tsirelson CHSH expectation `2√2`. -/
theorem bmvCluster_chsh_tsirelson :
    (expectation (chshOp pauliZ pauliX tsirelsonB₀ (-tsirelsonB₁))
      (bmvEvolvedState 0 0 0 Real.pi)).re = 2 * Real.sqrt 2 := by
  have hexp :
      expectation (chshOp pauliZ pauliX tsirelsonB₀ (-tsirelsonB₁))
          (bmvEvolvedState 0 0 0 Real.pi) =
        expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
            (bmvEvolvedState 0 0 0 Real.pi) +
          expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
            (bmvEvolvedState 0 0 0 Real.pi) +
          expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
            (bmvEvolvedState 0 0 0 Real.pi) -
          expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
            (bmvEvolvedState 0 0 0 Real.pi) := by
    unfold chshOp expectation
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, bmvCluster_corr_A0B0, bmvCluster_corr_A0_negB1,
    bmvCluster_corr_A1B0, bmvCluster_corr_A1_negB1]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, invSqrt2C,
    Complex.ofReal_re]
  exact scalar_four_inv_sqrt2

/-- **BMV Device-Independent Non-Classicality Theorem:**
no finite local hidden-variable probability model `(p, A₀, A₁, B₀, B₁)` bounded in
`[-1, 1]` can reproduce the four quantum gravitational correlators of
`bmvEvolvedState 0 0 0 Real.pi`. -/
theorem no_lhv_model_for_bmv :
    ¬ ∃ (n : ℕ) (p A₀ A₁ B₀ B₁ : Fin n → ℝ),
        (∀ l, 0 ≤ p l) ∧
        (∑ l, p l = 1) ∧
        (∀ l, |A₀ l| ≤ 1) ∧
        (∀ l, |A₁ l| ≤ 1) ∧
        (∀ l, |B₀ l| ≤ 1) ∧
        (∀ l, |B₁ l| ≤ 1) ∧
        lhvCorrelator p A₀ B₀ =
          (expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
            (bmvEvolvedState 0 0 0 Real.pi)).re ∧
        lhvCorrelator p A₀ B₁ =
          (expectation ((pauliZ ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
            (bmvEvolvedState 0 0 0 Real.pi)).re ∧
        lhvCorrelator p A₁ B₀ =
          (expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ tsirelsonB₀))
            (bmvEvolvedState 0 0 0 Real.pi)).re ∧
        lhvCorrelator p A₁ B₁ =
          (expectation ((pauliX ⊗ₖ pauliId) * (pauliId ⊗ₖ (-tsirelsonB₁)))
            (bmvEvolvedState 0 0 0 Real.pi)).re := by
  rintro ⟨n, p, A₀, A₁, B₀, B₁, hp0, hpsum, hA0, hA1, hB0, hB1, h00, h01, h10, h11⟩
  have hbound : |lhvCHSH p A₀ A₁ B₀ B₁| ≤ 2 :=
    lhv_chsh_bound p A₀ A₁ B₀ B₁ hp0 hpsum hA0 hA1 hB0 hB1
  have hs : lhvCHSH p A₀ A₁ B₀ B₁ = 2 * Real.sqrt 2 := by
    unfold lhvCHSH
    rw [h00, h01, h10, h11, bmvCluster_corr_A0B0, bmvCluster_corr_A0_negB1,
      bmvCluster_corr_A1B0, bmvCluster_corr_A1_negB1]
    simp only [invSqrt2C, Complex.neg_re, Complex.ofReal_re]
    exact scalar_four_inv_sqrt2
  have hle : lhvCHSH p A₀ A₁ B₀ B₁ ≤ 2 := (abs_le.mp hbound).2
  rw [hs] at hle
  linarith [tsirelson_exceeds_bell_bound]

end InfoGeometry.QuantumGravity.BMVBellViolationBridge
