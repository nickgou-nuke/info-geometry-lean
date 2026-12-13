/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LogitKZTransport

/-!
# Identifying the two-letter coefficient

Two distinct samples recover both letters in the affine family. Outside that
family, specifying the endpoints and all pairwise brackets leaves a scalar
function undetermined for the real Pauli pair. Its trace fixes this freedom.
These statements concern coefficients, without assumptions on an ODE solution.
-/

namespace InfoGeometry.Canonical.LogitTransportIdentifiability

open InfoGeometry.Canonical.LogitKZTransport
open InfoGeometry.Canonical.KZLogarithmicConnection
open InfoGeometry.Clifford.RealDiracMassExtensions

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Invert the two-sample system. The determinant is the scalar q - p. -/
theorem recover_letters (X Y : R) {p q : ℝ} (hpq : p ≠ q) :
    (q-p)⁻¹ • (q • mixture X Y p - p • mixture X Y q) = X ∧
    (q-p)⁻¹ • ((1-p) • mixture X Y q - (1-q) • mixture X Y p) = Y := by
  have hx : q • mixture X Y p - p • mixture X Y q = (q-p) • X := by
    unfold mixture
    module
  have hy : (1-p) • mixture X Y q - (1-q) • mixture X Y p = (q-p) • Y := by
    unfold mixture
    module
  have hn := sub_ne_zero.mpr hpq.symm
  rw [hx, hy, smul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

theorem two_samples_iff (X Y U V : R) {p q : ℝ} (hpq : p ≠ q) :
    (mixture X Y p = mixture U V p ∧ mixture X Y q = mixture U V q) ↔
      X = U ∧ Y = V := by
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨hx, hy⟩ := recover_letters X Y hpq
    rw [hp, hq] at hx hy
    obtain ⟨hu, hv⟩ := recover_letters U V hpq
    exact ⟨hx.symm.trans hu, hy.symm.trans hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Scalar shifts are invisible even if every two-time bracket is observed. -/
theorem bracket_scalar_shifts (A B : R) (c d : ℝ) :
    bracket (A + c • (1 : R)) (B + d • (1 : R)) = bracket A B := by
  unfold bracket
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

private theorem pauli_difference_scalar (A B : Mat2R)
    (hz : bracket A sigmaZ = bracket B sigmaZ)
    (hx : bracket A sigmaX = bracket B sigmaX) :
    ∃ c : ℝ, A = B + c • (1 : Mat2R) := by
  have h01 := congrArg (fun M : Mat2R => M 0 1) hz
  have h10 := congrArg (fun M : Mat2R => M 1 0) hz
  have hd := congrArg (fun M : Mat2R => M 0 1) hx
  norm_num [bracket, sigmaZ, sigmaX, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01 h10 hd
  refine ⟨A 0 0 - B 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply] <;> linarith

/-- With both endpoints fixed the center is exactly the remaining ambiguity. -/
theorem pauli_bracket_iff_scalar_shift (F : ℝ → Mat2R)
    (h0 : F 0 = sigmaZ) (h1 : F 1 = sigmaX) :
    (∀ p q, bracket (F p) (F q) = (2*(q-p)) • massJ) ↔
      ∀ p, ∃ c : ℝ, F p = mixture sigmaZ sigmaX p + c • (1 : Mat2R) := by
  constructor
  · intro h p
    apply pauli_difference_scalar
    · have e := (h p 0).trans (pauli_bracket p 0).symm
      rwa [h0, show mixture sigmaZ sigmaX 0 = sigmaZ by simp [mixture]] at e
    · have e := (h p 1).trans (pauli_bracket p 1).symm
      rwa [h1, show mixture sigmaZ sigmaX 1 = sigmaX by simp [mixture]] at e
  · intro h p q
    obtain ⟨c, hc⟩ := h p
    obtain ⟨d, hd⟩ := h q
    rw [hc, hd, bracket_scalar_shifts, pauli_bracket]

/-- A trace normalization removes the full ambiguity without assuming affinity. -/
theorem pauli_unique_iff_traceless (F : ℝ → Mat2R)
    (h0 : F 0 = sigmaZ) (h1 : F 1 = sigmaX)
    (h : ∀ p q, bracket (F p) (F q) = (2*(q-p)) • massJ) :
    F = mixture sigmaZ sigmaX ↔ ∀ p, (F p).trace = 0 := by
  have ht (p : ℝ) : (mixture sigmaZ sigmaX p).trace = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, mixture, sigmaZ, sigmaX]
  constructor
  · intro he p
    rw [he, ht]
  · intro hf
    funext p
    obtain ⟨c, hc⟩ := (pauli_bracket_iff_scalar_shift F h0 h1).mp h p
    have he := hf p
    rw [hc, Matrix.trace_add, ht, Matrix.trace_smul] at he
    norm_num [Matrix.trace, Fin.sum_univ_two] at he
    have hz : c = 0 := by linarith
    rw [hc, hz, zero_smul, add_zero]

/-- The quadratic scalar shift vanishes at the endpoints and changes the
midpoint while retaining the nonzero commutator at every distinct pair. -/
theorem pauli_bracket_nonunique :
    ∃ F : ℝ → Mat2R, F 0 = sigmaZ ∧ F 1 = sigmaX ∧
      (∀ p q, bracket (F p) (F q) = (2*(q-p)) • massJ) ∧
      (∀ p q, p ≠ q → bracket (F p) (F q) ≠ 0) ∧
      F (1/2) ≠ mixture sigmaZ sigmaX (1/2) := by
  let F := fun p : ℝ => mixture sigmaZ sigmaX p + (p * (1-p)) • (1 : Mat2R)
  have hb (p q : ℝ) : bracket (F p) (F q) = (2*(q-p)) • massJ := by
    dsimp [F]
    rw [bracket_scalar_shifts, pauli_bracket]
  refine ⟨F, by simp [F, mixture], by simp [F, mixture], hb, ?_, ?_⟩
  · intro p q hpq
    have hj : massJ ≠ 0 := by
      intro he
      have h01 := congrArg (fun M : Mat2R => M 0 1) he
      norm_num [massJ] at h01
    rw [hb]
    exact smul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hpq.symm)) hj
  · intro he
    have h00 := congrArg (fun M : Mat2R => M 0 0) he
    norm_num [F, mixture, sigmaZ, sigmaX] at h00

end InfoGeometry.Canonical.LogitTransportIdentifiability
