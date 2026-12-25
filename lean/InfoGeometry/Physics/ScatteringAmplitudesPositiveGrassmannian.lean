/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace ScatteringAmplitudesPositiveGrassmannian

open Matrix Polynomial

section SpinorHelicityAndBCFW

def spinorBracket (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

@[simp]
theorem spinorBracket_self (u : Fin 2 → ℂ) : spinorBracket u u = 0 := by
  unfold spinorBracket; ring

theorem spinorBracket_antisymm (u v : Fin 2 → ℂ) :
    spinorBracket v u = -spinorBracket u v := by
  unfold spinorBracket; ring

theorem schouten_identity (a b c : Fin 2 → ℂ) :
    spinorBracket b c • a + spinorBracket c a • b + spinorBracket a b • c = 0 := by
  ext i
  fin_cases i <;> simp [spinorBracket] <;> ring

def nullMomentum (lam lamt : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec lam lamt

theorem nullMomentum_det_zero (lam lamt : Fin 2 → ℂ) :
    (nullMomentum lam lamt).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [nullMomentum, Matrix.vecMulVec_apply]
  ring

theorem nullMomentum_littleGroup_invariant {t : ℂ} (ht : t ≠ 0) (lam lamt : Fin 2 → ℂ) :
    nullMomentum (t • lam) (t⁻¹ • lamt) = nullMomentum lam lamt := by
  ext i j
  simp only [nullMomentum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc (t * lam i) * (t⁻¹ * lamt j) = (t * t⁻¹) * (lam i * lamt j) := by ring
    _ = lam i * lamt j := by rw [mul_inv_cancel₀ ht, one_mul]

private theorem det_sum_two_nullMomenta (u₁ u₂ v₁ v₂ : Fin 2 → ℂ) :
    (nullMomentum u₁ v₁ + nullMomentum u₂ v₂).det =
      spinorBracket u₁ u₂ * spinorBracket v₁ v₂ := by
  rw [Matrix.det_fin_two]
  simp [nullMomentum, Matrix.vecMulVec_apply, spinorBracket]
  ring

theorem three_particle_kinematics_dichotomy
    (lam1 lam2 lam3 lamt1 lamt2 lamt3 : Fin 2 → ℂ)
    (hcons : nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3 = 0) :
    (spinorBracket lam1 lam2 = 0 ∧ spinorBracket lam2 lam3 = 0 ∧ spinorBracket lam3 lam1 = 0) ∨
      (spinorBracket lamt1 lamt2 = 0 ∧ spinorBracket lamt2 lamt3 = 0 ∧ spinorBracket lamt3 lamt1 = 0) := by
  have h12 : spinorBracket lam1 lam2 * spinorBracket lamt1 lamt2 = 0 := by
    have heq : nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 = -nullMomentum lam3 lamt3 :=
      eq_neg_of_add_eq_zero_left hcons
    have hdet := congrArg Matrix.det heq
    rw [det_sum_two_nullMomenta, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
      one_mul, nullMomentum_det_zero] at hdet
    exact hdet
  have h23 : spinorBracket lam2 lam3 * spinorBracket lamt2 lamt3 = 0 := by
    have heq : nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3 = -nullMomentum lam1 lamt1 := by
      have h : nullMomentum lam1 lamt1 + (nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3) = 0 := by
        simpa [add_assoc] using hcons
      exact eq_neg_of_add_eq_zero_right h
    have hdet := congrArg Matrix.det heq
    rw [det_sum_two_nullMomenta, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
      one_mul, nullMomentum_det_zero] at hdet
    exact hdet
  have h31 : spinorBracket lam3 lam1 * spinorBracket lamt3 lamt1 = 0 := by
    have h : nullMomentum lam3 lamt3 + nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using hcons
    have heq : nullMomentum lam3 lamt3 + nullMomentum lam1 lamt1 = -nullMomentum lam2 lamt2 :=
      eq_neg_of_add_eq_zero_left h
    have hdet := congrArg Matrix.det heq
    rw [det_sum_two_nullMomenta, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
      one_mul, nullMomentum_det_zero] at hdet
    exact hdet
  have hcross : ∀ a b : Fin 2 → ℂ,
      (a 1 * (nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3) 0 0 -
        a 0 * (nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3) 1 0) * b 1 -
      (a 1 * (nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3) 0 1 -
        a 0 * (nullMomentum lam1 lamt1 + nullMomentum lam2 lamt2 + nullMomentum lam3 lamt3) 1 1) * b 0 = 0 := by
    intro a b
    rw [hcons]
    simp
  have hc13 : spinorBracket lam1 lam2 * spinorBracket lamt2 lamt3 = 0 := by
    have h := hcross lam1 lamt3
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  have hc21 : spinorBracket lam2 lam3 * spinorBracket lamt3 lamt1 = 0 := by
    have h := hcross lam2 lamt1
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  have hc32 : spinorBracket lam3 lam1 * spinorBracket lamt1 lamt2 = 0 := by
    have h := hcross lam3 lamt2
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  have hc12' : spinorBracket lam1 lam2 * spinorBracket lamt3 lamt1 = 0 := by
    have h := hcross lam2 lamt3
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  have hc23' : spinorBracket lam2 lam3 * spinorBracket lamt1 lamt2 = 0 := by
    have h := hcross lam3 lamt1
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  have hc31' : spinorBracket lam3 lam1 * spinorBracket lamt2 lamt3 = 0 := by
    have h := hcross lam1 lamt2
    simp only [Matrix.add_apply, nullMomentum, Matrix.vecMulVec_apply, Matrix.zero_apply] at h
    unfold spinorBracket
    linear_combination -h
  by_cases hA12 : spinorBracket lam1 lam2 = 0
  · by_cases hA23 : spinorBracket lam2 lam3 = 0
    · by_cases hA31 : spinorBracket lam3 lam1 = 0
      · exact Or.inl ⟨hA12, hA23, hA31⟩
      · exact Or.inr ⟨(mul_eq_zero.mp hc32).resolve_left hA31,
          (mul_eq_zero.mp hc31').resolve_left hA31,
          (mul_eq_zero.mp h31).resolve_left hA31⟩
    · exact Or.inr ⟨(mul_eq_zero.mp hc23').resolve_left hA23,
        (mul_eq_zero.mp h23).resolve_left hA23,
        (mul_eq_zero.mp hc21).resolve_left hA23⟩
  · exact Or.inr ⟨(mul_eq_zero.mp h12).resolve_left hA12,
      (mul_eq_zero.mp hc13).resolve_left hA12,
      (mul_eq_zero.mp hc12').resolve_left hA12⟩

def bcfwShift (α : ℂ) (lama lamta lamb lamtb : Fin 2 → ℂ) :
    (Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (lama, lamta - α • lamtb, lamb + α • lama, lamtb)

theorem bcfwShift_conserves_momentum (α : ℂ) (lama lamta lamb lamtb : Fin 2 → ℂ) :
    let s := bcfwShift α lama lamta lamb lamtb
    nullMomentum s.1 s.2.1 + nullMomentum s.2.2.1 s.2.2.2 =
      nullMomentum lama lamta + nullMomentum lamb lamtb := by
  ext i j
  simp [bcfwShift, nullMomentum, Matrix.vecMulVec_apply]
  ring

theorem bcfwShift_preserves_brackets (α : ℂ) (lama lamta lamb lamtb : Fin 2 → ℂ) :
    let s := bcfwShift α lama lamta lamb lamtb
    spinorBracket s.1 s.2.2.1 = spinorBracket lama lamb ∧
      spinorBracket s.2.1 s.2.2.2 = spinorBracket lamta lamtb := by
  simp [bcfwShift, spinorBracket]
  constructor <;> ring

end SpinorHelicityAndBCFW

section GrassmannianAndMomentumTwistors

def minor2 {n : ℕ} {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin n) R) (a b : Fin n) : R :=
  (Matrix.of fun i : Fin 2 => ![C i a, C i b]).det

def minor4 {n : ℕ} {R : Type*} [CommRing R] (Z : Fin n → Fin 4 → R) (a b c d : Fin n) : R :=
  (Matrix.of fun i : Fin 4 => ![Z a i, Z b i, Z c i, Z d i]).det

theorem minor2_eq {n : ℕ} {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin n) R) (a b : Fin n) :
    minor2 C a b = C 0 a * C 1 b - C 1 a * C 0 b := by
  unfold minor2
  rw [Matrix.det_fin_two]
  simp [mul_comm]

theorem minor2_gl2_invariant {n : ℕ} {R : Type*} [CommRing R]
    (Λ : Matrix (Fin 2) (Fin 2) R) (C : Matrix (Fin 2) (Fin n) R) (a b : Fin n) :
    minor2 (Λ * C) a b = Λ.det * minor2 C a b := by
  simp only [minor2_eq, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem scalar_plucker_id {R : Type*} [CommRing R]
    (a0 a1 b0 b1 c0 c1 d0 d1 : R) :
    (a0 * c1 - a1 * c0) * (b0 * d1 - b1 * d0) =
      (a0 * b1 - a1 * b0) * (c0 * d1 - c1 * d0) + (a0 * d1 - a1 * d0) * (b0 * c1 - b1 * c0) := by
  ring

private theorem scalar_det_neg_swap (a0 a1 b0 b1 : ℝ) :
    a0 * (-b1) - a1 * (-b0) = b0 * a1 - b1 * a0 := by
  ring

private theorem scalar_det_add_col (a0 a1 b0 b1 c0 c1 : ℝ) :
    (a0 + b0) * c1 - (a1 + b1) * c0 = (a0 * c1 - a1 * c0) + (b0 * c1 - b1 * c0) := by
  ring

private theorem scalar_det_scaled_sum (x y sa sb : ℝ) :
    (y * sa) * x - y * (x * sb) = y * x * (sa - sb) := by
  ring

private theorem scalar_det_shift_left (a0 a1 b0 b1 c0 c1 α : ℝ) :
    (b0 + α * a0) * c1 - (b1 + α * a1) * c0 =
      (b0 * c1 - b1 * c0) + α * (a0 * c1 - a1 * c0) := by
  ring

private theorem scalar_det_shift_right (a0 a1 b0 b1 c0 c1 α : ℝ) :
    a0 * (c1 + α * b1) - a1 * (c0 + α * b0) =
      (a0 * c1 - a1 * c0) + α * (a0 * b1 - a1 * b0) := by
  ring

private theorem real_pos_add_mul_nonneg {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 ≤ α) :
    0 < x + α * y :=
  add_pos_of_pos_of_nonneg hx (mul_nonneg hα hy.le)

theorem minor2_plucker_relation {n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin 2) (Fin n) R) (a b c d : Fin n) :
    minor2 C a c * minor2 C b d = minor2 C a b * minor2 C c d + minor2 C a d * minor2 C b c := by
  simp only [minor2_eq]
  exact scalar_plucker_id (C 0 a) (C 1 a) (C 0 b) (C 1 b) (C 0 c) (C 1 c) (C 0 d) (C 1 d)

theorem cramer_5term_cyclic (z : Fin 5 → Fin 4 → ℂ) :
    minor4 z 1 2 3 4 • z 0 + minor4 z 2 3 4 0 • z 1 + minor4 z 3 4 0 1 • z 2 +
      minor4 z 4 0 1 2 • z 3 + minor4 z 0 1 2 3 • z 4 = 0 := by
  ext r
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
    if h : i = 0 then z j r else z j ⟨(i : ℕ) - 1, by omega⟩
  have hrow_eq : M 0 = M r.succ := by
    ext j
    simp [M]
  have hMdet : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm hrow_eq
  rw [Matrix.det_succ_row_zero] at hMdet
  rw [Fin.sum_univ_five] at hMdet
  have hsub0 : (M.submatrix Fin.succ (0 : Fin 5).succAbove).det = minor4 z 1 2 3 4 := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub1 : (M.submatrix Fin.succ (1 : Fin 5).succAbove).det = -minor4 z 2 3 4 0 := by
    let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1
    have hperm := Matrix.det_permute' σ₁ (Matrix.of fun i : Fin 4 =>
      ![z 2 i, z 3 i, z 4 i, z 0 i])
    have hsign_u : σ₁.sign = -1 := by
      simp [σ₁, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide)]
    have hsub : (Matrix.of fun i : Fin 4 => ![z 2 i, z 3 i, z 4 i, z 0 i]).submatrix id σ₁ =
        M.submatrix Fin.succ (1 : Fin 5).succAbove := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, σ₁, Equiv.swap_apply_def, Fin.succAbove] <;> rfl
    rw [hsub, hsign_u] at hperm
    simpa [minor4] using hperm
  have hsub2 : (M.submatrix Fin.succ (2 : Fin 5).succAbove).det = minor4 z 3 4 0 1 := by
    let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hperm := Matrix.det_permute' σ₂ (Matrix.of fun i : Fin 4 =>
      ![z 3 i, z 4 i, z 0 i, z 1 i])
    have hsign_u : σ₂.sign = 1 := by
      simp [σ₂, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)]
    have hsub : (Matrix.of fun i : Fin 4 => ![z 3 i, z 4 i, z 0 i, z 1 i]).submatrix id σ₂ =
        M.submatrix Fin.succ (2 : Fin 5).succAbove := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, σ₂, Equiv.swap_apply_def, Fin.succAbove]
    rw [hsub, hsign_u] at hperm
    simpa [minor4] using hperm
  have hsub3 : (M.submatrix Fin.succ (3 : Fin 5).succAbove).det = -minor4 z 4 0 1 2 := by
    let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    have hperm := Matrix.det_permute' σ₃ (Matrix.of fun i : Fin 4 =>
      ![z 4 i, z 0 i, z 1 i, z 2 i])
    have hsign_u : σ₃.sign = -1 := by
      simp [σ₃, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
    have hsub : (Matrix.of fun i : Fin 4 => ![z 4 i, z 0 i, z 1 i, z 2 i]).submatrix id σ₃ =
        M.submatrix Fin.succ (3 : Fin 5).succAbove := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, σ₃, Equiv.swap_apply_def, Fin.succAbove] <;> rfl
    rw [hsub, hsign_u] at hperm
    simpa [minor4] using hperm
  have hsub4 : (M.submatrix Fin.succ (4 : Fin 5).succAbove).det = minor4 z 0 1 2 3 := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Fin.val_zero, Fin.val_one, Fin.val_two] at hMdet
  have h3 : (3 : Fin 5).val = 3 := rfl
  have h4 : (4 : Fin 5).val = 4 := rfl
  rw [h3, h4, hsub0, hsub1, hsub2, hsub3, hsub4] at hMdet
  have hM0 : ∀ j : Fin 5, M 0 j = z j r := fun j => rfl
  simp only [hM0] at hMdet
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination hMdet

def gaugeFixedPlane {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℂ) :
    Matrix (Fin k) (Fin k ⊕ Fin m) ℂ :=
  Matrix.of fun i j => match j with | Sum.inl a => if i = a then 1 else 0 | Sum.inr b => A i b

def orthoComplementPlane {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℂ) :
    Matrix (Fin m) (Fin k ⊕ Fin m) ℂ :=
  Matrix.of fun i j => match j with | Sum.inl a => -A a i | Sum.inr b => if i = b then 1 else 0

theorem orthoComplementPlane_mul_transpose {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℂ) :
    orthoComplementPlane A * (gaugeFixedPlane A)ᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthoComplementPlane, gaugeFixedPlane,
    Matrix.of_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  have h1 : (∑ a : Fin k, -A a i * if j = a then (1 : ℂ) else 0) = -A j i := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (∑ b : Fin m, (if i = b then (1 : ℂ) else 0) * A j b) = A j i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, neg_add_cancel]

def momentumTwistorQ {n : ℕ} [NeZero n] (lam : ZMod n → Fin 2 → ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun a b =>
    (if b = a - 1 then spinorBracket (lam a) (lam (a + 1)) else 0) +
    (if b = a then spinorBracket (lam (a + 1)) (lam (a - 1)) else 0) +
    (if b = a + 1 then spinorBracket (lam (a - 1)) (lam a) else 0)

def momentumTwistorQScaled {n : ℕ} [NeZero n] (lam : ZMod n → Fin 2 → ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun a b =>
    momentumTwistorQ lam a b /
      (spinorBracket (lam (a - 1)) (lam a) * spinorBracket (lam a) (lam (a + 1)))

theorem momentumTwistorQ_annihilates_lambda {n : ℕ} [NeZero n]
    (lam : ZMod n → Fin 2 → ℂ) (α : Fin 2) :
    (momentumTwistorQ lam *ᵥ fun b => lam b α) = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, momentumTwistorQ, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.zero_apply]
  have hs := congrFun (schouten_identity (lam (a - 1)) (lam a) (lam (a + 1))) α
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hs

theorem momentumTwistorQScaled_symm {n : ℕ} (hn : 3 ≤ n) (lam : ZMod n → Fin 2 → ℂ)
    (hgen : ∀ a : ZMod n, spinorBracket (lam a) (lam (a + 1)) ≠ 0) :
    letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)⟩
    (momentumTwistorQScaled lam)ᵀ = momentumTwistorQScaled lam := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn)⟩
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod n).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h1] at hval
    exact Nat.one_ne_zero hval
  have h20 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h2 : (2 : ZMod n).val = 2 := by
      change ((2 : ℕ) : ZMod n).val = 2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h2] at hval
    norm_num at hval
  ext a b
  simp only [Matrix.transpose_apply, momentumTwistorQScaled, momentumTwistorQ, Matrix.of_apply]
  by_cases hba : b = a
  · subst hba; rfl
  · by_cases hba1 : b = a + 1
    · subst hba1
      have hne1 : a ≠ a + 1 + 1 := fun h => h20 (by linear_combination -h)
      have hne2 : a ≠ a + 1 := fun h => h10 (by linear_combination -h)
      have hne3 : a + 1 ≠ a - 1 := fun h => h20 (by linear_combination h)
      have hne4 : a + 1 ≠ a := fun h => h10 (by linear_combination h)
      have hsub : a + 1 - 1 = a := by ring
      simp only [hne1, hne2, hne3, hne4, hsub, ↓reduceIte, add_zero, zero_add]
      have hd1 : spinorBracket (lam a) (lam (a + 1)) ≠ 0 := hgen a
      have hd2 : spinorBracket (lam (a + 1)) (lam (a + 1 + 1)) ≠ 0 := hgen (a + 1)
      have hd3 : spinorBracket (lam (a - 1)) (lam a) ≠ 0 := by
        simpa [sub_add_cancel] using hgen (a - 1)
      field_simp [hd1, hd2, hd3]
    · by_cases hba_sub : b = a - 1
      · subst hba_sub
        have hne1 : a ≠ a - 1 - 1 := fun h => h20 (by linear_combination h)
        have hne2 : a ≠ a - 1 := fun h => h10 (by linear_combination h)
        have hne3 : a - 1 ≠ a + 1 := fun h => h20 (by linear_combination -h)
        have hne4 : a - 1 ≠ a := fun h => h10 (by linear_combination -h)
        have hadd : a - 1 + 1 = a := by ring
        simp only [hne1, hne2, hne3, hne4, hadd, ↓reduceIte, add_zero, zero_add]
        have hd1 : spinorBracket (lam (a - 1)) (lam a) ≠ 0 := by
          simpa [sub_add_cancel] using hgen (a - 1)
        have hd2 : spinorBracket (lam a) (lam (a + 1)) ≠ 0 := hgen a
        have hd3 : spinorBracket (lam (a - 1 - 1)) (lam (a - 1)) ≠ 0 := by
          simpa [sub_add_cancel] using hgen (a - 1 - 1)
        field_simp [hd1, hd2, hd3]
      · have hne1 : a ≠ b - 1 := fun h => hba1 (by rw [h]; ring)
        have hne2 : a ≠ b := fun h => hba h.symm
        have hne3 : a ≠ b + 1 := fun h => hba_sub (by rw [h]; ring)
        simp [hne1, hne2, hne3, hba, hba1, hba_sub]

theorem euler_planar_trivalent_dim (nV nI nF n : ℤ)
    (htriv : 3 * nV = 2 * nI + n)
    (heuler : (nF - n) - nI + nV = 1) :
    2 * nV - nI = nF - 1 := by
  linarith [htriv, heuler]

theorem dim_momentum_twistor_cell_shift (dimC n k : ℤ) :
    dimC - 2 * n + k ^ 2 - (k - 2) ^ 2 = dimC - (2 * n - 4) + 4 * (k - 2) := by
  ring

end GrassmannianAndMomentumTwistors

section DecoratedPermutationsAndKinematicalSupport

structure IsDecoratedPerm (n : ℕ) (σ : ℤ → ℤ) : Prop where
  period : ∀ a : ℤ, σ (a + n) = σ a + n
  bounds : ∀ a : ℤ, a ≤ σ a ∧ σ a ≤ a + n
  bij : Function.Bijective σ

def sampleDecoratedPerm : ℤ → ℤ := fun a => a

theorem sampleDecoratedPerm_isDecoratedPerm (n : ℕ) : IsDecoratedPerm n sampleDecoratedPerm :=
  ⟨fun _ => rfl, fun a => ⟨le_rfl, by simp [sampleDecoratedPerm]⟩, Function.bijective_id⟩

def decoratedPermK (n : ℕ) (σ : ℤ → ℤ) : ℤ :=
  ∑ a ∈ Finset.range n, (σ a - a)

def twistorShiftPerm (σ : ℤ → ℤ) (a : ℤ) : ℤ :=
  σ (a - 1) - 1

theorem twistorShiftPerm_isDecoratedPerm {n : ℕ} {σ : ℤ → ℤ}
    (hσ : IsDecoratedPerm n σ) (hshift : ∀ a : ℤ, a + 2 ≤ σ a) :
    IsDecoratedPerm n (twistorShiftPerm σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold twistorShiftPerm
    have hp := hσ.period (a - 1)
    rw [show a + n - 1 = a - 1 + n by ring, hp]
    ring
  · intro a
    unfold twistorShiftPerm
    have h1 := hshift (a - 1)
    have h2 := (hσ.bounds (a - 1)).2
    constructor <;> linarith
  · have hsub : Function.Bijective (fun a : ℤ => a - 1) :=
      ⟨fun a b h => by linarith, fun b => ⟨b + 1, by ring⟩⟩
    exact (hsub.comp hσ.bij).comp hsub

theorem twistorShiftPerm_k_eq {n : ℕ} (hn : 1 ≤ n) {σ : ℤ → ℤ} (hσ : IsDecoratedPerm n σ) :
    decoratedPermK n (twistorShiftPerm σ) = decoratedPermK n σ - 2 * n := by
  unfold decoratedPermK twistorShiftPerm
  have h0 : σ (-1) - (-1) = σ ((n - 1 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) := by
    have hp := hσ.period (-1)
    have hn1 : ((n - 1 : ℕ) : ℤ) = -1 + n := by omega
    rw [hn1, hp]
    ring
  have hsplit1 : (∑ a ∈ Finset.range n, (σ ((a : ℤ) - 1) - 1 - a)) =
      (∑ a ∈ Finset.range n, (σ ((a : ℤ) - 1) - ((a : ℤ) - 1))) - 2 * n := by
    have hterm : ∀ a ∈ Finset.range n,
        σ ((a : ℤ) - 1) - 1 - (a : ℤ) = (σ ((a : ℤ) - 1) - ((a : ℤ) - 1)) - 2 := fun a _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hshift_sum : (∑ a ∈ Finset.range n, (σ ((a : ℤ) - 1) - ((a : ℤ) - 1))) =
      ∑ a ∈ Finset.range n, (σ a - a) := by
    have h1 := Finset.sum_range_succ' (fun a : ℕ => σ ((a : ℤ) - 1) - ((a : ℤ) - 1)) (n - 1)
    have h2 := Finset.sum_range_succ (fun a : ℕ => σ (a : ℤ) - (a : ℤ)) (n - 1)
    rw [Nat.sub_add_cancel hn] at h1 h2
    simp only [Nat.cast_zero, zero_sub] at h1
    rw [h1, h2, h0]
    have hmid : (∑ k ∈ Finset.range (n - 1),
        (σ (((k + 1 : ℕ) : ℤ) - 1) - (((k + 1 : ℕ) : ℤ) - 1))) =
        ∑ k ∈ Finset.range (n - 1), (σ (k : ℤ) - (k : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring_nf
    rw [hmid, add_comm]
  rw [hsplit1, hshift_sum]

theorem kinematicalSupport_1D_necessary {k n : ℕ}
    (C : Matrix (Fin k) (Fin n) ℂ) (Z : Fin n → ℂ)
    (hCZ : C *ᵥ Z = 0)
    (r : Fin k) (a : Fin n) (hra : C r a = 1) (hrow : ∀ b : Fin n, b ≠ a → C r b = 0) :
    Z a = 0 := by
  have hr := congrFun hCZ r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
  rw [Finset.sum_eq_single a] at hr
  · simpa [hra] using hr
  · intro b _ hba; simp [hrow b hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

end DecoratedPermutationsAndKinematicalSupport

section PositiveGrassmannian

def IsTotallyPositive2 {n : ℕ} (C : Matrix (Fin 2) (Fin n) ℝ) : Prop :=
  ∀ a b : Fin n, a < b → 0 < minor2 C a b

theorem positive2_plucker_nonvanishing {C : Matrix (Fin 2) (Fin 4) ℝ}
    (hC : IsTotallyPositive2 C) :
    0 < minor2 C 0 2 * minor2 C 1 3 := by
  rw [minor2_plucker_relation C 0 1 2 3]
  have h1 := hC 0 1 (by decide)
  have h2 := hC 2 3 (by decide)
  have h3 := hC 0 3 (by decide)
  have h4 := hC 1 2 (by decide)
  positivity

def twistedCyclic2 {n : ℕ} (C : Matrix (Fin 2) (Fin (n + 1)) ℝ) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < n then C i ⟨(j : ℕ) + 1, by omega⟩ else -C i 0

theorem twistedCyclic2_preserves_positivity {n : ℕ} {C : Matrix (Fin 2) (Fin (n + 1)) ℝ}
    (hC : IsTotallyPositive2 C) :
    IsTotallyPositive2 (twistedCyclic2 C) := by
  intro a b hab
  have hb_le : (b : ℕ) ≤ n := Nat.lt_succ_iff.mp b.isLt
  have ha_lt : (a : ℕ) < n := lt_of_lt_of_le hab hb_le
  by_cases hb_lt : (b : ℕ) < n
  · have hminor : minor2 (twistedCyclic2 C) a b =
        minor2 C ⟨(a : ℕ) + 1, by omega⟩ ⟨(b : ℕ) + 1, by omega⟩ := by
      simp [minor2_eq, twistedCyclic2, ha_lt, hb_lt]
    rw [hminor]
    exact hC _ _ (Fin.mk_lt_mk.mpr (by omega))
  · have hbn : (b : ℕ) = n := le_antisymm hb_le (Nat.le_of_not_lt hb_lt)
    have hminor : minor2 (twistedCyclic2 C) a b =
        minor2 C 0 ⟨(a : ℕ) + 1, by omega⟩ := by
      simp only [minor2_eq, twistedCyclic2, Matrix.of_apply, ha_lt, hb_lt, ↓reduceDIte]
      exact scalar_det_neg_swap (C 0 ⟨(a : ℕ) + 1, by omega⟩) (C 1 ⟨(a : ℕ) + 1, by omega⟩)
        (C 0 0) (C 1 0)
    rw [hminor]
    exact hC 0 _ (Fin.mk_lt_mk.mpr (Nat.succ_pos _))

def amalgamationProj2 {n : ℕ} (C : Matrix (Fin 2) (Fin (n + 2)) ℝ) :
    Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if j = 0 then C i 0 + C i 1 else C i ⟨(j : ℕ) + 1, by omega⟩

theorem amalgamationProj2_minor_formula {n : ℕ} (C : Matrix (Fin 2) (Fin (n + 2)) ℝ)
    (b : Fin (n + 1)) (hb : 0 < b) :
    minor2 (amalgamationProj2 C) 0 b =
      minor2 C 0 ⟨(b : ℕ) + 1, by omega⟩ + minor2 C 1 ⟨(b : ℕ) + 1, by omega⟩ := by
  have hb0 : b ≠ 0 := hb.ne'
  simp [minor2_eq, amalgamationProj2, hb0]
  exact scalar_det_add_col (C 0 0) (C 1 0) (C 0 1) (C 1 1)
    (C 0 ⟨(b : ℕ) + 1, by omega⟩) (C 1 ⟨(b : ℕ) + 1, by omega⟩)

theorem amalgamationProj2_preserves_positivity {n : ℕ} {C : Matrix (Fin 2) (Fin (n + 2)) ℝ}
    (hC : IsTotallyPositive2 C) :
    IsTotallyPositive2 (amalgamationProj2 C) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    rw [amalgamationProj2_minor_formula C b hab]
    have hb_pos : 0 < (b : ℕ) := hab
    have hb_lt : (b : ℕ) + 1 < n + 2 := Nat.add_lt_add_right b.isLt 1
    have h1 := hC ⟨0, by omega⟩ ⟨(b : ℕ) + 1, hb_lt⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h2 := hC ⟨1, by omega⟩ ⟨(b : ℕ) + 1, hb_lt⟩ (Fin.mk_lt_mk.mpr (by omega))
    exact add_pos h1 h2
  · have ha_pos : 0 < (a : ℕ) := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
    have hb_pos : 0 < (b : ℕ) := lt_trans ha_pos hab
    have hminor : minor2 (amalgamationProj2 C) a b =
        minor2 C ⟨(a : ℕ) + 1, Nat.add_lt_add_right a.isLt 1⟩
          ⟨(b : ℕ) + 1, Nat.add_lt_add_right b.isLt 1⟩ := by
      have hb : b ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hb_pos
      simp [minor2_eq, amalgamationProj2, ha, hb]
    rw [hminor]
    exact hC _ _ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1))

def positiveCoordG2n {n : ℕ} (β₁ β₂ : Fin n → ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i a =>
    match i with
    | 0 => β₂ a * ∑ j ∈ Finset.Ioi a, β₁ j
    | 1 => β₂ a

theorem positiveCoordG2n_totallyPositive {n : ℕ} {β₁ β₂ : Fin n → ℝ}
    (h₁ : ∀ i, 0 < β₁ i) (h₂ : ∀ i, 0 < β₂ i) :
    IsTotallyPositive2 (positiveCoordG2n β₁ β₂) := by
  intro a b hab
  have hminor : minor2 (positiveCoordG2n β₁ β₂) a b =
      β₂ a * β₂ b * (∑ j ∈ Finset.Ioi a, β₁ j - ∑ j ∈ Finset.Ioi b, β₁ j) := by
    simp [minor2_eq, positiveCoordG2n]
    exact scalar_det_scaled_sum (β₂ b) (β₂ a)
      (∑ j ∈ Finset.Ioi a, β₁ j) (∑ j ∈ Finset.Ioi b, β₁ j)
  have hsub : ∑ j ∈ Finset.Ioi a, β₁ j - ∑ j ∈ Finset.Ioi b, β₁ j =
      ∑ j ∈ Finset.Ioc a b, β₁ j := by
    have hunion : Finset.Ioc a b ∪ Finset.Ioi b = Finset.Ioi a := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact lt_trans hab h2
      · intro hja
        by_cases hjb : j ≤ b
        · exact Or.inl ⟨hja, hjb⟩
        · exact Or.inr (lt_of_not_ge hjb)
    have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioi b) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioc] at hj1
      simp only [Finset.mem_Ioi] at hj2
      exact not_lt_of_ge hj1.2 hj2
    rw [← hunion, Finset.sum_union hdisj]
    ring
  have hpos_sum : 0 < ∑ j ∈ Finset.Ioc a b, β₁ j := by
    have hb_mem : b ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩
    have hle := Finset.single_le_sum (fun j _ => (h₁ j).le) hb_mem
    exact lt_of_lt_of_le (h₁ b) hle
  rw [hminor, hsub]
  exact mul_pos (mul_pos (h₂ a) (h₂ b)) hpos_sum

def bcfwColShift {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℝ) (a b : Fin n) (α : ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j => if j = b then C i b + α * C i a else C i j

theorem bcfwColShift_preserves_positivity {n : ℕ} {C : Matrix (Fin 2) (Fin n) ℝ}
    (hC : IsTotallyPositive2 C) {p : Fin n} (hp : (p : ℕ) + 1 < n) {α : ℝ} (hα : 0 ≤ α) :
    let q : Fin n := ⟨(p : ℕ) + 1, hp⟩
    IsTotallyPositive2 (bcfwColShift C p q α) := by
  intro q a b hab
  have hpq : p < q := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  by_cases ha : a = q
  · subst ha
    have hqb : q ≠ b := hab.ne
    have hpb : p < b := lt_trans hpq hab
    have hminor : minor2 (bcfwColShift C p q α) q b =
        minor2 C q b + α * minor2 C p b := by
      simp [minor2_eq, bcfwColShift, hpq.ne', hqb.symm]
      exact scalar_det_shift_left (C 0 p) (C 1 p) (C 0 q) (C 1 q) (C 0 b) (C 1 b) α
    rw [hminor]
    exact real_pos_add_mul_nonneg (hC q b hab) (hC p b hpb) hα
  · by_cases hb : b = q
    · subst hb
      have hminor : minor2 (bcfwColShift C p q α) a q =
          minor2 C a q + α * minor2 C a p := by
        simp [minor2_eq, bcfwColShift, ha]
        exact scalar_det_shift_right (C 0 a) (C 1 a) (C 0 p) (C 1 p) (C 0 q) (C 1 q) α
      rw [hminor]
      have hap : a ≤ p := Fin.mk_le_mk.mpr (by
        have h1 : (a : ℕ) < (p : ℕ) + 1 := hab
        omega)
      rcases eq_or_lt_of_le hap with rfl | hap_lt
      · have hself : minor2 C a a = 0 := by
          simp only [minor2_eq]
          exact sub_eq_zero.mpr (mul_comm (C 0 a) (C 1 a))
        rw [hself, mul_zero, add_zero]
        exact hC a q hpq
      · exact real_pos_add_mul_nonneg (hC a q hab) (hC a p hap_lt) hα
    · have hminor : minor2 (bcfwColShift C p q α) a b = minor2 C a b := by
        simp [minor2_eq, bcfwColShift, ha, hb]
      rw [hminor]
      exact hC a b hab

theorem signedBcfwColShift_G23 (α : ℝ) :
    let C₀ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
    let C₁ : Matrix (Fin 2) (Fin 3) ℝ := bcfwColShift C₀ 0 2 (-α)
    minor2 C₁ 0 1 = 1 ∧ minor2 C₁ 0 2 = 0 ∧ minor2 C₁ 1 2 = α := by
  intro C₀ C₁
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [C₁, C₀, minor2_eq, bcfwColShift]

end PositiveGrassmannian

section ClusterMutationsSquareMoveAndNMHV

structure Seed (n : ℕ) where
  eps : Matrix (Fin n) (Fin n) ℝ
  skew : epsᵀ = -eps

def sampleSeed (n : ℕ) : Seed n :=
  ⟨0, by simp⟩

instance (n : ℕ) : Inhabited (Seed n) := ⟨sampleSeed n⟩

def mutateMatrix {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = k ∨ j = k then -ε i j
    else if 0 < ε i k * ε k j then ε i j + |ε i k| * ε k j
    else ε i j

theorem mutateMatrix_skew {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℝ} (hε : εᵀ = -ε) (k : Fin n) :
    (mutateMatrix ε k)ᵀ = -mutateMatrix ε k := by
  ext i j
  have hij : ε j i = -ε i j := by simpa using congrFun (congrFun hε i) j
  have hik : ε k i = -ε i k := by simpa using congrFun (congrFun hε i) k
  have hkj : ε j k = -ε k j := by simpa using congrFun (congrFun hε k) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, mutateMatrix, Matrix.of_apply]
  by_cases h1 : j = k ∨ i = k
  · have h1' : i = k ∨ j = k := h1.symm
    simp only [h1, h1', ↓reduceIte, hij, neg_neg]
  · have h1' : ¬(i = k ∨ j = k) := fun h => h1 h.symm
    simp only [h1, h1', ↓reduceIte]
    have hprod : ε j k * ε k i = ε i k * ε k j := by rw [hik, hkj]; ring
    rw [hprod]
    split_ifs with hpos
    · have hcase : 0 < ε i k ∧ 0 < ε k j ∨ ε i k < 0 ∧ ε k j < 0 := by
        rcases lt_trichotomy (ε i k) 0 with hlt | heq | hgt
        · right; exact ⟨hlt, neg_pos.mp (by nlinarith)⟩
        · simp [heq] at hpos
        · left; exact ⟨hgt, pos_of_mul_pos_right hpos hgt.le⟩
      rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hkj, hik, abs_of_neg (neg_neg_iff_pos.mpr hb), abs_of_pos ha, hij]
        ring
      · rw [hkj, hik, abs_of_pos (neg_pos.mpr hb), abs_of_neg ha, hij]
        ring
    · rw [hij]

theorem mutateMatrix_involutive {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) :
    mutateMatrix (mutateMatrix ε k) k = ε := by
  ext i j
  by_cases h1 : i = k ∨ j = k
  · simp [mutateMatrix, h1]
  · have h_ik : (-ε i k) * (-ε k j) = ε i k * ε k j := by ring
    have h_abs : |-ε i k| = |ε i k| := abs_neg _
    simp only [mutateMatrix, Matrix.of_apply, h1, ↓reduceIte, or_true, true_or, h_ik, h_abs]
    split_ifs with hpos
    · ring
    · rfl

def mutateXCoord {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (X : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i =>
    if i = k then (X k)⁻¹
    else if 0 ≤ ε i k then X i * (1 + (X k)⁻¹) ^ (-ε i k)
    else X i * (1 + X k) ^ (-ε i k)

theorem mutateXCoord_involutive {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℝ}
    (k : Fin n) {X : Fin n → ℝ} (hXk : 0 < X k) :
    mutateXCoord (mutateMatrix ε k) k (mutateXCoord ε k X) = X := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp [mutateXCoord, inv_inv]
  · have hmk : (mutateMatrix ε k) i k = -ε i k := by
      simp [mutateMatrix, hik]
    have hX'k : mutateXCoord ε k X k = (X k)⁻¹ := by simp [mutateXCoord]
    have h1Xk : 0 < 1 + X k := add_pos zero_lt_one hXk
    have h1Xk_inv : 0 < 1 + (X k)⁻¹ := add_pos zero_lt_one (inv_pos.mpr hXk)
    simp only [mutateXCoord, hik, ↓reduceIte, hmk, hX'k, inv_inv, neg_neg]
    rcases lt_trichotomy (ε i k) 0 with hneg | hzero | hpos
    · have hle : ¬(0 ≤ ε i k) := not_le.mpr hneg
      have hge : 0 ≤ -ε i k := neg_nonneg.mpr hneg.le
      simp only [hle, hge, ↓reduceIte, inv_inv]
      rw [mul_assoc, ← Real.rpow_add h1Xk, neg_add_cancel, Real.rpow_zero, mul_one]
    · simp only [hzero, le_refl, ↓reduceIte, neg_zero, Real.rpow_zero, mul_one]
    · have hge : 0 ≤ ε i k := hpos.le
      have hle : ¬(0 ≤ -ε i k) := not_le.mpr (neg_neg_iff_pos.mpr hpos)
      simp only [hge, hle, ↓reduceIte]
      rw [mul_assoc, ← Real.rpow_add h1Xk_inv, neg_add_cancel, Real.rpow_zero, mul_one]

def squareMoveFace (f : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => (f 0)⁻¹
  | 1 => f 1 / (1 + (f 0)⁻¹)
  | 2 => f 2 * (1 + f 0)
  | 3 => f 3 / (1 + (f 0)⁻¹)
  | 4 => f 4 * (1 + f 0)

def squareMoveFaceInv (f : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => (f 0)⁻¹
  | 1 => f 1 * (1 + f 0)
  | 2 => f 2 / (1 + (f 0)⁻¹)
  | 3 => f 3 * (1 + f 0)
  | 4 => f 4 / (1 + (f 0)⁻¹)

theorem squareMoveFace_left_right_inv {f : Fin 5 → ℝ} (hf0 : 0 < f 0) :
    squareMoveFaceInv (squareMoveFace f) = f ∧
      squareMoveFace (squareMoveFaceInv f) = f := by
  have h1 : 1 + f 0 ≠ 0 := by linarith
  have h2 : 1 + (f 0)⁻¹ ≠ 0 := by positivity
  constructor
  · ext i; fin_cases i <;> simp [squareMoveFace, squareMoveFaceInv] <;> field_simp [hf0.ne', h1, h2]
  · ext i; fin_cases i <;> simp [squareMoveFace, squareMoveFaceInv] <;> field_simp [hf0.ne', h1, h2]

theorem squareMove_dlog_jacobian (f₀ : ℝ) :
    let J : Matrix (Fin 5) (Fin 5) ℝ :=
      !![-1, 0, 0, 0, 0;
         (1 + f₀)⁻¹, 1, 0, 0, 0;
         f₀ * (1 + f₀)⁻¹, 0, 1, 0, 0;
         (1 + f₀)⁻¹, 0, 0, 1, 0;
         f₀ * (1 + f₀)⁻¹, 0, 0, 0, 1]
    J.det = -1 := by
  intro J
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, Fin.isValue]
  have h00 : J 0 0 = -1 := rfl
  have h01 : J 0 1 = 0 := rfl
  have h02 : J 0 2 = 0 := rfl
  have h03 : J 0 3 = 0 := rfl
  have h04 : J 0 4 = 0 := rfl
  rw [h00, h01, h02, h03, h04]
  simp only [mul_zero, zero_mul, add_zero]
  have hsub : (J.submatrix Fin.succ (0 : Fin 5).succAbove) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_one]
  norm_num

theorem cauchyResidueVanishing_P1 {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : Function.Injective v)
    (P : Polynomial ℂ) (hP : P.natDegree < n) :
    (∑ i : Fin (n + 1), P.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)) = 0 := by
  let w : Fin (n + 1) → ℂ := fun i => ∏ j ∈ Finset.univ.erase i, (v i - v j)
  have hw_ne : ∀ i, w i ≠ 0 := by
    intro i
    dsimp [w]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hv h).symm
  let L : Polynomial ℂ :=
    ∑ i : Fin (n + 1), C (P.eval (v i) / w i) * ∏ j ∈ Finset.univ.erase i, (X - C (v j))
  have hL_eval : ∀ k : Fin (n + 1), L.eval (v k) = P.eval (v k) := by
    intro k
    dsimp [L]
    have heval_sum : (∑ i : Fin (n + 1), C (P.eval (v i) / w i) *
        ∏ j ∈ Finset.univ.erase i, (X - C (v j))).eval (v k) =
        ∑ i : Fin (n + 1), (C (P.eval (v i) / w i) *
          ∏ j ∈ Finset.univ.erase i, (X - C (v j))).eval (v k) :=
      map_sum (Polynomial.evalRingHom (v k)) _ _
    rw [heval_sum, Finset.sum_eq_single k]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      exact div_mul_cancel₀ _ (hw_ne k)
    · intro i _ hik
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hk_mem (sub_self (v k)), mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hterm_deg : ∀ i : Fin (n + 1),
      (C (P.eval (v i) / w i) * ∏ j ∈ Finset.univ.erase i, (X - C (v j))).natDegree ≤ n := by
    intro i
    have h1 := Polynomial.natDegree_C_mul_le (P.eval (v i) / w i)
      (∏ j ∈ Finset.univ.erase i, (X - C (v j)))
    have h2 : (∏ j ∈ Finset.univ.erase i, (X - C (v j))).natDegree ≤ n := by
      calc (∏ j ∈ Finset.univ.erase i, (X - C (v j))).natDegree
          ≤ ∑ j ∈ Finset.univ.erase i, (X - C (v j)).natDegree := Polynomial.natDegree_prod_le _ _
        _ = ∑ _ ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C _
        _ = (Finset.univ.erase i).card := by simp
        _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]
    exact h1.trans h2
  have hL_deg : L.natDegree ≤ n := by
    dsimp [L]
    exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => hterm_deg i)
  have hLP_deg : (L - P).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le L P).trans (max_le hL_deg hP.le)
  have hLP_zero : L - P = 0 := by
    by_contra hne
    let S : Finset ℂ := Finset.image v Finset.univ
    have hS_card : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    have hS_sub : S ⊆ (L - P).roots.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hL_eval k, sub_self]
    have hle1 : S.card ≤ (L - P).roots.toFinset.card := Finset.card_le_card hS_sub
    have hle2 : (L - P).roots.toFinset.card ≤ (L - P).roots.card := Multiset.toFinset_card_le _
    have hle3 : (L - P).roots.card ≤ (L - P).natDegree := Polynomial.card_roots' _
    omega
  have hL_eq : L = P := sub_eq_zero.mp hLP_zero
  have hP_coeff : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hP
  have hL_coeff : L.coeff n =
      ∑ i : Fin (n + 1), P.eval (v i) / w i := by
    dsimp [L]
    rw [show (∑ i : Fin (n + 1), C (P.eval (v i) / w i) *
        ∏ j ∈ Finset.univ.erase i, (X - C (v j))).coeff n =
        ∑ i : Fin (n + 1), (C (P.eval (v i) / w i) *
          ∏ j ∈ Finset.univ.erase i, (X - C (v j))).coeff n from
      map_sum (Polynomial.lcoeff ℂ n) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ Finset.univ.erase i, (X - C (v j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg : (∏ j ∈ Finset.univ.erase i, (X - C (v j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hlc : (∏ j ∈ Finset.univ.erase i, (X - C (v j))).coeff n = 1 := by
      have hl : (∏ j ∈ Finset.univ.erase i, (X - C (v j))).leadingCoeff = 1 := hmonic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hl
    rw [hlc, mul_one]
  rw [← hL_coeff, hL_eq, hP_coeff]

end ClusterMutationsSquareMoveAndNMHV

section ABJMYangBaxterAndNLess4Jacobian

def abjmCanonical (θ : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![1, 0, Complex.I * Real.sin θ, -Complex.I * Real.cos θ;
     0, 1, Complex.I * Real.cos θ, Complex.I * Real.sin θ]

theorem abjmCanonical_isNull (θ : ℝ) :
    abjmCanonical θ * (abjmCanonical θ)ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [abjmCanonical, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.zero_apply]
  · calc (1 : ℂ) * 1 + 0 * 0 + Complex.I * Real.sin θ * (Complex.I * Real.sin θ) +
          -Complex.I * Real.cos θ * (-Complex.I * Real.cos θ)
        = 1 + (Complex.I * Complex.I) * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) := by ring
      _ = 1 - ((Real.sin θ ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
      _ = 0 := by rw [Real.sin_sq_add_cos_sq, Complex.ofReal_one, sub_self]
  · simp [Complex.I_mul_I]; ring
  · simp [Complex.I_mul_I]; ring
  · calc (0 : ℂ) * 0 + 1 * 1 + Complex.I * Real.cos θ * (Complex.I * Real.cos θ) +
          Complex.I * Real.sin θ * (Complex.I * Real.sin θ)
        = 1 + (Complex.I * Complex.I) * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) := by ring
      _ = 1 - ((Real.sin θ ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
      _ = 0 := by rw [Real.sin_sq_add_cos_sq, Complex.ofReal_one, sub_self]

def abjmRational (z : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![-Complex.I, -Complex.I * z, z, 1;
     -z, 1, -Complex.I, Complex.I * z]

theorem abjmRational_isNull (z : ℂ) :
    abjmRational z * (abjmRational z)ᵀ = 0 := by
  have hIz : Complex.I * z * (Complex.I * z) = -(z * z) := by
    calc Complex.I * z * (Complex.I * z) = (Complex.I * Complex.I) * (z * z) := by ring
      _ = -(z * z) := by rw [Complex.I_mul_I]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [abjmRational, Matrix.mul_apply, Fin.sum_univ_four, hIz] <;>
    simp [mul_comm]

theorem abjm_weierstrass_param (z : ℂ) (hz : z ^ 2 + 1 ≠ 0) :
    let s := 2 * z / (z ^ 2 + 1)
    let c := (z ^ 2 - 1) / (z ^ 2 + 1)
    s ^ 2 + c ^ 2 = 1 := by
  intro s c
  dsimp [s, c]
  field_simp [hz]
  ring

theorem abjmOrthogonalGauge_isNull {k : ℕ} (R : Matrix (Fin k) (Fin k) ℂ)
    (hR : R * Rᵀ = 1) :
    let C : Matrix (Fin k) (Fin k ⊕ Fin k) ℂ :=
      Matrix.of fun i j => match j with | Sum.inl a => Complex.I * if i = a then 1 else 0 | Sum.inr b => R i b
    C * Cᵀ = 0 := by
  intro C
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, C, Matrix.of_apply,
    Matrix.zero_apply]
  have h1 : (∑ a : Fin k, (Complex.I * if i = a then (1 : ℂ) else 0) *
      (Complex.I * if j = a then 1 else 0)) =
      if i = j then -1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [Complex.I_mul_I]
      · simp [hij, Ne.symm hij]
    · intro a _ hai; simp [hai.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ b : Fin k, R i b * R j b) = if i = j then 1 else 0 := by
    have hij := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M i j) hR
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  rw [h1, h2]
  by_cases hij : i = j <;> simp [hij]

theorem yangBaxter_face_relation (α β γ : ℝ) (hab : α + β ≠ 0) :
    α * γ / (α + β) + β * γ / (α + β) = γ ∧
      (α + β) * (α * γ / (α + β)) = α * γ := by
  have h1 : α * γ / (α + β) + β * γ / (α + β) = γ := by
    field_simp [hab]
  have h2 : (α + β) * (α * γ / (α + β)) = α * γ := by
    field_simp [hab]
  exact ⟨h1, h2⟩

theorem n3_jacobian_cancellation (f : ℝ) (hf : f ≠ 0) (hf1 : 1 + f ≠ 0) :
    (1 + f)⁻¹ + (1 + f⁻¹)⁻¹ = 1 := by
  have h1f : 1 + f⁻¹ ≠ 0 := by
    intro h0
    have hmul : f * (1 + f⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_one, mul_inv_cancel₀ hf, add_comm] at hmul
    exact hf1 hmul
  rw [show (1 + f⁻¹ : ℝ) = (f + 1) / f by field_simp [hf]]
  rw [inv_div, show f + 1 = 1 + f by ring]
  field_simp [hf1]

theorem nLess4_jacobian_pos_on_positroid (f₁ f₂ f₃ f₄ : ℝ)
    (h₁ : 0 < f₁) (h₂ : 0 < f₂) (h₃ : 0 < f₃) (h₄ : 0 < f₄) :
    1 ≤ 1 + (f₁ + f₂⁻¹ + f₃ + f₂⁻¹ * f₄⁻¹) + f₁ * f₃ := by
  have ha : 0 ≤ f₂⁻¹ := (inv_pos.mpr h₂).le
  have hb : 0 ≤ f₂⁻¹ * f₄⁻¹ := mul_nonneg ha (inv_pos.mpr h₄).le
  have hc : 0 ≤ f₁ * f₃ := mul_nonneg h₁.le h₃.le
  linarith

end ABJMYangBaxterAndNLess4Jacobian

theorem scat_mat2r_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

def scatMatE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

def scatMatE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem scatMatE01_mul_scatMatE10_ne_comm :
    scatMatE01 * scatMatE10 ≠ scatMatE10 * scatMatE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [scatMatE01, scatMatE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end ScatteringAmplitudesPositiveGrassmannian
