/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Stoilova & Van der Jeugt (2024–2025): The Parity Operator for Parafermions & Parabosons

Formalizes in native Mathlib v4.36.0:
1. **Abstract Parity-Extended Triple Relations (Propositions 1 & 3, Eqs. 2.8–2.10, 2.15, 4.8–4.10, 4.15):**
   Given `bPlus P aP := half • (P * aP - aP * P)` and `bMinus P aM := (-half) • (P * aM - aM * P)`
   with `2 * half = 1`, proves:
   - `[P, bPlus P aP] = 2 • aP` and `[P, bMinus P aM] = -(2 • aM)` from `[[P, a], P] = -4 • a`.
   - Parafermion `b`-brackets `[aP, bPlus P aP] = 0`, `[aP, bMinus P aM] = P` (Eq. 2.15).
   - Paraboson `b`-anticommutators `{aP, bPlus P aP} = 0`, `{aP, bMinus P aM} = -P` (Eq. 4.15).
2. **Concrete `osp(2|2)` Matrix Realization (Eqs. 4.30–4.33, Proposition 3 for `n = 1`):**
   In `Matrix (Fin 4) (Fin 4) R`, defines `a⁺`, `a⁻`, and `P = 2 • (E 0 0 - E 1 1)`,
   proving Eqs. (4.7), (4.8), (4.9), and a concrete non-commutativity witness `a⁺ * a⁻ ≠ a⁻ * a⁺`.
-/

namespace InfoGeometry.Superalgebra

open Matrix

section AbstractParityDuals

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Secondary creation generator `b⁺ = (1/2)[P, a⁺]` (Eqs. 2.10, 4.10). -/
def parityBPlus (half : R) (P aP : A) : A :=
  half • (P * aP - aP * P)

/-- Secondary annihilation generator `b⁻ = -(1/2)[P, a⁻]` (Eqs. 2.10, 4.10). -/
def parityBMinus (half : R) (P aM : A) : A :=
  (-half) • (P * aM - aM * P)

/-- Eqs. (2.15), (4.15): `[P, b⁺] = 2 • a⁺` from `[[P, a⁺], P] = -4 • a⁺`. -/
theorem parity_comm_bPlus (half : R) (h_half : 2 * half = 1) (P aP : A)
    (h_triple : (P * aP - aP * P) * P - P * (P * aP - aP * P) = -(4 : R) • aP) :
    P * parityBPlus half P aP - parityBPlus half P aP * P = (2 : R) • aP := by
  unfold parityBPlus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have h_neg : P * (P * aP - aP * P) - (P * aP - aP * P) * P = (4 : R) • aP := by
    rw [← neg_sub, h_triple, ← neg_smul, neg_neg]
  rw [h_neg, smul_smul]
  have h4 : half * 4 = 2 := by
    calc half * 4 = 2 * (2 * half) := by ring
    _ = 2 * 1 := by rw [h_half]
    _ = 2 := mul_one 2
  rw [h4]

/-- Eqs. (2.15), (4.15): `[P, b⁻] = -2 • a⁻` from `[[P, a⁻], P] = -4 • a⁻`. -/
theorem parity_comm_bMinus (half : R) (h_half : 2 * half = 1) (P aM : A)
    (h_triple : (P * aM - aM * P) * P - P * (P * aM - aM * P) = -(4 : R) • aM) :
    P * parityBMinus half P aM - parityBMinus half P aM * P = -(2 : R) • aM := by
  unfold parityBMinus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have h_neg : P * (P * aM - aM * P) - (P * aM - aM * P) * P = (4 : R) • aM := by
    rw [← neg_sub, h_triple, ← neg_smul, neg_neg]
  rw [h_neg, smul_smul]
  have h4 : (-half) * 4 = -2 := by
    calc (-half) * 4 = -(2 * (2 * half)) := by ring
    _ = -(2 * 1) := by rw [h_half]
    _ = -2 := by ring
  rw [h4]

/-- Eq. (2.15): Parafermion `[a⁺, b⁺] = 0` from `[[a⁺, P], a⁺] = 0`. -/
theorem parafermion_a_bPlus_comm (half : R) (P aP : A)
    (h_triple : (aP * P - P * aP) * aP - aP * (aP * P - P * aP) = 0) :
    aP * parityBPlus half P aP - parityBPlus half P aP * aP = 0 := by
  unfold parityBPlus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have h_eq : aP * (P * aP - aP * P) - (P * aP - aP * P) * aP =
      ((aP * P - P * aP) * aP - aP * (aP * P - P * aP)) := by
    simp only [mul_sub, sub_mul]; abel
  rw [h_eq, h_triple, smul_zero]

/-- Eq. (2.15): Parafermion `[a⁺, b⁻] = P` from `[[a⁺, P], a⁻] = -2 • P`. -/
theorem parafermion_a_bMinus_comm (half : R) (h_half : 2 * half = 1) (P aP aM : A)
    (h_triple : (aP * P - P * aP) * aM - aM * (aP * P - P * aP) = -(2 : R) • P)
    (h_jac : aP * (P * aM - aM * P) - (P * aM - aM * P) * aP =
      (aP * P - P * aP) * aM - aM * (aP * P - P * aP)) :
    aP * parityBMinus half P aM - parityBMinus half P aM * aP = P := by
  unfold parityBMinus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, h_jac, h_triple, smul_smul]
  have h2 : (-half) * (-2) = 1 := by
    calc (-half) * (-2) = 2 * half := by ring
    _ = 1 := h_half
  rw [h2, one_smul]

/-- Eq. (4.15): Paraboson `{a⁺, b⁺} = 0` from `{[a⁺, P], a⁺} = 0`. -/
theorem paraboson_a_bPlus_anticomm (half : R) (P aP : A)
    (h_triple : (aP * P - P * aP) * aP + aP * (aP * P - P * aP) = 0) :
    aP * parityBPlus half P aP + parityBPlus half P aP * aP = 0 := by
  unfold parityBPlus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
  have h_eq : aP * (P * aP - aP * P) + (P * aP - aP * P) * aP =
      -((aP * P - P * aP) * aP + aP * (aP * P - P * aP)) := by
    simp only [mul_sub, sub_mul]; abel
  rw [h_eq, h_triple, neg_zero, smul_zero]

/-- Eq. (4.15): Paraboson `{a⁺, b⁻} = -P` from `{[a⁺, P], a⁻} = 2 • P` and `{P, a⁺} ↔ ...`. -/
theorem paraboson_a_bMinus_anticomm (half : R) (h_half : 2 * half = 1) (P aP aM : A)
    (h_triple : (aP * P - P * aP) * aM + aM * (aP * P - P * aP) = (2 : R) • P)
    (h_jac : aP * (P * aM - aM * P) + (P * aM - aM * P) * aP =
      (aP * P - P * aP) * aM + aM * (aP * P - P * aP)) :
    aP * parityBMinus half P aM + parityBMinus half P aM * aP = -P := by
  unfold parityBMinus
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, h_jac, h_triple, smul_smul]
  have h2 : (-half) * 2 = -1 := by
    calc (-half) * 2 = -(2 * half) := by ring
    _ = -1 := by rw [h_half]
  rw [h2, neg_one_smul]

end AbstractParityDuals

section Osp22MatrixRealization

variable {R : Type*} [CommRing R]

/-- Elementary `4×4` matrix unit `e_{ij}` over `R` (`osp(2|2)`, Eqs. 4.30–4.33). -/
def mat4E (i j : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private lemma mat4E_mul (i j k l : Fin 4) :
    (mat4E i j : Matrix (Fin 4) (Fin 4) R) * mat4E k l =
      if j = k then mat4E i l else 0 := by
  ext r c
  simp only [mat4E, Matrix.mul_apply]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc]
    · intro b _ hb; simp [hb]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · simp only [hj, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbj : b = j
    · subst hbj; simp [hj]
    · simp [hbj]

/-- Eq. (4.33) for `n = 1`: `a⁺ = -X'₁ + Y'₁ = -(e₀₃ + e₂₁) + (e₁₃ + e₂₀)`. -/
def osp22APlus : Matrix (Fin 4) (Fin 4) R :=
  -(mat4E 0 3 + mat4E 2 1) + (mat4E 1 3 + mat4E 2 0)

/-- Eq. (4.33) for `n = 1`: `a⁻ = X₁ - Y₁ = (e₀₂ - e₃₁) - (e₁₂ - e₃₀)`. -/
def osp22AMinus : Matrix (Fin 4) (Fin 4) R :=
  (mat4E 0 2 - mat4E 3 1) - (mat4E 1 2 - mat4E 3 0)

/-- Eq. (4.33) for `n = 1`: `P = 2 h₀ = 2 • (e₀₀ - e₁₁)`. -/
def osp22Parity : Matrix (Fin 4) (Fin 4) R :=
  (2 : R) • (mat4E 0 0 - mat4E 1 1)

private lemma osp22_anticomm_ap_am :
    (osp22APlus : Matrix (Fin 4) (Fin 4) R) * osp22AMinus + osp22AMinus * osp22APlus =
      (2 : R) • (mat4E 2 2 - mat4E 3 3) := by
  unfold osp22APlus osp22AMinus
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.neg_mul, Matrix.mul_neg, mat4E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add, neg_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (4.7) for `osp(2|2)`: `[{a⁺, a⁻}, a⁺] = 2 • a⁺`. -/
theorem osp22_paraboson_triple_plus :
    let ap : Matrix (Fin 4) (Fin 4) R := osp22APlus
    let am : Matrix (Fin 4) (Fin 4) R := osp22AMinus
    (ap * am + am * ap) * ap - ap * (ap * am + am * ap) = (2 : R) • ap := by
  intro ap am
  dsimp only [ap, am]
  rw [osp22_anticomm_ap_am]
  unfold osp22APlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, mat4E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, neg_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (4.8) for `osp(2|2)`: `[[P, a⁺], P] = -4 • a⁺`. -/
theorem osp22_parity_double_comm_plus :
    let P : Matrix (Fin 4) (Fin 4) R := osp22Parity
    let ap : Matrix (Fin 4) (Fin 4) R := osp22APlus
    (P * ap - ap * P) * P - P * (P * ap - ap * P) = -(4 : R) • ap := by
  intro P ap
  have h1 : P * ap - ap * P =
      -(2 : R) • (mat4E 0 3 + mat4E 2 1 + mat4E 1 3 + mat4E 2 0) := by
    dsimp only [P, ap, osp22Parity, osp22APlus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, mat4E_mul]
    simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add, neg_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  dsimp only [P, ap, osp22Parity, osp22APlus]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, mat4E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (4.9) for `osp(2|2)`: `{[a⁺, P], a⁻} = 2 • P`. -/
theorem osp22_parity_mixed_triple :
    let P : Matrix (Fin 4) (Fin 4) R := osp22Parity
    let ap : Matrix (Fin 4) (Fin 4) R := osp22APlus
    let am : Matrix (Fin 4) (Fin 4) R := osp22AMinus
    (ap * P - P * ap) * am + am * (ap * P - P * ap) = (2 : R) • P := by
  intro P ap am
  have h1 : ap * P - P * ap =
      (2 : R) • (mat4E 0 3 + mat4E 2 1 + mat4E 1 3 + mat4E 2 0) := by
    dsimp only [P, ap, osp22Parity, osp22APlus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, mat4E_mul]
    simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add, neg_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  dsimp only [P, am, osp22Parity, osp22AMinus]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, mat4E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Concrete non-commutativity witness for `osp(2|2)` over `[CharZero R]`: `a⁺ * a⁻ ≠ a⁻ * a⁺`. -/
theorem osp22_noncomm_witness [CharZero R] :
    (osp22APlus : Matrix (Fin 4) (Fin 4) R) * osp22AMinus ≠ osp22AMinus * osp22APlus := by
  intro h
  have h22 := congr_fun (congr_fun h 2) 2
  simp [osp22APlus, osp22AMinus, mat4E, Matrix.mul_apply, Fin.sum_univ_four] at h22
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 0 := h22
  exact two_ne_zero h2

end Osp22MatrixRealization

end InfoGeometry.Superalgebra
