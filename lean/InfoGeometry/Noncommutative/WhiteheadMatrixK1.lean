/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Noncommutative Whitehead Lemma, Gauss–Schur LDU Factorization, and Steinberg Relations

This module establishes foundational algebraic `K₁` and elementary-matrix identities
over an **arbitrary noncommutative ring `[Ring A]`** (with no commutativity or
determinants):

1. **Elementary `2 × 2` Shears (`E12`, `E21`) and Weyl Element (`weyl2`)**:
   Shear additivity (`E12 a * E12 b = E12 (a + b)`), unit witnesses, and
   `weyl2 u = E12 u * E21 (-u⁻¹) * E12 u = ![![0, u], ![-u⁻¹, 0]]`.
2. **Noncommutative Whitehead Lemma**:
   For every unit `u : Aˣ`, `diag2 u u⁻¹ = weyl2 u * weyl2 (-1)` and the 5-shear
   factorization `diag2 u u⁻¹ = E12 u * E21 (-u⁻¹) * E12 (u - 1) * E21 1 * E12 (-1)`,
   together with the commutator stabilization identity
   `diag2 (u * v * u⁻¹ * v⁻¹) 1 = diag2 (u * v) (u * v)⁻¹ * diag2 v⁻¹ v * diag2 u⁻¹ u`.
3. **Noncommutative Gauss–Schur LDU Factorization**:
   Every `2 × 2` block `![![a, b], ![c, d]]` with `a = (u : A)` factors as
   `E21 (c * u⁻¹) * diag2 a (d - c * u⁻¹ * b) * E12 (u⁻¹ * b)`, yielding two-sided
   invertibility from invertibility of `a` and the Schur complement `d - c * u⁻¹ * b`.
4. **Steinberg Perfectness Relation in `M₃(A)`**:
   `E3_12 a * E3_23 b * E3_12 (-a) * E3_23 (-b) = E3_13 (a * b)` over arbitrary
   noncommutative `[Ring A]`.
-/

namespace InfoGeometry.Noncommutative.WhiteheadMatrixK1

open Matrix

section Mat2

variable {A : Type*}

private lemma mat2_eq_iff (M N : Matrix (Fin 2) (Fin 2) A) :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h00, h01, h10, h11⟩ => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

variable [Ring A]

/-- General `2 × 2` matrix `![![a, b], ![c, d]]` typed explicitly as `Matrix (Fin 2) (Fin 2) A`. -/
def block2 (a b c d : A) : Matrix (Fin 2) (Fin 2) A := ![![a, b], ![c, d]]

/-- Upper triangular elementary `2 × 2` shear matrix `I + a E₁₂`. -/
def E12 (a : A) : Matrix (Fin 2) (Fin 2) A := block2 1 a 0 1

/-- Lower triangular elementary `2 × 2` shear matrix `I + a E₂₁`. -/
def E21 (a : A) : Matrix (Fin 2) (Fin 2) A := block2 1 0 a 1

/-- Diagonal `2 × 2` matrix `diag(a, d)`. -/
def diag2 (a d : A) : Matrix (Fin 2) (Fin 2) A := block2 a 0 0 d

/-- The noncommutative Weyl matrix built from three elementary shears. -/
def weyl2 (u : Aˣ) : Matrix (Fin 2) (Fin 2) A :=
  E12 (u : A) * E21 (-(↑u⁻¹ : A)) * E12 (u : A)

theorem E12_zero : (E12 (0 : A) : Matrix (Fin 2) (Fin 2) A) = 1 := by
  rw [mat2_eq_iff]
  simp [E12, block2]

theorem E21_zero : (E21 (0 : A) : Matrix (Fin 2) (Fin 2) A) = 1 := by
  rw [mat2_eq_iff]
  simp [E21, block2]

theorem E12_mul (a b : A) : E12 a * E12 b = E12 (a + b) := by
  have h := Matrix.two_mul_expl (E12 a) (E12 b)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; simp [E12, block2]
  · rw [h.2.1]; simp [E12, block2]; abel
  · rw [h.2.2.1]; simp [E12, block2]
  · rw [h.2.2.2]; simp [E12, block2]

theorem E21_mul (a b : A) : E21 a * E21 b = E21 (a + b) := by
  have h := Matrix.two_mul_expl (E21 a) (E21 b)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; simp [E21, block2]
  · rw [h.2.1]; simp [E21, block2]
  · rw [h.2.2.1]; simp [E21, block2]
  · rw [h.2.2.2]; simp [E21, block2]

theorem isUnit_E12 (a : A) : IsUnit (E12 a) :=
  ⟨⟨E12 a, E12 (-a), by rw [E12_mul, add_neg_cancel, E12_zero],
    by rw [E12_mul, neg_add_cancel, E12_zero]⟩, rfl⟩

theorem isUnit_E21 (a : A) : IsUnit (E21 a) :=
  ⟨⟨E21 a, E21 (-a), by rw [E21_mul, add_neg_cancel, E21_zero],
    by rw [E21_mul, neg_add_cancel, E21_zero]⟩, rfl⟩

theorem diag2_one : (diag2 (1 : A) (1 : A) : Matrix (Fin 2) (Fin 2) A) = 1 := by
  rw [mat2_eq_iff]
  simp [diag2, block2]

theorem diag2_mul (a₁ d₁ a₂ d₂ : A) :
    diag2 a₁ d₁ * diag2 a₂ d₂ = diag2 (a₁ * a₂) (d₁ * d₂) := by
  have h := Matrix.two_mul_expl (diag2 a₁ d₁) (diag2 a₂ d₂)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; simp [diag2, block2]
  · rw [h.2.1]; simp [diag2, block2]
  · rw [h.2.2.1]; simp [diag2, block2]
  · rw [h.2.2.2]; simp [diag2, block2]

theorem isUnit_diag2 {a d : A} (ha : IsUnit a) (hd : IsUnit d) : IsUnit (diag2 a d) := by
  rcases ha with ⟨ua, rfl⟩
  rcases hd with ⟨ud, rfl⟩
  refine ⟨⟨diag2 (ua : A) (ud : A), diag2 (↑ua⁻¹ : A) (↑ud⁻¹ : A), ?_, ?_⟩, rfl⟩
  · rw [diag2_mul, ua.mul_inv, ud.mul_inv, diag2_one]
  · rw [diag2_mul, ua.inv_mul, ud.inv_mul, diag2_one]

theorem weyl2_eq (u : Aˣ) :
    weyl2 u = block2 0 (u : A) (-(↑u⁻¹ : A)) 0 := by
  have h1 := Matrix.two_mul_expl (E12 (u : A)) (E21 (-(↑u⁻¹ : A)))
  have hL : E12 (u : A) * E21 (-(↑u⁻¹ : A)) = block2 0 (u : A) (-(↑u⁻¹ : A)) 1 := by
    rw [mat2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1.1]; simp [E12, E21, block2, u.mul_inv]
    · rw [h1.2.1]; simp [E12, E21, block2]
    · rw [h1.2.2.1]; simp [E12, E21, block2]
    · rw [h1.2.2.2]; simp [E12, E21, block2]
  dsimp [weyl2]
  rw [hL]
  have h2 := Matrix.two_mul_expl (block2 0 (u : A) (-(↑u⁻¹ : A)) 1) (E12 (u : A))
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2.1]; simp [E12, block2]
  · rw [h2.2.1]; simp [E12, block2]
  · rw [h2.2.2.1]; simp [E12, block2]
  · rw [h2.2.2.2]; simp [E12, block2, u.inv_mul]

/-- **Whitehead's Lemma (Weyl form)** over any noncommutative ring:
`diag(u, u⁻¹) = weyl2 u * weyl2 (-1)`. -/
theorem whitehead_diag_weyl (u : Aˣ) :
    diag2 (u : A) (↑u⁻¹ : A) = weyl2 u * weyl2 (-1) := by
  rw [weyl2_eq u, weyl2_eq (-1)]
  have h := Matrix.two_mul_expl
    (block2 0 (u : A) (-(↑u⁻¹ : A)) 0)
    (block2 0 ((-1 : Aˣ) : A) (-(↑(-1 : Aˣ)⁻¹ : A)) 0)
  rw [mat2_eq_iff]
  have hm1 : ((-1 : Aˣ) : A) = -1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; simp [diag2, block2]
  · rw [h.2.1]; simp [diag2, block2]
  · rw [h.2.2.1]; simp [diag2, block2]
  · rw [h.2.2.2]; simp [diag2, block2, hm1]

/-- **Whitehead's Lemma (5-shear explicit factorization)** over any noncommutative ring:
`diag(u, u⁻¹)` is an explicit product of elementary shear matrices in `E₂(A)`. -/
theorem whitehead_diag_five_shears (u : Aˣ) :
    diag2 (u : A) (↑u⁻¹ : A) =
      E12 (u : A) * E21 (-(↑u⁻¹ : A)) * E12 ((u : A) - 1) * E21 (1 : A) * E12 (-1 : A) := by
  rw [whitehead_diag_weyl u]
  dsimp [weyl2]
  have hneg_m1inv : -(↑(-1 : Aˣ)⁻¹ : A) = (1 : A) := by simp
  rw [hneg_m1inv]
  calc
    (E12 (u : A) * E21 (-(↑u⁻¹ : A)) * E12 (u : A)) *
        (E12 (-1 : A) * E21 (1 : A) * E12 (-1 : A))
        = E12 (u : A) * E21 (-(↑u⁻¹ : A)) * (E12 (u : A) * E12 (-1 : A)) *
            E21 (1 : A) * E12 (-1 : A) := by simp only [Matrix.mul_assoc]
    _ = E12 (u : A) * E21 (-(↑u⁻¹ : A)) * E12 ((u : A) - 1) *
          E21 (1 : A) * E12 (-1 : A) := by
          rw [E12_mul, sub_eq_add_neg]

/-- **Whitehead Commutator Factorization**:
`diag(u * v * u⁻¹ * v⁻¹, 1)` factors as a product of `diag(w, w⁻¹)` matrices over any
noncommutative ring, hence lies in `E₂(A)`. -/
theorem whitehead_commutator_diag (u v : Aˣ) :
    diag2 (((u * v * u⁻¹ * v⁻¹ : Aˣ)) : A) (1 : A) =
      diag2 (((u * v : Aˣ)) : A) (↑(u * v)⁻¹ : A) *
        diag2 (↑u⁻¹ : A) (u : A) *
        diag2 (↑v⁻¹ : A) (v : A) := by
  rw [diag2_mul, diag2_mul, mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [diag2, block2, mul_assoc]
  · simp [diag2, block2]
  · simp [diag2, block2]
  · simp [diag2, block2, mul_assoc]

/-- **Noncommutative Gauss–Schur LDU Factorization** of a `2 × 2` matrix whose top-left
entry is a unit `u`. -/
theorem mat2_ldu_factorization (u : Aˣ) (b c d : A) :
    block2 (u : A) b c d =
      E21 (c * (↑u⁻¹ : A)) *
        diag2 (u : A) (d - c * (↑u⁻¹ : A) * b) *
        E12 ((↑u⁻¹ : A) * b) := by
  have h1 := Matrix.two_mul_expl (E21 (c * (↑u⁻¹ : A)))
    (diag2 (u : A) (d - c * (↑u⁻¹ : A) * b))
  have hL : E21 (c * (↑u⁻¹ : A)) * diag2 (u : A) (d - c * (↑u⁻¹ : A) * b) =
      block2 (u : A) 0 c (d - c * (↑u⁻¹ : A) * b) := by
    rw [mat2_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1.1]; simp [E21, diag2, block2]
    · rw [h1.2.1]; simp [E21, diag2, block2]
    · rw [h1.2.2.1]; simp [E21, diag2, block2, mul_assoc, u.inv_mul]
    · rw [h1.2.2.2]; simp [E21, diag2, block2]
  rw [hL]
  have h2 := Matrix.two_mul_expl
    (block2 (u : A) 0 c (d - c * (↑u⁻¹ : A) * b))
    (E12 ((↑u⁻¹ : A) * b))
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2.1]; simp [E12, block2]
  · rw [h2.2.1]; simp [E12, block2, ← mul_assoc, u.mul_inv]
  · rw [h2.2.2.1]; simp [E12, block2]
  · rw [h2.2.2.2]; simp [E12, block2]; noncomm_ring

/-- Invertibility of a `2 × 2` matrix over a noncommutative ring from invertibility
of its `(0,0)` entry and its Schur complement. -/
theorem isUnit_mat2_of_isUnit_schur {a b c d : A} (ha : IsUnit a)
    (hschur : ∀ u : Aˣ, (u : A) = a → IsUnit (d - c * (↑u⁻¹ : A) * b)) :
    IsUnit (block2 a b c d) := by
  rcases ha with ⟨u, rfl⟩
  rw [mat2_ldu_factorization u b c d]
  exact ((isUnit_E21 (c * (↑u⁻¹ : A))).mul
    (isUnit_diag2 u.isUnit (hschur u rfl))).mul
    (isUnit_E12 ((↑u⁻¹ : A) * b))

end Mat2

section Mat3Steinberg

variable {A : Type*}

private lemma mat3_eq_iff (M N : Matrix (Fin 3) (Fin 3) A) :
    M = N ↔
      M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 0 2 = N 0 2 ∧
      M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 ∧ M 1 2 = N 1 2 ∧
      M 2 0 = N 2 0 ∧ M 2 1 = N 2 1 ∧ M 2 2 = N 2 2 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

variable [Ring A]

private lemma mat3_mul_apply (M N : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  erw [Matrix.mul_apply]
  rw [Fin.sum_univ_three]

/-- General `3 × 3` upper-triangular unipotent matrix helper. -/
def upper3 (a b c : A) : Matrix (Fin 3) (Fin 3) A :=
  ![![1, a, c], ![0, 1, b], ![0, 0, 1]]

theorem upper3_zero : (upper3 (0 : A) 0 0 : Matrix (Fin 3) (Fin 3) A) = 1 := by
  rw [mat3_eq_iff]
  simp [upper3]

theorem upper3_mul (a₁ b₁ c₁ a₂ b₂ c₂ : A) :
    upper3 a₁ b₁ c₁ * upper3 a₂ b₂ c₂ = upper3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂) := by
  rw [mat3_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [mat3_mul_apply] <;> simp [upper3] <;> abel

/-- Elementary `3 × 3` shear matrix `I + a E₁₂`. -/
def E3_12 (a : A) : Matrix (Fin 3) (Fin 3) A := upper3 a 0 0

/-- Elementary `3 × 3` shear matrix `I + b E₂₃`. -/
def E3_23 (b : A) : Matrix (Fin 3) (Fin 3) A := upper3 0 b 0

/-- Elementary `3 × 3` shear matrix `I + c E₁₃`. -/
def E3_13 (c : A) : Matrix (Fin 3) (Fin 3) A := upper3 0 0 c

theorem E3_12_mul_neg (a : A) : E3_12 a * E3_12 (-a) = 1 := by
  dsimp [E3_12]
  rw [upper3_mul]
  simp [upper3_zero]

theorem E3_23_mul_neg (b : A) : E3_23 b * E3_23 (-b) = 1 := by
  dsimp [E3_23]
  rw [upper3_mul]
  simp [upper3_zero]

/-- **Steinberg Commutator Relation** over any noncommutative ring:
`[E₁₂(a), E₂₃(b)] = E₁₃(a * b)`. -/
theorem steinberg_commutator_12_23 (a b : A) :
    E3_12 a * E3_23 b * E3_12 (-a) * E3_23 (-b) = E3_13 (a * b) := by
  dsimp [E3_12, E3_23, E3_13]
  calc
    upper3 a 0 0 * upper3 0 b 0 * upper3 (-a) 0 0 * upper3 0 (-b) 0
        = (upper3 a 0 0 * upper3 0 b 0) * (upper3 (-a) 0 0 * upper3 0 (-b) 0) := by
            simp only [Matrix.mul_assoc]
    _ = upper3 a b (a * b) * upper3 (-a) (-b) (a * b) := by
          rw [upper3_mul, upper3_mul]
          simp
    _ = upper3 0 0 (a * b) := by
          rw [upper3_mul]
          congr 1
          · exact add_neg_cancel a
          · exact add_neg_cancel b
          · noncomm_ring

theorem steinberg_perfect_gen (b : A) :
    E3_12 (1 : A) * E3_23 b * E3_12 (-1 : A) * E3_23 (-b) = E3_13 b := by
  simpa using steinberg_commutator_12_23 (1 : A) b

end Mat3Steinberg

end InfoGeometry.Noncommutative.WhiteheadMatrixK1

private theorem noncomm_witness_mat_2_A {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_3_A {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 3) (Fin 3) A, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) A => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
