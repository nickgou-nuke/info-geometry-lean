/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Doubly-Magic Core Breaking and Peirce 5-Graded Core-Decoupling Flow

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]` and `*`-rings `[Ring A] [StarRing A]`, complementing
`RecursivePeirceTowerFiveGrading.lean`:

1. **5-Graded Levi / Off-Diagonal Splitting**:
   `grade0 X + offDiag5 X = X`, `grade0 (offDiag5 X) = 0`, `offDiag5 (grade0 X) = 0`,
   off-diagonal ideal annihilation `grade0 (grade0 X * offDiag5 Y) = 0`, and
   exact decoupling equivalences (`decoupled_iff_comm_projectors`, `decoupled_iff_off_blocks_zero`,
   `unitary_conjugation_decoupled_iff`, `block_unitary_preserves_pinch`).
2. **Wegner / VS-IMSRG Core-Decoupling Generator**:
   `wegnerGen H = [grade0 H, offDiag5 H]` is purely off-diagonal (`grade0 (wegnerGen H) = 0`),
   vanishes iff `grade0 H` and `offDiag5 H` commute (`wegnerGen_eq_zero_iff`), and is anti-Hermitian
   (`star (wegnerGen H) = -wegnerGen H`) whenever `H` and the Peirce projectors are self-adjoint.
3. **Exact Noncommutative Wegner Trace Identity & 5-Grade Pythagorean Split**:
   For any cyclic additive trace `τ : A →+ R`,
   - `trace_pythagorean` and `trace_five_grade_pythagorean` split `τ(star X * X)` across the 5 grades,
   - `wegner_isospectral_trace` (`τ(H * [η, H]) = 0`), `wegner_diag_growth`, and `wegner_offDiag_decay`,
   - `trace_wegner_flow_decay_nonpos` and the concrete `Matrix n n ℝ` instantiations
     `matrix_wegner_offDiag_decay_nonpos` and `matrix_five_grade_pythagorean`.
4. **Exact Doubly-Magic Core-Breaking Sum Rule**:
   For any idempotent density `ρ² = ρ` and core projector `P² = P` (`Q = 1 - P`),
   `P ρ P - (P ρ P)² = (P ρ Q)(Q ρ P)`, so compressed core idempotence holds iff the
   cross-shell grade-`±1/±2` coupling squares to zero, and under `star P = P`, `star ρ = ρ`:
   `τ(P ρ P) - τ((P ρ P)²) = τ((P ρ Q) * star (P ρ Q))`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.PeirceCoreDecouplingFlow

namespace ThreePeircePartition

open _root_.InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading (ThreePeircePartition)
open _root_.InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading.ThreePeircePartition
  (grade0 offDiag5 nPlus nMinus gradePos1 gradePos2 gradeNeg1 gradeNeg2)

variable {A : Type*} [Ring A] (T : ThreePeircePartition A)

theorem grade0_add (X Y : A) : T.grade0 (X + Y) = T.grade0 X + T.grade0 Y := by
  dsimp only [grade0]
  noncomm_ring

theorem grade0_sub (X Y : A) : T.grade0 (X - Y) = T.grade0 X - T.grade0 Y := by
  dsimp only [grade0]
  noncomm_ring

theorem offDiag5_add (X Y : A) : T.offDiag5 (X + Y) = T.offDiag5 X + T.offDiag5 Y := by
  dsimp only [offDiag5, nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring

theorem offDiag5_sub (X Y : A) : T.offDiag5 (X - Y) = T.offDiag5 X - T.offDiag5 Y := by
  dsimp only [offDiag5, nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring

/-- Exact splitting of any ring element into Levi diagonal `grade0` and off-diagonal `offDiag5`. -/
theorem grade0_add_offDiag5 (X : A) : T.grade0 X + T.offDiag5 X = X := by
  dsimp only [offDiag5]
  rw [← add_assoc]
  exact T.decomp_levi_plus_minus X

theorem offDiag5_eq_sub_grade0 (X : A) : T.offDiag5 X = X - T.grade0 X := by
  have h := grade0_add_offDiag5 T X
  exact eq_sub_of_add_eq' h

theorem offDiag5_eq_sum_grades (X : A) :
    T.offDiag5 X = T.gradeNeg2 X + T.gradeNeg1 X + T.gradePos1 X + T.gradePos2 X := by
  dsimp only [offDiag5, nPlus, nMinus]
  abel

theorem offDiag5_grade0 (X : A) : T.offDiag5 (T.grade0 X) = 0 := by
  dsimp only [offDiag5]
  rw [T.nPlus_grade0, T.nMinus_grade0, add_zero]

private lemma P₁_mul_P₁_mul (y : A) : T.P₁ * (T.P₁ * y) = T.P₁ * y := by rw [← mul_assoc, T.idem₁]
private lemma P₂_mul_P₂_mul (y : A) : T.P₂ * (T.P₂ * y) = T.P₂ * y := by rw [← mul_assoc, T.idem₂]
private lemma P₃_mul_P₃_mul (y : A) : T.P₃ * (T.P₃ * y) = T.P₃ * y := by rw [← mul_assoc, T.idem₃]
private lemma P₁_mul_P₂_mul (y : A) : T.P₁ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₁₂, zero_mul]
private lemma P₂_mul_P₁_mul (y : A) : T.P₂ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₂₁, zero_mul]
private lemma P₁_mul_P₃_mul (y : A) : T.P₁ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₁₃, zero_mul]
private lemma P₃_mul_P₁_mul (y : A) : T.P₃ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₃₁, zero_mul]
private lemma P₂_mul_P₃_mul (y : A) : T.P₂ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₂₃, zero_mul]
private lemma P₃_mul_P₂_mul (y : A) : T.P₃ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₃₂, zero_mul]

private lemma P₁_mul_grade0 (X : A) : T.P₁ * T.grade0 X = T.P₁ * X * T.P₁ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [P₁_mul_P₁_mul T, P₁_mul_P₂_mul T, P₁_mul_P₃_mul T, add_zero]

private lemma P₂_mul_grade0 (X : A) : T.P₂ * T.grade0 X = T.P₂ * X * T.P₂ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [P₂_mul_P₁_mul T, P₂_mul_P₂_mul T, P₂_mul_P₃_mul T, zero_add, add_zero]

private lemma P₃_mul_grade0 (X : A) : T.P₃ * T.grade0 X = T.P₃ * X * T.P₃ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [P₃_mul_P₁_mul T, P₃_mul_P₂_mul T, P₃_mul_P₃_mul T, zero_add]

private lemma grade0_mul_P₁ (X : A) : T.grade0 X * T.P₁ = T.P₁ * X * T.P₁ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [T.idem₁, T.orth₂₁, T.orth₃₁, mul_zero, add_zero]

private lemma grade0_mul_P₂ (X : A) : T.grade0 X * T.P₂ = T.P₂ * X * T.P₂ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [T.orth₁₂, T.idem₂, T.orth₃₂, mul_zero, zero_add, add_zero]

private lemma grade0_mul_P₃ (X : A) : T.grade0 X * T.P₃ = T.P₃ * X * T.P₃ := by
  dsimp only [grade0]
  noncomm_ring
  simp only [T.orth₁₃, T.orth₂₃, T.idem₃, mul_zero, zero_add]

theorem grade0_comm_P₁ (X : A) : T.grade0 X * T.P₁ = T.P₁ * T.grade0 X := by
  rw [grade0_mul_P₁ T, P₁_mul_grade0 T]

theorem grade0_comm_P₂ (X : A) : T.grade0 X * T.P₂ = T.P₂ * T.grade0 X := by
  rw [grade0_mul_P₂ T, P₂_mul_grade0 T]

theorem grade0_comm_P₃ (X : A) : T.grade0 X * T.P₃ = T.P₃ * T.grade0 X := by
  rw [grade0_mul_P₃ T, P₃_mul_grade0 T]

/-- **Core–Valence Decoupling Equivalence (Commutant Form)**: `offDiag5 H = 0` iff `H` commutes
with all three shell projectors `(P₁, P₂, P₃)`. -/
theorem decoupled_iff_comm_projectors (H : A) :
    T.offDiag5 H = 0 ↔ H * T.P₁ = T.P₁ * H ∧ H * T.P₂ = T.P₂ * H ∧ H * T.P₃ = T.P₃ * H := by
  constructor
  · intro hoff
    have h0 : T.grade0 H = H := by
      have h := grade0_add_offDiag5 T H
      rw [hoff, add_zero] at h
      exact h
    rw [← h0]
    exact ⟨grade0_comm_P₁ T H, grade0_comm_P₂ T H, grade0_comm_P₃ T H⟩
  · rintro ⟨h1, h2, h3⟩
    have h0 : T.grade0 H = H := by
      dsimp only [grade0]
      calc
        T.P₁ * H * T.P₁ + T.P₂ * H * T.P₂ + T.P₃ * H * T.P₃
            = T.P₁ * (H * T.P₁) + T.P₂ * (H * T.P₂) + T.P₃ * (H * T.P₃) := by noncomm_ring
        _ = T.P₁ * (T.P₁ * H) + T.P₂ * (T.P₂ * H) + T.P₃ * (T.P₃ * H) := by rw [h1, h2, h3]
        _ = (T.P₁ * T.P₁ + T.P₂ * T.P₂ + T.P₃ * T.P₃) * H := by noncomm_ring
        _ = (T.P₁ + T.P₂ + T.P₃) * H := by rw [T.idem₁, T.idem₂, T.idem₃]
        _ = H := by rw [T.sum_one, one_mul]
    rw [offDiag5_eq_sub_grade0 T, h0, sub_self]

/-- **Core–Valence Decoupling Equivalence (Block Form)**: `offDiag5 H = 0` iff all six
off-diagonal Peirce blocks vanish. -/
theorem decoupled_iff_off_blocks_zero (H : A) :
    T.offDiag5 H = 0 ↔
      T.P₁ * H * T.P₂ = 0 ∧ T.P₂ * H * T.P₁ = 0 ∧
      T.P₁ * H * T.P₃ = 0 ∧ T.P₃ * H * T.P₁ = 0 ∧
      T.P₂ * H * T.P₃ = 0 ∧ T.P₃ * H * T.P₂ = 0 := by
  constructor
  · intro hoff
    rcases (decoupled_iff_comm_projectors T H).mp hoff with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc T.P₁ * H * T.P₂ = T.P₁ * (T.P₂ * H) := by rw [mul_assoc, h2]
        _ = (T.P₁ * T.P₂) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₁₂, zero_mul]
    · calc T.P₂ * H * T.P₁ = T.P₂ * (T.P₁ * H) := by rw [mul_assoc, h1]
        _ = (T.P₂ * T.P₁) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₂₁, zero_mul]
    · calc T.P₁ * H * T.P₃ = T.P₁ * (T.P₃ * H) := by rw [mul_assoc, h3]
        _ = (T.P₁ * T.P₃) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₁₃, zero_mul]
    · calc T.P₃ * H * T.P₁ = T.P₃ * (T.P₁ * H) := by rw [mul_assoc, h1]
        _ = (T.P₃ * T.P₁) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₃₁, zero_mul]
    · calc T.P₂ * H * T.P₃ = T.P₂ * (T.P₃ * H) := by rw [mul_assoc, h3]
        _ = (T.P₂ * T.P₃) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₂₃, zero_mul]
    · calc T.P₃ * H * T.P₂ = T.P₃ * (T.P₂ * H) := by rw [mul_assoc, h2]
        _ = (T.P₃ * T.P₂) * H := by noncomm_ring
        _ = 0 := by rw [T.orth₃₂, zero_mul]
  · rintro ⟨h12, h21, h13, h31, h23, h32⟩
    rw [offDiag5_eq_sum_grades T]
    dsimp only [gradeNeg2, gradeNeg1, gradePos1, gradePos2]
    rw [h13, h12, h23, h21, h32, h31]
    abel

private lemma P₁_mul_offDiag5_mul_P₁ (Y : A) : T.P₁ * T.offDiag5 Y * T.P₁ = 0 := by
  dsimp only [offDiag5, nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [P₁_mul_P₂_mul T, P₁_mul_P₃_mul T, T.orth₂₁, T.orth₃₁, mul_zero, add_zero]

private lemma P₂_mul_offDiag5_mul_P₂ (Y : A) : T.P₂ * T.offDiag5 Y * T.P₂ = 0 := by
  dsimp only [offDiag5, nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [P₂_mul_P₁_mul T, P₂_mul_P₃_mul T, T.orth₁₂, T.orth₃₂, mul_zero, add_zero]

private lemma P₃_mul_offDiag5_mul_P₃ (Y : A) : T.P₃ * T.offDiag5 Y * T.P₃ = 0 := by
  dsimp only [offDiag5, nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [P₃_mul_P₁_mul T, P₃_mul_P₂_mul T, T.orth₁₃, T.orth₂₃, mul_zero, add_zero]

theorem grade0_offDiag5 (X : A) : T.grade0 (T.offDiag5 X) = 0 := by
  dsimp only [grade0]
  rw [P₁_mul_offDiag5_mul_P₁ T, P₂_mul_offDiag5_mul_P₂ T, P₃_mul_offDiag5_mul_P₃ T,
    zero_add, zero_add]

theorem offDiag5_idem (X : A) : T.offDiag5 (T.offDiag5 X) = T.offDiag5 X := by
  rw [offDiag5_eq_sub_grade0 T (T.offDiag5 X), grade0_offDiag5 T, sub_zero]

theorem grade0_mul_offDiag5_grade0 (X Y : A) :
    T.grade0 (T.grade0 X * T.offDiag5 Y) = 0 := by
  have h1 : T.P₁ * (T.grade0 X * T.offDiag5 Y) * T.P₁ = 0 := by
    calc
      T.P₁ * (T.grade0 X * T.offDiag5 Y) * T.P₁
          = (T.P₁ * T.grade0 X) * T.offDiag5 Y * T.P₁ := by simp only [mul_assoc]
      _ = (T.P₁ * X * T.P₁) * T.offDiag5 Y * T.P₁ := by rw [P₁_mul_grade0 T]
      _ = T.P₁ * X * (T.P₁ * T.offDiag5 Y * T.P₁) := by simp only [mul_assoc]
      _ = 0 := by rw [P₁_mul_offDiag5_mul_P₁ T, mul_zero]
  have h2 : T.P₂ * (T.grade0 X * T.offDiag5 Y) * T.P₂ = 0 := by
    calc
      T.P₂ * (T.grade0 X * T.offDiag5 Y) * T.P₂
          = (T.P₂ * T.grade0 X) * T.offDiag5 Y * T.P₂ := by simp only [mul_assoc]
      _ = (T.P₂ * X * T.P₂) * T.offDiag5 Y * T.P₂ := by rw [P₂_mul_grade0 T]
      _ = T.P₂ * X * (T.P₂ * T.offDiag5 Y * T.P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [P₂_mul_offDiag5_mul_P₂ T, mul_zero]
  have h3 : T.P₃ * (T.grade0 X * T.offDiag5 Y) * T.P₃ = 0 := by
    calc
      T.P₃ * (T.grade0 X * T.offDiag5 Y) * T.P₃
          = (T.P₃ * T.grade0 X) * T.offDiag5 Y * T.P₃ := by simp only [mul_assoc]
      _ = (T.P₃ * X * T.P₃) * T.offDiag5 Y * T.P₃ := by rw [P₃_mul_grade0 T]
      _ = T.P₃ * X * (T.P₃ * T.offDiag5 Y * T.P₃) := by simp only [mul_assoc]
      _ = 0 := by rw [P₃_mul_offDiag5_mul_P₃ T, mul_zero]
  change T.P₁ * (T.grade0 X * T.offDiag5 Y) * T.P₁ +
      T.P₂ * (T.grade0 X * T.offDiag5 Y) * T.P₂ +
      T.P₃ * (T.grade0 X * T.offDiag5 Y) * T.P₃ = 0
  rw [h1, h2, h3, zero_add, zero_add]

theorem offDiag5_mul_grade0_grade0 (X Y : A) :
    T.grade0 (T.offDiag5 X * T.grade0 Y) = 0 := by
  have h1 : T.P₁ * (T.offDiag5 X * T.grade0 Y) * T.P₁ = 0 := by
    calc
      T.P₁ * (T.offDiag5 X * T.grade0 Y) * T.P₁
          = T.P₁ * T.offDiag5 X * (T.grade0 Y * T.P₁) := by simp only [mul_assoc]
      _ = T.P₁ * T.offDiag5 X * (T.P₁ * Y * T.P₁) := by rw [grade0_mul_P₁ T]
      _ = (T.P₁ * T.offDiag5 X * T.P₁) * Y * T.P₁ := by simp only [mul_assoc]
      _ = 0 := by rw [P₁_mul_offDiag5_mul_P₁ T, zero_mul, zero_mul]
  have h2 : T.P₂ * (T.offDiag5 X * T.grade0 Y) * T.P₂ = 0 := by
    calc
      T.P₂ * (T.offDiag5 X * T.grade0 Y) * T.P₂
          = T.P₂ * T.offDiag5 X * (T.grade0 Y * T.P₂) := by simp only [mul_assoc]
      _ = T.P₂ * T.offDiag5 X * (T.P₂ * Y * T.P₂) := by rw [grade0_mul_P₂ T]
      _ = (T.P₂ * T.offDiag5 X * T.P₂) * Y * T.P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [P₂_mul_offDiag5_mul_P₂ T, zero_mul, zero_mul]
  have h3 : T.P₃ * (T.offDiag5 X * T.grade0 Y) * T.P₃ = 0 := by
    calc
      T.P₃ * (T.offDiag5 X * T.grade0 Y) * T.P₃
          = T.P₃ * T.offDiag5 X * (T.grade0 Y * T.P₃) := by simp only [mul_assoc]
      _ = T.P₃ * T.offDiag5 X * (T.P₃ * Y * T.P₃) := by rw [grade0_mul_P₃ T]
      _ = (T.P₃ * T.offDiag5 X * T.P₃) * Y * T.P₃ := by simp only [mul_assoc]
      _ = 0 := by rw [P₃_mul_offDiag5_mul_P₃ T, zero_mul, zero_mul]
  change T.P₁ * (T.offDiag5 X * T.grade0 Y) * T.P₁ +
      T.P₂ * (T.offDiag5 X * T.grade0 Y) * T.P₂ +
      T.P₃ * (T.offDiag5 X * T.grade0 Y) * T.P₃ = 0
  rw [h1, h2, h3, zero_add, zero_add]

/-- Canonical Wegner / VS-IMSRG generator decoupling the 5-graded core–valence sectors:
`η(H) = [grade0 H, offDiag5 H] = grade0 H * offDiag5 H - offDiag5 H * grade0 H`. -/
def wegnerGen (H : A) : A :=
  T.grade0 H * T.offDiag5 H - T.offDiag5 H * T.grade0 H

theorem wegnerGen_grade0_eq_zero (H : A) : T.grade0 (wegnerGen T H) = 0 := by
  dsimp only [wegnerGen]
  rw [grade0_sub T, grade0_mul_offDiag5_grade0 T, offDiag5_mul_grade0_grade0 T, sub_zero]

theorem wegnerGen_offDiag5 (H : A) : T.offDiag5 (wegnerGen T H) = wegnerGen T H := by
  rw [offDiag5_eq_sub_grade0 T, wegnerGen_grade0_eq_zero T, sub_zero]

theorem wegnerGen_eq_zero_of_decoupled (H : A) (h : T.offDiag5 H = 0) :
    wegnerGen T H = 0 := by
  dsimp only [wegnerGen]
  rw [h, mul_zero, zero_mul, sub_zero]

/-- **Fixed-Point / Intruder-State Characterization**: `η(H) = 0` iff the diagonal shell blocks
`grade0 H` commute with the off-diagonal coupling `offDiag5 H`. -/
theorem wegnerGen_eq_zero_iff (H : A) :
    wegnerGen T H = 0 ↔ T.grade0 H * T.offDiag5 H = T.offDiag5 H * T.grade0 H := by
  dsimp only [wegnerGen]
  exact sub_eq_zero

section StarWegner

variable [StarRing A]

theorem star_grade0 (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (X : A) : star (T.grade0 X) = T.grade0 (star X) := by
  dsimp only [grade0]
  simp only [star_add, star_mul, h1, h2, h3, mul_assoc]

theorem star_offDiag5 (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (X : A) : star (T.offDiag5 X) = T.offDiag5 (star X) := by
  rw [offDiag5_eq_sub_grade0 T, offDiag5_eq_sub_grade0 T, star_sub, star_grade0 T h1 h2 h3]

theorem star_gradePos1 (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (X : A) : star (T.gradePos1 X) = T.gradeNeg1 (star X) := by
  dsimp only [gradePos1, gradeNeg1]
  simp only [star_add, star_mul, h1, h2, h3, mul_assoc]

theorem star_gradeNeg1 (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (X : A) : star (T.gradeNeg1 X) = T.gradePos1 (star X) := by
  dsimp only [gradeNeg1, gradePos1]
  simp only [star_add, star_mul, h1, h2, h3, mul_assoc]

theorem star_gradePos2 (h1 : star T.P₁ = T.P₁) (h3 : star T.P₃ = T.P₃) (X : A) :
    star (T.gradePos2 X) = T.gradeNeg2 (star X) := by
  dsimp only [gradePos2, gradeNeg2]
  simp only [star_mul, h1, h3, mul_assoc]

theorem star_gradeNeg2 (h1 : star T.P₁ = T.P₁) (h3 : star T.P₃ = T.P₃) (X : A) :
    star (T.gradeNeg2 X) = T.gradePos2 (star X) := by
  dsimp only [gradeNeg2, gradePos2]
  simp only [star_mul, h1, h3, mul_assoc]

/-- Anti-Hermiticity of the Wegner VS-IMSRG generator when `H` and Peirce projectors are
self-adjoint: `(η(H))^* = -η(H)`. -/
theorem star_wegnerGen (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    {H : A} (hH : star H = H) :
    star (wegnerGen T H) = -wegnerGen T H := by
  have h0 : star (T.grade0 H) = T.grade0 H := by rw [star_grade0 T h1 h2 h3, hH]
  have hod : star (T.offDiag5 H) = T.offDiag5 H := by rw [star_offDiag5 T h1 h2 h3, hH]
  dsimp only [wegnerGen]
  rw [star_sub, star_mul, star_mul, h0, hod]
  abel

end StarWegner

section UnitaryEquivalence

variable [StarRing A]

/-- **Unitary VS-IMSRG Decoupling Criterion**: a unitary transformation `U` decouples `H`
(`offDiag5 (U * H * star U) = 0`) iff `H` commutes with the unitary pullbacks
`star U * P₁ * U`, `star U * P₂ * U`, `star U * P₃ * U`. -/
theorem unitary_conjugation_decoupled_iff (U H : A)
    (hUL : star U * U = 1) (hUR : U * star U = 1) :
    T.offDiag5 (U * H * star U) = 0 ↔
      H * (star U * T.P₁ * U) = (star U * T.P₁ * U) * H ∧
      H * (star U * T.P₂ * U) = (star U * T.P₂ * U) * H ∧
      H * (star U * T.P₃ * U) = (star U * T.P₃ * U) * H := by
  rw [decoupled_iff_comm_projectors T]
  have step (Q : A) :
      (U * H * star U) * Q = Q * (U * H * star U) ↔
        H * (star U * Q * U) = (star U * Q * U) * H := by
    constructor
    · intro h
      have h1 : star U * ((U * H * star U) * Q) * U = star U * (Q * (U * H * star U)) * U := by
        rw [h]
      calc
        H * (star U * Q * U) = (star U * U) * H * (star U * Q * U) := by rw [hUL, one_mul]
        _ = star U * ((U * H * star U) * Q) * U := by noncomm_ring
        _ = star U * (Q * (U * H * star U)) * U := h1
        _ = (star U * Q * U) * H * (star U * U) := by noncomm_ring
        _ = (star U * Q * U) * H := by rw [hUL, mul_one]
    · intro h
      have h1 : U * (H * (star U * Q * U)) * star U = U * ((star U * Q * U) * H) * star U := by
        rw [h]
      calc
        (U * H * star U) * Q = U * H * (star U * Q * (U * star U)) := by
            rw [hUR, mul_one]; noncomm_ring
        _ = U * (H * (star U * Q * U)) * star U := by noncomm_ring
        _ = U * ((star U * Q * U) * H) * star U := h1
        _ = (U * star U) * Q * (U * H * star U) := by noncomm_ring
        _ = Q * (U * H * star U) := by rw [hUR, one_mul]
  exact ⟨fun ⟨hc, hv, he⟩ => ⟨(step T.P₁).mp hc, (step T.P₂).mp hv, (step T.P₃).mp he⟩,
         fun ⟨hc, hv, he⟩ => ⟨(step T.P₁).mpr hc, (step T.P₂).mpr hv, (step T.P₃).mpr he⟩⟩

/-- **Block-Diagonal Unitary Equivalence**: any unitary `W` commuting with `(P₁, P₂, P₃)` commutes
with the pinching expectation `grade0`. -/
theorem block_unitary_preserves_pinch (W X : A)
    (h1 : W * T.P₁ = T.P₁ * W) (h2 : W * T.P₂ = T.P₂ * W) (h3 : W * T.P₃ = T.P₃ * W)
    (hWL : star W * W = 1) (hWR : W * star W = 1) :
    W * T.grade0 X * star W = T.grade0 (W * X * star W) := by
  have h1' : T.P₁ * star W = star W * T.P₁ := by
    calc
      T.P₁ * star W = (star W * W) * T.P₁ * star W := by rw [hWL, one_mul]
      _ = star W * (T.P₁ * W) * star W := by rw [← h1]; noncomm_ring
      _ = star W * T.P₁ * (W * star W) := by noncomm_ring
      _ = star W * T.P₁ := by rw [hWR, mul_one]
  have h2' : T.P₂ * star W = star W * T.P₂ := by
    calc
      T.P₂ * star W = (star W * W) * T.P₂ * star W := by rw [hWL, one_mul]
      _ = star W * (T.P₂ * W) * star W := by rw [← h2]; noncomm_ring
      _ = star W * T.P₂ * (W * star W) := by noncomm_ring
      _ = star W * T.P₂ := by rw [hWR, mul_one]
  have h3' : T.P₃ * star W = star W * T.P₃ := by
    calc
      T.P₃ * star W = (star W * W) * T.P₃ * star W := by rw [hWL, one_mul]
      _ = star W * (T.P₃ * W) * star W := by rw [← h3]; noncomm_ring
      _ = star W * T.P₃ * (W * star W) := by noncomm_ring
      _ = star W * T.P₃ := by rw [hWR, mul_one]
  dsimp only [grade0]
  calc
    W * (T.P₁ * X * T.P₁ + T.P₂ * X * T.P₂ + T.P₃ * X * T.P₃) * star W
        = (W * T.P₁) * X * (T.P₁ * star W) + (W * T.P₂) * X * (T.P₂ * star W) +
            (W * T.P₃) * X * (T.P₃ * star W) := by noncomm_ring
    _ = T.P₁ * (W * X * star W) * T.P₁ + T.P₂ * (W * X * star W) * T.P₂ +
          T.P₃ * (W * X * star W) * T.P₃ := by
            rw [h1, h2, h3, h1', h2', h3']; noncomm_ring

end UnitaryEquivalence

section WegnerTraceDecay

variable {R : Type*} [AddCommGroup R] (τ : A →+ R)

omit T in
theorem trace_comm_eq_zero (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (a b : A) :
    τ (a * b - b * a) = 0 := by
  rw [map_sub, htrace a b, sub_self]

theorem trace_offDiag5_mul_comm_offDiag5 (htrace : ∀ a b : A, τ (a * b) = τ (b * a))
    (η H : A) :
    τ (T.offDiag5 H * (η * T.offDiag5 H - T.offDiag5 H * η)) = 0 := by
  rw [mul_sub, map_sub]
  have h : τ (T.offDiag5 H * (η * T.offDiag5 H)) =
      τ (T.offDiag5 H * (T.offDiag5 H * η)) := by
    calc
      τ (T.offDiag5 H * (η * T.offDiag5 H))
          = τ ((T.offDiag5 H * η) * T.offDiag5 H) := by rw [mul_assoc]
      _ = τ (T.offDiag5 H * (T.offDiag5 H * η)) := htrace _ _
  rw [h, sub_self]

/-- **Exact Noncommutative Wegner / VS-IMSRG Decay Identity**:
Under any cyclic additive trace `τ`, the commutator flow `Ḣ = [η(H), H]` satisfies
`τ (H_od * [η(H), H]) = τ (η(H) * η(H))`. -/
theorem trace_wegner_flow_decay (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (H : A) :
    τ (T.offDiag5 H * (wegnerGen T H * H - H * wegnerGen T H)) =
      τ (wegnerGen T H * wegnerGen T H) := by
  have hsplit : H = T.grade0 H + T.offDiag5 H := (grade0_add_offDiag5 T H).symm
  have hsub : wegnerGen T H * H - H * wegnerGen T H =
      wegnerGen T H * (T.grade0 H + T.offDiag5 H) -
        (T.grade0 H + T.offDiag5 H) * wegnerGen T H := by
    conv_rhs => rw [← hsplit]
  have hcomm :
      T.offDiag5 H * (wegnerGen T H * H - H * wegnerGen T H) =
      (T.offDiag5 H * (wegnerGen T H * T.grade0 H) -
        T.offDiag5 H * (T.grade0 H * wegnerGen T H)) +
      T.offDiag5 H * (wegnerGen T H * T.offDiag5 H - T.offDiag5 H * wegnerGen T H) := by
    rw [hsub]
    noncomm_ring
  rw [hcomm, map_add, trace_offDiag5_mul_comm_offDiag5 T τ htrace (wegnerGen T H) H, add_zero]
  rw [map_sub]
  have hcy :
      τ (T.offDiag5 H * (wegnerGen T H * T.grade0 H)) =
        τ ((T.grade0 H * T.offDiag5 H) * wegnerGen T H) := by
    calc
      τ (T.offDiag5 H * (wegnerGen T H * T.grade0 H))
          = τ ((T.offDiag5 H * wegnerGen T H) * T.grade0 H) := by rw [mul_assoc]
      _ = τ (T.grade0 H * (T.offDiag5 H * wegnerGen T H)) := htrace _ _
      _ = τ ((T.grade0 H * T.offDiag5 H) * wegnerGen T H) := by rw [mul_assoc]
  rw [hcy, ← mul_assoc (T.offDiag5 H) (T.grade0 H) (wegnerGen T H), ← map_sub, ← sub_mul]
  rfl

/-- **Signed Wegner trace identity in `[StarRing A]`**:
When `H` and the Peirce projectors are self-adjoint,
`τ (H_od * [η(H), H]) = -τ (star (η(H)) * η(H))`. This identity alone does not imply
nonpositivity unless the codomain is ordered and `τ (star X * X)` is nonnegative. -/
theorem trace_wegner_flow_decay_star [StarRing A] (htrace : ∀ a b : A, τ (a * b) = τ (b * a))
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    {H : A} (hH : star H = H) :
    τ (T.offDiag5 H * (wegnerGen T H * H - H * wegnerGen T H)) =
      -τ (star (wegnerGen T H) * wegnerGen T H) := by
  rw [trace_wegner_flow_decay T τ htrace H, star_wegnerGen T h1 h2 h3 hH, neg_mul, map_neg,
    neg_neg]

/-- **Wegner nonincrease under a positive trace**:
If the trace codomain is partially ordered, addition is monotone, and every star-square has
nonnegative trace, the signed identity implies a nonpositive off-diagonal contraction term. -/
theorem trace_wegner_flow_decay_nonpos [StarRing A] [PartialOrder R]
    [IsOrderedAddMonoid R]
    (htrace : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpositive : ∀ x : A, 0 ≤ τ (star x * x))
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    {H : A} (hH : star H = H) :
    τ (T.offDiag5 H * (wegnerGen T H * H - H * wegnerGen T H)) ≤ 0 := by
  rw [trace_wegner_flow_decay_star T τ htrace h1 h2 h3 hH]
  exact neg_nonpos.mpr (hpositive (wegnerGen T H))

omit T in
private lemma trace_block_mul_zero (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {Q₁ Q₂ Q₃ Q₄ U V : A} (horth : Q₂ * Q₃ = 0 ∨ Q₄ * Q₁ = 0) :
    τ ((Q₁ * U * Q₂) * (Q₃ * V * Q₄)) = 0 := by
  rcases horth with h23 | h41
  · have h0 : (Q₁ * U * Q₂) * (Q₃ * V * Q₄) = Q₁ * U * (Q₂ * Q₃) * V * Q₄ := by noncomm_ring
    rw [h0, h23]
    simp only [mul_zero, zero_mul, map_zero]
  · rw [hcyc]
    have h0 : (Q₃ * V * Q₄) * (Q₁ * U * Q₂) = Q₃ * V * (Q₄ * Q₁) * U * Q₂ := by noncomm_ring
    rw [h0, h41]
    simp only [mul_zero, zero_mul, map_zero]

/-- **Pinching Trace Self-Adjointness**: `τ (grade0 X * Y) = τ (X * grade0 Y)`. -/
theorem trace_pinch_mul (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (T.grade0 X * Y) = τ (X * T.grade0 Y) := by
  dsimp only [grade0]
  have h1 : τ ((T.P₁ * X * T.P₁) * Y) = τ (X * (T.P₁ * Y * T.P₁)) := by
    rw [show (T.P₁ * X * T.P₁) * Y = T.P₁ * (X * (T.P₁ * Y)) by noncomm_ring, hcyc]
    congr 1; noncomm_ring
  have h2 : τ ((T.P₂ * X * T.P₂) * Y) = τ (X * (T.P₂ * Y * T.P₂)) := by
    rw [show (T.P₂ * X * T.P₂) * Y = T.P₂ * (X * (T.P₂ * Y)) by noncomm_ring, hcyc]
    congr 1; noncomm_ring
  have h3 : τ ((T.P₃ * X * T.P₃) * Y) = τ (X * (T.P₃ * Y * T.P₃)) := by
    rw [show (T.P₃ * X * T.P₃) * Y = T.P₃ * (X * (T.P₃ * Y)) by noncomm_ring, hcyc]
    congr 1; noncomm_ring
  simp only [add_mul, mul_add, map_add, h1, h2, h3]

/-- Diagonal and off-diagonal Peirce sectors are trace-orthogonal. -/
theorem trace_pinch_mul_offDiag (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (T.grade0 X * T.offDiag5 Y) = 0 := by
  rw [trace_pinch_mul T τ hcyc, grade0_offDiag5 T, mul_zero, map_zero]

theorem trace_offDiag_mul_pinch (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (T.offDiag5 X * T.grade0 Y) = 0 := by
  rw [hcyc, trace_pinch_mul_offDiag T τ hcyc]

/-- **Pythagorean Frobenius Norm Identity**: `‖X‖_F² = ‖grade0 X‖_F² + ‖offDiag5 X‖_F²`. -/
theorem trace_pythagorean [StarRing A]
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X : A) :
    τ (star X * X) = τ (star (T.grade0 X) * T.grade0 X) + τ (star (T.offDiag5 X) * T.offDiag5 X) := by
  have hsplit : X = T.grade0 X + T.offDiag5 X := (grade0_add_offDiag5 T X).symm
  have hs : star X = T.grade0 (star X) + T.offDiag5 (star X) := by
    rw [← star_grade0 T h1 h2 h3, ← star_offDiag5 T h1 h2 h3, ← star_add, ← hsplit]
  have hprod : star X * X =
      (T.grade0 (star X) + T.offDiag5 (star X)) * (T.grade0 X + T.offDiag5 X) :=
    congrArg₂ (· * ·) hs hsplit
  calc
    τ (star X * X)
        = τ ((T.grade0 (star X) + T.offDiag5 (star X)) * (T.grade0 X + T.offDiag5 X)) := by
            rw [hprod]
    _ = τ (T.grade0 (star X) * T.grade0 X) + τ (T.grade0 (star X) * T.offDiag5 X) +
          τ (T.offDiag5 (star X) * T.grade0 X) + τ (T.offDiag5 (star X) * T.offDiag5 X) := by
            simp only [add_mul, mul_add, map_add]; abel
    _ = τ (star (T.grade0 X) * T.grade0 X) + 0 + 0 + τ (star (T.offDiag5 X) * T.offDiag5 X) := by
            rw [trace_pinch_mul_offDiag T τ hcyc, trace_offDiag_mul_pinch T τ hcyc,
                star_grade0 T h1 h2 h3, star_offDiag5 T h1 h2 h3]
    _ = τ (star (T.grade0 X) * T.grade0 X) + τ (star (T.offDiag5 X) * T.offDiag5 X) := by abel

private lemma offDiag5_grade_cross_zero [StarRing A]
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X : A) :
    τ (star (T.gradeNeg2 X) * T.gradeNeg1 X) = 0 ∧
    τ (star (T.gradeNeg1 X) * T.gradeNeg2 X) = 0 ∧
    τ (star (T.gradeNeg2 X) * T.gradePos1 X) = 0 ∧
    τ (star (T.gradePos1 X) * T.gradeNeg2 X) = 0 ∧
    τ (star (T.gradeNeg2 X) * T.gradePos2 X) = 0 ∧
    τ (star (T.gradePos2 X) * T.gradeNeg2 X) = 0 ∧
    τ (star (T.gradeNeg1 X) * T.gradePos1 X) = 0 ∧
    τ (star (T.gradePos1 X) * T.gradeNeg1 X) = 0 ∧
    τ (star (T.gradeNeg1 X) * T.gradePos2 X) = 0 ∧
    τ (star (T.gradePos2 X) * T.gradeNeg1 X) = 0 ∧
    τ (star (T.gradePos1 X) * T.gradePos2 X) = 0 ∧
    τ (star (T.gradePos2 X) * T.gradePos1 X) = 0 := by
  have hc := @trace_block_mul_zero A _ R _ τ hcyc
  rw [star_gradeNeg2 T h1 h3, star_gradeNeg1 T h1 h2 h3,
      star_gradePos1 T h1 h2 h3, star_gradePos2 T h1 h3]
  dsimp only [gradeNeg2, gradeNeg1, gradePos1, gradePos2]
  simp only [add_mul, mul_add, map_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc (Or.inr T.orth₂₃), hc (Or.inl T.orth₁₂), add_zero]
  · rw [hc (Or.inr T.orth₃₂), hc (Or.inl T.orth₂₁), add_zero]
  · rw [hc (Or.inl T.orth₁₂), hc (Or.inl T.orth₁₃), add_zero]
  · rw [hc (Or.inl T.orth₂₁), hc (Or.inl T.orth₃₁), add_zero]
  · exact hc (Or.inl T.orth₁₃)
  · exact hc (Or.inl T.orth₃₁)
  · rw [hc (Or.inl T.orth₁₂), hc (Or.inl T.orth₁₃), hc (Or.inr T.orth₁₃), hc (Or.inl T.orth₂₃)]
    abel
  · rw [hc (Or.inl T.orth₂₁), hc (Or.inr T.orth₃₁), hc (Or.inl T.orth₃₁), hc (Or.inl T.orth₃₂)]
    abel
  · rw [hc (Or.inl T.orth₁₃), hc (Or.inl T.orth₂₃), add_zero]
  · rw [hc (Or.inl T.orth₃₁), hc (Or.inl T.orth₃₂), add_zero]
  · rw [hc (Or.inl T.orth₂₃), hc (Or.inr T.orth₁₂), add_zero]
  · rw [hc (Or.inl T.orth₃₂), hc (Or.inr T.orth₂₁), add_zero]

/-- **5-Grade Pythagorean Frobenius Split**: all five Peirce grades `{-2, -1, 0, +1, +2}` are
mutually Frobenius-orthogonal. -/
theorem trace_five_grade_pythagorean [StarRing A]
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X : A) :
    τ (star X * X) =
      τ (star (T.gradeNeg2 X) * T.gradeNeg2 X) +
      τ (star (T.gradeNeg1 X) * T.gradeNeg1 X) +
      τ (star (T.grade0 X) * T.grade0 X) +
      τ (star (T.gradePos1 X) * T.gradePos1 X) +
      τ (star (T.gradePos2 X) * T.gradePos2 X) := by
  rw [trace_pythagorean T τ h1 h2 h3 hcyc X]
  have hoff : T.offDiag5 X =
      T.gradeNeg2 X + T.gradeNeg1 X + T.gradePos1 X + T.gradePos2 X :=
    offDiag5_eq_sum_grades T X
  have hsoff : star (T.offDiag5 X) =
      star (T.gradeNeg2 X) + star (T.gradeNeg1 X) +
        star (T.gradePos1 X) + star (T.gradePos2 X) := by
    rw [hoff]; simp only [star_add]
  rcases offDiag5_grade_cross_zero T τ h1 h2 h3 hcyc X with
    ⟨h21, h12, h2p1, hp12, h2p2, hp22, hm1p1, hp1m1, hm1p2, hp2m1, hp1p2, hp2p1⟩
  have hdiag : τ (star (T.offDiag5 X) * T.offDiag5 X) =
      τ (star (T.gradeNeg2 X) * T.gradeNeg2 X) +
      τ (star (T.gradeNeg1 X) * T.gradeNeg1 X) +
      τ (star (T.gradePos1 X) * T.gradePos1 X) +
      τ (star (T.gradePos2 X) * T.gradePos2 X) := by
    conv_lhs => rw [hsoff, hoff]
    simp only [add_mul, mul_add, map_add]
    rw [h21, h12, h2p1, hp12, h2p2, hp22, hm1p1, hp1m1, hm1p2, hp2m1, hp1p2, hp2p1]
    abel
  rw [hdiag]
  abel

/-- **Exact Wegner Isospectrality (Frobenius Energy Conservation)**:
`τ (H * [η(H), H]) = 0`. -/
theorem wegner_isospectral_trace (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (H : A) :
    τ (H * (wegnerGen T H * H - H * wegnerGen T H)) = 0 := by
  have hmul : H * (wegnerGen T H * H - H * wegnerGen T H) =
      (H * wegnerGen T H) * H - (H * H) * wegnerGen T H := by noncomm_ring
  rw [hmul, map_sub, hcyc (H * H) (wegnerGen T H)]
  rw [show wegnerGen T H * (H * H) = (wegnerGen T H * H) * H by noncomm_ring,
    hcyc (wegnerGen T H * H) H, mul_assoc H (wegnerGen T H) H, sub_self]

/-- **Wegner / VS-IMSRG Diagonal Growth Law**:
for any Hermitian `H`, `τ (grade0 H * grade0 [η(H), H]) = τ (star η(H) * η(H))`. -/
theorem wegner_diag_growth [StarRing A]
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) {H : A} (hH : star H = H) :
    τ (T.grade0 H * T.grade0 (wegnerGen T H * H - H * wegnerGen T H)) =
      τ (star (wegnerGen T H) * wegnerGen T H) := by
  rw [← trace_pinch_mul T τ hcyc, T.grade0_idem]
  have ha : τ (T.grade0 H * (wegnerGen T H * H)) =
      τ (wegnerGen T H * (H * T.grade0 H)) := by
    rw [show T.grade0 H * (wegnerGen T H * H) = (T.grade0 H * wegnerGen T H) * H by noncomm_ring]
    rw [hcyc]
    rw [show H * (T.grade0 H * wegnerGen T H) = (H * T.grade0 H) * wegnerGen T H by noncomm_ring]
    rw [hcyc]
  have hb : τ (T.grade0 H * (H * wegnerGen T H)) =
      τ (wegnerGen T H * (T.grade0 H * H)) := by
    rw [show T.grade0 H * (H * wegnerGen T H) = (T.grade0 H * H) * wegnerGen T H by noncomm_ring]
    rw [hcyc]
  have hweg : H * T.grade0 H - T.grade0 H * H = -wegnerGen T H := by
    dsimp only [wegnerGen]
    rw [offDiag5_eq_sub_grade0 T H]
    noncomm_ring
  calc
    τ (T.grade0 H * (wegnerGen T H * H - H * wegnerGen T H))
        = τ (T.grade0 H * (wegnerGen T H * H)) - τ (T.grade0 H * (H * wegnerGen T H)) := by
            rw [mul_sub, map_sub]
    _ = τ (wegnerGen T H * (H * T.grade0 H)) - τ (wegnerGen T H * (T.grade0 H * H)) := by
            rw [ha, hb]
    _ = τ (wegnerGen T H * (H * T.grade0 H - T.grade0 H * H)) := by
            rw [← map_sub, ← mul_sub]
    _ = τ ((-wegnerGen T H) * wegnerGen T H) := by
            rw [hweg, mul_neg, neg_mul]
    _ = τ (star (wegnerGen T H) * wegnerGen T H) := by
            rw [star_wegnerGen T h1 h2 h3 hH]

/-- **Wegner / VS-IMSRG Off-Diagonal Dissipation Law**:
for any Hermitian `H`, `τ (offDiag5 H * offDiag5 [η(H), H]) = -τ (star η(H) * η(H))`. -/
theorem wegner_offDiag_decay [StarRing A]
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) {H : A} (hH : star H = H) :
    τ (T.offDiag5 H * T.offDiag5 (wegnerGen T H * H - H * wegnerGen T H)) =
      -τ (star (wegnerGen T H) * wegnerGen T H) := by
  set C := wegnerGen T H * H - H * wegnerGen T H
  rw [offDiag5_eq_sub_grade0 T C, mul_sub, map_sub, trace_offDiag_mul_pinch T τ hcyc, sub_zero]
  exact trace_wegner_flow_decay_star T τ hcyc h1 h2 h3 hH

end WegnerTraceDecay

end ThreePeircePartition

/-! ## Part 4: Exact Doubly-Magic Core-Breaking Sum Rule -/

section CoreBreakingSumRule

variable {A : Type*} [Ring A]

/-- **Algebraic Core-Breaking Sum Rule**:
For any idempotent density `ρ * ρ = ρ` and core projector `P * P = P` (`Q = 1 - P`),
the idempotence defect of the compressed core density `P * ρ * P` equals the square
of the cross-shell core–valence coupling `(P * ρ * (1 - P)) * ((1 - P) * ρ * P)`. -/
theorem core_idempotent_offdiag_sq {P ρ : A} (hP : P * P = P) (hρ : ρ * ρ = ρ) :
    P * ρ * P - (P * ρ * P) * (P * ρ * P) =
      (P * ρ * (1 - P)) * ((1 - P) * ρ * P) := by
  have hexpand :
      (P * ρ * P) * (P * ρ * P) + (P * ρ * (1 - P)) * ((1 - P) * ρ * P) =
        P * ρ * ((P * P) + (1 - P) * (1 - P)) * ρ * P := by
    noncomm_ring
  have hproj : P * P + (1 - P) * (1 - P) = 1 := by
    calc
      P * P + (1 - P) * (1 - P) = P * P + (1 - (P + P) + P * P) := by noncomm_ring
      _ = P + (1 - (P + P) + P) := by rw [hP]
      _ = 1 := by abel
  have hsum :
      (P * ρ * P) * (P * ρ * P) + (P * ρ * (1 - P)) * ((1 - P) * ρ * P) = P * ρ * P := by
    calc
      (P * ρ * P) * (P * ρ * P) + (P * ρ * (1 - P)) * ((1 - P) * ρ * P)
          = P * ρ * (P * P + (1 - P) * (1 - P)) * ρ * P := hexpand
      _ = P * (ρ * ρ) * P := by rw [hproj, mul_one]; noncomm_ring
      _ = P * ρ * P := by rw [hρ]
  exact eq_sub_of_add_eq' hsum |>.symm

theorem core_proj_idem_iff_offdiag_sq_zero {P ρ : A} (hP : P * P = P) (hρ : ρ * ρ = ρ) :
    (P * ρ * P) * (P * ρ * P) = P * ρ * P ↔
      (P * ρ * (1 - P)) * ((1 - P) * ρ * P) = 0 := by
  have h := core_idempotent_offdiag_sq hP hρ
  constructor
  · intro hidem
    rw [hidem, sub_self] at h
    exact h.symm
  · intro hzero
    rw [hzero] at h
    exact (sub_eq_zero.mp h).symm

theorem core_idempotent_offdiag_star [StarRing A] {P ρ : A}
    (hP : P * P = P) (hρ : ρ * ρ = ρ) (hPstar : star P = P) (hρstar : star ρ = ρ) :
    P * ρ * P - (P * ρ * P) * (P * ρ * P) =
      (P * ρ * (1 - P)) * star (P * ρ * (1 - P)) := by
  have hstar : star (P * ρ * (1 - P)) = (1 - P) * ρ * P := by
    simp only [star_mul, star_sub, star_one, hPstar, hρstar, mul_assoc]
  rw [hstar]
  exact core_idempotent_offdiag_sq hP hρ

/-- **Traced Doubly-Magic Core-Breaking Sum Rule**:
`τ(P ρ P) - τ((P ρ P)²) = τ((P ρ Q)(P ρ Q)^*)`, equating the core particle-hole
depletion (`1 - n_i` summed over core orbitals) directly to the squared Frobenius norm
`‖P_core ρ P_val‖_F²` of the grade-`±1/±2` core-breaking blocks. -/
theorem trace_core_breaking_sum_rule [StarRing A] {R : Type*} [AddCommGroup R] (τ : A →+ R)
    {P ρ : A} (hP : P * P = P) (hρ : ρ * ρ = ρ)
    (hPstar : star P = P) (hρstar : star ρ = ρ) :
    τ (P * ρ * P) - τ ((P * ρ * P) * (P * ρ * P)) =
      τ ((P * ρ * (1 - P)) * star (P * ρ * (1 - P))) := by
  rw [← map_sub, core_idempotent_offdiag_star hP hρ hPstar hρstar]

end CoreBreakingSumRule

section RealMatrixBucket2

open Matrix

/-- Concrete `Matrix.trace` as an additive homomorphism on `Matrix n n ℝ`. -/
noncomputable def matrixTraceAddHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →+ ℝ where
  toFun := Matrix.trace
  map_zero' := Matrix.trace_zero n ℝ
  map_add' := fun A B => Matrix.trace_add A B

private lemma matrixTrace_sq_nonneg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    0 ≤ Matrix.trace (star M * M) := by
  change 0 ≤ ∑ i : n, (star M * M) i i
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  simp only [Matrix.star_apply, star_trivial, mul_self_nonneg]

/-- **Bucket 2 Concrete Matrix Frobenius Dissipation Theorem**:
Over finite real symmetric matrices (`Hᵀ = H`), the Wegner / VS-IMSRG off-diagonal Frobenius
derivative is unconditionally non-positive (`tr(offDiag5 H * offDiag5 [η, H]) ≤ 0`). -/
theorem matrix_wegner_offDiag_decay_nonpos {n : Type*} [Fintype n] [DecidableEq n]
    (T : _root_.InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading.ThreePeircePartition
      (Matrix n n ℝ))
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    {H : Matrix n n ℝ} (hH : star H = H) :
    Matrix.trace (T.offDiag5 H *
      T.offDiag5 (ThreePeircePartition.wegnerGen T H * H - H * ThreePeircePartition.wegnerGen T H)) ≤ 0 := by
  have hcyc : ∀ a b : Matrix n n ℝ,
      matrixTraceAddHom n (a * b) = matrixTraceAddHom n (b * a) :=
    fun a b => Matrix.trace_mul_comm a b
  have hdec := ThreePeircePartition.wegner_offDiag_decay T (matrixTraceAddHom n) h1 h2 h3 hcyc hH
  change Matrix.trace (T.offDiag5 H *
      T.offDiag5 (ThreePeircePartition.wegnerGen T H * H - H * ThreePeircePartition.wegnerGen T H)) =
      -Matrix.trace (star (ThreePeircePartition.wegnerGen T H) * ThreePeircePartition.wegnerGen T H) at hdec
  rw [hdec]
  exact neg_nonpos.mpr (matrixTrace_sq_nonneg (ThreePeircePartition.wegnerGen T H))

/-- **Bucket 2 Concrete Matrix 5-Grade Pythagorean Identity**. -/
theorem matrix_five_grade_pythagorean {n : Type*} [Fintype n] [DecidableEq n]
    (T : _root_.InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading.ThreePeircePartition
      (Matrix n n ℝ))
    (h1 : star T.P₁ = T.P₁) (h2 : star T.P₂ = T.P₂) (h3 : star T.P₃ = T.P₃)
    (X : Matrix n n ℝ) :
    Matrix.trace (star X * X) =
      Matrix.trace (star (T.gradeNeg2 X) * T.gradeNeg2 X) +
      Matrix.trace (star (T.gradeNeg1 X) * T.gradeNeg1 X) +
      Matrix.trace (star (T.grade0 X) * T.grade0 X) +
      Matrix.trace (star (T.gradePos1 X) * T.gradePos1 X) +
      Matrix.trace (star (T.gradePos2 X) * T.gradePos2 X) := by
  have hcyc : ∀ a b : Matrix n n ℝ,
      matrixTraceAddHom n (a * b) = matrixTraceAddHom n (b * a) :=
    fun a b => Matrix.trace_mul_comm a b
  exact ThreePeircePartition.trace_five_grade_pythagorean T (matrixTraceAddHom n) h1 h2 h3 hcyc X

end RealMatrixBucket2

end InfoGeometry.OperatorAlgebra.PeirceCoreDecouplingFlow
