/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Para-Kähler 5-Grading and Krein Horizon Guardrail

Complementary noncommutative operator-ring formalization focused strictly on the 3-part
Peirce 5-grading, Para-Kähler polarization, and Krein–Para-Kähler / horizon duality
(general `Fintype`-indexed `PeircePartition`, `pinch`, martingale refinement towers,
and CRT central-idempotent splitting live in `RecursivePeirceTowerMartingale.lean`):

1. **3-part orthogonal Peirce partition ⇒ exact 5-grading**:
   Any three mutually orthogonal idempotents `P₁ + P₂ + P₃ = 1` in `[Ring A]` induce
   `A = g_{-2} ⊕ g_{-1} ⊕ g_0 ⊕ g_{+1} ⊕ g_{+2}` (`g_k = ⨁_{i - j = k} P_i A P_j`)
   with exact projection idempotence, Levi closure `[g_0, g_0] ⊆ g_0`, adjacent-to-extreme
   closure `[g_{±1}, g_{±1}] ⊆ g_{±2}`, and extreme square-zero annihilation `g_{±2}² = 0`.
2. **Para-Kähler polarization `(n_+, n_-)` and paracomplex operator `K`**:
   `n_+ = g_{+1} + g_{+2}` and `n_- = g_{-1} + g_{-2}` are 3-step nilpotent subalgebras;
   `K = n_+ - n_-` satisfies `K² = offDiag5`, `K n_+ = n_+`, `K n_- = -n_-`, `K g_0 = 0`;
   and any cyclic trace `τ : A →+ R` induces a symmetric metric `paraMetric τ` and
   skew-symmetric compatible symplectic form `paraOmega τ` vanishing on `n_+` and `n_-`.
3. **Krein–Para-Kähler duality & horizon guardrail**:
   In `[StarRing A]` with Krein fundamental symmetry `η` (`η² = 1`), Krein-self-adjoint
   3-part partitions map `g_k` to `g_{-k}`, exchange `n_+ ↔ n_-`, and anti-commute with
   `paraK` (`(K X)^♯ = -K (X^♯)`). Moreover, a certified slice inverse of the compressed
   Krein metric `P * η * P` rules out nonzero Krein-isotropic radical vectors in `ran P`.
-/

namespace InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading

/-! ## Part 1: Three-Part Peirce Partition and Exact 5-Grading -/

/-- Three mutually orthogonal idempotents summing to `1` in a noncommutative ring `A`. -/
structure ThreePeircePartition (A : Type*) [Ring A] where
  P₁ : A
  P₂ : A
  P₃ : A
  idem₁ : P₁ * P₁ = P₁
  idem₂ : P₂ * P₂ = P₂
  idem₃ : P₃ * P₃ = P₃
  orth₁₂ : P₁ * P₂ = 0
  orth₂₁ : P₂ * P₁ = 0
  orth₁₃ : P₁ * P₃ = 0
  orth₃₁ : P₃ * P₁ = 0
  orth₂₃ : P₂ * P₃ = 0
  orth₃₂ : P₃ * P₂ = 0
  sum_one : P₁ + P₂ + P₃ = 1

namespace ThreePeircePartition

variable {A : Type*} [Ring A] (T : ThreePeircePartition A)

private lemma mul_P₁_P₁ (y : A) : T.P₁ * (T.P₁ * y) = T.P₁ * y := by rw [← mul_assoc, T.idem₁]
private lemma mul_P₂_P₂ (y : A) : T.P₂ * (T.P₂ * y) = T.P₂ * y := by rw [← mul_assoc, T.idem₂]
private lemma mul_P₃_P₃ (y : A) : T.P₃ * (T.P₃ * y) = T.P₃ * y := by rw [← mul_assoc, T.idem₃]
private lemma mul_P₁_P₂ (y : A) : T.P₁ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₁₂, zero_mul]
private lemma mul_P₂_P₁ (y : A) : T.P₂ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₂₁, zero_mul]
private lemma mul_P₁_P₃ (y : A) : T.P₁ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₁₃, zero_mul]
private lemma mul_P₃_P₁ (y : A) : T.P₃ * (T.P₁ * y) = 0 := by rw [← mul_assoc, T.orth₃₁, zero_mul]
private lemma mul_P₂_P₃ (y : A) : T.P₂ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₂₃, zero_mul]
private lemma mul_P₃_P₂ (y : A) : T.P₃ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₃₂, zero_mul]

/-- Grade `0` (Levi diagonal sector): `P₁ A P₁ ⊕ P₂ A P₂ ⊕ P₃ A P₃`. -/
def grade0 (X : A) : A :=
  T.P₁ * X * T.P₁ + T.P₂ * X * T.P₂ + T.P₃ * X * T.P₃

/-- Grade `+1` (`i - j = 1`): `P₂ A P₁ ⊕ P₃ A P₂`. -/
def gradePos1 (X : A) : A :=
  T.P₂ * X * T.P₁ + T.P₃ * X * T.P₂

/-- Grade `-1` (`i - j = -1`): `P₁ A P₂ ⊕ P₂ A P₃`. -/
def gradeNeg1 (X : A) : A :=
  T.P₁ * X * T.P₂ + T.P₂ * X * T.P₃

/-- Grade `+2` (`i - j = 2`): `P₃ A P₁`. -/
def gradePos2 (X : A) : A :=
  T.P₃ * X * T.P₁

/-- Grade `-2` (`i - j = -2`): `P₁ A P₃`. -/
def gradeNeg2 (X : A) : A :=
  T.P₁ * X * T.P₃

/-- Complete 5-graded decomposition `g_{-2} + g_{-1} + g_0 + g_{+1} + g_{+2} = X`. -/
theorem fiveGrading_decomp (X : A) :
    T.gradeNeg2 X + T.gradeNeg1 X + T.grade0 X + T.gradePos1 X + T.gradePos2 X = X := by
  calc
    T.gradeNeg2 X + T.gradeNeg1 X + T.grade0 X + T.gradePos1 X + T.gradePos2 X
        = (T.P₁ + T.P₂ + T.P₃) * X * (T.P₁ + T.P₂ + T.P₃) := by
          dsimp only [gradeNeg2, gradeNeg1, grade0, gradePos1, gradePos2]
          noncomm_ring
    _ = 1 * X * 1 := by rw [T.sum_one]
    _ = X := by simp

theorem grade0_idem (X : A) : T.grade0 (T.grade0 X) = T.grade0 X := by
  dsimp only [grade0]
  noncomm_ring
  simp only [T.mul_P₁_P₁, T.mul_P₂_P₂, T.mul_P₃_P₃,
    T.idem₁, T.idem₂, T.idem₃, T.orth₁₂, T.orth₂₁, T.orth₁₃, T.orth₃₁,
    T.orth₂₃, T.orth₃₂, mul_zero, zero_add]

theorem gradePos1_idem (X : A) : T.gradePos1 (T.gradePos1 X) = T.gradePos1 X := by
  dsimp only [gradePos1]
  noncomm_ring
  simp only [T.mul_P₂_P₂, T.mul_P₃_P₃,
    T.idem₁, T.idem₂, T.orth₁₂, T.orth₂₁, mul_zero, zero_add]

theorem gradeNeg1_idem (X : A) : T.gradeNeg1 (T.gradeNeg1 X) = T.gradeNeg1 X := by
  dsimp only [gradeNeg1]
  noncomm_ring
  simp only [T.mul_P₁_P₁, T.mul_P₂_P₂,
    T.idem₂, T.idem₃, T.orth₂₃, T.orth₃₂, mul_zero, zero_add]

theorem gradePos2_idem (X : A) : T.gradePos2 (T.gradePos2 X) = T.gradePos2 X := by
  dsimp only [gradePos2]
  calc
    T.P₃ * (T.P₃ * X * T.P₁) * T.P₁
        = (T.P₃ * T.P₃) * X * (T.P₁ * T.P₁) := by noncomm_ring
    _ = T.P₃ * X * T.P₁ := by rw [T.idem₃, T.idem₁]

theorem gradeNeg2_idem (X : A) : T.gradeNeg2 (T.gradeNeg2 X) = T.gradeNeg2 X := by
  dsimp only [gradeNeg2]
  calc
    T.P₁ * (T.P₁ * X * T.P₃) * T.P₃
        = (T.P₁ * T.P₁) * X * (T.P₃ * T.P₃) := by noncomm_ring
    _ = T.P₁ * X * T.P₃ := by rw [T.idem₁, T.idem₃]

theorem grade0_mul_closed (X Y : A) :
    T.grade0 (T.grade0 X * T.grade0 Y) = T.grade0 X * T.grade0 Y := by
  dsimp only [grade0]
  noncomm_ring
  simp only [T.mul_P₁_P₁, T.mul_P₂_P₂, T.mul_P₃_P₃,
    T.mul_P₁_P₂, T.mul_P₂_P₁, T.mul_P₁_P₃, T.mul_P₃_P₁, T.mul_P₂_P₃, T.mul_P₃_P₂,
    T.idem₁, T.idem₂, T.idem₃, T.orth₁₂, T.orth₂₁, T.orth₁₃, T.orth₃₁,
    T.orth₂₃, T.orth₃₂, mul_zero, zero_add]

theorem gradePos1_mul_eq (X Y : A) :
    T.gradePos1 X * T.gradePos1 Y = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
  dsimp only [gradePos1]
  noncomm_ring
  simp only [T.mul_P₂_P₂, T.mul_P₁_P₂, T.mul_P₁_P₃, T.mul_P₂_P₃, mul_zero, add_zero, zero_add]

theorem gradeNeg1_mul_eq (X Y : A) :
    T.gradeNeg1 X * T.gradeNeg1 Y = T.P₁ * (X * T.P₂ * Y) * T.P₃ := by
  dsimp only [gradeNeg1]
  noncomm_ring
  simp only [T.mul_P₂_P₂, T.mul_P₂_P₁, T.mul_P₃_P₁, T.mul_P₃_P₂, mul_zero, add_zero, zero_add]

theorem gradePos1_mul_in_gradePos2 (X Y : A) :
    T.gradePos2 (T.gradePos1 X * T.gradePos1 Y) = T.gradePos1 X * T.gradePos1 Y := by
  rw [T.gradePos1_mul_eq]
  exact T.gradePos2_idem (X * T.P₂ * Y)

theorem gradeNeg1_mul_in_gradeNeg2 (X Y : A) :
    T.gradeNeg2 (T.gradeNeg1 X * T.gradeNeg1 Y) = T.gradeNeg1 X * T.gradeNeg1 Y := by
  rw [T.gradeNeg1_mul_eq]
  exact T.gradeNeg2_idem (X * T.P₂ * Y)

theorem gradePos2_mul_gradePos2 (X Y : A) :
    T.gradePos2 X * T.gradePos2 Y = 0 := by
  dsimp only [gradePos2]
  calc
    T.P₃ * X * T.P₁ * (T.P₃ * Y * T.P₁)
        = T.P₃ * X * (T.P₁ * T.P₃) * Y * T.P₁ := by noncomm_ring
    _ = 0 := by rw [T.orth₁₃]; simp

theorem gradeNeg2_mul_gradeNeg2 (X Y : A) :
    T.gradeNeg2 X * T.gradeNeg2 Y = 0 := by
  dsimp only [gradeNeg2]
  calc
    T.P₁ * X * T.P₃ * (T.P₁ * Y * T.P₃)
        = T.P₁ * X * (T.P₃ * T.P₁) * Y * T.P₃ := by noncomm_ring
    _ = 0 := by rw [T.orth₃₁]; simp

theorem gradePos1_mul_gradePos2 (X Y : A) :
    T.gradePos1 X * T.gradePos2 Y = 0 := by
  dsimp only [gradePos1, gradePos2]
  calc
    (T.P₂ * X * T.P₁ + T.P₃ * X * T.P₂) * (T.P₃ * Y * T.P₁)
        = T.P₂ * X * (T.P₁ * T.P₃) * Y * T.P₁ + T.P₃ * X * (T.P₂ * T.P₃) * Y * T.P₁ := by
          noncomm_ring
    _ = 0 := by rw [T.orth₁₃, T.orth₂₃]; simp

theorem gradePos2_mul_gradePos1 (X Y : A) :
    T.gradePos2 X * T.gradePos1 Y = 0 := by
  dsimp only [gradePos1, gradePos2]
  calc
    (T.P₃ * X * T.P₁) * (T.P₂ * Y * T.P₁ + T.P₃ * Y * T.P₂)
        = T.P₃ * X * (T.P₁ * T.P₂) * Y * T.P₁ + T.P₃ * X * (T.P₁ * T.P₃) * Y * T.P₂ := by
          noncomm_ring
    _ = 0 := by rw [T.orth₁₂, T.orth₁₃]; simp

theorem gradeNeg1_mul_gradeNeg2 (X Y : A) :
    T.gradeNeg1 X * T.gradeNeg2 Y = 0 := by
  dsimp only [gradeNeg1, gradeNeg2]
  calc
    (T.P₁ * X * T.P₂ + T.P₂ * X * T.P₃) * (T.P₁ * Y * T.P₃)
        = T.P₁ * X * (T.P₂ * T.P₁) * Y * T.P₃ + T.P₂ * X * (T.P₃ * T.P₁) * Y * T.P₃ := by
          noncomm_ring
    _ = 0 := by rw [T.orth₂₁, T.orth₃₁]; simp

theorem gradeNeg2_mul_gradeNeg1 (X Y : A) :
    T.gradeNeg2 X * T.gradeNeg1 Y = 0 := by
  dsimp only [gradeNeg1, gradeNeg2]
  calc
    (T.P₁ * X * T.P₃) * (T.P₁ * Y * T.P₂ + T.P₂ * Y * T.P₃)
        = T.P₁ * X * (T.P₃ * T.P₁) * Y * T.P₂ + T.P₁ * X * (T.P₃ * T.P₂) * Y * T.P₃ := by
          noncomm_ring
    _ = 0 := by rw [T.orth₃₁, T.orth₃₂]; simp

/-- Lie bracket `[g_{+1}, g_{+1}] ⊆ g_{+2}` (extreme dipole/pair channel from adjacent couplings). -/
theorem lie_gradePos1_in_gradePos2 (X Y : A) :
    let br := T.gradePos1 X * T.gradePos1 Y - T.gradePos1 Y * T.gradePos1 X
    T.gradePos2 br = br := by
  intro br
  dsimp only [br]
  rw [T.gradePos1_mul_eq, T.gradePos1_mul_eq]
  dsimp only [gradePos2]
  calc
    T.P₃ * (T.P₃ * (X * T.P₂ * Y) * T.P₁ - T.P₃ * (Y * T.P₂ * X) * T.P₁) * T.P₁
        = (T.P₃ * T.P₃) * (X * T.P₂ * Y) * (T.P₁ * T.P₁) -
            (T.P₃ * T.P₃) * (Y * T.P₂ * X) * (T.P₁ * T.P₁) := by noncomm_ring
    _ = T.P₃ * (X * T.P₂ * Y) * T.P₁ - T.P₃ * (Y * T.P₂ * X) * T.P₁ := by
          rw [T.idem₃, T.idem₁]

/-- Lie bracket `[g_{-1}, g_{-1}] ⊆ g_{-2}`. -/
theorem lie_gradeNeg1_in_gradeNeg2 (X Y : A) :
    let br := T.gradeNeg1 X * T.gradeNeg1 Y - T.gradeNeg1 Y * T.gradeNeg1 X
    T.gradeNeg2 br = br := by
  intro br
  dsimp only [br]
  rw [T.gradeNeg1_mul_eq, T.gradeNeg1_mul_eq]
  dsimp only [gradeNeg2]
  calc
    T.P₁ * (T.P₁ * (X * T.P₂ * Y) * T.P₃ - T.P₁ * (Y * T.P₂ * X) * T.P₃) * T.P₃
        = (T.P₁ * T.P₁) * (X * T.P₂ * Y) * (T.P₃ * T.P₃) -
            (T.P₁ * T.P₁) * (Y * T.P₂ * X) * (T.P₃ * T.P₃) := by noncomm_ring
    _ = T.P₁ * (X * T.P₂ * Y) * T.P₃ - T.P₁ * (Y * T.P₂ * X) * T.P₃ := by
          rw [T.idem₁, T.idem₃]

/-! ## Part 2: Para-Kähler Polarization `(n_+, n_-)` and Paracomplex Structure `K` -/

/-- Upper nilpotent distribution `n_+ = g_{+1} ⊕ g_{+2}`. -/
def nPlus (X : A) : A := T.gradePos1 X + T.gradePos2 X

/-- Lower nilpotent distribution `n_- = g_{-1} ⊕ g_{-2}`. -/
def nMinus (X : A) : A := T.gradeNeg1 X + T.gradeNeg2 X

/-- Total off-diagonal tangent component `n_+ ⊕ n_-`. -/
def offDiag5 (X : A) : A := T.nPlus X + T.nMinus X

/-- Paracomplex operator `K = n_+ - n_-` (acts by `+1` on `n_+`, `-1` on `n_-`, `0` on `g_0`). -/
def paraK (X : A) : A := T.nPlus X - T.nMinus X

theorem decomp_levi_plus_minus (X : A) :
    T.grade0 X + T.nPlus X + T.nMinus X = X := by
  have h := T.fiveGrading_decomp X
  dsimp only [nPlus, nMinus]
  calc
    T.grade0 X + (T.gradePos1 X + T.gradePos2 X) + (T.gradeNeg1 X + T.gradeNeg2 X)
        = T.gradeNeg2 X + T.gradeNeg1 X + T.grade0 X + T.gradePos1 X + T.gradePos2 X := by abel
    _ = X := h

theorem nPlus_nPlus (X : A) : T.nPlus (T.nPlus X) = T.nPlus X := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring
  simp only [T.mul_P₂_P₂, T.mul_P₃_P₃, T.mul_P₂_P₃, T.mul_P₃_P₂,
    T.idem₁, T.idem₂, T.orth₁₂, T.orth₂₁, mul_zero, add_zero, zero_add]

theorem nMinus_nMinus (X : A) : T.nMinus (T.nMinus X) = T.nMinus X := by
  dsimp only [nMinus, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [T.mul_P₁_P₁, T.mul_P₂_P₂, T.mul_P₁_P₂, T.mul_P₂_P₁,
    T.idem₂, T.idem₃, T.orth₂₃, T.orth₃₂, mul_zero, add_zero, zero_add]

theorem nPlus_nMinus (X : A) : T.nPlus (T.nMinus X) = 0 := by
  dsimp only [nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [T.mul_P₃_P₁, T.orth₂₁, T.orth₃₁, T.orth₃₂, mul_zero, add_zero]

theorem nMinus_nPlus (X : A) : T.nMinus (T.nPlus X) = 0 := by
  dsimp only [nPlus, nMinus, gradePos1, gradePos2, gradeNeg1, gradeNeg2]
  noncomm_ring
  simp only [T.mul_P₁_P₂, T.mul_P₁_P₃, T.mul_P₂_P₃, T.orth₁₃, mul_zero, add_zero]

theorem nPlus_grade0 (X : A) : T.nPlus (T.grade0 X) = 0 := by
  dsimp only [nPlus, gradePos1, gradePos2, grade0]
  noncomm_ring
  simp only [T.mul_P₂_P₁, T.mul_P₃_P₁, T.mul_P₃_P₂,
    T.orth₂₁, T.orth₃₁, T.orth₃₂, mul_zero, add_zero]

theorem nMinus_grade0 (X : A) : T.nMinus (T.grade0 X) = 0 := by
  dsimp only [nMinus, gradeNeg1, gradeNeg2, grade0]
  noncomm_ring
  simp only [T.mul_P₁_P₂, T.mul_P₁_P₃, T.mul_P₂_P₃,
    T.orth₁₂, T.orth₁₃, T.orth₂₃, mul_zero, add_zero]

private lemma nPlus_sub (X Y : A) : T.nPlus (X - Y) = T.nPlus X - T.nPlus Y := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring

private lemma nMinus_sub (X Y : A) : T.nMinus (X - Y) = T.nMinus X - T.nMinus Y := by
  dsimp only [nMinus, gradeNeg1, gradeNeg2]
  noncomm_ring

private lemma nPlus_paraK (X : A) : T.nPlus (T.paraK X) = T.nPlus X := by
  dsimp only [paraK]
  rw [T.nPlus_sub, T.nPlus_nPlus, T.nPlus_nMinus, sub_zero]

private lemma nMinus_paraK (X : A) : T.nMinus (T.paraK X) = -T.nMinus X := by
  dsimp only [paraK]
  rw [T.nMinus_sub, T.nMinus_nPlus, T.nMinus_nMinus, zero_sub]

theorem paraK_nPlus (X : A) : T.paraK (T.nPlus X) = T.nPlus X := by
  dsimp only [paraK]
  rw [T.nPlus_nPlus, T.nMinus_nPlus, sub_zero]

theorem paraK_nMinus (X : A) : T.paraK (T.nMinus X) = -T.nMinus X := by
  dsimp only [paraK]
  rw [T.nPlus_nMinus, T.nMinus_nMinus, zero_sub]

theorem paraK_grade0 (X : A) : T.paraK (T.grade0 X) = 0 := by
  dsimp only [paraK]
  rw [T.nPlus_grade0, T.nMinus_grade0, sub_zero]

/-- `K² = id` on the off-diagonal tangent `n_+ ⊕ n_-`. -/
theorem paraK_sq_eq_offDiag5 (X : A) : T.paraK (T.paraK X) = T.offDiag5 X := by
  change T.nPlus (T.paraK X) - T.nMinus (T.paraK X) = T.nPlus X + T.nMinus X
  rw [T.nPlus_paraK, T.nMinus_paraK, sub_neg_eq_add]

theorem offDiag5_paraK (X : A) : T.offDiag5 (T.paraK X) = T.paraK X := by
  change T.nPlus (T.paraK X) + T.nMinus (T.paraK X) = T.nPlus X - T.nMinus X
  rw [T.nPlus_paraK, T.nMinus_paraK, ← sub_eq_add_neg]

/-- 3-step nilpotency of `n_+`: `(n_+)^3 = 0`. -/
theorem nPlus_cube_eq_zero (X Y Z : A) : T.nPlus X * T.nPlus Y * T.nPlus Z = 0 := by
  dsimp only [nPlus]
  calc
    (T.gradePos1 X + T.gradePos2 X) * (T.gradePos1 Y + T.gradePos2 Y) *
        (T.gradePos1 Z + T.gradePos2 Z)
        = (T.gradePos1 X * T.gradePos1 Y + T.gradePos1 X * T.gradePos2 Y +
            T.gradePos2 X * T.gradePos1 Y + T.gradePos2 X * T.gradePos2 Y) *
            (T.gradePos1 Z + T.gradePos2 Z) := by noncomm_ring
    _ = (T.P₃ * (X * T.P₂ * Y) * T.P₁) * (T.gradePos1 Z + T.gradePos2 Z) := by
          rw [T.gradePos1_mul_eq, T.gradePos1_mul_gradePos2, T.gradePos2_mul_gradePos1,
            T.gradePos2_mul_gradePos2]
          simp
    _ = T.gradePos2 (X * T.P₂ * Y) * T.gradePos1 Z +
          T.gradePos2 (X * T.P₂ * Y) * T.gradePos2 Z := by
          dsimp only [gradePos2]; noncomm_ring
    _ = 0 := by
          rw [T.gradePos2_mul_gradePos1, T.gradePos2_mul_gradePos2, add_zero]

/-- 3-step nilpotency of `n_-`: `(n_-)^3 = 0`. -/
theorem nMinus_cube_eq_zero (X Y Z : A) : T.nMinus X * T.nMinus Y * T.nMinus Z = 0 := by
  dsimp only [nMinus]
  calc
    (T.gradeNeg1 X + T.gradeNeg2 X) * (T.gradeNeg1 Y + T.gradeNeg2 Y) *
        (T.gradeNeg1 Z + T.gradeNeg2 Z)
        = (T.gradeNeg1 X * T.gradeNeg1 Y + T.gradeNeg1 X * T.gradeNeg2 Y +
            T.gradeNeg2 X * T.gradeNeg1 Y + T.gradeNeg2 X * T.gradeNeg2 Y) *
            (T.gradeNeg1 Z + T.gradeNeg2 Z) := by noncomm_ring
    _ = (T.P₁ * (X * T.P₂ * Y) * T.P₃) * (T.gradeNeg1 Z + T.gradeNeg2 Z) := by
          rw [T.gradeNeg1_mul_eq, T.gradeNeg1_mul_gradeNeg2, T.gradeNeg2_mul_gradeNeg1,
            T.gradeNeg2_mul_gradeNeg2]
          simp
    _ = T.gradeNeg2 (X * T.P₂ * Y) * T.gradeNeg1 Z +
          T.gradeNeg2 (X * T.P₂ * Y) * T.gradeNeg2 Z := by
          dsimp only [gradeNeg2]; noncomm_ring
    _ = 0 := by
          rw [T.gradeNeg2_mul_gradeNeg1, T.gradeNeg2_mul_gradeNeg2, add_zero]

section CyclicParaKahler

variable {R : Type*} [AddCommGroup R] (τ : A →+ R)

/-- Trace of any `n_+ * n_+` product vanishes by cyclicity and `P₁ * P₃ = 0`. -/
theorem trace_nPlus_mul_nPlus (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (T.nPlus X * T.nPlus Y) = 0 := by
  have hmul : T.nPlus X * T.nPlus Y = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
    dsimp only [nPlus]
    calc
      (T.gradePos1 X + T.gradePos2 X) * (T.gradePos1 Y + T.gradePos2 Y)
          = T.gradePos1 X * T.gradePos1 Y + T.gradePos1 X * T.gradePos2 Y +
              T.gradePos2 X * T.gradePos1 Y + T.gradePos2 X * T.gradePos2 Y := by noncomm_ring
      _ = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
            rw [T.gradePos1_mul_eq, T.gradePos1_mul_gradePos2, T.gradePos2_mul_gradePos1,
              T.gradePos2_mul_gradePos2]
            simp
  rw [hmul, mul_assoc, htrace, mul_assoc (X * T.P₂ * Y) T.P₁ T.P₃, T.orth₁₃, mul_zero,
    map_zero]

/-- Trace of any `n_- * n_-` product vanishes by cyclicity and `P₃ * P₁ = 0`. -/
theorem trace_nMinus_mul_nMinus (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (T.nMinus X * T.nMinus Y) = 0 := by
  have hmul : T.nMinus X * T.nMinus Y = T.P₁ * (X * T.P₂ * Y) * T.P₃ := by
    dsimp only [nMinus]
    calc
      (T.gradeNeg1 X + T.gradeNeg2 X) * (T.gradeNeg1 Y + T.gradeNeg2 Y)
          = T.gradeNeg1 X * T.gradeNeg1 Y + T.gradeNeg1 X * T.gradeNeg2 Y +
              T.gradeNeg2 X * T.gradeNeg1 Y + T.gradeNeg2 X * T.gradeNeg2 Y := by noncomm_ring
      _ = T.P₁ * (X * T.P₂ * Y) * T.P₃ := by
            rw [T.gradeNeg1_mul_eq, T.gradeNeg1_mul_gradeNeg2, T.gradeNeg2_mul_gradeNeg1,
              T.gradeNeg2_mul_gradeNeg2]
            simp
  rw [hmul, mul_assoc, htrace, mul_assoc (X * T.P₂ * Y) T.P₃ T.P₁, T.orth₃₁, mul_zero,
    map_zero]

/-- Para-Kähler neutral metric induced by a cyclic trace on `offDiag5`:
`g(X, Y) = τ(offDiag5 X * offDiag5 Y)`. -/
def paraMetric (X Y : A) : R := τ (T.offDiag5 X * T.offDiag5 Y)

/-- Para-Kähler symplectic 2-form induced by `K` and a cyclic trace:
`ω(X, Y) = τ(paraK X * offDiag5 Y)`. -/
def paraOmega (X Y : A) : R := τ (T.paraK X * T.offDiag5 Y)

theorem paraMetric_eq_cross (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraMetric τ X Y = τ (T.nPlus X * T.nMinus Y) + τ (T.nMinus X * T.nPlus Y) := by
  dsimp only [paraMetric, offDiag5]
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add,
    T.trace_nPlus_mul_nPlus τ htrace, T.trace_nMinus_mul_nMinus τ htrace]
  abel

theorem paraOmega_eq_cross (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraOmega τ X Y = τ (T.nPlus X * T.nMinus Y) - τ (T.nMinus X * T.nPlus Y) := by
  dsimp only [paraOmega, paraK, offDiag5]
  rw [sub_mul, mul_add, mul_add, map_sub, map_add, map_add,
    T.trace_nPlus_mul_nPlus τ htrace, T.trace_nMinus_mul_nMinus τ htrace]
  abel

theorem paraMetric_symm (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraMetric τ Y X = T.paraMetric τ X Y := by
  dsimp only [paraMetric]
  exact htrace _ _

theorem paraOmega_skew (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraOmega τ Y X = -T.paraOmega τ X Y := by
  rw [T.paraOmega_eq_cross τ htrace Y X, T.paraOmega_eq_cross τ htrace X Y,
    htrace (T.nPlus Y) (T.nMinus X), htrace (T.nMinus Y) (T.nPlus X)]
  abel

theorem paraOmega_eq_paraMetric_paraK (X Y : A) :
    T.paraOmega τ X Y = T.paraMetric τ (T.paraK X) Y := by
  dsimp only [paraOmega, paraMetric]
  rw [T.offDiag5_paraK]

/-- `n_+` is strictly isotropic for `paraMetric` and Lagrangian for `paraOmega`. -/
theorem paraMetric_nPlus_isotropic (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraMetric τ (T.nPlus X) (T.nPlus Y) = 0 := by
  rw [T.paraMetric_eq_cross τ htrace, T.nMinus_nPlus, T.nMinus_nPlus, mul_zero, zero_mul,
    map_zero, add_zero]

theorem paraOmega_nPlus_lagrangian (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraOmega τ (T.nPlus X) (T.nPlus Y) = 0 := by
  rw [T.paraOmega_eq_cross τ htrace, T.nMinus_nPlus, T.nMinus_nPlus, mul_zero, zero_mul,
    map_zero, sub_zero]

/-- `n_-` is strictly isotropic for `paraMetric` and Lagrangian for `paraOmega`. -/
theorem paraMetric_nMinus_isotropic (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraMetric τ (T.nMinus X) (T.nMinus Y) = 0 := by
  rw [T.paraMetric_eq_cross τ htrace, T.nPlus_nMinus, T.nPlus_nMinus, zero_mul, mul_zero,
    map_zero, add_zero]

theorem paraOmega_nMinus_lagrangian (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    T.paraOmega τ (T.nMinus X) (T.nMinus Y) = 0 := by
  rw [T.paraOmega_eq_cross τ htrace, T.nPlus_nMinus, T.nPlus_nMinus, zero_mul, mul_zero,
    map_zero, sub_zero]

end CyclicParaKahler

end ThreePeircePartition

/-! ## Part 3: Krein–Para-Kähler Involution and Horizon Non-Degeneracy -/

section KreinGuardrail

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein adjoint `X^♯ = η * star X * η` relative to fundamental symmetry `η`. -/
def kreinAdj (η X : A) : A := η * star X * η

theorem kreinAdj_kreinAdj {η : A} (hsq : η * η = 1) (hstar : star η = η) (X : A) :
    kreinAdj η (kreinAdj η X) = X := by
  dsimp only [kreinAdj]
  simp only [star_mul, star_star, hstar]
  calc
    η * (η * (X * η)) * η = (η * η) * X * (η * η) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hsq]
    _ = X := by simp

theorem kreinAdj_mul {η : A} (hsq : η * η = 1) (X Y : A) :
    kreinAdj η (X * Y) = kreinAdj η Y * kreinAdj η X := by
  dsimp only [kreinAdj]
  simp only [star_mul]
  calc
    η * (star Y * star X) * η
        = η * star Y * 1 * star X * η := by simp [mul_assoc]
    _ = η * star Y * (η * η) * star X * η := by rw [hsq]
    _ = (η * star Y * η) * (η * star X * η) := by noncomm_ring

theorem kreinAdj_add (η X Y : A) :
    kreinAdj η (X + Y) = kreinAdj η X + kreinAdj η Y := by
  dsimp only [kreinAdj]
  simp only [star_add, mul_add, add_mul]

theorem kreinAdj_sub (η X Y : A) :
    kreinAdj η (X - Y) = kreinAdj η X - kreinAdj η Y := by
  dsimp only [kreinAdj]
  simp only [star_sub, mul_sub, sub_mul]

theorem kreinAdj_neg (η X : A) :
    kreinAdj η (-X) = -kreinAdj η X := by
  dsimp only [kreinAdj]
  simp only [star_neg, mul_neg, neg_mul]

theorem kreinAdj_one {η : A} (hsq : η * η = 1) : kreinAdj η 1 = 1 := by
  dsimp only [kreinAdj]
  rw [star_one, mul_one, hsq]

section ThreePeirceKrein

variable (T : ThreePeircePartition A)

theorem kreinAdj_grade0 {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.grade0 X) = T.grade0 (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.grade0]
  rw [kreinAdj_add, kreinAdj_add]
  simp only [kreinAdj_mul hsq, h1, h2, h3, mul_assoc]

theorem kreinAdj_gradePos1 {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.gradePos1 X) = T.gradeNeg1 (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.gradePos1, ThreePeircePartition.gradeNeg1]
  rw [kreinAdj_add]
  simp only [kreinAdj_mul hsq, h1, h2, h3, mul_assoc]

theorem kreinAdj_gradeNeg1 {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.gradeNeg1 X) = T.gradePos1 (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.gradeNeg1, ThreePeircePartition.gradePos1]
  rw [kreinAdj_add]
  simp only [kreinAdj_mul hsq, h1, h2, h3, mul_assoc]

theorem kreinAdj_gradePos2 {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h3 : kreinAdj η T.P₃ = T.P₃) (X : A) :
    kreinAdj η (T.gradePos2 X) = T.gradeNeg2 (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.gradePos2, ThreePeircePartition.gradeNeg2]
  simp only [kreinAdj_mul hsq, h1, h3, mul_assoc]

theorem kreinAdj_gradeNeg2 {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h3 : kreinAdj η T.P₃ = T.P₃) (X : A) :
    kreinAdj η (T.gradeNeg2 X) = T.gradePos2 (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.gradeNeg2, ThreePeircePartition.gradePos2]
  simp only [kreinAdj_mul hsq, h1, h3, mul_assoc]

theorem kreinAdj_nPlus {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.nPlus X) = T.nMinus (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.nPlus, ThreePeircePartition.nMinus]
  rw [kreinAdj_add, kreinAdj_gradePos1 T hsq h1 h2 h3, kreinAdj_gradePos2 T hsq h1 h3]

theorem kreinAdj_nMinus {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.nMinus X) = T.nPlus (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.nMinus, ThreePeircePartition.nPlus]
  rw [kreinAdj_add, kreinAdj_gradeNeg1 T hsq h1 h2 h3, kreinAdj_gradeNeg2 T hsq h1 h3]

/-- Krein conjugation flips the Para-Kähler paracomplex structure: `(K X)^♯ = -K(X^♯)`. -/
theorem kreinAdj_paraK {η : A} (hsq : η * η = 1)
    (h1 : kreinAdj η T.P₁ = T.P₁) (h2 : kreinAdj η T.P₂ = T.P₂) (h3 : kreinAdj η T.P₃ = T.P₃)
    (X : A) :
    kreinAdj η (T.paraK X) = -T.paraK (kreinAdj η X) := by
  dsimp only [ThreePeircePartition.paraK]
  rw [kreinAdj_sub, kreinAdj_nPlus T hsq h1 h2 h3, kreinAdj_nMinus T hsq h1 h2 h3]
  abel

end ThreePeirceKrein

omit [StarRing A] in
/-- **Krein Non-Degeneracy Guardrail (Absence of Kato/Krein Horizon)**:
If `P` is an idempotent and the compressed Krein form `P * η * P` admits a certified
slice left-inverse `G` on `P * A` (`G * (P * η * P) = P`), then `ran P` contains no
nonzero Krein-isotropic radical vector (`(P * η * P) * v = 0 → v = 0`). -/
theorem krein_slice_no_isotropic_radical (η P G v : A)
    (hinv : G * (P * η * P) = P) (hv : P * v = v) (hzero : (P * η * P) * v = 0) :
    v = 0 := by
  calc
    v = P * v := hv.symm
    _ = (G * (P * η * P)) * v := by rw [hinv]
    _ = G * ((P * η * P) * v) := by rw [mul_assoc]
    _ = 0 := by rw [hzero, mul_zero]

end KreinGuardrail

end InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
