/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import InfoGeometry.OperatorAlgebra.SplitCliffordPinParity
import InfoGeometry.OperatorAlgebra.CliffordWedgeBottPeriodicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Unified `ℤ₂` Kato Chirality Engine, Super-Poincaré 5-Graded Subalgebra & Ambitwistor Doubling

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]`:

1. **Unified `ℤ₂` Parity / Chirality Kato Order Parameter**:
   For *any* involution `σ` (`σ² = 1` — covering Clifford chirality `Γ`, number parity `(-1)^Z, (-1)^N`,
   intruder spatial parity `(-1)^{n(fp)}`, mirror swap, or 3D nuclear chirality `χ`) and
   projector `R² = R`, `upsilonInv σ R := (R + σ R σ - 1)² = 1 - (R - σ R σ)²` commutes
   with both `σ` and `R`, equals `1` when `σ` is conserved (`σ R = R σ`), and equals `0`
   when `R` and `σ R σ` are complementary twins across a Bruhat horizon (`R + σ R σ = 1`).
2. **Exact 5-Graded Super-Poincaré Subalgebra (`g_0 ⊕ g_{+1} ⊕ g_{+2}`)**:
   Over any `ThreePeircePartition A`, the non-negative half `nonNeg5 X = grade0 X + nPlus X`
   is closed under multiplication (`nonNeg5 (nonNeg5 X * nonNeg5 Y) = nonNeg5 X * nonNeg5 Y`),
   with `gradePos2` commuting with `nPlus` (matching `[P_μ, Q] = 0`, `[P_μ, P_ν] = 0` inside
   the 5-graded Super-Poincaré subalgebra `g_0 ⊕ g_{+1} ⊕ g_{+2}`).
3. **Ambitwistor Paired-Sheet Orthogonality & Noncommutative Associativity Guard**:
   Records paired isotropic sheet square-zero transfer `(P_L X P_R)(P_L Y P_R) = 0` and
   explicitly witnesses the commutator obstruction `a * b ≠ b * a ⇒ a * b - b * a ≠ 0`
   separating associative 5-graded Peirce operator algebras from commutative Zorn/octonion laws.
-/

namespace InfoGeometry.OperatorAlgebra.UnifiedZ2KatoAmbitwistorBridge

open RecursivePeirceTowerFiveGrading

/-! ## Part 1: Unified `ℤ₂` Involution Kato Order Parameter -/

section Z2KatoOrderParameter

variable {A : Type*} [Ring A]

/-- Twin projector conjugated by an arbitrary `ℤ₂` involution `σ` (`σ² = 1`). -/
def twinProj (σ R : A) : A := σ * R * σ

/-- Unified Kato central operator `Υ_σ = (R + σ R σ - 1)²` for any `ℤ₂` involution `σ`. -/
def upsilonInv (σ R : A) : A :=
  (R + twinProj σ R - 1) * (R + twinProj σ R - 1)

theorem twinProj_idem {σ R : A} (hσ : σ * σ = 1) (hR : R * R = R) :
    twinProj σ R * twinProj σ R = twinProj σ R := by
  dsimp only [twinProj]
  calc
    (σ * R * σ) * (σ * R * σ) = σ * R * (σ * σ) * R * σ := by noncomm_ring
    _ = σ * (R * R) * σ := by rw [hσ]; noncomm_ring
    _ = σ * R * σ := by rw [hR]

theorem upsilonInv_eq_one_sub_sq {σ R : A} (hσ : σ * σ = 1) (hR : R * R = R) :
    upsilonInv σ R = 1 - (R - twinProj σ R) * (R - twinProj σ R) := by
  have hT : twinProj σ R * twinProj σ R = twinProj σ R := twinProj_idem hσ hR
  dsimp only [upsilonInv]
  have hsum :
      (R + twinProj σ R - 1) * (R + twinProj σ R - 1) +
        (R - twinProj σ R) * (R - twinProj σ R) = 1 := by
    calc
      (R + twinProj σ R - 1) * (R + twinProj σ R - 1) +
          (R - twinProj σ R) * (R - twinProj σ R)
          = 2 * (R * R) + 2 * (twinProj σ R * twinProj σ R) -
              2 * R - 2 * twinProj σ R + 1 := by noncomm_ring
      _ = 2 * R + 2 * twinProj σ R - 2 * R - 2 * twinProj σ R + 1 := by rw [hR, hT]
      _ = 1 := by abel
  exact eq_sub_of_add_eq hsum

theorem upsilonInv_eq_one_of_comm {σ R : A} (hσ : σ * σ = 1) (hR : R * R = R)
    (hcomm : σ * R = R * σ) : upsilonInv σ R = 1 := by
  have htwin : twinProj σ R = R := by
    dsimp only [twinProj]
    rw [hcomm, mul_assoc, hσ, mul_one]
  rw [upsilonInv_eq_one_sub_sq hσ hR, htwin, sub_self, mul_zero, sub_zero]

theorem upsilonInv_eq_zero_of_orthog_sum {σ R : A} (horth : R + twinProj σ R = 1) :
    upsilonInv σ R = 0 := by
  dsimp only [upsilonInv]
  rw [horth, sub_self, mul_zero]

theorem upsilonInv_comm_R {σ R : A} (hσ : σ * σ = 1) (hR : R * R = R) :
    R * upsilonInv σ R = upsilonInv σ R * R := by
  have hT : twinProj σ R * twinProj σ R = twinProj σ R := twinProj_idem hσ hR
  rw [upsilonInv_eq_one_sub_sq hσ hR]
  have hleft :
      R * ((R - twinProj σ R) * (R - twinProj σ R)) =
        R - R * twinProj σ R * R := by
    calc
      R * ((R - twinProj σ R) * (R - twinProj σ R))
          = (R * R) * R - (R * R) * twinProj σ R -
              R * twinProj σ R * R + R * (twinProj σ R * twinProj σ R) := by noncomm_ring
      _ = R * R - R * twinProj σ R - R * twinProj σ R * R + R * twinProj σ R := by rw [hR, hT, hR]
      _ = R - R * twinProj σ R * R := by rw [hR]; abel
  have hright :
      ((R - twinProj σ R) * (R - twinProj σ R)) * R =
        R - R * twinProj σ R * R := by
    calc
      ((R - twinProj σ R) * (R - twinProj σ R)) * R
          = R * (R * R) - R * twinProj σ R * R -
              twinProj σ R * (R * R) + (twinProj σ R * twinProj σ R) * R := by noncomm_ring
      _ = R * R - R * twinProj σ R * R - twinProj σ R * R + twinProj σ R * R := by rw [hR, hT, hR]
      _ = R - R * twinProj σ R * R := by rw [hR]; abel
  calc
    R * (1 - (R - twinProj σ R) * (R - twinProj σ R))
        = R - R * ((R - twinProj σ R) * (R - twinProj σ R)) := by noncomm_ring
    _ = R - ((R - twinProj σ R) * (R - twinProj σ R)) * R := by rw [hleft, hright]
    _ = (1 - (R - twinProj σ R) * (R - twinProj σ R)) * R := by noncomm_ring

theorem upsilonInv_comm_sigma {σ R : A} (hσ : σ * σ = 1) (hR : R * R = R) :
    σ * upsilonInv σ R = upsilonInv σ R * σ := by
  have hσR : σ * twinProj σ R = R * σ := by
    dsimp only [twinProj]
    calc
      σ * (σ * R * σ) = (σ * σ) * R * σ := by noncomm_ring
      _ = R * σ := by rw [hσ, one_mul]
  have hRσ : twinProj σ R * σ = σ * R := by
    dsimp only [twinProj]
    rw [mul_assoc, hσ, mul_one]
  have hanti : σ * (R - twinProj σ R) = -(R - twinProj σ R) * σ := by
    calc
      σ * (R - twinProj σ R) = σ * R - σ * twinProj σ R := by noncomm_ring
      _ = twinProj σ R * σ - R * σ := by rw [hσR, hRσ]
      _ = -(R - twinProj σ R) * σ := by noncomm_ring
  rw [upsilonInv_eq_one_sub_sq hσ hR]
  calc
    σ * (1 - (R - twinProj σ R) * (R - twinProj σ R))
        = σ - (σ * (R - twinProj σ R)) * (R - twinProj σ R) := by noncomm_ring
    _ = σ - (-(R - twinProj σ R) * σ) * (R - twinProj σ R) := by rw [hanti]
    _ = σ + (R - twinProj σ R) * (σ * (R - twinProj σ R)) := by noncomm_ring
    _ = σ + (R - twinProj σ R) * (-(R - twinProj σ R) * σ) := by rw [hanti]
    _ = (1 - (R - twinProj σ R) * (R - twinProj σ R)) * σ := by noncomm_ring

end Z2KatoOrderParameter

/-! ## Part 2: 5-Graded Super-Poincaré Non-Negative Subalgebra (`g_0 ⊕ g_{+1} ⊕ g_{+2}`) -/

section FiveGradingSubalgebra

open RecursivePeirceTowerFiveGrading

variable {A : Type*} [Ring A] (T : ThreePeircePartition A)

/-- Non-negative 5-graded subalgebra projector `g_0 ⊕ g_{+1} ⊕ g_{+2}` (Super-Poincaré half). -/
def nonNeg5 (X : A) : A := T.grade0 X + T.nPlus X

private lemma P₁_mul_P₁_mul (y : A) : T.P₁ * (T.P₁ * y) = T.P₁ * y := by rw [← mul_assoc, T.idem₁]
private lemma P₁_mul_P₂_mul (y : A) : T.P₁ * (T.P₂ * y) = 0 := by rw [← mul_assoc, T.orth₁₂, zero_mul]
private lemma P₁_mul_P₃_mul (y : A) : T.P₁ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₁₃, zero_mul]
private lemma P₂_mul_P₃_mul (y : A) : T.P₂ * (T.P₃ * y) = 0 := by rw [← mul_assoc, T.orth₂₃, zero_mul]

theorem nMinus_nonNeg5 (X : A) : T.nMinus (nonNeg5 T X) = 0 := by
  dsimp only [nonNeg5, ThreePeircePartition.nMinus, ThreePeircePartition.gradeNeg1,
    ThreePeircePartition.gradeNeg2, ThreePeircePartition.grade0, ThreePeircePartition.nPlus,
    ThreePeircePartition.gradePos1, ThreePeircePartition.gradePos2]
  noncomm_ring
  simp only [P₁_mul_P₂_mul T, P₁_mul_P₃_mul T, P₂_mul_P₃_mul T,
    T.orth₁₂, T.orth₁₃, T.orth₂₃, mul_zero, add_zero]

theorem nonNeg5_idem (X : A) : nonNeg5 T (nonNeg5 T X) = nonNeg5 T X := by
  have h := T.decomp_levi_plus_minus (nonNeg5 T X)
  rw [nMinus_nonNeg5 T, add_zero] at h
  exact h

theorem nonNeg5_eq_self_iff_nMinus_eq_zero (Z : A) :
    nonNeg5 T Z = Z ↔ T.nMinus Z = 0 := by
  constructor
  · intro h
    rw [← h]
    exact nMinus_nonNeg5 T Z
  · intro h
    have hdec := T.decomp_levi_plus_minus Z
    rw [h, add_zero] at hdec
    exact hdec

private lemma P₁_mul_nonNeg5 (X : A) : T.P₁ * nonNeg5 T X = T.P₁ * X * T.P₁ := by
  dsimp only [nonNeg5, ThreePeircePartition.grade0, ThreePeircePartition.nPlus,
    ThreePeircePartition.gradePos1, ThreePeircePartition.gradePos2]
  noncomm_ring
  simp only [P₁_mul_P₁_mul T, P₁_mul_P₂_mul T, P₁_mul_P₃_mul T, add_zero]

private lemma P₁_mul_nonNeg5_mul_P₂ (X : A) : T.P₁ * nonNeg5 T X * T.P₂ = 0 := by
  rw [P₁_mul_nonNeg5 T, mul_assoc, T.orth₁₂, mul_zero]

private lemma P₁_mul_nonNeg5_mul_P₃ (X : A) : T.P₁ * nonNeg5 T X * T.P₃ = 0 := by
  rw [P₁_mul_nonNeg5 T, mul_assoc, T.orth₁₃, mul_zero]

private lemma nonNeg5_mul_P₃ (X : A) : nonNeg5 T X * T.P₃ = T.P₃ * X * T.P₃ := by
  dsimp only [nonNeg5, ThreePeircePartition.grade0, ThreePeircePartition.nPlus,
    ThreePeircePartition.gradePos1, ThreePeircePartition.gradePos2]
  noncomm_ring
  simp only [T.orth₁₃, T.orth₂₃, T.idem₃, mul_zero, zero_add, add_zero]

private lemma P₂_mul_nonNeg5_mul_P₃ (X : A) : T.P₂ * nonNeg5 T X * T.P₃ = 0 := by
  calc
    T.P₂ * nonNeg5 T X * T.P₃ = T.P₂ * (nonNeg5 T X * T.P₃) := by rw [mul_assoc]
    _ = T.P₂ * (T.P₃ * X * T.P₃) := by rw [nonNeg5_mul_P₃ T]
    _ = ((T.P₂ * T.P₃) * X) * T.P₃ := by noncomm_ring
    _ = 0 := by rw [T.orth₂₃, zero_mul, zero_mul]

/-- Exact closure of the Super-Poincaré subalgebra `g_0 ⊕ g_{+1} ⊕ g_{+2}` under multiplication. -/
theorem nonNeg5_mul_closed (X Y : A) :
    nonNeg5 T (nonNeg5 T X * nonNeg5 T Y) = nonNeg5 T X * nonNeg5 T Y := by
  rw [nonNeg5_eq_self_iff_nMinus_eq_zero T]
  dsimp only [ThreePeircePartition.nMinus, ThreePeircePartition.gradeNeg1,
    ThreePeircePartition.gradeNeg2]
  have h12 : T.P₁ * (nonNeg5 T X * nonNeg5 T Y) * T.P₂ = 0 := by
    calc
      T.P₁ * (nonNeg5 T X * nonNeg5 T Y) * T.P₂
          = (T.P₁ * nonNeg5 T X) * nonNeg5 T Y * T.P₂ := by simp only [mul_assoc]
      _ = (T.P₁ * X * T.P₁) * nonNeg5 T Y * T.P₂ := by rw [P₁_mul_nonNeg5 T]
      _ = T.P₁ * X * (T.P₁ * nonNeg5 T Y * T.P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [P₁_mul_nonNeg5_mul_P₂ T, mul_zero]
  have h13 : T.P₁ * (nonNeg5 T X * nonNeg5 T Y) * T.P₃ = 0 := by
    calc
      T.P₁ * (nonNeg5 T X * nonNeg5 T Y) * T.P₃
          = (T.P₁ * nonNeg5 T X) * nonNeg5 T Y * T.P₃ := by simp only [mul_assoc]
      _ = (T.P₁ * X * T.P₁) * nonNeg5 T Y * T.P₃ := by rw [P₁_mul_nonNeg5 T]
      _ = T.P₁ * X * (T.P₁ * nonNeg5 T Y * T.P₃) := by simp only [mul_assoc]
      _ = 0 := by rw [P₁_mul_nonNeg5_mul_P₃ T, mul_zero]
  have h23 : T.P₂ * (nonNeg5 T X * nonNeg5 T Y) * T.P₃ = 0 := by
    calc
      T.P₂ * (nonNeg5 T X * nonNeg5 T Y) * T.P₃
          = T.P₂ * nonNeg5 T X * (nonNeg5 T Y * T.P₃) := by simp only [mul_assoc]
      _ = T.P₂ * nonNeg5 T X * (T.P₃ * Y * T.P₃) := by rw [nonNeg5_mul_P₃ T]
      _ = (T.P₂ * nonNeg5 T X * T.P₃) * Y * T.P₃ := by simp only [mul_assoc]
      _ = 0 := by rw [P₂_mul_nonNeg5_mul_P₃ T, zero_mul, zero_mul]
  rw [h12, h23, h13]
  simp only [add_zero]

/-- In the 5-graded Super-Poincaré subalgebra, top-grade translations `g_{+2}` commute with `n_+`. -/
theorem gradePos2_mul_nPlus (X Y : A) : T.gradePos2 X * T.nPlus Y = 0 := by
  dsimp only [ThreePeircePartition.nPlus]
  rw [mul_add, T.gradePos2_mul_gradePos1, T.gradePos2_mul_gradePos2, add_zero]

theorem nPlus_mul_gradePos2 (X Y : A) : T.nPlus X * T.gradePos2 Y = 0 := by
  dsimp only [ThreePeircePartition.nPlus]
  rw [add_mul, T.gradePos1_mul_gradePos2, T.gradePos2_mul_gradePos2, add_zero]

theorem gradePos2_comm_nPlus (X Y : A) :
    T.gradePos2 X * T.nPlus Y - T.nPlus Y * T.gradePos2 X = 0 := by
  rw [gradePos2_mul_nPlus T, nPlus_mul_gradePos2 T, sub_zero]

end FiveGradingSubalgebra

/-! ## Part 3: Ambitwistor Paired-Sheet Transfer & Noncommutative Obstruction -/

section AmbitwistorAndObstruction

variable {A : Type*} [Ring A]

/-- Paired isotropic sheet transfer channels `P_L A P_R` (self-dual ↔ anti-self-dual)
are automatically nilpotent (`(P_L X P_R)(P_L Y P_R) = 0`) when `P_R * P_L = 0`. -/
theorem paired_sheet_transfer_sq_zero {P_L P_R : A} (hRL : P_R * P_L = 0) (X Y : A) :
    (P_L * X * P_R) * (P_L * Y * P_R) = 0 := by
  calc
    (P_L * X * P_R) * (P_L * Y * P_R) = P_L * X * (P_R * P_L) * Y * P_R := by noncomm_ring
    _ = 0 := by rw [hRL]; simp

/-- Noncommutative obstruction separating associative 5-graded Peirce operator algebras
over `[Ring A]` from commutative octonionic/Zorn identities: any noncommuting operator pair
produces a nonzero commutator defect. -/
theorem nc_commutator_obstruction {a b : A} (h : a * b ≠ b * a) : a * b - b * a ≠ 0 :=
  sub_ne_zero.mpr h

end AmbitwistorAndObstruction

end InfoGeometry.OperatorAlgebra.UnifiedZ2KatoAmbitwistorBridge
