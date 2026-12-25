/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

/-!
# Palev (1996) & Stoilova–Van der Jeugt (2005) Green Preoscillator Algebra

Formalizes over arbitrary rings `[Ring R]` with zero wrappers or proof holes:
1. **Para-Fermi & Para-Bose Triple Relations (Palev 1996, Eq. 20–21):**
   Proves that canonical CAR (`{A, C}`, `{B, C}` scalar multiples of `1`) imply
   `[[A, B], C] = 2 * {B, C} * A - 2 * {A, C} * B`, and canonical CCR
   (`[A, C]`, `[B, C]` scalar multiples of `1`) imply
   `[{A, B}, C] = 2 * [B, C] * A + 2 * [A, C] * B`.
2. **$q$-Deformed Bracket & Sylvester Cyclotomic Braiding (Palev 1996, Eq. 35):**
   Unifies commutator (`q = 1`), anticommutator (`q = -1`), and Sylvester
   clock-shift braiding `X * Z = ω * Z * X ↔ qComm ω X Z = 0` with `Nat`
   power braiding `X ^ n * Z = ω ^ n * Z * X ^ n`.
3. **Concrete `Fin 2 × Fin 2` Non-Commuting CAR / Para-Fermi Witness.**
-/

open Matrix
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

namespace InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator

section GreenTripleRelations

variable {R : Type*} [Ring R]

/-- Lie commutator `[X, Y] = X * Y - Y * X`. -/
def lieComm (X Y : R) : R := X * Y - Y * X

/-- Jordan anticommutator `{X, Y} = X * Y + Y * X`. -/
def jordanAnticomm (X Y : R) : R := X * Y + Y * X

theorem lieComm_skew (X Y : R) : lieComm X Y = -lieComm Y X := by
  unfold lieComm
  exact (neg_sub _ _).symm

theorem jordanAnticomm_symm (X Y : R) : jordanAnticomm X Y = jordanAnticomm Y X := by
  unfold jordanAnticomm
  exact add_comm _ _

/-- **Palev (1996) Eq. (21) — Canonical CAR Implies Para-Fermi Triple Relation:**
Whenever anticommutators `{A, C}` and `{B, C}` are central scalar multiples of `1`,
the nested commutator satisfies `[[A, B], C] = 2 c₂ A - 2 c₁ B`. -/
theorem car_implies_paraFermi_triple (A B C : R) (c₁ c₂ : ℤ)
    (hAC : jordanAnticomm A C = c₁ • (1 : R))
    (hBC : jordanAnticomm B C = c₂ • (1 : R)) :
    lieComm (lieComm A B) C = (2 * c₂) • A - (2 * c₁) • B := by
  unfold jordanAnticomm at hAC hBC
  have hAC_eq : A * C = c₁ • (1 : R) - C * A := eq_sub_of_add_eq hAC
  have hBC_eq : B * C = c₂ • (1 : R) - C * B := eq_sub_of_add_eq hBC
  have h1 : A * (B * C) = c₂ • A - (A * C) * B := by
    calc
      A * (B * C) = A * (c₂ • (1 : R) - C * B) := by rw [hBC_eq]
      _ = A * (c₂ • (1 : R)) - (A * C) * B := by noncomm_ring
      _ = c₂ • A - (A * C) * B := by
            simp only [zsmul_eq_mul, mul_one]
            rw [(Int.commute_cast A c₂).eq]
  have h2 : B * (A * C) = c₁ • B - (B * C) * A := by
    calc
      B * (A * C) = B * (c₁ • (1 : R) - C * A) := by rw [hAC_eq]
      _ = B * (c₁ • (1 : R)) - (B * C) * A := by noncomm_ring
      _ = c₁ • B - (B * C) * A := by
            simp only [zsmul_eq_mul, mul_one]
            rw [(Int.commute_cast B c₁).eq]
  have h3 : (A * C) * B = c₁ • B - C * (A * B) := by
    calc
      (A * C) * B = (c₁ • (1 : R) - C * A) * B := by rw [hAC_eq]
      _ = (c₁ • (1 : R)) * B - C * (A * B) := by noncomm_ring
      _ = c₁ • B - C * (A * B) := by simp only [zsmul_eq_mul, mul_one]
  have h4 : (B * C) * A = c₂ • A - C * (B * A) := by
    calc
      (B * C) * A = (c₂ • (1 : R) - C * B) * A := by rw [hBC_eq]
      _ = (c₂ • (1 : R)) * A - C * (B * A) := by noncomm_ring
      _ = c₂ • A - C * (B * A) := by simp only [zsmul_eq_mul, mul_one]
  unfold lieComm
  calc
    (A * B - B * A) * C - C * (A * B - B * A)
        = A * (B * C) - B * (A * C) - C * (A * B) + C * (B * A) := by noncomm_ring
    _ = (c₂ • A - (A * C) * B) - (c₁ • B - (B * C) * A) - C * (A * B) + C * (B * A) := by
          rw [h1, h2]
    _ = c₂ • A - (c₁ • B - C * (A * B)) - c₁ • B + (c₂ • A - C * (B * A)) -
          C * (A * B) + C * (B * A) := by
          rw [h3, h4]; abel
    _ = (c₂ • A + c₂ • A) - (c₁ • B + c₁ • B) := by abel
    _ = (2 * c₂) • A - (2 * c₁) • B := by
          rw [← add_smul, ← add_smul]
          have h2c2 : c₂ + c₂ = 2 * c₂ := (two_mul c₂).symm
          have h2c1 : c₁ + c₁ = 2 * c₁ := (two_mul c₁).symm
          rw [h2c2, h2c1]

/-- **Palev (1996) Eq. (20) — Canonical CCR Implies Para-Bose Triple Relation:**
Whenever commutators `[A, C]` and `[B, C]` are central scalar multiples of `1`,
the nested anticommutator-commutator satisfies `[{A, B}, C] = 2 c₂ A + 2 c₁ B`. -/
theorem ccr_implies_paraBose_triple (A B C : R) (c₁ c₂ : ℤ)
    (hAC : lieComm A C = c₁ • (1 : R))
    (hBC : lieComm B C = c₂ • (1 : R)) :
    lieComm (jordanAnticomm A B) C = (2 * c₂) • A + (2 * c₁) • B := by
  unfold lieComm at hAC hBC
  have hAC_eq : A * C = C * A + c₁ • (1 : R) := by
    have := eq_add_of_sub_eq hAC; rw [add_comm] at this; exact this
  have hBC_eq : B * C = C * B + c₂ • (1 : R) := by
    have := eq_add_of_sub_eq hBC; rw [add_comm] at this; exact this
  have hCA_eq : C * A = A * C - c₁ • (1 : R) := by
    rw [hAC_eq]; abel
  have hCB_eq : C * B = B * C - c₂ • (1 : R) := by
    rw [hBC_eq]; abel
  have h_pair1 : A * (B * C) - (C * A) * B = c₂ • A + c₁ • B := by
    calc
      A * (B * C) - (C * A) * B
          = A * (C * B + c₂ • (1 : R)) - (A * C - c₁ • (1 : R)) * B := by
              rw [hBC_eq, hCA_eq]
      _ = A * (c₂ • (1 : R)) + (c₁ • (1 : R)) * B := by noncomm_ring
      _ = c₂ • A + c₁ • B := by
            simp only [zsmul_eq_mul, mul_one]
            rw [(Int.commute_cast A c₂).eq]
  have h_pair2 : B * (A * C) - (C * B) * A = c₁ • B + c₂ • A := by
    calc
      B * (A * C) - (C * B) * A
          = B * (C * A + c₁ • (1 : R)) - (B * C - c₂ • (1 : R)) * A := by
              rw [hAC_eq, hCB_eq]
      _ = B * (c₁ • (1 : R)) + (c₂ • (1 : R)) * A := by noncomm_ring
      _ = c₁ • B + c₂ • A := by
            simp only [zsmul_eq_mul, mul_one]
            rw [(Int.commute_cast B c₁).eq]
  unfold lieComm jordanAnticomm
  calc
    (A * B + B * A) * C - C * (A * B + B * A)
        = (A * (B * C) - (C * A) * B) + (B * (A * C) - (C * B) * A) := by noncomm_ring
    _ = (c₂ • A + c₁ • B) + (c₁ • B + c₂ • A) := by rw [h_pair1, h_pair2]
    _ = (c₂ • A + c₂ • A) + (c₁ • B + c₁ • B) := by abel
    _ = (2 * c₂) • A + (2 * c₁) • B := by
          rw [← add_smul, ← add_smul]
          have h2c2 : c₂ + c₂ = 2 * c₂ := (two_mul c₂).symm
          have h2c1 : c₁ + c₁ = 2 * c₁ := (two_mul c₁).symm
          rw [h2c2, h2c1]

end GreenTripleRelations

/-!
## 2. $q$-Deformed Bracket & Sylvester Cyclotomic Braid Link
-/

section QDeformedSylvester

variable {R : Type*} [Ring R]

/-- `q`-deformed commutator `[X, Y]_q = X * Y - q * (Y * X)`. -/
def qComm (q X Y : R) : R := X * Y - q * (Y * X)

theorem qComm_one_eq_lieComm (X Y : R) :
    qComm (1 : R) X Y = lieComm X Y := by
  unfold qComm lieComm
  rw [one_mul]

theorem qComm_neg_one_eq_anticomm (X Y : R) :
    qComm (-1 : R) X Y = jordanAnticomm X Y := by
  unfold qComm jordanAnticomm
  noncomm_ring

/-- **Sylvester Clock–Shift Braiding (`X * Z = ω * Z * X ↔ [X, Z]_ω = 0`):**
When `ω` is central (`∀ y, ω * y = y * ω`), `X * Z = ω * (Z * X)` implies
`qComm ω X Z = 0` and `X ^ n * Z = ω ^ n * (Z * X ^ n)` for all `n : ℕ`. -/
theorem sylvester_weyl_qComm_pow (ω X Z : R)
    (hω_comm : ∀ y : R, ω * y = y * ω)
    (hbraid : X * Z = ω * (Z * X)) :
    qComm ω X Z = 0 ∧ ∀ n : ℕ, X ^ n * Z = ω ^ n * (Z * X ^ n) := by
  refine ⟨?_, ?_⟩
  · unfold qComm
    rw [hbraid, sub_self]
  · intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc
          X ^ (k + 1) * Z = X ^ k * (X * Z) := by rw [pow_succ, mul_assoc]
          _ = X ^ k * (ω * (Z * X)) := by rw [hbraid]
          _ = (X ^ k * ω) * (Z * X) := by noncomm_ring
          _ = (ω * X ^ k) * (Z * X) := by rw [← hω_comm]
          _ = ω * (X ^ k * Z) * X := by noncomm_ring
          _ = ω * (ω ^ k * (Z * X ^ k)) * X := by rw [ih]
          _ = (ω * ω ^ k) * (Z * (X ^ k * X)) := by noncomm_ring
          _ = ω ^ (k + 1) * (Z * X ^ (k + 1)) := by rw [pow_succ', pow_succ]

end QDeformedSylvester

/-!
## 3. Concrete `Fin 2 × Fin 2` Non-Commuting CAR / Para-Fermi Witness
-/

section ConcreteWitness

theorem concrete_car_paraFermi_witness :
    let Fp : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 0 0
    let Fm : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 1 0
    jordanAnticomm Fp Fm = 1 ∧
    jordanAnticomm Fm Fm = 0 ∧
    lieComm (lieComm Fp Fm) Fp = (2 : ℤ) • Fp ∧
    Fp * Fm ≠ Fm * Fp := by
  intro Fp Fm
  have h1 : jordanAnticomm Fp Fm = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [one_zsmul]
    apply ext_fin2 <;> norm_num [jordanAnticomm, Fp, Fm, mat2]
  have h2 : jordanAnticomm Fm Fm = (0 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [zero_zsmul]
    apply ext_fin2 <;> norm_num [jordanAnticomm, Fm, mat2]
  have h3 := car_implies_paraFermi_triple Fp Fm Fp 0 1
    (by
      rw [zero_zsmul]
      apply ext_fin2 <;> norm_num [jordanAnticomm, Fp, mat2])
    (by
      simpa [jordanAnticomm_symm] using h1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [one_zsmul] using h1
  · simpa [zero_zsmul] using h2
  · simpa using h3
  · intro hcomm
    have h00 : (Fp * Fm) 0 0 = (Fm * Fp) 0 0 := by rw [hcomm]
    dsimp [Fp, Fm] at h00
    norm_num [mat2] at h00

end ConcreteWitness

end InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator
