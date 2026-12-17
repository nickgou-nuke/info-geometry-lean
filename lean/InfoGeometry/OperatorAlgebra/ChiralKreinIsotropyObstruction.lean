/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chiral-Sheet Krein Isotropy, Lorentzian Pseudoscalar Obstruction, and `Cl(1,1)` Atom

This module formalizes four clean structural boundaries in noncommutative Clifford and
Dirac–Krein geometry over arbitrary rings `[Ring A]` and `*`-rings `[StarRing A]`:

1. **Lorentzian Pseudoscalar vs. Split Chirality Obstruction**:
   When a volume pseudoscalar satisfies `I * I = 1` (e.g., split `(2,2)` or `Cl(1,1)`),
   `⅟2 * (1 ± I)` form complementary orthogonal chiral Peirce projectors. When `I * I = -1`
   (real 4D Lorentzian `Cl(1,3)` or `Cl(3,1)`), `(⅟2 * (1 ± I))² - ⅟2 * (1 ± I) = -⅟2 ≠ 0`,
   obstructing real chiral projectors without complexification or signature change.
2. **Dirac Krein Isotropy & Two-Sheet Inseparability**:
   Under the Krein adjoint `kreinAdj η x = η * star x * η` (`η² = 1`, `star η = η`) with
   Weyl-basis swap `kreinAdj η P_L = P_R`, each chiral sheet is strictly **Krein-isotropic**
   (`kreinAdj η (P_L * x) * (P_L * y) = 0`, `kreinAdj η (P_R * x) * (P_R * y) = 0`) and fails
   Krein self-adjointness (`kreinAdj η P_L ≠ P_L`). Consequently, the Dirac Krein pairing lives
   purely in the cross-sheet terms (`P_L ↔ P_R`), contrasting sharply with block-diagonal
   Krein-self-adjoint Peirce slices (`kreinAdj η P = P`).
3. **Constructive 4×4 Weyl-Basis Dirac Witness** on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`:
   `weylGamma0 := fromBlocks 0 1 1 0`, `weylPL := fromBlocks 1 0 0 0`,
   `weylPR := fromBlocks 0 0 0 1` constructively satisfy all hypotheses.
4. **`Cl(1,1)` Chirality Atom & `M = 2` Majorana vs. `ℤ₃` Clock Guardrail**:
   Any `Cl(1,1)` pair (`x² = 1`, `y² = -1`, `x*y + y*x = 0`) satisfies `(x*y)² = 1`, while
   a non-trivial cubic parafermion/clock generator (`α^3 = 1`, `α ≠ 1`) cannot satisfy `α² = 1`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction

section PseudoscalarChirality

variable {A : Type*} [Ring A] [Invertible (2 : A)]

private lemma invOf_two_comm (x : A) : ⅟(2 : A) * x = x * ⅟(2 : A) := by
  calc
    ⅟(2 : A) * x = ⅟(2 : A) * (x * ((2 : A) * ⅟(2 : A))) := by rw [mul_invOf_self, mul_one]
    _ = ⅟(2 : A) * (((2 : A) * x) * ⅟(2 : A)) := by
      have h : x * (2 : A) = (2 : A) * x := by noncomm_ring
      have hx2 : x * ((2 : A) * ⅟(2 : A)) = ((2 : A) * x) * ⅟(2 : A) := by
        rw [← mul_assoc, h]
      rw [hx2]
    _ = (⅟(2 : A) * (2 : A)) * x * ⅟(2 : A) := by simp only [mul_assoc]
    _ = x * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]

/-- Positive chiral projector candidate `P₊ = ⅟2 * (1 + I)`. -/
def chiralProjPlus (I : A) : A := ⅟(2 : A) * (1 + I)

/-- Negative chiral projector candidate `P₋ = ⅟2 * (1 - I)`. -/
def chiralProjMinus (I : A) : A := ⅟(2 : A) * (1 - I)

/-- Complementary chiral candidates always sum to `1`. -/
theorem split_chirality_sum (I : A) :
    chiralProjPlus I + chiralProjMinus I = 1 := by
  unfold chiralProjPlus chiralProjMinus
  rw [← mul_add]
  have h : (1 + I) + (1 - I) = (2 : A) := by
    rw [show (1 + I) + (1 - I) = 1 + 1 by abel, one_add_one_eq_two]
  rw [h, invOf_mul_self]

/-- In split/hyperbolic signature `I * I = 1`, `P₊` is idempotent. -/
theorem split_chirality_idempotent_plus (I : A) (hI : I * I = 1) :
    chiralProjPlus I * chiralProjPlus I = chiralProjPlus I := by
  unfold chiralProjPlus
  calc
    (⅟(2 : A) * (1 + I)) * (⅟(2 : A) * (1 + I))
        = ⅟(2 : A) * ((1 + I) * ⅟(2 : A)) * (1 + I) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + I)) * (1 + I) := by rw [← invOf_two_comm]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 + I) * (1 + I))) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((2 : A) * (1 + I))) := by
      have hsq : (1 + I) * (1 + I) = (2 : A) * (1 + I) := by
        calc
          (1 + I) * (1 + I) = 1 + I + I + I * I := by noncomm_ring
          _ = 1 + I + I + 1 := by rw [hI]
          _ = (2 : A) * (1 + I) := by noncomm_ring
      rw [hsq]
    _ = ⅟(2 : A) * ((⅟(2 : A) * (2 : A)) * (1 + I)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (1 + I) := by rw [invOf_mul_self, one_mul]

/-- In split/hyperbolic signature `I * I = 1`, `P₋` is idempotent. -/
theorem split_chirality_idempotent_minus (I : A) (hI : I * I = 1) :
    chiralProjMinus I * chiralProjMinus I = chiralProjMinus I := by
  unfold chiralProjMinus
  calc
    (⅟(2 : A) * (1 - I)) * (⅟(2 : A) * (1 - I))
        = ⅟(2 : A) * ((1 - I) * ⅟(2 : A)) * (1 - I) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 - I)) * (1 - I) := by rw [← invOf_two_comm]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 - I) * (1 - I))) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((2 : A) * (1 - I))) := by
      have hsq : (1 - I) * (1 - I) = (2 : A) * (1 - I) := by
        calc
          (1 - I) * (1 - I) = 1 - I - I + I * I := by noncomm_ring
          _ = 1 - I - I + 1 := by rw [hI]
          _ = (2 : A) * (1 - I) := by noncomm_ring
      rw [hsq]
    _ = ⅟(2 : A) * ((⅟(2 : A) * (2 : A)) * (1 - I)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (1 - I) := by rw [invOf_mul_self, one_mul]

/-- In split/hyperbolic signature `I * I = 1`, `P₊` and `P₋` are mutually orthogonal. -/
theorem split_chirality_ortho (I : A) (hI : I * I = 1) :
    chiralProjPlus I * chiralProjMinus I = 0 := by
  unfold chiralProjPlus chiralProjMinus
  calc
    (⅟(2 : A) * (1 + I)) * (⅟(2 : A) * (1 - I))
        = ⅟(2 : A) * ((1 + I) * ⅟(2 : A)) * (1 - I) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + I)) * (1 - I) := by rw [← invOf_two_comm]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 + I) * (1 - I))) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * 0) := by
      have hmul : (1 + I) * (1 - I) = 0 := by
        calc
          (1 + I) * (1 - I) = 1 - I * I := by noncomm_ring
          _ = 1 - 1 := by rw [hI]
          _ = 0 := sub_self 1
      rw [hmul]
    _ = 0 := by simp

/-- Exact idempotent defect for a Lorentzian pseudoscalar `I * I = -1`:
`(⅟2 * (1 + I))² - ⅟2 * (1 + I) = -⅟2`. -/
theorem lorentzian_pseudoscalar_idempotent_defect (I : A) (hI : I * I = -1) :
    chiralProjPlus I * chiralProjPlus I - chiralProjPlus I = -⅟(2 : A) := by
  unfold chiralProjPlus
  have hsq : (⅟(2 : A) * (1 + I)) * (⅟(2 : A) * (1 + I)) = ⅟(2 : A) * I := by
    calc
      (⅟(2 : A) * (1 + I)) * (⅟(2 : A) * (1 + I))
          = ⅟(2 : A) * ((1 + I) * ⅟(2 : A)) * (1 + I) := by simp only [mul_assoc]
      _ = ⅟(2 : A) * (⅟(2 : A) * (1 + I)) * (1 + I) := by rw [← invOf_two_comm]
      _ = ⅟(2 : A) * (⅟(2 : A) * ((1 + I) * (1 + I))) := by simp only [mul_assoc]
      _ = ⅟(2 : A) * (⅟(2 : A) * ((2 : A) * I)) := by
        have h : (1 + I) * (1 + I) = (2 : A) * I := by
          calc
            (1 + I) * (1 + I) = 1 + I + I + I * I := by noncomm_ring
            _ = 1 + I + I + (-1) := by rw [hI]
            _ = (2 : A) * I := by noncomm_ring
        rw [h]
      _ = ⅟(2 : A) * ((⅟(2 : A) * (2 : A)) * I) := by simp only [mul_assoc]
      _ = ⅟(2 : A) * I := by rw [invOf_mul_self, one_mul]
  rw [hsq]
  calc
    ⅟(2 : A) * I - ⅟(2 : A) * (1 + I) = -(⅟(2 : A) * 1) := by noncomm_ring
    _ = -⅟(2 : A) := by rw [mul_one]

/-- No real Lorentzian chiral Peirce projector `⅟2 * (1 + I)` exists when `I * I = -1`. -/
theorem lorentzian_pseudoscalar_not_idempotent [Nontrivial A] (I : A) (hI : I * I = -1) :
    chiralProjPlus I * chiralProjPlus I ≠ chiralProjPlus I := by
  intro hidem
  have hdef := lorentzian_pseudoscalar_idempotent_defect I hI
  rw [hidem, sub_self] at hdef
  have hzero : (2 : A) * (-⅟(2 : A)) = (2 : A) * 0 := congrArg ((2 : A) * ·) hdef.symm
  have hneg1 : (-1 : A) = 0 := by
    calc
      (-1 : A) = -((2 : A) * ⅟(2 : A)) := by rw [mul_invOf_self]
      _ = (2 : A) * (-⅟(2 : A)) := by noncomm_ring
      _ = (2 : A) * 0 := hzero
      _ = 0 := mul_zero (2 : A)
  have h1 : (1 : A) = 0 := neg_eq_zero.mp hneg1
  exact one_ne_zero h1

end PseudoscalarChirality

section KreinChiralIsotropy

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein adjoint relative to a fundamental symmetry `η` (`η² = 1`, `star η = η`). -/
def kreinAdj (η x : A) : A := η * star x * η

theorem kreinAdj_one (η : A) (hη_sq : η * η = 1) :
    kreinAdj η 1 = 1 := by
  simp [kreinAdj, star_one, hη_sq]

theorem kreinAdj_add (η x y : A) :
    kreinAdj η (x + y) = kreinAdj η x + kreinAdj η y := by
  simp only [kreinAdj, star_add]
  noncomm_ring

theorem kreinAdj_mul (η x y : A) (hη_sq : η * η = 1) :
    kreinAdj η (x * y) = kreinAdj η y * kreinAdj η x := by
  calc
    kreinAdj η (x * y) = η * (star y * star x) * η := by simp [kreinAdj, star_mul]
    _ = η * star y * 1 * star x * η := by simp only [mul_one, mul_assoc]
    _ = η * star y * (η * η) * star x * η := by rw [← hη_sq]
    _ = (η * star y * η) * (η * star x * η) := by simp only [mul_assoc]
    _ = kreinAdj η y * kreinAdj η x := rfl

theorem kreinAdj_involutive (η x : A) (hη_sq : η * η = 1) (hη_sa : star η = η) :
    kreinAdj η (kreinAdj η x) = x := by
  calc
    kreinAdj η (kreinAdj η x) = η * star (η * star x * η) * η := rfl
    _ = η * (star η * star (star x) * star η) * η := by
      simp only [star_mul, mul_assoc]
    _ = η * (η * x * η) * η := by rw [hη_sa, star_star]
    _ = (η * η) * x * (η * η) := by simp only [mul_assoc]
    _ = x := by rw [hη_sq, one_mul, mul_one]

/-- When `η` swaps left and right chiral projectors (`kreinAdj η P_L = P_R`),
it also swaps `P_R` back to `P_L`. -/
theorem chiral_swap_right (η P_L P_R : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η) (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η P_R = P_L := by
  rw [← hswap]
  exact kreinAdj_involutive η P_L hη_sq hη_sa

/-- Under Weyl-basis chiral swap, `P_L` fails Krein self-adjointness (`P_L♯ ≠ P_L`). -/
theorem chiral_left_not_kreinSelfAdjoint [Nontrivial A] (η P_L P_R : A)
    (hPR_sq : P_R * P_R = P_R) (hsum : P_L + P_R = 1) (hLR : P_L * P_R = 0)
    (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η P_L ≠ P_L := by
  intro hsa
  have hRL_eq : P_R = P_L := hswap.symm.trans hsa
  have hPR0 : P_R = 0 := by
    calc
      P_R = P_R * P_R := hPR_sq.symm
      _ = P_L * P_R := by rw [← hRL_eq]
      _ = 0 := hLR
  have hPL0 : P_L = 0 := hRL_eq.symm.trans hPR0
  have h10 : (1 : A) = 0 := by rw [← hsum, hPL0, hPR0, add_zero]
  exact one_ne_zero h10

/-- Both chiral sheets are strictly Krein-isotropic on projectors (`P_L♯ * P_L = 0`). -/
theorem chiral_left_krein_isotropic (η P_L P_R : A)
    (hRL : P_R * P_L = 0) (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η P_L * P_L = 0 := by
  rw [hswap, hRL]

theorem chiral_right_krein_isotropic (η P_L P_R : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hLR : P_L * P_R = 0) (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η P_R * P_R = 0 := by
  rw [chiral_swap_right η P_L P_R hη_sq hη_sa hswap, hLR]

/-- Intra-sheet Dirac Krein pairings vanish identically for all `x, y : A`:
`(P_L * x)♯ * (P_L * y) = 0` and `(P_R * x)♯ * (P_R * y) = 0`. -/
theorem chiral_left_sheet_isotropic (η P_L P_R x y : A)
    (hη_sq : η * η = 1) (hRL : P_R * P_L = 0) (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η (P_L * x) * (P_L * y) = 0 := by
  rw [kreinAdj_mul η P_L x hη_sq, hswap]
  calc
    kreinAdj η x * P_R * (P_L * y) = kreinAdj η x * (P_R * P_L) * y := by
      simp only [mul_assoc]
    _ = 0 := by rw [hRL, mul_zero, zero_mul]

theorem chiral_right_sheet_isotropic (η P_L P_R x y : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hLR : P_L * P_R = 0) (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η (P_R * x) * (P_R * y) = 0 := by
  rw [kreinAdj_mul η P_R x hη_sq, chiral_swap_right η P_L P_R hη_sq hη_sa hswap]
  calc
    kreinAdj η x * P_L * (P_R * y) = kreinAdj η x * (P_L * P_R) * y := by
      simp only [mul_assoc]
    _ = 0 := by rw [hLR, mul_zero, zero_mul]

/-- The full Dirac Krein pairing lives strictly in the cross-sheet `(P_L ↔ P_R)` channels. -/
theorem chiral_krein_pairing_purely_cross_sheet (η P_L P_R x y : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hsum : P_L + P_R = 1) (hLR : P_L * P_R = 0) (hRL : P_R * P_L = 0)
    (hswap : kreinAdj η P_L = P_R) :
    kreinAdj η x * y =
      kreinAdj η (P_L * x) * (P_R * y) + kreinAdj η (P_R * x) * (P_L * y) := by
  have hx : x = P_L * x + P_R * x := by
    calc
      x = 1 * x := (one_mul x).symm
      _ = (P_L + P_R) * x := by rw [hsum]
      _ = P_L * x + P_R * x := add_mul P_L P_R x
  have hy : y = P_L * y + P_R * y := by
    calc
      y = 1 * y := (one_mul y).symm
      _ = (P_L + P_R) * y := by rw [hsum]
      _ = P_L * y + P_R * y := add_mul P_L P_R y
  conv_lhs => rw [hx, hy, kreinAdj_add]
  have hLL := chiral_left_sheet_isotropic η P_L P_R x y hη_sq hRL hswap
  have hRR := chiral_right_sheet_isotropic η P_L P_R x y hη_sq hη_sa hLR hswap
  calc
    (kreinAdj η (P_L * x) + kreinAdj η (P_R * x)) * (P_L * y + P_R * y)
        = kreinAdj η (P_L * x) * (P_L * y) + kreinAdj η (P_L * x) * (P_R * y) +
            (kreinAdj η (P_R * x) * (P_L * y) + kreinAdj η (P_R * x) * (P_R * y)) := by
          noncomm_ring
    _ = 0 + kreinAdj η (P_L * x) * (P_R * y) +
          (kreinAdj η (P_R * x) * (P_L * y) + 0) := by rw [hLL, hRR]
    _ = kreinAdj η (P_L * x) * (P_R * y) + kreinAdj η (P_R * x) * (P_L * y) := by abel

/-- In sharp contrast, a **Krein-self-adjoint Peirce slice** (`P♯ = P`, `P² = P`) has
vanishing cross-sheet pairings and decouples block-diagonally. -/
theorem peirce_krein_pairing_cross_zero (η P x y : A)
    (hη_sq : η * η = 1) (hidem : P * P = P) (hsa : kreinAdj η P = P) :
    kreinAdj η (P * x) * ((1 - P) * y) = 0 := by
  rw [kreinAdj_mul η P x hη_sq, hsa]
  have hcomp : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = P - P := by rw [hidem]
      _ = 0 := sub_self P
  calc
    kreinAdj η x * P * ((1 - P) * y) = kreinAdj η x * (P * (1 - P)) * y := by
      simp only [mul_assoc]
    _ = 0 := by rw [hcomp, mul_zero, zero_mul]

theorem peirce_krein_pairing_cross_zero_opp (η P x y : A)
    (hη_sq : η * η = 1) (hidem : P * P = P) (hsa : kreinAdj η P = P) :
    kreinAdj η ((1 - P) * x) * (P * y) = 0 := by
  have hsa_c : kreinAdj η (1 - P) = 1 - P := by
    have hsub : kreinAdj η (1 - P) = kreinAdj η 1 - kreinAdj η P := by
      rw [sub_eq_add_neg, kreinAdj_add]
      have hneg : kreinAdj η (-P) = -kreinAdj η P := by
        simp [kreinAdj, star_neg]
      rw [hneg, sub_eq_add_neg]
    rw [hsub, kreinAdj_one η hη_sq, hsa]
  rw [kreinAdj_mul η (1 - P) x hη_sq, hsa_c]
  have hcomp : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = P - P := by rw [hidem]
      _ = 0 := sub_self P
  calc
    kreinAdj η x * (1 - P) * (P * y) = kreinAdj η x * ((1 - P) * P) * y := by
      simp only [mul_assoc]
    _ = 0 := by rw [hcomp, mul_zero, zero_mul]

theorem peirce_krein_pairing_block_diagonal (η P x y : A)
    (hη_sq : η * η = 1) (hidem : P * P = P) (hsa : kreinAdj η P = P) :
    kreinAdj η x * y =
      kreinAdj η (P * x) * (P * y) + kreinAdj η ((1 - P) * x) * ((1 - P) * y) := by
  have hx : x = P * x + (1 - P) * x := by noncomm_ring
  have hy : y = P * y + (1 - P) * y := by noncomm_ring
  conv_lhs => rw [hx, hy, kreinAdj_add]
  have h10 := peirce_krein_pairing_cross_zero η P x y hη_sq hidem hsa
  have h01 := peirce_krein_pairing_cross_zero_opp η P x y hη_sq hidem hsa
  calc
    (kreinAdj η (P * x) + kreinAdj η ((1 - P) * x)) * (P * y + (1 - P) * y)
        = kreinAdj η (P * x) * (P * y) + kreinAdj η (P * x) * ((1 - P) * y) +
            (kreinAdj η ((1 - P) * x) * (P * y) + kreinAdj η ((1 - P) * x) * ((1 - P) * y)) := by
          noncomm_ring
    _ = kreinAdj η (P * x) * (P * y) + 0 + (0 + kreinAdj η ((1 - P) * x) * ((1 - P) * y)) := by
          rw [h10, h01]
    _ = kreinAdj η (P * x) * (P * y) + kreinAdj η ((1 - P) * x) * ((1 - P) * y) := by abel

end KreinChiralIsotropy

section WeylBasisWitness

abbrev WeylMat := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

/-- Constructive 4×4 Weyl-basis `γ⁰ = [[0, I], [I, 0]]`. -/
def weylGamma0 : WeylMat := Matrix.fromBlocks 0 1 1 0

/-- Constructive left chiral projector `P_L = [[I, 0], [0, 0]]`. -/
def weylPL : WeylMat := Matrix.fromBlocks 1 0 0 0

/-- Constructive right chiral projector `P_R = [[0, 0], [0, I]]`. -/
def weylPR : WeylMat := Matrix.fromBlocks 0 0 0 1

theorem weylGamma0_sq : weylGamma0 * weylGamma0 = 1 := by
  simp [weylGamma0, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem weylGamma0_star : star weylGamma0 = weylGamma0 := by
  rw [weylGamma0, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
  simp

theorem weylPL_idem : weylPL * weylPL = weylPL := by
  simp [weylPL, Matrix.fromBlocks_multiply]

theorem weylPR_idem : weylPR * weylPR = weylPR := by
  simp [weylPR, Matrix.fromBlocks_multiply]

theorem weylPL_add_PR : weylPL + weylPR = 1 := by
  simp [weylPL, weylPR, Matrix.fromBlocks_add, Matrix.fromBlocks_one]

theorem weylPL_mul_PR : weylPL * weylPR = 0 := by
  simp [weylPL, weylPR, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]

theorem weylPR_mul_PL : weylPR * weylPL = 0 := by
  simp [weylPL, weylPR, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]

theorem weyl_chiral_swap : kreinAdj weylGamma0 weylPL = weylPR := by
  unfold kreinAdj
  have hstar : star weylPL = weylPL := by
    rw [weylPL, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
    simp
  rw [hstar]
  simp [weylGamma0, weylPL, weylPR, Matrix.fromBlocks_multiply]

theorem weyl_chiral_left_isotropic : kreinAdj weylGamma0 weylPL * weylPL = 0 :=
  chiral_left_krein_isotropic weylGamma0 weylPL weylPR weylPR_mul_PL weyl_chiral_swap

end WeylBasisWitness

section Cl11AndParafermionGuardrail

variable {A : Type*} [Ring A]

/-- `Cl(1,1)` fundamental hyperbolic atom: if `x² = 1`, `y² = -1`, and `xy + yx = 0`,
then the real pseudoscalar `x * y` satisfies `(x * y)² = 1` (yielding real chiral Peirce splits). -/
theorem cl11_chirality_sq (x y : A)
    (hx : x * x = 1) (hy : y * y = -1) (hanti : x * y + y * x = 0) :
    (x * y) * (x * y) = 1 := by
  have hyx : y * x = -(x * y) := eq_neg_of_add_eq_zero_right hanti
  calc
    (x * y) * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
    _ = x * (-(x * y)) * y := by rw [hyx]
    _ = -((x * x) * (y * y)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [hx, hy]
    _ = 1 := by noncomm_ring

/-- `M = 2` Majorana vs. `ℤ₃` clock/parafermion guardrail: any non-trivial cubic clock
operator (`α ^ 3 = 1`, `α ≠ 1`) fails the Majorana involution `α * α = 1`. -/
theorem clock_three_ne_majorana_sq (α : A) (h3 : α ^ 3 = 1) (hne : α ≠ 1) :
    α * α ≠ 1 := by
  intro hsq
  have h1 : α = 1 := by
    calc
      α = 1 * α := (one_mul α).symm
      _ = (α * α) * α := by rw [hsq]
      _ = α ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h3
  exact hne h1

end Cl11AndParafermionGuardrail

end InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction
