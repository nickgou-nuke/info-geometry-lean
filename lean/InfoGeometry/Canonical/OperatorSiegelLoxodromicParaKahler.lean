/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler

/-!
# Operator Siegel–Bergman Modularity and Para-Kähler Forward/Backward Sheet Swap

Formalizes the remaining non-duplicative operator-algebraic components over general
noncommutative star-rings and `Matrix (Fin 2) (Fin 2) A` (complementing
`InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube` and `ZornVectorMatrix`):
1. `OperatorSiegelModular`: general-ring `sl2_automorphy_cocycle_chain_rule` and the
   noncommutative `bergman_siegel_kernel_modular_law`.
2. `DoubledRealParaKahler`: `Matrix (Fin 2) (Fin 2) A` para-Kähler triad `{pkJ, pkEta, pkK}`,
   forward/backward Peirce decomposition and sheet swap, plus an existential matrix
   non-commutativity witness.
-/

-- ============================================================================
-- Section 1: Operator SL(2, ℝ) Cocycle Chain Rule & Siegel Modular Kernel Law
-- ============================================================================

section OperatorSiegelModular

variable {A : Type*} [Ring A]

/-- Cocycle chain rule for operator-valued linear fractional transformations over any ring. -/
theorem sl2_automorphy_cocycle_chain_rule
    (Z a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ J₂_inv : A)
    (hJ₂_left : J₂_inv * (c₂ * Z + d₂) = 1) :
    let J₁ := fun W : A => c₁ * W + d₁
    let J₂ := c₂ * Z + d₂
    let MZ := (a₂ * Z + b₂) * J₂_inv
    J₁ MZ * J₂ = (c₁ * a₂ + d₁ * c₂) * Z + (c₁ * b₂ + d₁ * d₂) := by
  intro J₁ J₂ MZ
  dsimp [J₁, J₂, MZ]
  calc (c₁ * ((a₂ * Z + b₂) * J₂_inv) + d₁) * (c₂ * Z + d₂)
      = c₁ * ((a₂ * Z + b₂) * (J₂_inv * (c₂ * Z + d₂))) + d₁ * (c₂ * Z + d₂) := by
          noncomm_ring
    _ = c₁ * ((a₂ * Z + b₂) * 1) + d₁ * (c₂ * Z + d₂) := by rw [hJ₂_left]
    _ = (c₁ * a₂ + d₁ * c₂) * Z + (c₁ * b₂ + d₁ * d₂) := by noncomm_ring

/-- Operator Siegel–Bergman modular transformation law `K(M Z, M W) = (c Z + d) K(Z, W) (c W + d)⋆`. -/
theorem bergman_siegel_kernel_modular_law [StarRing A]
    (Z W a b c d JZ_inv JW_inv K_ZW K_MZW : A)
    (ha : star a = a) (hb : star b = b) (hc : star c = c) (hd : star d = d)
    (h_center : ∀ k x : A, (k = a ∨ k = b ∨ k = c ∨ k = d) → k * x = x * k)
    (h_det : a * d - b * c = 1)
    (hJZ_left : JZ_inv * (c * Z + d) = 1)
    (hJZ_right : (c * Z + d) * JZ_inv = 1)
    (hJW_right : (c * W + d) * JW_inv = 1)
    (hK_ZW : (Z - star W) * K_ZW = 1)
    (hK_MZW : K_MZW * ((a * Z + b) * JZ_inv - star ((a * W + b) * JW_inv)) = 1) :
    K_MZW = (c * Z + d) * K_ZW * star (c * W + d) := by
  have hca := h_center a
  have hcb := h_center b
  have hcc := h_center c
  have hcd := h_center d
  have h_star_JW_right : star JW_inv * (c * star W + d) = 1 := by
    have h_st : star (c * W + d) = c * star W + d := by
      rw [star_add, star_mul, hc, hd, (hcc (star W) (Or.inr (Or.inr (Or.inl rfl)))).symm]
    calc star JW_inv * (c * star W + d)
        = star JW_inv * star (c * W + d) := by rw [h_st]
      _ = star ((c * W + d) * JW_inv) := by rw [← star_mul]
      _ = star (1 : A) := by rw [hJW_right]
      _ = 1 := star_one A
  have h_star_MW : star ((a * W + b) * JW_inv) = star JW_inv * (a * star W + b) := by
    rw [star_mul, star_add, star_mul, ha, hb, (hca (star W) (Or.inl rfl)).symm]
  have h_num : (c * star W + d) * (a * Z + b) - (a * star W + b) * (c * Z + d) = Z - star W := by
    have h_caZ : (c * star W) * (a * Z) = (a * star W) * (c * Z) := by
      calc (c * star W) * (a * Z)
          = c * (star W * a) * Z := by noncomm_ring
        _ = c * (a * star W) * Z := by rw [← hca (star W) (Or.inl rfl)]
        _ = (c * a) * (star W * Z) := by noncomm_ring
        _ = (a * c) * (star W * Z) := by rw [← hca c (Or.inl rfl)]
        _ = a * (c * star W) * Z := by noncomm_ring
        _ = a * (star W * c) * Z := by rw [hcc (star W) (Or.inr (Or.inr (Or.inl rfl)))]
        _ = (a * star W) * (c * Z) := by noncomm_ring
    have h_cbWs : (c * star W) * b = b * (c * star W) := by
      rw [← hcb (c * star W) (Or.inr (Or.inl rfl))]
    have h_daZ : d * (a * Z) = (a * d) * Z := by
      calc d * (a * Z) = (d * a) * Z := by noncomm_ring
        _ = (a * d) * Z := by rw [← hca d (Or.inl rfl)]
    have h_adWs : (a * star W) * d = (a * d) * star W := by
      calc (a * star W) * d = a * (star W * d) := by noncomm_ring
        _ = a * (d * star W) := by rw [← hcd (star W) (Or.inr (Or.inr (Or.inr rfl)))]
        _ = (a * d) * star W := by noncomm_ring
    have h_db : d * b = b * d := hcd b (Or.inr (Or.inr (Or.inr rfl)))
    calc (c * star W + d) * (a * Z + b) - (a * star W + b) * (c * Z + d)
        = (c * star W) * (a * Z) + (c * star W) * b + d * (a * Z) + d * b -
          ((a * star W) * (c * Z) + (a * star W) * d + b * (c * Z) + b * d) := by noncomm_ring
      _ = (a * star W) * (c * Z) + (b * c) * star W + (a * d) * Z + b * d -
          ((a * star W) * (c * Z) + (a * d) * star W + (b * c) * Z + b * d) := by
          rw [h_caZ, h_cbWs, h_daZ, h_db, h_adWs]; noncomm_ring
      _ = (a * d - b * c) * Z - (a * d - b * c) * star W := by noncomm_ring
      _ = 1 * Z - 1 * star W := by rw [h_det]
      _ = Z - star W := by noncomm_ring
  have h_diff_factor :
      (a * Z + b) * JZ_inv - star ((a * W + b) * JW_inv) =
      star JW_inv * (Z - star W) * JZ_inv := by
    rw [h_star_MW]
    calc (a * Z + b) * JZ_inv - star JW_inv * (a * star W + b)
        = star JW_inv * ((c * star W + d) * (a * Z + b)) * JZ_inv -
          star JW_inv * ((a * star W + b) * (c * Z + d)) * JZ_inv := by
            have h1 : (a * Z + b) * JZ_inv =
                star JW_inv * ((c * star W + d) * (a * Z + b)) * JZ_inv := by
              calc (a * Z + b) * JZ_inv
                  = 1 * ((a * Z + b) * JZ_inv) := (one_mul _).symm
                _ = (star JW_inv * (c * star W + d)) * ((a * Z + b) * JZ_inv) := by
                    rw [h_star_JW_right]
                _ = star JW_inv * ((c * star W + d) * (a * Z + b)) * JZ_inv := by noncomm_ring
            have h2 : star JW_inv * (a * star W + b) =
                star JW_inv * ((a * star W + b) * (c * Z + d)) * JZ_inv := by
              calc star JW_inv * (a * star W + b)
                  = (star JW_inv * (a * star W + b)) * 1 := (mul_one _).symm
                _ = (star JW_inv * (a * star W + b)) * ((c * Z + d) * JZ_inv) := by rw [hJZ_right]
                _ = star JW_inv * ((a * star W + b) * (c * Z + d)) * JZ_inv := by noncomm_ring
            rw [← h1, ← h2]
      _ = star JW_inv * ((c * star W + d) * (a * Z + b) -
                        (a * star W + b) * (c * Z + d)) * JZ_inv := by noncomm_ring
      _ = star JW_inv * (Z - star W) * JZ_inv := by rw [h_num]
  have h_right_inv :
      ((a * Z + b) * JZ_inv - star ((a * W + b) * JW_inv)) *
      ((c * Z + d) * K_ZW * star (c * W + d)) = 1 := by
    rw [h_diff_factor]
    calc (star JW_inv * (Z - star W) * JZ_inv) * ((c * Z + d) * K_ZW * star (c * W + d))
        = star JW_inv * (Z - star W) * (JZ_inv * (c * Z + d)) * K_ZW * star (c * W + d) := by
            noncomm_ring
      _ = star JW_inv * ((Z - star W) * K_ZW) * star (c * W + d) := by
            rw [hJZ_left]; noncomm_ring
      _ = star JW_inv * star (c * W + d) := by rw [hK_ZW]; noncomm_ring
      _ = star ((c * W + d) * JW_inv) := by rw [← star_mul]
      _ = star (1 : A) := by rw [hJW_right]
      _ = 1 := star_one A
  calc K_MZW = K_MZW * 1 := (mul_one K_MZW).symm
    _ = K_MZW * (((a * Z + b) * JZ_inv - star ((a * W + b) * JW_inv)) *
                 ((c * Z + d) * K_ZW * star (c * W + d))) := by rw [h_right_inv]
    _ = (K_MZW * ((a * Z + b) * JZ_inv - star ((a * W + b) * JW_inv))) *
        ((c * Z + d) * K_ZW * star (c * W + d)) := by noncomm_ring
    _ = 1 * ((c * Z + d) * K_ZW * star (c * W + d)) := by rw [hK_MZW]
    _ = (c * Z + d) * K_ZW * star (c * W + d) := one_mul _

end OperatorSiegelModular

-- ============================================================================
-- Section 2: Doubled-Real Hestenes–Krein Para-Kähler Forward/Backward Sheet Swap
-- ============================================================================

section DoubledRealParaKahler

variable {A : Type*} [Ring A]

def pkJ : Matrix (Fin 2) (Fin 2) A := !![0, -1; 1, 0]
def pkEta : Matrix (Fin 2) (Fin 2) A := !![1, 0; 0, -1]
def pkK : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, 0]
def pkFwd (half : A) : Matrix (Fin 2) (Fin 2) A := !![half, half; half, half]
def pkBwd (half : A) : Matrix (Fin 2) (Fin 2) A := !![half, -half; -half, half]

/-- Exact doubled-real para-Kähler triad relations on `Matrix (Fin 2) (Fin 2) A`. -/
theorem paraKahler_triad_relations :
    (pkJ : Matrix (Fin 2) (Fin 2) A) * pkJ = -1 ∧
    (pkEta : Matrix (Fin 2) (Fin 2) A) * pkEta = 1 ∧
    (pkJ : Matrix (Fin 2) (Fin 2) A) * pkEta + pkEta * pkJ = 0 ∧
    (pkJ : Matrix (Fin 2) (Fin 2) A) * pkEta = pkK ∧
    (pkK : Matrix (Fin 2) (Fin 2) A) * pkK = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pkJ, pkEta, pkK, Matrix.mul_apply, Fin.sum_univ_two]

/-- Forward/backward para-Kähler Peirce projectors and Lagrangian sheet swap on `Matrix (Fin 2) (Fin 2) A`. -/
theorem paraKahler_forward_backward_peirce_and_swap (half : A)
    (h_half : half + half = 1) :
    let Pf := pkFwd half
    let Pb := pkBwd half
    Pf * Pf = Pf ∧
    Pb * Pb = Pb ∧
    Pf * Pb = 0 ∧
    Pf + Pb = 1 ∧
    pkEta * Pf * pkEta = Pb ∧
    pkEta * Pb * pkEta = Pf ∧
    pkJ * Pf * (-pkJ) = Pb := by
  intro Pf Pb
  have h2h : half * half + half * half = half := by
    calc half * half + half * half = (half + half) * half := by noncomm_ring
      _ = 1 * half := by rw [h_half]
      _ = half := one_mul half
  have hneg : -(half * half) + -(half * half) = -half := by
    rw [← neg_add, h2h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, pkFwd, Matrix.mul_apply, Fin.sum_univ_two, h2h]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pb, pkBwd, Matrix.mul_apply, Fin.sum_univ_two, h2h, hneg]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, Pb, pkFwd, pkBwd, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, Pb, pkFwd, pkBwd, h_half]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, Pb, pkFwd, pkBwd, pkEta, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, Pb, pkFwd, pkBwd, pkEta, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pf, Pb, pkFwd, pkBwd, pkJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) A` over any nontrivial ring. -/
theorem paraKahler_matrix2_noncomm_witness [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end DoubledRealParaKahler

end InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler
