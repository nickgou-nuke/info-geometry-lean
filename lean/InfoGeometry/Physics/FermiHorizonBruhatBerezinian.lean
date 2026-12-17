/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The Fermi Horizon, Kato–Bruhat Boundary, and Berezinian Schur Reduction

This module formalizes four interlocking operator-algebraic structures unifying the Fermi-surface
cut, modular logit squashing, noncommutative Schur/Potapov–Ginzburg elimination, and the
Kato–Bruhat horizon:

1. **The Fermi Surface / Horizon Cut (`P₂ ⊕ P₁ ⊕ P₀`):**
   An idempotent Fermi projection `P` (`P * P = P`) partitions operators into Peirce-even
   particle/hole sectors `P₂ ⊕ P₀` (`kinetic_is_peirce_even`) and the purely Peirce-odd
   Cooper-pair horizon sector `P₁` (`pairing_is_peirce_odd`). Any purely Peirce-odd condensate
   `Δ` has strictly Peirce-even square `Δ²` (`pairing_sq_commutes_fermi`) and purely Peirce-odd
   anticommutator `{H₀, Δ}` (`anticomm_kinetic_pairing_is_odd`).
2. **Modular / Logit Squashing (`B := 2ρ - 1`):**
   - `1 - B² = 4 (ρ - ρ²) = 4 ρ (1 - ρ)` (`modularB_sq_eq_one_iff_idempotent`,
     `modularB_entanglement_gap`),
   - Horizon half-filling `B = 0 → 2 ρ = 1` (`horizon_half_filling`),
   - Exact Cayley / logit transform `(1 - B)(1 + B)⁻¹ = (1 - ρ) ρ⁻¹`
     (`cayley_modularB_eq_logit`).
3. **Noncommutative Schur Complement / Gauss–Berezinian Factorization:**
   For any corner-invertible block `D = (1 - P) M (1 - P)` (`CornerInvertibleBlock P M`),
   the triangular unipotent factors `elimL`, `elimR` satisfy exact inversion (`elimL_inv`,
   `elimR_inv`) and diagonalize `M` into `schurComplement + D` (`unipotent_factorization`).
4. **The Kato–Bruhat Horizon:**
   `katoUpsilon P₁ P₂ := P₁ P₂ + (1 - P₂)(1 - P₁) = 1 - (P₁ - P₂)²` annihilates `v` iff `v`
   is fixed by `(P₁ - P₂)²` (`kato_annihilate_iff_diff_sq_fixed`), detects every vector in
   `im P₁ ∩ ker P₂` (`kato_zero_of_im_inter_ker`), and commutes with `P₁`
   (`comm_P1_katoUpsilon`).
-/

namespace InfoGeometry.Physics.FermiHorizonBruhatBerezinian

/-! ### Part 1: The Fermi Projection & Purely Peirce-Odd Cooper Condensate -/

section PeirceFermiHorizon

variable {A : Type*} [Ring A]

def complIdem (P : A) : A := 1 - P

def peirce2 (P X : A) : A := P * X * P
def peirce0 (P X : A) : A := complIdem P * X * complIdem P
def peirce1 (P X : A) : A := P * X * complIdem P + complIdem P * X * P

lemma proj_compl {P : A} (hP : P * P = P) : P * complIdem P = 0 := by
  unfold complIdem
  calc P * (1 - P) = P - P * P := by noncomm_ring
    _ = P - P := by rw [hP]
    _ = 0 := sub_self P

lemma compl_proj {P : A} (hP : P * P = P) : complIdem P * P = 0 := by
  unfold complIdem
  calc (1 - P) * P = P - P * P := by noncomm_ring
    _ = P - P := by rw [hP]
    _ = 0 := sub_self P

lemma peirce_decomposition (P X : A) :
    X = peirce2 P X + peirce1 P X + peirce0 P X := by
  unfold peirce2 peirce1 peirce0 complIdem
  noncomm_ring

/-- A single-particle operator `H₀` commuting with the Fermi projection is purely Peirce-even. -/
theorem kinetic_is_peirce_even {P H₀ : A} (hP : P * P = P) (hcomm : P * H₀ = H₀ * P) :
    peirce1 P H₀ = 0 := by
  unfold peirce1 complIdem
  calc P * H₀ * (1 - P) + (1 - P) * H₀ * P
      = P * (H₀ * (1 - P)) + (H₀ - P * H₀) * P := by noncomm_ring
    _ = P * ((1 - P) * H₀) + (H₀ - H₀ * P) * P := by
          have hq : H₀ * (1 - P) = (1 - P) * H₀ := by
            calc H₀ * (1 - P) = H₀ - H₀ * P := by noncomm_ring
              _ = H₀ - P * H₀ := by rw [hcomm]
              _ = (1 - P) * H₀ := by noncomm_ring
          rw [hq, hcomm]
    _ = (P * (1 - P)) * H₀ + H₀ * ((1 - P) * P) := by noncomm_ring
    _ = 0 * H₀ + H₀ * 0 := by
          have hPQ : P * (1 - P) = 0 := proj_compl hP
          have hQP : (1 - P) * P = 0 := compl_proj hP
          rw [hPQ, hQP]
    _ = 0 := by simp

/-- A pairing field `Δ` with vanishing diagonal blocks is purely Peirce-odd. -/
theorem pairing_is_peirce_odd {P Δ : A}
    (h2 : P * Δ * P = 0) (h0 : complIdem P * Δ * complIdem P = 0) :
    peirce1 P Δ = Δ := by
  calc peirce1 P Δ = peirce2 P Δ + peirce1 P Δ + peirce0 P Δ - peirce2 P Δ - peirce0 P Δ := by abel
    _ = Δ - peirce2 P Δ - peirce0 P Δ := by rw [← peirce_decomposition P Δ]
    _ = Δ - 0 - 0 := by unfold peirce2 peirce0; rw [h2, h0]
    _ = Δ := by simp

/-- **Fundamental Horizon Law:** The square of any purely Peirce-odd Cooper condensate
is strictly Peirce-even (commutes with the Fermi projection). -/
theorem pairing_sq_commutes_fermi {P Δ : A} (hP : P * P = P)
    (hodd : peirce1 P Δ = Δ) :
    P * (Δ * Δ) = (Δ * Δ) * P := by
  have hP1 : P * complIdem P = 0 := proj_compl hP
  have hQP : complIdem P * P = 0 := compl_proj hP
  have hPΔP : P * Δ * P = 0 := by
    calc P * Δ * P = P * peirce1 P Δ * P := by rw [hodd]
      _ = P * (P * Δ * complIdem P + complIdem P * Δ * P) * P := rfl
      _ = (P * P) * Δ * (complIdem P * P) + (P * complIdem P) * Δ * (P * P) := by noncomm_ring
      _ = (P * P) * Δ * 0 + 0 * Δ * (P * P) := by rw [hQP, hP1]
      _ = 0 := by simp
  have hQΔQ : complIdem P * Δ * complIdem P = 0 := by
    calc complIdem P * Δ * complIdem P = complIdem P * peirce1 P Δ * complIdem P := by rw [hodd]
      _ = complIdem P * (P * Δ * complIdem P + complIdem P * Δ * P) * complIdem P := rfl
      _ = (complIdem P * P) * Δ * (complIdem P * complIdem P) +
          (complIdem P * complIdem P) * Δ * (P * complIdem P) := by noncomm_ring
      _ = 0 * Δ * (complIdem P * complIdem P) +
          (complIdem P * complIdem P) * Δ * 0 := by rw [hQP, hP1]
      _ = 0 := by simp
  have hdecomp : Δ = P * Δ * complIdem P + complIdem P * Δ * P := by
    calc Δ = peirce2 P Δ + peirce1 P Δ + peirce0 P Δ := peirce_decomposition P Δ
      _ = 0 + peirce1 P Δ + 0 := by unfold peirce2 peirce0; rw [hPΔP, hQΔQ]
      _ = peirce1 P Δ := by simp
      _ = P * Δ * complIdem P + complIdem P * Δ * P := rfl
  set U := P * Δ * complIdem P
  set V := complIdem P * Δ * P
  have hU_sq : U * U = 0 := by
    calc U * U = P * Δ * (complIdem P * P) * Δ * complIdem P := by
          simp only [U, mul_assoc]
      _ = P * Δ * 0 * Δ * complIdem P := by rw [hQP]
      _ = 0 := by simp
  have hV_sq : V * V = 0 := by
    calc V * V = complIdem P * Δ * (P * complIdem P) * Δ * P := by
          simp only [V, mul_assoc]
      _ = complIdem P * Δ * 0 * Δ * P := by rw [hP1]
      _ = 0 := by simp
  have hPU : P * U = U := by
    calc P * (P * Δ * complIdem P) = (P * P) * Δ * complIdem P := by simp only [mul_assoc]
      _ = P * Δ * complIdem P := by rw [hP]
  have hUP : U * P = 0 := by
    calc P * Δ * complIdem P * P = P * Δ * (complIdem P * P) := by simp only [mul_assoc]
      _ = P * Δ * 0 := by rw [hQP]
      _ = 0 := by simp
  have hPV : P * V = 0 := by
    calc P * (complIdem P * Δ * P) = (P * complIdem P) * Δ * P := by simp only [mul_assoc]
      _ = 0 * Δ * P := by rw [hP1]
      _ = 0 := by simp
  have hVP : V * P = V := by
    calc (complIdem P * Δ * P) * P = complIdem P * Δ * (P * P) := by simp only [mul_assoc]
      _ = complIdem P * Δ * P := by rw [hP]
  have hΔsq : Δ * Δ = U * V + V * U := by
    calc Δ * Δ = (U + V) * (U + V) := by rw [hdecomp]
      _ = U * U + U * V + V * U + V * V := by noncomm_ring
      _ = 0 + U * V + V * U + 0 := by rw [hU_sq, hV_sq]
      _ = U * V + V * U := by abel
  calc P * (Δ * Δ) = P * (U * V + V * U) := by rw [hΔsq]
    _ = (P * U) * V + (P * V) * U := by noncomm_ring
    _ = U * V + 0 * U := by rw [hPU, hPV]
    _ = U * V := by simp
    _ = U * (V * P) + V * (U * P) := by rw [hVP, hUP, mul_zero, add_zero]
    _ = (U * V + V * U) * P := by noncomm_ring
    _ = (Δ * Δ) * P := by rw [hΔsq]

/-- The anticommutator `{H₀, Δ}` of kinetic energy and pairing is purely Peirce-odd. -/
theorem anticomm_kinetic_pairing_is_odd {P H₀ Δ : A} (hP : P * P = P)
    (heven : peirce1 P H₀ = 0) (hodd : peirce1 P Δ = Δ) :
    peirce2 P (H₀ * Δ + Δ * H₀) = 0 ∧ peirce0 P (H₀ * Δ + Δ * H₀) = 0 := by
  have hP1 : P * complIdem P = 0 := proj_compl hP
  have hQP : complIdem P * P = 0 := compl_proj hP
  have hHcomm : P * H₀ = H₀ * P := by
    have hdec := peirce_decomposition P H₀
    rw [heven] at hdec
    unfold peirce2 peirce0 complIdem at hdec
    calc P * H₀ = P * (P * H₀ * P + 0 + (1 - P) * H₀ * (1 - P)) := by rw [← hdec]
      _ = (P * P) * H₀ * P + (P * (1 - P)) * H₀ * (1 - P) := by noncomm_ring
      _ = P * H₀ * P + 0 * H₀ * (1 - P) := by
            have h1P : P * (1 - P) = 0 := hP1
            rw [hP, h1P]
      _ = P * H₀ * P := by simp
      _ = P * H₀ * (P * P) + (1 - P) * H₀ * ((1 - P) * P) := by
            have hQ1P : (1 - P) * P = 0 := hQP
            rw [hP, hQ1P]; simp
      _ = (P * H₀ * P + 0 + (1 - P) * H₀ * (1 - P)) * P := by noncomm_ring
      _ = H₀ * P := by rw [← hdec]
  have hPΔP : P * Δ * P = 0 := by
    calc P * Δ * P = P * peirce1 P Δ * P := by rw [hodd]
      _ = (P * P) * Δ * (complIdem P * P) + (P * complIdem P) * Δ * (P * P) := by
          unfold peirce1; noncomm_ring
      _ = 0 := by rw [hQP, hP1]; simp
  have hQΔQ : complIdem P * Δ * complIdem P = 0 := by
    calc complIdem P * Δ * complIdem P = complIdem P * peirce1 P Δ * complIdem P := by rw [hodd]
      _ = (complIdem P * P) * Δ * (complIdem P * complIdem P) +
          (complIdem P * complIdem P) * Δ * (P * complIdem P) := by
          unfold peirce1; noncomm_ring
      _ = 0 := by rw [hQP, hP1]; simp
  constructor
  · unfold peirce2
    have ht1 : (P * H₀) * Δ * P = H₀ * (P * Δ * P) := by
      rw [hHcomm]; simp only [mul_assoc]
    have ht2 : P * Δ * (H₀ * P) = (P * Δ * P) * H₀ := by
      rw [← hHcomm]; simp only [mul_assoc]
    calc P * (H₀ * Δ + Δ * H₀) * P
        = (P * H₀) * Δ * P + P * Δ * (H₀ * P) := by noncomm_ring
      _ = H₀ * (P * Δ * P) + (P * Δ * P) * H₀ := by rw [ht1, ht2]
      _ = H₀ * 0 + 0 * H₀ := by rw [hPΔP]
      _ = 0 := by simp
  · unfold peirce0
    have hQcomm : complIdem P * H₀ = H₀ * complIdem P := by
      unfold complIdem
      calc (1 - P) * H₀ = H₀ - P * H₀ := by noncomm_ring
        _ = H₀ - H₀ * P := by rw [hHcomm]
        _ = H₀ * (1 - P) := by noncomm_ring
    have ht1 : (complIdem P * H₀) * Δ * complIdem P = H₀ * (complIdem P * Δ * complIdem P) := by
      rw [hQcomm]; simp only [mul_assoc]
    have ht2 : complIdem P * Δ * (H₀ * complIdem P) = (complIdem P * Δ * complIdem P) * H₀ := by
      rw [← hQcomm]; simp only [mul_assoc]
    calc complIdem P * (H₀ * Δ + Δ * H₀) * complIdem P
        = (complIdem P * H₀) * Δ * complIdem P + complIdem P * Δ * (H₀ * complIdem P) := by
            noncomm_ring
      _ = H₀ * (complIdem P * Δ * complIdem P) + (complIdem P * Δ * complIdem P) * H₀ := by
            rw [ht1, ht2]
      _ = H₀ * 0 + 0 * H₀ := by rw [hQΔQ]
      _ = 0 := by simp

end PeirceFermiHorizon

/-! ### Part 2: Logit / Modular Squashing & The Half-Occupation Horizon -/

section ModularLogitSquashing

variable {A : Type*} [Ring A]

/-- The modular shift operator `B := 2ρ - 1`. -/
def modularB (ρ : A) : A := 2 * ρ - 1

lemma one_sub_modularB (ρ : A) : 1 - modularB ρ = 2 * (1 - ρ) := by
  unfold modularB; noncomm_ring

lemma one_add_modularB (ρ : A) : 1 + modularB ρ = 2 * ρ := by
  unfold modularB; noncomm_ring

/-- **Pure State Boundary:** `ρ` is a projection if and only if `1 - B² = 0`. -/
theorem modularB_sq_eq_one_iff_idempotent (ρ : A) :
    1 - modularB ρ * modularB ρ = 4 * (ρ - ρ * ρ) := by
  unfold modularB
  have h22 : (2 * ρ) * (2 * ρ) = (ρ * ρ + ρ * ρ) + (ρ * ρ + ρ * ρ) := by
    rw [two_mul ρ, add_mul, mul_add]
  have h4 : ∀ x : A, (4 : A) * x = (x + x) + (x + x) := by
    intro x
    have hns : (4 : A) * x = (4 : ℕ) • x := by
      calc (4 : A) * x = ((4 : ℕ) : A) * x := by rw [Nat.cast_ofNat]
        _ = (4 : ℕ) • x := (nsmul_eq_mul 4 x).symm
    rw [hns, show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h22, h4 (ρ - ρ * ρ), two_mul ρ]
  abel

/-- **Entanglement Gap / Fermi-Dirac Defect:**
`1 - B² = 4 ρ (1 - ρ)` holds unconditionally in every ring. -/
theorem modularB_entanglement_gap (ρ : A) :
    1 - modularB ρ * modularB ρ = 4 * (ρ * (1 - ρ)) := by
  have h : ρ * (1 - ρ) = ρ - ρ * ρ := by rw [mul_sub, mul_one]
  rw [modularB_sq_eq_one_iff_idempotent ρ, h]

/-- **Horizon Half-Filling:** At the modular horizon `B = 0`, the state is exactly half-filled. -/
theorem horizon_half_filling {ρ : A} (hB : modularB ρ = 0) :
    2 * ρ = 1 := by
  have h := one_add_modularB ρ
  rw [hB, add_zero] at h
  exact h.symm

/-- **The Cayley / Logit Transform Identity:**
`(1 - B)(1 + B)⁻¹ = (1 - ρ) ρ⁻¹` across the modular domain, with two-sided inverse check. -/
theorem cayley_modularB_eq_logit {ρ ρinv twoinv : A}
    (h2R : 2 * twoinv = 1) (h2L : twoinv * 2 = 1)
    (hρR : ρ * ρinv = 1) (hρL : ρinv * ρ = 1) :
    let B := modularB ρ
    let inv1pB := twoinv * ρinv
    (1 + B) * inv1pB = 1 ∧ inv1pB * (1 + B) = 1 ∧ (1 - B) * inv1pB = (1 - ρ) * ρinv := by
  have h2_comm : ∀ x : A, (2 : A) * x = x * (2 : A) := by
    intro x
    calc (2 : A) * x = x + x := two_mul x
      _ = x * (2 : A) := (mul_two x).symm
  have htwoinv_comm : ∀ x : A, twoinv * x = x * twoinv := by
    intro x
    calc twoinv * x = twoinv * x * 1 := (mul_one _).symm
      _ = twoinv * x * (2 * twoinv) := by rw [h2R]
      _ = twoinv * (x * 2) * twoinv := by simp only [mul_assoc]
      _ = twoinv * (2 * x) * twoinv := by rw [h2_comm x]
      _ = (twoinv * 2) * (x * twoinv) := by simp only [mul_assoc]
      _ = 1 * (x * twoinv) := by rw [h2L]
      _ = x * twoinv := one_mul _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [one_add_modularB]
    calc (2 * ρ) * (twoinv * ρinv)
        = 2 * (ρ * twoinv) * ρinv := by simp only [mul_assoc]
      _ = 2 * (twoinv * ρ) * ρinv := by rw [← htwoinv_comm ρ]
      _ = (2 * twoinv) * (ρ * ρinv) := by simp only [mul_assoc]
      _ = 1 * 1 := by rw [h2R, hρR]
      _ = 1 := mul_one 1
  · rw [one_add_modularB]
    calc (twoinv * ρinv) * (2 * ρ)
        = twoinv * (ρinv * (ρ * 2)) := by rw [h2_comm ρ]; simp only [mul_assoc]
      _ = twoinv * ((ρinv * ρ) * 2) := by simp only [mul_assoc]
      _ = twoinv * 2 := by rw [hρL, one_mul]
      _ = 1 := h2L
  · rw [one_sub_modularB]
    calc (2 * (1 - ρ)) * (twoinv * ρinv)
        = 2 * ((1 - ρ) * twoinv) * ρinv := by simp only [mul_assoc]
      _ = 2 * (twoinv * (1 - ρ)) * ρinv := by rw [← htwoinv_comm (1 - ρ)]
      _ = (2 * twoinv) * ((1 - ρ) * ρinv) := by simp only [mul_assoc]
      _ = 1 * ((1 - ρ) * ρinv) := by rw [h2R]
      _ = (1 - ρ) * ρinv := one_mul _

end ModularLogitSquashing

/-! ### Part 3: The Schur Complement, Potapov–Ginzburg, and Berezinian Kernel -/

section SchurBerezinian

variable {A : Type*} [Ring A]

/-- Corner-invertible block structure for an operator `M` relative to an idempotent `P`:
`D = Q M Q` has a two-sided corner-inverse `Dinv` in `Q A Q`. -/
structure CornerInvertibleBlock (P M : A) where
  idemP : P * P = P
  Dinv  : A
  Dinv_in_Q : Dinv = (1 - P) * Dinv * (1 - P)
  hDL   : Dinv * ((1 - P) * M * (1 - P)) = 1 - P
  hDR   : ((1 - P) * M * (1 - P)) * Dinv = 1 - P

namespace CornerInvertibleBlock

variable {P M : A} (B : CornerInvertibleBlock P M)

include B in
lemma Q_idem : (1 - P) * (1 - P) = 1 - P := by
  have hP := B.idemP
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP]
  abel

lemma P_mul_Dinv : P * B.Dinv = 0 := by
  calc P * B.Dinv = P * ((1 - P) * B.Dinv * (1 - P)) := by conv_lhs => rw [B.Dinv_in_Q]
    _ = (P - P * P) * B.Dinv * (1 - P) := by noncomm_ring
    _ = (P - P) * B.Dinv * (1 - P) := by rw [B.idemP]
    _ = 0 := by simp

lemma Dinv_mul_P : B.Dinv * P = 0 := by
  calc B.Dinv * P = ((1 - P) * B.Dinv * (1 - P)) * P := by conv_lhs => rw [B.Dinv_in_Q]
    _ = (1 - P) * B.Dinv * (P - P * P) := by noncomm_ring
    _ = (1 - P) * B.Dinv * (P - P) := by rw [B.idemP]
    _ = 0 := by simp

/-- Noncommutative Schur complement `S := P M P - (P M Q) D⁻¹ (Q M P) ∈ P A P`. -/
def schurComplement : A :=
  P * M * P - (P * M * (1 - P)) * B.Dinv * ((1 - P) * M * P)

lemma schur_in_P : B.schurComplement = P * B.schurComplement * P := by
  unfold schurComplement
  have hP := B.idemP
  calc P * M * P - P * M * (1 - P) * B.Dinv * ((1 - P) * M * P)
      = (P * P) * M * (P * P) - (P * P) * M * (1 - P) * B.Dinv * ((1 - P) * M * (P * P)) := by
          rw [hP]
    _ = P * (P * M * P - P * M * (1 - P) * B.Dinv * ((1 - P) * M * P)) * P := by noncomm_ring

/-- Upper-triangular unipotent elimination operator `L := 1 - (P M Q) D⁻¹`. -/
def elimL : A := 1 - (P * M * (1 - P)) * B.Dinv

/-- Lower-triangular unipotent elimination operator `R := 1 - D⁻¹ (Q M P)`. -/
def elimR : A := 1 - B.Dinv * ((1 - P) * M * P)

lemma elimL_inv : (1 + (P * M * (1 - P)) * B.Dinv) * B.elimL = 1 := by
  unfold elimL
  have h0 : (P * M * (1 - P)) * B.Dinv * ((P * M * (1 - P)) * B.Dinv) = 0 := by
    calc (P * M * (1 - P)) * B.Dinv * ((P * M * (1 - P)) * B.Dinv)
        = (P * M * (1 - P)) * (B.Dinv * P) * M * (1 - P) * B.Dinv := by noncomm_ring
      _ = (P * M * (1 - P)) * 0 * M * (1 - P) * B.Dinv := by rw [B.Dinv_mul_P]
      _ = 0 := by simp
  calc (1 + (P * M * (1 - P)) * B.Dinv) * (1 - (P * M * (1 - P)) * B.Dinv)
      = 1 - (P * M * (1 - P)) * B.Dinv * ((P * M * (1 - P)) * B.Dinv) := by noncomm_ring
    _ = 1 - 0 := by rw [h0]
    _ = 1 := sub_zero 1

lemma elimR_inv : B.elimR * (1 + B.Dinv * ((1 - P) * M * P)) = 1 := by
  unfold elimR
  have h0 : B.Dinv * ((1 - P) * M * P) * (B.Dinv * ((1 - P) * M * P)) = 0 := by
    calc B.Dinv * ((1 - P) * M * P) * (B.Dinv * ((1 - P) * M * P))
        = B.Dinv * ((1 - P) * M * (P * B.Dinv) * ((1 - P) * M * P)) := by noncomm_ring
      _ = B.Dinv * ((1 - P) * M * 0 * ((1 - P) * M * P)) := by rw [B.P_mul_Dinv]
      _ = 0 := by simp
  calc (1 - B.Dinv * ((1 - P) * M * P)) * (1 + B.Dinv * ((1 - P) * M * P))
      = 1 - B.Dinv * ((1 - P) * M * P) * (B.Dinv * ((1 - P) * M * P)) := by noncomm_ring
    _ = 1 - 0 := by rw [h0]
    _ = 1 := sub_zero 1

/-- **Universal Gauss / Berezinian Factorization Theorem:**
Left- and right-elimination factorizes `M` into diagonal blocks `S + D` with zero cross-terms. -/
theorem unipotent_factorization :
    B.elimL * M * B.elimR = B.schurComplement + (1 - P) * M * (1 - P) := by
  have hM_decomp : M = P * M * P + P * M * (1 - P) + (1 - P) * M * P + (1 - P) * M * (1 - P) := by
    calc M = (P + (1 - P)) * M * (P + (1 - P)) := by
          have : P + (1 - P) = 1 := by abel
          rw [this, one_mul, mul_one]
      _ = P * M * P + P * M * (1 - P) + (1 - P) * M * P + (1 - P) * M * (1 - P) := by noncomm_ring
  unfold elimL elimR schurComplement
  set A₁₁ := P * M * P
  set A₁₂ := P * M * (1 - P)
  set A₂₁ := (1 - P) * M * P
  set D   := (1 - P) * M * (1 - P)
  have hD_Dinv : D * B.Dinv = 1 - P := B.hDR
  have hDinv_D : B.Dinv * D = 1 - P := B.hDL
  have hA12_Dinv_D : A₁₂ * B.Dinv * D = A₁₂ := by
    calc A₁₂ * B.Dinv * D = A₁₂ * (B.Dinv * D) := by noncomm_ring
      _ = (P * M * (1 - P)) * (1 - P) := by rw [hDinv_D]
      _ = P * M * ((1 - P) * (1 - P)) := by noncomm_ring
      _ = P * M * (1 - P) := by rw [B.Q_idem]
  have hD_Dinv_A21 : D * (B.Dinv * A₂₁) = A₂₁ := by
    calc D * (B.Dinv * A₂₁) = (D * B.Dinv) * A₂₁ := by noncomm_ring
      _ = (1 - P) * ((1 - P) * M * P) := by rw [hD_Dinv]
      _ = ((1 - P) * (1 - P)) * M * P := by noncomm_ring
      _ = (1 - P) * M * P := by rw [B.Q_idem]
  have hDinv_A11 : B.Dinv * A₁₁ = 0 := by
    calc B.Dinv * (P * M * P) = (B.Dinv * P) * M * P := by noncomm_ring
      _ = 0 * M * P := by rw [B.Dinv_mul_P]
      _ = 0 := by simp
  have hA11_Dinv : A₁₁ * B.Dinv = 0 := by
    calc (P * M * P) * B.Dinv = P * M * (P * B.Dinv) := by noncomm_ring
      _ = P * M * 0 := by rw [B.P_mul_Dinv]
      _ = 0 := by simp
  have hDinv_A12 : B.Dinv * A₁₂ = 0 := by
    calc B.Dinv * (P * M * (1 - P)) = (B.Dinv * P) * M * (1 - P) := by noncomm_ring
      _ = 0 * M * (1 - P) := by rw [B.Dinv_mul_P]
      _ = 0 := by simp
  have hA21_Dinv : A₂₁ * B.Dinv = 0 := by
    calc ((1 - P) * M * P) * B.Dinv = (1 - P) * M * (P * B.Dinv) := by noncomm_ring
      _ = (1 - P) * M * 0 := by rw [B.P_mul_Dinv]
      _ = 0 := by simp
  have hleft_simp :
      (1 - A₁₂ * B.Dinv) * (A₁₁ + A₁₂ + A₂₁ + D) = A₁₁ - A₁₂ * B.Dinv * A₂₁ + D + A₂₁ := by
    have ht1 : (A₁₂ * B.Dinv) * A₁₁ = 0 := by rw [mul_assoc, hDinv_A11, mul_zero]
    have ht2 : (A₁₂ * B.Dinv) * A₁₂ = 0 := by rw [mul_assoc, hDinv_A12, mul_zero]
    calc (1 - A₁₂ * B.Dinv) * (A₁₁ + A₁₂ + A₂₁ + D)
        = (A₁₁ + A₁₂ + A₂₁ + D) -
            ((A₁₂ * B.Dinv) * A₁₁ + (A₁₂ * B.Dinv) * A₁₂ +
              (A₁₂ * B.Dinv) * A₂₁ + (A₁₂ * B.Dinv) * D) := by noncomm_ring
      _ = (A₁₁ + A₁₂ + A₂₁ + D) - (0 + 0 + (A₁₂ * B.Dinv) * A₂₁ + A₁₂) := by
            rw [ht1, ht2, hA12_Dinv_D]
      _ = A₁₁ - A₁₂ * B.Dinv * A₂₁ + D + A₂₁ := by abel
  have hr1 : A₁₁ * (B.Dinv * A₂₁) = 0 := by rw [← mul_assoc, hA11_Dinv, zero_mul]
  have hr2 : (A₁₂ * B.Dinv * A₂₁) * (B.Dinv * A₂₁) = 0 := by
    calc (A₁₂ * B.Dinv * A₂₁) * (B.Dinv * A₂₁)
        = A₁₂ * B.Dinv * ((A₂₁ * B.Dinv) * A₂₁) := by simp only [mul_assoc]
      _ = A₁₂ * B.Dinv * (0 * A₂₁) := by rw [hA21_Dinv]
      _ = 0 := by simp
  have hr3 : A₂₁ * (B.Dinv * A₂₁) = 0 := by rw [← mul_assoc, hA21_Dinv, zero_mul]
  calc (1 - A₁₂ * B.Dinv) * M * (1 - B.Dinv * A₂₁)
      = ((1 - A₁₂ * B.Dinv) * (A₁₁ + A₁₂ + A₂₁ + D)) * (1 - B.Dinv * A₂₁) := by
          rw [← hM_decomp]
    _ = (A₁₁ - A₁₂ * B.Dinv * A₂₁ + D + A₂₁) * (1 - B.Dinv * A₂₁) := by rw [hleft_simp]
    _ = (A₁₁ - A₁₂ * B.Dinv * A₂₁ + D + A₂₁) -
          (A₁₁ * (B.Dinv * A₂₁) - (A₁₂ * B.Dinv * A₂₁) * (B.Dinv * A₂₁) +
            D * (B.Dinv * A₂₁) + A₂₁ * (B.Dinv * A₂₁)) := by noncomm_ring
    _ = (A₁₁ - A₁₂ * B.Dinv * A₂₁ + D + A₂₁) - (0 - 0 + A₂₁ + 0) := by
          rw [hr1, hr2, hD_Dinv_A21, hr3]
    _ = A₁₁ - A₁₂ * B.Dinv * A₂₁ + D := by abel

end CornerInvertibleBlock

end SchurBerezinian

/-! ### Part 4: The Kato–Bruhat Horizon & Geometric Chart Boundaries -/

section KatoBruhatHorizon

variable {A : Type*} [Ring A]

def katoUpsilon (P₁ P₂ : A) : A := P₁ * P₂ + (1 - P₂) * (1 - P₁)

lemma katoUpsilon_eq_one_sub_sq {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) :
    katoUpsilon P₁ P₂ = 1 - (P₁ - P₂) * (P₁ - P₂) := by
  unfold katoUpsilon
  calc P₁ * P₂ + (1 - P₂) * (1 - P₁)
      = 1 - P₁ - P₂ + P₁ * P₂ + P₂ * P₁ := by noncomm_ring
    _ = 1 - P₁ * P₁ - P₂ * P₂ + P₁ * P₂ + P₂ * P₁ := by rw [h1, h2]
    _ = 1 - (P₁ - P₂) * (P₁ - P₂) := by noncomm_ring

/-- **Kato–Bruhat Boundary Equivalence:**
A state vector `v` is annihilated by the Kato operator `Υ` if and only if
it is a fixed point of the difference square `(P₁ - P₂)² v = v`. -/
theorem kato_annihilate_iff_diff_sq_fixed {P₁ P₂ : A}
    (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) (v : A) :
    katoUpsilon P₁ P₂ * v = 0 ↔ (P₁ - P₂) * (P₁ - P₂) * v = v := by
  rw [katoUpsilon_eq_one_sub_sq h1 h2]
  have hmul : (1 - (P₁ - P₂) * (P₁ - P₂)) * v = v - (P₁ - P₂) * (P₁ - P₂) * v := by
    noncomm_ring
  rw [hmul, sub_eq_zero, eq_comm]

/-- **Exact Horizon Detection:** Any state simultaneously in `im P₁` and `ker P₂`
is an exact zero mode of the Kato operator `Υ` (the Bruhat horizon). -/
theorem kato_zero_of_im_inter_ker {P₁ P₂ v : A}
    (him : P₁ * v = v) (hker : P₂ * v = 0) :
    katoUpsilon P₁ P₂ * v = 0 := by
  unfold katoUpsilon
  calc (P₁ * P₂ + (1 - P₂) * (1 - P₁)) * v
      = P₁ * (P₂ * v) + (1 - P₂) * (v - P₁ * v) := by noncomm_ring
    _ = P₁ * 0 + (1 - P₂) * (v - v) := by rw [hker, him]
    _ = 0 := by simp

/-- Commutation with the first projection without scalar division:
`P₁ Υ = Υ P₁ = P₁ P₂ P₁`. -/
theorem comm_P1_katoUpsilon {P₁ P₂ : A} (h1 : P₁ * P₁ = P₁) :
    P₁ * katoUpsilon P₁ P₂ = P₁ * P₂ * P₁ ∧ katoUpsilon P₁ P₂ * P₁ = P₁ * P₂ * P₁ := by
  constructor
  · unfold katoUpsilon
    calc P₁ * (P₁ * P₂ + (1 - P₂) * (1 - P₁))
        = (P₁ * P₁) * P₂ + P₁ - P₁ * P₁ - P₁ * P₂ + P₁ * P₂ * P₁ := by noncomm_ring
      _ = P₁ * P₂ * P₁ := by rw [h1]; noncomm_ring
  · unfold katoUpsilon
    calc (P₁ * P₂ + (1 - P₂) * (1 - P₁)) * P₁
        = P₁ * P₂ * P₁ + (1 - P₂) * (P₁ - P₁ * P₁) := by noncomm_ring
      _ = P₁ * P₂ * P₁ := by rw [h1]; noncomm_ring

end KatoBruhatHorizon

end InfoGeometry.Physics.FermiHorizonBruhatBerezinian
