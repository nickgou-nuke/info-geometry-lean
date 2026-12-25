/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Two-state Krein involution projections and Kato–Cayley operators

This module formalizes the finite-algebraic core of Appendix A.1–A.3 and
Section 2.6 of Jan Dereziński and Christian Gaß,
*Propagators in curved spacetimes from operator theory* (`arXiv:2409.03279v3`).
-/

namespace InfoGeometry.Krein.TwoStateInvolutionProjections

section PureRingHelpers

variable {A : Type*} [Ring A]

/-- The relative operator `K = S₂ * S₁` (eq. A.4). -/
def relOp (S₁ S₂ : A) : A := S₂ * S₁

theorem relOp_mul_rev {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    relOp S₁ S₂ * relOp S₂ S₁ = 1 := by
  dsimp [relOp]
  calc
    S₂ * S₁ * (S₁ * S₂) = S₂ * (S₁ * S₁) * S₂ := by noncomm_ring
    _ = S₂ * 1 * S₂ := by rw [h₁]
    _ = S₂ * S₂ := by noncomm_ring
    _ = 1 := h₂

theorem isUnit_relOp {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    IsUnit (relOp S₁ S₂) :=
  ⟨⟨relOp S₁ S₂, relOp S₂ S₁, relOp_mul_rev h₁ h₂, relOp_mul_rev h₂ h₁⟩, rfl⟩

theorem relOp_conj_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) :
    S₁ * relOp S₁ S₂ * S₁ = relOp S₂ S₁ := by
  dsimp [relOp]
  calc
    S₁ * (S₂ * S₁) * S₁ = S₁ * S₂ * (S₁ * S₁) := by noncomm_ring
    _ = S₁ * S₂ * 1 := by rw [h₁]
    _ = S₁ * S₂ := by noncomm_ring

theorem relOp_conj_right {S₁ S₂ : A} (h₂ : S₂ * S₂ = 1) :
    S₂ * relOp S₁ S₂ * S₂ = relOp S₂ S₁ := by
  dsimp [relOp]
  calc
    S₂ * (S₂ * S₁) * S₂ = (S₂ * S₂) * (S₁ * S₂) := by noncomm_ring
    _ = 1 * (S₁ * S₂) := by rw [h₂]
    _ = S₁ * S₂ := one_mul _

theorem one_add_relOp_comm {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁) = (1 + relOp S₂ S₁) * (1 + relOp S₁ S₂) := by
  have h1 : (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁) = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
    calc
      (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)
          = 1 + relOp S₁ S₂ + relOp S₂ S₁ + relOp S₁ S₂ * relOp S₂ S₁ := by noncomm_ring
      _ = 1 + relOp S₁ S₂ + relOp S₂ S₁ + 1 := by rw [relOp_mul_rev h₁ h₂]
      _ = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
            rw [← one_add_one_eq_two]; abel
  have h2 : (1 + relOp S₂ S₁) * (1 + relOp S₁ S₂) = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
    calc
      (1 + relOp S₂ S₁) * (1 + relOp S₁ S₂)
          = 1 + relOp S₂ S₁ + relOp S₁ S₂ + relOp S₂ S₁ * relOp S₁ S₂ := by noncomm_ring
      _ = 1 + relOp S₂ S₁ + relOp S₁ S₂ + 1 := by rw [relOp_mul_rev h₂ h₁]
      _ = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
            rw [← one_add_one_eq_two]; abel
  rw [h1, h2]

theorem one_add_relOp_rev_eq {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    1 + relOp S₂ S₁ = relOp S₂ S₁ * (1 + relOp S₁ S₂) := by
  calc
    1 + relOp S₂ S₁ = relOp S₂ S₁ * relOp S₁ S₂ + relOp S₂ S₁ := by
      rw [relOp_mul_rev h₂ h₁]
    _ = relOp S₂ S₁ * (1 + relOp S₁ S₂) := by noncomm_ring

private theorem isUnit_left_of_mul_comm_isUnit {x y : A} (hcomm : x * y = y * x)
    (hu : IsUnit (x * y)) : IsUnit x := by
  rcases hu with ⟨u, hu⟩
  refine ⟨⟨x, y * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc
      x * (y * ↑u⁻¹) = (x * y) * ↑u⁻¹ := (mul_assoc _ _ _).symm
      _ = (u : A) * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u
  · calc
      y * ↑u⁻¹ * x = y * (↑u⁻¹ * x) := mul_assoc _ _ _
      _ = y * (↑u⁻¹ * (x * ((u : A) * ↑u⁻¹))) := by rw [Units.mul_inv, mul_one]
      _ = y * (↑u⁻¹ * ((x * (x * y)) * ↑u⁻¹)) := by rw [← hu, mul_assoc]
      _ = y * (↑u⁻¹ * (((x * y) * x) * ↑u⁻¹)) := by
            have hx : x * (x * y) = (x * y) * x := by
              calc x * (x * y) = x * (y * x) := by rw [hcomm]
                _ = (x * y) * x := (mul_assoc x y x).symm
            rw [hx]
      _ = y * ((↑u⁻¹ * (u : A)) * (x * ↑u⁻¹)) := by
            rw [hu]
            simp only [mul_assoc]
      _ = (y * x) * ↑u⁻¹ := by rw [Units.inv_mul, one_mul, mul_assoc]
      _ = (x * y) * ↑u⁻¹ := by rw [hcomm]
      _ = (u : A) * ↑u⁻¹ := by rw [← hu]
      _ = 1 := Units.mul_inv u

private theorem comm_unit_inv {x y : A} (hy : IsUnit y) (hxy : y * x = x * y) :
    (↑(hy.unit⁻¹) : A) * x = x * (↑(hy.unit⁻¹) : A) := by
  have hy_eq : (hy.unit : A) = y := hy.unit_spec
  calc
    (↑(hy.unit⁻¹) : A) * x
        = (↑(hy.unit⁻¹) : A) * (x * ((hy.unit : A) * (↑(hy.unit⁻¹) : A))) := by
          rw [Units.mul_inv, mul_one]
    _ = (↑(hy.unit⁻¹) : A) * ((x * y) * (↑(hy.unit⁻¹) : A)) := by
          rw [hy_eq, mul_assoc]
    _ = (↑(hy.unit⁻¹) : A) * ((y * x) * (↑(hy.unit⁻¹) : A)) := by
          rw [hxy]
    _ = ((↑(hy.unit⁻¹) : A) * (hy.unit : A)) * (x * (↑(hy.unit⁻¹) : A)) := by
          rw [hy_eq]; noncomm_ring
    _ = x * (↑(hy.unit⁻¹) : A) := by
          rw [Units.inv_mul, one_mul]

end PureRingHelpers

section RingCore

variable {A : Type*} [Ring A] [Invertible (2 : A)]

omit [Invertible (2 : A)] in
theorem two_comm (x : A) : (2 : A) * x = x * (2 : A) := by
  rw [← one_add_one_eq_two]
  noncomm_ring

theorem invOf_two_comm (x : A) : ⅟(2 : A) * x = x * ⅟(2 : A) := by
  have h := congrArg (fun y => ⅟(2 : A) * y * ⅟(2 : A)) (two_comm x)
  simpa [mul_assoc, invOf_mul_self, mul_invOf_self] using h.symm

theorem two_mul_invOf_two : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self (2 : A)

theorem invOf_two_mul_two : ⅟(2 : A) * (2 : A) = 1 := invOf_mul_self (2 : A)

theorem isUnit_invOf_two_sq : IsUnit (⅟(2 : A) * ⅟(2 : A)) :=
  (isUnit_of_invertible (⅟(2 : A))).mul (isUnit_of_invertible (⅟(2 : A)))

/-! ### 1. Involutions and complementary projections (Appendix A.1) -/

/-- Positive spectral projection associated to an involution `S`: `(1 + S) / 2`. -/
def projPos (S : A) : A := ⅟(2 : A) * (1 + S)

/-- Negative spectral projection associated to an involution `S`: `(1 - S) / 2`. -/
def projNeg (S : A) : A := ⅟(2 : A) * (1 - S)

theorem projPos_add_projNeg (S : A) : projPos S + projNeg S = 1 := by
  dsimp [projPos, projNeg]
  rw [← mul_add]
  have h : (1 + S) + (1 - S) = (2 : A) := by
    rw [← one_add_one_eq_two]; abel
  rw [h, invOf_two_mul_two]

theorem projPos_sub_projNeg (S : A) : projPos S - projNeg S = S := by
  dsimp [projPos, projNeg]
  rw [← mul_sub]
  have h : (1 + S) - (1 - S) = (2 : A) * S := by
    rw [← one_add_one_eq_two]; noncomm_ring
  rw [h, ← mul_assoc, invOf_two_mul_two, one_mul]

theorem projPos_mul_projPos {S : A} (hS : S * S = 1) :
    projPos S * projPos S = projPos S := by
  dsimp [projPos]
  have hsq : (1 + S) * (1 + S) = (2 : A) * (1 + S) := by
    calc
      (1 + S) * (1 + S) = 1 + S + S + S * S := by noncomm_ring
      _ = 1 + S + S + 1 := by rw [hS]
      _ = (1 + 1) * (1 + S) := by noncomm_ring
      _ = (2 : A) * (1 + S) := by rw [one_add_one_eq_two]
  calc
    (⅟(2 : A) * (1 + S)) * (⅟(2 : A) * (1 + S))
        = ⅟(2 : A) * ((1 + S) * ⅟(2 : A)) * (1 + S) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + S)) * (1 + S) := by rw [invOf_two_comm (1 + S)]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 + S) * (1 + S))) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * ((2 : A) * (1 + S))) := by rw [hsq]
    _ = ⅟(2 : A) * ((⅟(2 : A) * (2 : A)) * (1 + S)) := by rw [← mul_assoc (⅟(2 : A)) (2 : A)]
    _ = ⅟(2 : A) * (1 + S) := by rw [invOf_two_mul_two, one_mul]

theorem projNeg_mul_projNeg {S : A} (hS : S * S = 1) :
    projNeg S * projNeg S = projNeg S := by
  dsimp [projNeg]
  have hsq : (1 - S) * (1 - S) = (2 : A) * (1 - S) := by
    calc
      (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
      _ = 1 - S - S + 1 := by rw [hS]
      _ = (1 + 1) * (1 - S) := by noncomm_ring
      _ = (2 : A) * (1 - S) := by rw [one_add_one_eq_two]
  calc
    (⅟(2 : A) * (1 - S)) * (⅟(2 : A) * (1 - S))
        = ⅟(2 : A) * ((1 - S) * ⅟(2 : A)) * (1 - S) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 - S)) * (1 - S) := by rw [invOf_two_comm (1 - S)]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 - S) * (1 - S))) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * ((2 : A) * (1 - S))) := by rw [hsq]
    _ = ⅟(2 : A) * ((⅟(2 : A) * (2 : A)) * (1 - S)) := by rw [← mul_assoc (⅟(2 : A)) (2 : A)]
    _ = ⅟(2 : A) * (1 - S) := by rw [invOf_two_mul_two, one_mul]

theorem projPos_mul_projNeg {S : A} (hS : S * S = 1) :
    projPos S * projNeg S = 0 := by
  dsimp [projPos, projNeg]
  have hprod : (1 + S) * (1 - S) = 0 := by
    calc
      (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
      _ = 1 - 1 := by rw [hS]
      _ = 0 := sub_self 1
  calc
    (⅟(2 : A) * (1 + S)) * (⅟(2 : A) * (1 - S))
        = ⅟(2 : A) * ((1 + S) * ⅟(2 : A)) * (1 - S) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + S)) * (1 - S) := by rw [invOf_two_comm (1 + S)]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 + S) * (1 - S))) := by noncomm_ring
    _ = 0 := by rw [hprod, mul_zero, mul_zero]

theorem projNeg_mul_projPos {S : A} (hS : S * S = 1) :
    projNeg S * projPos S = 0 := by
  dsimp [projNeg, projPos]
  have hprod : (1 - S) * (1 + S) = 0 := by
    calc
      (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
      _ = 1 - 1 := by rw [hS]
      _ = 0 := sub_self 1
  calc
    (⅟(2 : A) * (1 - S)) * (⅟(2 : A) * (1 + S))
        = ⅟(2 : A) * ((1 - S) * ⅟(2 : A)) * (1 + S) := by noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 - S)) * (1 + S) := by rw [invOf_two_comm (1 - S)]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((1 - S) * (1 + S))) := by noncomm_ring
    _ = 0 := by rw [hprod, mul_zero, mul_zero]

theorem S_mul_projPos {S : A} (hS : S * S = 1) : S * projPos S = projPos S := by
  dsimp [projPos]
  rw [← mul_assoc, ← invOf_two_comm S, mul_assoc]
  have h : S * (1 + S) = 1 + S := by
    calc
      S * (1 + S) = S + S * S := by noncomm_ring
      _ = S + 1 := by rw [hS]
      _ = 1 + S := add_comm S 1
  rw [h]

theorem projPos_mul_S {S : A} (hS : S * S = 1) : projPos S * S = projPos S := by
  dsimp [projPos]
  rw [mul_assoc]
  have h : (1 + S) * S = 1 + S := by
    calc
      (1 + S) * S = S + S * S := by noncomm_ring
      _ = S + 1 := by rw [hS]
      _ = 1 + S := add_comm S 1
  rw [h]

theorem S_mul_projNeg {S : A} (hS : S * S = 1) : S * projNeg S = -projNeg S := by
  dsimp [projNeg]
  rw [← mul_assoc, ← invOf_two_comm S, mul_assoc]
  have h : S * (1 - S) = -(1 - S) := by
    calc
      S * (1 - S) = S - S * S := by noncomm_ring
      _ = S - 1 := by rw [hS]
      _ = -(1 - S) := by abel
  rw [h, mul_neg]

theorem projNeg_mul_S {S : A} (hS : S * S = 1) : projNeg S * S = -projNeg S := by
  dsimp [projNeg]
  rw [mul_assoc]
  have h : (1 - S) * S = -(1 - S) := by
    calc
      (1 - S) * S = S - S * S := by noncomm_ring
      _ = S - 1 := by rw [hS]
      _ = -(1 - S) := by abel
  rw [h, mul_neg]

/-! ### 2. Kato operator `Υ` (Appendix A.2–A.3) -/

/-- Kato's symmetric operator `Υ = (S₁ + S₂)^2 / 4` (eq. A.2). -/
def upsilon (S₁ S₂ : A) : A := ⅟(2 : A) * ⅟(2 : A) * ((S₁ + S₂) * (S₁ + S₂))

theorem upsilon_symm (S₁ S₂ : A) : upsilon S₁ S₂ = upsilon S₂ S₁ := by
  simp only [upsilon, add_comm]

theorem upsilon_self {S : A} (hS : S * S = 1) : upsilon S S = 1 := by
  dsimp [upsilon]
  have hsq : (S + S) * (S + S) = (2 : A) * (2 : A) := by
    calc
      (S + S) * (S + S) = ((1 + 1) * (1 + 1)) * (S * S) := by noncomm_ring
      _ = ((1 + 1) * (1 + 1)) * 1 := by rw [hS]
      _ = (2 : A) * (2 : A) := by rw [one_add_one_eq_two, mul_one]
  rw [hsq, ← mul_assoc, mul_assoc (⅟(2 : A)) (⅟(2 : A)) (2 : A), invOf_two_mul_two, mul_one,
    invOf_two_mul_two]

theorem upsilon_eq_two_add_relOp {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ = ⅟(2 : A) * ⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁) := by
  dsimp [upsilon, relOp]
  have h : (S₁ + S₂) * (S₁ + S₂) = 2 + S₂ * S₁ + S₁ * S₂ := by
    calc
      (S₁ + S₂) * (S₁ + S₂) = S₁ * S₁ + S₁ * S₂ + S₂ * S₁ + S₂ * S₂ := by noncomm_ring
      _ = 1 + S₁ * S₂ + S₂ * S₁ + 1 := by rw [h₁, h₂]
      _ = 2 + S₂ * S₁ + S₁ * S₂ := by rw [← one_add_one_eq_two]; abel
  rw [h]

theorem upsilon_eq_relOp {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ = ⅟(2 : A) * ⅟(2 : A) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) := by
  rw [upsilon_eq_two_add_relOp h₁ h₂]
  have h : (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁) = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
    calc
      (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)
          = 1 + relOp S₁ S₂ + relOp S₂ S₁ + relOp S₁ S₂ * relOp S₂ S₁ := by noncomm_ring
      _ = 1 + relOp S₁ S₂ + relOp S₂ S₁ + 1 := by rw [relOp_mul_rev h₁ h₂]
      _ = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by rw [← one_add_one_eq_two]; abel
  rw [h]

theorem upsilon_comm_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * S₁ = S₁ * upsilon S₁ S₂ := by
  rw [upsilon_eq_two_add_relOp h₁ h₂]
  have hcomm : (2 + relOp S₁ S₂ + relOp S₂ S₁) * S₁ =
      S₁ * (2 + relOp S₁ S₂ + relOp S₂ S₁) := by
    dsimp [relOp]
    calc
      (2 + S₂ * S₁ + S₁ * S₂) * S₁
          = 2 * S₁ + S₂ * (S₁ * S₁) + S₁ * S₂ * S₁ := by noncomm_ring
      _ = 2 * S₁ + S₂ * 1 + S₁ * S₂ * S₁ := by rw [h₁]
      _ = S₁ * 2 + S₁ * (S₂ * S₁) + (S₁ * S₁) * S₂ := by
          rw [h₁, ← one_add_one_eq_two]; noncomm_ring
      _ = S₁ * (2 + S₂ * S₁ + S₁ * S₂) := by noncomm_ring
  calc
    ⅟(2 : A) * ⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁) * S₁
        = ⅟(2 : A) * ⅟(2 : A) * ((2 + relOp S₁ S₂ + relOp S₂ S₁) * S₁) := by rw [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (S₁ * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by rw [hcomm]
    _ = ⅟(2 : A) * (⅟(2 : A) * (S₁ * (2 + relOp S₁ S₂ + relOp S₂ S₁))) := by
          rw [mul_assoc]
    _ = ⅟(2 : A) * ((⅟(2 : A) * S₁) * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by
          rw [← mul_assoc (⅟(2 : A)) S₁]
    _ = ⅟(2 : A) * ((S₁ * ⅟(2 : A)) * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by
          rw [invOf_two_comm S₁]
    _ = (⅟(2 : A) * S₁) * (⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by
          rw [mul_assoc S₁ (⅟(2 : A)), ← mul_assoc (⅟(2 : A))]
    _ = (S₁ * ⅟(2 : A)) * (⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by
          rw [invOf_two_comm S₁]
    _ = S₁ * (⅟(2 : A) * ⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁)) := by
          rw [mul_assoc S₁, ← mul_assoc (⅟(2 : A)) (⅟(2 : A))]

theorem upsilon_comm_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * S₂ = S₂ * upsilon S₁ S₂ := by
  rw [upsilon_symm]
  exact upsilon_comm_left h₂ h₁

theorem upsilon_comm_projPos_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * projPos S₁ = projPos S₁ * upsilon S₁ S₂ := by
  dsimp [projPos]
  calc
    upsilon S₁ S₂ * (⅟(2 : A) * (1 + S₁))
        = (upsilon S₁ S₂ * ⅟(2 : A)) * (1 + S₁) := by rw [← mul_assoc]
    _ = (⅟(2 : A) * upsilon S₁ S₂) * (1 + S₁) := by rw [← invOf_two_comm]
    _ = ⅟(2 : A) * (upsilon S₁ S₂ + upsilon S₁ S₂ * S₁) := by noncomm_ring
    _ = ⅟(2 : A) * (upsilon S₁ S₂ + S₁ * upsilon S₁ S₂) := by rw [upsilon_comm_left h₁ h₂]
    _ = ⅟(2 : A) * (1 + S₁) * upsilon S₁ S₂ := by noncomm_ring

theorem upsilon_comm_projNeg_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * projNeg S₁ = projNeg S₁ * upsilon S₁ S₂ := by
  have hsub : upsilon S₁ S₂ * (1 - projPos S₁) = (1 - projPos S₁) * upsilon S₁ S₂ := by
    calc
      upsilon S₁ S₂ * (1 - projPos S₁)
          = upsilon S₁ S₂ - upsilon S₁ S₂ * projPos S₁ := by noncomm_ring
      _ = upsilon S₁ S₂ - projPos S₁ * upsilon S₁ S₂ := by
          rw [upsilon_comm_projPos_left h₁ h₂]
      _ = (1 - projPos S₁) * upsilon S₁ S₂ := by noncomm_ring
  have hneg : projNeg S₁ = 1 - projPos S₁ := by
    rw [← projPos_add_projNeg S₁]; abel
  rw [hneg]
  exact hsub

theorem upsilon_comm_projPos_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * projPos S₂ = projPos S₂ * upsilon S₁ S₂ := by
  rw [upsilon_symm]
  exact upsilon_comm_projPos_left h₂ h₁

theorem upsilon_comm_projNeg_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ * projNeg S₂ = projNeg S₂ * upsilon S₁ S₂ := by
  rw [upsilon_symm]
  exact upsilon_comm_projNeg_left h₂ h₁

/-- Eq. (A.3): `Υ = (Π₁⁺ + Π₂⁻)(Π₂⁺ + Π₁⁻)`. -/
theorem upsilon_factor {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ = (projPos S₁ + projNeg S₂) * (projPos S₂ + projNeg S₁) := by
  dsimp [projPos, projNeg]
  have hsum1 : ⅟(2 : A) * (1 + S₁) + ⅟(2 : A) * (1 - S₂) = ⅟(2 : A) * (2 + S₁ - S₂) := by
    rw [← mul_add]
    congr 1
    rw [← one_add_one_eq_two]
    abel
  have hsum2 : ⅟(2 : A) * (1 + S₂) + ⅟(2 : A) * (1 - S₁) = ⅟(2 : A) * (2 - S₁ + S₂) := by
    rw [← mul_add]
    congr 1
    rw [← one_add_one_eq_two]
    abel
  have hprod : (2 + S₁ - S₂) * (2 - S₁ + S₂) = 2 + relOp S₁ S₂ + relOp S₂ S₁ := by
    dsimp [relOp]
    calc
      (2 + S₁ - S₂) * (2 - S₁ + S₂)
          = (1 + 1 + S₁ - S₂) * (1 + 1 - S₁ + S₂) := by rw [one_add_one_eq_two]
      _ = 2 + 2 - S₁ * S₁ + S₁ * S₂ + S₂ * S₁ - S₂ * S₂ := by
          rw [← one_add_one_eq_two]; noncomm_ring
      _ = 2 + 2 - 1 + S₁ * S₂ + S₂ * S₁ - 1 := by rw [h₁, h₂]
      _ = 2 + S₂ * S₁ + S₁ * S₂ := by rw [← one_add_one_eq_two]; abel
  rw [hsum1, hsum2, upsilon_eq_two_add_relOp h₁ h₂]
  calc
    ⅟(2 : A) * ⅟(2 : A) * (2 + relOp S₁ S₂ + relOp S₂ S₁)
        = ⅟(2 : A) * ⅟(2 : A) * ((2 + S₁ - S₂) * (2 - S₁ + S₂)) := by rw [hprod]
    _ = ⅟(2 : A) * (⅟(2 : A) * ((2 + S₁ - S₂) * (2 - S₁ + S₂))) := by
          rw [mul_assoc (⅟(2 : A))]
    _ = ⅟(2 : A) * ((⅟(2 : A) * (2 + S₁ - S₂)) * (2 - S₁ + S₂)) := by
          rw [← mul_assoc (⅟(2 : A)) (2 + S₁ - S₂)]
    _ = ⅟(2 : A) * (((2 + S₁ - S₂) * ⅟(2 : A)) * (2 - S₁ + S₂)) := by
          rw [invOf_two_comm (2 + S₁ - S₂)]
    _ = (⅟(2 : A) * (2 + S₁ - S₂)) * (⅟(2 : A) * (2 - S₁ + S₂)) := by
          rw [mul_assoc (2 + S₁ - S₂), ← mul_assoc (⅟(2 : A))]

theorem upsilon_factor_comm {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    (projPos S₁ + projNeg S₂) * (projPos S₂ + projNeg S₁) =
      (projPos S₂ + projNeg S₁) * (projPos S₁ + projNeg S₂) := by
  rw [← upsilon_factor h₁ h₂, upsilon_symm, upsilon_factor h₂ h₁]

/-- Orthogonal-sector expansion `Υ = Π₁⁺ Π₂⁺ + Π₂⁻ Π₁⁻`. -/
theorem upsilon_eq_projPos_mul_projPos_add {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ = projPos S₁ * projPos S₂ + projNeg S₂ * projNeg S₁ := by
  rw [upsilon_factor h₁ h₂]
  calc
    (projPos S₁ + projNeg S₂) * (projPos S₂ + projNeg S₁)
        = projPos S₁ * projPos S₂ + projPos S₁ * projNeg S₁ +
          projNeg S₂ * projPos S₂ + projNeg S₂ * projNeg S₁ := by noncomm_ring
    _ = projPos S₁ * projPos S₂ + 0 + 0 + projNeg S₂ * projNeg S₁ := by
        rw [projPos_mul_projNeg h₁, projNeg_mul_projPos h₂]
    _ = projPos S₁ * projPos S₂ + projNeg S₂ * projNeg S₁ := by abel

theorem upsilon_eq_projPos_swap_mul_projPos_add {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    upsilon S₁ S₂ = projPos S₂ * projPos S₁ + projNeg S₁ * projNeg S₂ := by
  rw [upsilon_symm]
  exact upsilon_eq_projPos_mul_projPos_add h₂ h₁

/-- Prop. A.4: `Υ` is invertible iff `Π₁⁺ + Π₂⁻` and `Π₂⁺ + Π₁⁻` are both invertible. -/
theorem isUnit_upsilon_iff_sum_proj {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    IsUnit (upsilon S₁ S₂) ↔
      IsUnit (projPos S₁ + projNeg S₂) ∧ IsUnit (projPos S₂ + projNeg S₁) := by
  rw [upsilon_factor h₁ h₂]
  constructor
  · intro hu
    have hcomm := upsilon_factor_comm h₁ h₂
    refine ⟨isUnit_left_of_mul_comm_isUnit hcomm hu, ?_⟩
    rw [hcomm] at hu
    exact isUnit_left_of_mul_comm_isUnit hcomm.symm hu
  · rintro ⟨ha, hb⟩
    exact ha.mul hb

/-- Prop. A.8(i)⇔(ii): `Υ` is invertible iff `1 + K` is invertible. -/
theorem isUnit_upsilon_iff_one_add_relOp {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    IsUnit (upsilon S₁ S₂) ↔ IsUnit (1 + relOp S₁ S₂) := by
  have h2u : IsUnit (⅟(2 : A) * ⅟(2 : A)) := isUnit_invOf_two_sq
  constructor
  · intro hu
    have h4 : (2 : A) * (2 : A) * upsilon S₁ S₂ = (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁) := by
      rw [upsilon_eq_relOp h₁ h₂]
      calc
        (2 : A) * (2 : A) * (⅟(2 : A) * ⅟(2 : A) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)))
            = ((2 : A) * ((2 : A) * ⅟(2 : A)) * ⅟(2 : A)) *
                ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) := by
              rw [← mul_assoc ((2 : A) * (2 : A)) (⅟(2 : A) * ⅟(2 : A)),
                ← mul_assoc ((2 : A) * (2 : A)) (⅟(2 : A)),
                mul_assoc (2 : A) (2 : A) (⅟(2 : A))]
        _ = ((2 : A) * 1 * ⅟(2 : A)) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) := by
              rw [two_mul_invOf_two]
        _ = ((2 : A) * ⅟(2 : A)) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) := by rw [mul_one]
        _ = (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁) := by rw [two_mul_invOf_two, one_mul]
    have hprod : IsUnit ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) := by
      rw [← h4]
      exact ((isUnit_of_invertible (2 : A)).mul (isUnit_of_invertible (2 : A))).mul hu
    exact isUnit_left_of_mul_comm_isUnit (one_add_relOp_comm h₁ h₂) hprod
  · intro hK
    rw [upsilon_eq_relOp h₁ h₂]
    have hK' : IsUnit (1 + relOp S₂ S₁) := by
      rw [one_add_relOp_rev_eq h₁ h₂]
      exact (isUnit_relOp h₂ h₁).mul hK
    exact h2u.mul (hK.mul hK')

/-! ### 3. Two-state oblique projections `Λ₁₂⁽±⁾` (Prop. A.5, §2.6) -/

/-- Two-state positive oblique projection `Λ₁₂⁺ = Π₁⁺ Υ⁻¹ Π₂⁺` onto `Z₁⁺` along `Z₂⁻`. -/
noncomputable def lambdaPos (S₁ S₂ : A) (hΥ : IsUnit (upsilon S₁ S₂)) : A :=
  projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂

/-- Two-state negative oblique projection `Λ₁₂⁻ = Π₂⁻ Υ⁻¹ Π₁⁻` onto `Z₂⁻` along `Z₁⁺`. -/
noncomputable def lambdaNeg (S₁ S₂ : A) (hΥ : IsUnit (upsilon S₁ S₂)) : A :=
  projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁

theorem upsilonInv_comm_S_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * S₁ = S₁ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_left h₁ h₂)

theorem upsilonInv_comm_S_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * S₂ = S₂ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_right h₁ h₂)

theorem upsilonInv_comm_projPos_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * projPos S₁ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_projPos_left h₁ h₂)

theorem upsilonInv_comm_projNeg_left {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * projNeg S₁ = projNeg S₁ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_projNeg_left h₁ h₂)

theorem upsilonInv_comm_projPos_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * projPos S₂ = projPos S₂ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_projPos_right h₁ h₂)

theorem upsilonInv_comm_projNeg_right {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * projNeg S₂ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) :=
  comm_unit_inv hΥ (upsilon_comm_projNeg_right h₁ h₂)

private theorem projPos_swap_mul_projPos_mul {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    projPos S₂ * projPos S₁ * projPos S₂ = projPos S₂ * upsilon S₁ S₂ := by
  have hu := congrArg (fun x => projPos S₂ * x) (upsilon_eq_projPos_mul_projPos_add h₁ h₂)
  rw [mul_add, ← mul_assoc, ← mul_assoc, projPos_mul_projNeg h₂, zero_mul, add_zero] at hu
  exact hu.symm

private theorem projNeg_left_mul_projNeg_mul {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) :
    projNeg S₁ * projNeg S₂ * projNeg S₁ = projNeg S₁ * upsilon S₁ S₂ := by
  have hu := congrArg (fun x => projNeg S₁ * x) (upsilon_eq_projPos_mul_projPos_add h₁ h₂)
  rw [mul_add, ← mul_assoc, ← mul_assoc, projNeg_mul_projPos h₁, zero_mul, zero_add] at hu
  exact hu.symm

private theorem upsilon_mul_inv (hΥ : IsUnit (upsilon S₁ S₂)) :
    upsilon S₁ S₂ * (↑(hΥ.unit⁻¹) : A) = 1 := by
  simpa only [hΥ.unit_spec] using Units.mul_inv hΥ.unit

private theorem upsilon_inv_mul (hΥ : IsUnit (upsilon S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * upsilon S₁ S₂ = 1 := by
  simpa only [hΥ.unit_spec] using Units.inv_mul hΥ.unit

theorem lambdaPos_add_lambdaNeg {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ + lambdaNeg S₁ S₂ hΥ = 1 := by
  dsimp [lambdaPos, lambdaNeg]
  rw [← upsilonInv_comm_projPos_left h₁ h₂ hΥ, ← upsilonInv_comm_projNeg_right h₁ h₂ hΥ]
  rw [mul_assoc (↑(hΥ.unit⁻¹) : A), mul_assoc (↑(hΥ.unit⁻¹) : A), ← mul_add]
  rw [← upsilon_eq_projPos_mul_projPos_add h₁ h₂, upsilon_inv_mul hΥ]

theorem lambdaPos_idempotent {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ * lambdaPos S₁ S₂ hΥ = lambdaPos S₁ S₂ hΥ := by
  dsimp [lambdaPos]
  calc
    projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂ *
        (projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂)
        = projPos S₁ * (↑(hΥ.unit⁻¹) : A) *
            (projPos S₂ * projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂) := by noncomm_ring
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) *
          ((projPos S₂ * projPos S₁) * ((↑(hΥ.unit⁻¹) : A) * projPos S₂)) := by noncomm_ring
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) *
          ((projPos S₂ * projPos S₁) * (projPos S₂ * (↑(hΥ.unit⁻¹) : A))) := by
        rw [upsilonInv_comm_projPos_right h₁ h₂ hΥ]
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) * (projPos S₂ * projPos S₁ * projPos S₂) *
          (↑(hΥ.unit⁻¹) : A) := by noncomm_ring
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) * (projPos S₂ * upsilon S₁ S₂) *
          (↑(hΥ.unit⁻¹) : A) := by rw [projPos_swap_mul_projPos_mul h₁ h₂]
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂ *
          (upsilon S₁ S₂ * (↑(hΥ.unit⁻¹) : A)) := by noncomm_ring
    _ = projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂ := by rw [upsilon_mul_inv hΥ, mul_one]

theorem lambdaNeg_idempotent {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaNeg S₁ S₂ hΥ * lambdaNeg S₁ S₂ hΥ = lambdaNeg S₁ S₂ hΥ := by
  dsimp [lambdaNeg]
  calc
    projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁ *
        (projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁)
        = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) *
            ((projNeg S₁ * projNeg S₂) * ((↑(hΥ.unit⁻¹) : A) * projNeg S₁)) := by noncomm_ring
    _ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) *
          ((projNeg S₁ * projNeg S₂) * (projNeg S₁ * (↑(hΥ.unit⁻¹) : A))) := by
        rw [upsilonInv_comm_projNeg_left h₁ h₂ hΥ]
    _ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * (projNeg S₁ * projNeg S₂ * projNeg S₁) *
          (↑(hΥ.unit⁻¹) : A) := by noncomm_ring
    _ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * (projNeg S₁ * upsilon S₁ S₂) *
          (↑(hΥ.unit⁻¹) : A) := by rw [projNeg_left_mul_projNeg_mul h₁ h₂]
    _ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁ *
          (upsilon S₁ S₂ * (↑(hΥ.unit⁻¹) : A)) := by noncomm_ring
    _ = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁ := by rw [upsilon_mul_inv hΥ, mul_one]

theorem lambdaPos_mul_lambdaNeg {S₁ S₂ : A} (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ * lambdaNeg S₁ S₂ hΥ = 0 := by
  dsimp [lambdaPos, lambdaNeg]
  calc
    projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂ *
        (projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁)
        = projPos S₁ * (↑(hΥ.unit⁻¹) : A) * (projPos S₂ * projNeg S₂) *
            (↑(hΥ.unit⁻¹) : A) * projNeg S₁ := by noncomm_ring
    _ = 0 := by rw [projPos_mul_projNeg h₂]; simp

theorem lambdaNeg_mul_lambdaPos {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaNeg S₁ S₂ hΥ * lambdaPos S₁ S₂ hΥ = 0 := by
  dsimp [lambdaPos, lambdaNeg]
  calc
    projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * projNeg S₁ *
        (projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂)
        = projNeg S₂ * (↑(hΥ.unit⁻¹) : A) * (projNeg S₁ * projPos S₁) *
            (↑(hΥ.unit⁻¹) : A) * projPos S₂ := by noncomm_ring
    _ = 0 := by rw [projNeg_mul_projPos h₁]; simp

theorem projPos_mul_lambdaPos {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    projPos S₁ * lambdaPos S₁ S₂ hΥ = lambdaPos S₁ S₂ hΥ := by
  dsimp [lambdaPos]
  rw [← mul_assoc, ← mul_assoc, projPos_mul_projPos h₁]

theorem lambdaPos_mul_projPos {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ * projPos S₁ = projPos S₁ := by
  dsimp [lambdaPos]
  rw [← upsilonInv_comm_projPos_left h₁ h₂ hΥ, mul_assoc, mul_assoc]
  have h1 : projPos S₂ * projPos S₁ = upsilon S₁ S₂ - projNeg S₁ * projNeg S₂ := by
    rw [upsilon_eq_projPos_swap_mul_projPos_add h₁ h₂]; abel
  rw [h1]
  have hL : (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * upsilon S₁ S₂) = projPos S₁ := by
    rw [← upsilon_comm_projPos_left h₁ h₂, ← mul_assoc, upsilon_inv_mul hΥ, one_mul]
  have hR : (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * (projNeg S₁ * projNeg S₂)) = 0 := by
    rw [← mul_assoc (projPos S₁) (projNeg S₁), projPos_mul_projNeg h₁, zero_mul, mul_zero]
  calc
    (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * (upsilon S₁ S₂ - projNeg S₁ * projNeg S₂))
        = (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * upsilon S₁ S₂ -
            projPos S₁ * (projNeg S₁ * projNeg S₂)) := by rw [mul_sub]
    _ = (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * upsilon S₁ S₂) -
          (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * (projNeg S₁ * projNeg S₂)) := by rw [mul_sub]
    _ = projPos S₁ - 0 := by rw [hL, hR]
    _ = projPos S₁ := sub_zero _

theorem projNeg_mul_lambdaPos {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    projNeg S₁ * lambdaPos S₁ S₂ hΥ = 0 := by
  dsimp [lambdaPos]
  rw [← mul_assoc, ← mul_assoc, projNeg_mul_projPos h₁, zero_mul, zero_mul]

theorem lambdaPos_mul_projNeg_right {S₁ S₂ : A} (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ * projNeg S₂ = 0 := by
  dsimp [lambdaPos]
  rw [mul_assoc, projPos_mul_projNeg h₂, mul_zero]

theorem lambdaPos_self {S : A} (hS : S * S = 1) (hΥ : IsUnit (upsilon S S)) :
    lambdaPos S S hΥ = projPos S := by
  dsimp [lambdaPos]
  have hu1 : upsilon S S = 1 := upsilon_self hS
  have hinv : (↑(hΥ.unit⁻¹) : A) = 1 := by
    calc
      (↑(hΥ.unit⁻¹) : A) = 1 * (↑(hΥ.unit⁻¹) : A) := (one_mul _).symm
      _ = (↑hΥ.unit : A) * (↑(hΥ.unit⁻¹) : A) := by
            congr 1; exact (hΥ.unit_spec.trans hu1).symm
      _ = 1 := Units.mul_inv hΥ.unit
  rw [hinv, mul_one, projPos_mul_projPos hS]

theorem lambdaNeg_self {S : A} (hS : S * S = 1) (hΥ : IsUnit (upsilon S S)) :
    lambdaNeg S S hΥ = projNeg S := by
  dsimp [lambdaNeg]
  have hu1 : upsilon S S = 1 := upsilon_self hS
  have hinv : (↑(hΥ.unit⁻¹) : A) = 1 := by
    calc
      (↑(hΥ.unit⁻¹) : A) = 1 * (↑(hΥ.unit⁻¹) : A) := (one_mul _).symm
      _ = (↑hΥ.unit : A) * (↑(hΥ.unit⁻¹) : A) := by
            congr 1; exact (hΥ.unit_spec.trans hu1).symm
      _ = 1 := Units.mul_inv hΥ.unit
  rw [hinv, mul_one, projNeg_mul_projNeg hS]

/-! ### 4. Cayley transform and Peirce corners (Prop. A.8) -/

/-- The relative Cayley transform `c + d = (1 - K)(1 + K)⁻¹`. -/
noncomputable def cayleyRel (S₁ S₂ : A) (hK : IsUnit (1 + relOp S₁ S₂)) : A :=
  (1 - relOp S₁ S₂) * (↑(hK.unit⁻¹) : A)

/-- Upper-right angular operator `c = Π₁⁺ ((1 - K)/(1 + K)) Π₁⁻` (eq. A.6). -/
noncomputable def cornerC (S₁ S₂ : A) (hK : IsUnit (1 + relOp S₁ S₂)) : A :=
  projPos S₁ * cayleyRel S₁ S₂ hK * projNeg S₁

/-- Lower-left angular operator `d = Π₁⁻ ((1 - K)/(1 + K)) Π₁⁺` (eq. A.6). -/
noncomputable def cornerD (S₁ S₂ : A) (hK : IsUnit (1 + relOp S₁ S₂)) : A :=
  projNeg S₁ * cayleyRel S₁ S₂ hK * projPos S₁

omit [Invertible (2 : A)] in
theorem cayleyRel_self {S : A} (hS : S * S = 1) (hK : IsUnit (1 + relOp S S)) :
    cayleyRel S S hK = 0 := by
  dsimp [cayleyRel]
  have hr : (1 - relOp S S) = 0 := by
    have hss : relOp S S = 1 := hS
    rw [hss, sub_self]
  rw [hr, zero_mul]

omit [Invertible (2 : A)] in
private theorem one_add_relOp_mul_inv {S₁ S₂ : A} (hK : IsUnit (1 + relOp S₁ S₂)) :
    (1 + relOp S₁ S₂) * (↑(hK.unit⁻¹) : A) = 1 := by
  simpa only [hK.unit_spec] using Units.mul_inv hK.unit

omit [Invertible (2 : A)] in
private theorem one_sub_comm_one_add (x : A) :
    (1 - x) * (1 + x) = (1 + x) * (1 - x) := by
  noncomm_ring

omit [Invertible (2 : A)] in
theorem two_mul_inv_one_add_relOp {S₁ S₂ : A} (hK : IsUnit (1 + relOp S₁ S₂)) :
    (2 : A) * (↑(hK.unit⁻¹) : A) = 1 + cayleyRel S₁ S₂ hK := by
  dsimp [cayleyRel]
  have h : (2 : A) = (1 + relOp S₁ S₂) + (1 - relOp S₁ S₂) := by
    rw [← one_add_one_eq_two]; abel
  rw [h, add_mul, one_add_relOp_mul_inv hK]

/- Eq. (A.9): `S₁ * cayleyRel S₁ S₂ * S₁ = -cayleyRel S₁ S₂`. -/
omit [Invertible (2 : A)] in
theorem S_mul_cayleyRel_mul_S {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hK : IsUnit (1 + relOp S₁ S₂)) :
    S₁ * cayleyRel S₁ S₂ hK * S₁ = -cayleyRel S₁ S₂ hK := by
  have hunit : IsUnit (1 + relOp S₂ S₁) := by
    rw [one_add_relOp_rev_eq h₁ h₂]
    exact (isUnit_relOp h₂ h₁).mul hK
  have hconj_add : 1 + relOp S₂ S₁ = S₁ * (1 + relOp S₁ S₂) * S₁ := by
    calc
      1 + relOp S₂ S₁ = S₁ * S₁ + S₁ * relOp S₁ S₂ * S₁ := by
        rw [h₁, relOp_conj_left h₁]
      _ = S₁ * (1 + relOp S₁ S₂) * S₁ := by noncomm_ring
  have hconj_sub : 1 - relOp S₂ S₁ = S₁ * (1 - relOp S₁ S₂) * S₁ := by
    calc
      1 - relOp S₂ S₁ = S₁ * S₁ - S₁ * relOp S₁ S₂ * S₁ := by
        rw [h₁, relOp_conj_left h₁]
      _ = S₁ * (1 - relOp S₁ S₂) * S₁ := by noncomm_ring
  have hleft : (1 + relOp S₂ S₁) * (S₁ * cayleyRel S₁ S₂ hK * S₁) = 1 - relOp S₂ S₁ := by
    dsimp [cayleyRel]
    rw [hconj_add, hconj_sub]
    calc
      (S₁ * (1 + relOp S₁ S₂) * S₁) * (S₁ * ((1 - relOp S₁ S₂) * (↑(hK.unit⁻¹) : A)) * S₁)
          = S₁ * (1 + relOp S₁ S₂) * (S₁ * S₁) * (1 - relOp S₁ S₂) * (↑(hK.unit⁻¹) : A) * S₁ := by
            noncomm_ring
      _ = S₁ * ((1 + relOp S₁ S₂) * (1 - relOp S₁ S₂)) * (↑(hK.unit⁻¹) : A) * S₁ := by
            rw [h₁, mul_one]; noncomm_ring
      _ = S₁ * ((1 - relOp S₁ S₂) * (1 + relOp S₁ S₂)) * (↑(hK.unit⁻¹) : A) * S₁ := by
            rw [one_sub_comm_one_add]
      _ = S₁ * (1 - relOp S₁ S₂) * ((1 + relOp S₁ S₂) * (↑(hK.unit⁻¹) : A)) * S₁ := by
            noncomm_ring
      _ = S₁ * (1 - relOp S₁ S₂) * S₁ := by
            rw [one_add_relOp_mul_inv hK, mul_one]
  have hright : (1 + relOp S₂ S₁) * (-cayleyRel S₁ S₂ hK) = 1 - relOp S₂ S₁ := by
    dsimp [cayleyRel]
    rw [one_add_relOp_rev_eq h₁ h₂, mul_neg]
    calc
      -(relOp S₂ S₁ * (1 + relOp S₁ S₂) * ((1 - relOp S₁ S₂) * (↑(hK.unit⁻¹) : A)))
          = -(relOp S₂ S₁ * ((1 + relOp S₁ S₂) * (1 - relOp S₁ S₂)) * (↑(hK.unit⁻¹) : A)) := by
            noncomm_ring
      _ = -(relOp S₂ S₁ * ((1 - relOp S₁ S₂) * (1 + relOp S₁ S₂)) * (↑(hK.unit⁻¹) : A)) := by
            rw [one_sub_comm_one_add]
      _ = -(relOp S₂ S₁ * (1 - relOp S₁ S₂) * ((1 + relOp S₁ S₂) * (↑(hK.unit⁻¹) : A))) := by
            noncomm_ring
      _ = -(relOp S₂ S₁ * (1 - relOp S₁ S₂)) := by
            rw [one_add_relOp_mul_inv hK, mul_one]
      _ = -(relOp S₂ S₁ - relOp S₂ S₁ * relOp S₁ S₂) := by noncomm_ring
      _ = 1 - relOp S₂ S₁ := by
            rw [relOp_mul_rev h₂ h₁]; abel
  rcases hunit with ⟨u, hu⟩
  have heq : (u : A) * (S₁ * cayleyRel S₁ S₂ hK * S₁) = (u : A) * (-cayleyRel S₁ S₂ hK) := by
    rw [hu, hleft, hright]
  have hres := congrArg (fun x => (↑u⁻¹ : A) * x) heq
  simpa [← mul_assoc, Units.inv_mul] using hres

/-- Eq. (A.10a): `Π₁⁺ * cayleyRel S₁ S₂ * Π₁⁺ = 0`. -/
theorem projPos_mul_cayleyRel_mul_projPos {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) (hK : IsUnit (1 + relOp S₁ S₂)) :
    projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ = 0 := by
  have h1 : projPos S₁ * (S₁ * cayleyRel S₁ S₂ hK * S₁) * projPos S₁ =
      projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by
    calc
      projPos S₁ * (S₁ * cayleyRel S₁ S₂ hK * S₁) * projPos S₁
          = (projPos S₁ * S₁) * cayleyRel S₁ S₂ hK * (S₁ * projPos S₁) := by noncomm_ring
      _ = projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by
          rw [projPos_mul_S h₁, S_mul_projPos h₁]
  rw [S_mul_cayleyRel_mul_S h₁ h₂ hK] at h1
  have hsum : projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ +
      projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ = 0 := by
    calc
      projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ +
          projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁
          = (projPos S₁ * (-cayleyRel S₁ S₂ hK) * projPos S₁) +
              projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by rw [← h1]
      _ = -(projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁) +
              projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by noncomm_ring
      _ = 0 := neg_add_cancel _
  have h2 : (2 : A) * (projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁) = 0 := by
    calc
      (2 : A) * (projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁)
          = (1 + 1) * (projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁) := by
            rw [one_add_one_eq_two]
      _ = projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ +
            projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by noncomm_ring
      _ = 0 := hsum
  have hres := congrArg (fun x => ⅟(2 : A) * x) h2
  simpa [← mul_assoc, invOf_two_mul_two] using hres

/-- Eq. (A.10b): `Π₁⁻ * cayleyRel S₁ S₂ * Π₁⁻ = 0`. -/
theorem projNeg_mul_cayleyRel_mul_projNeg {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) (hK : IsUnit (1 + relOp S₁ S₂)) :
    projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ = 0 := by
  have h1 : projNeg S₁ * (S₁ * cayleyRel S₁ S₂ hK * S₁) * projNeg S₁ =
      projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by
    calc
      projNeg S₁ * (S₁ * cayleyRel S₁ S₂ hK * S₁) * projNeg S₁
          = (projNeg S₁ * S₁) * cayleyRel S₁ S₂ hK * (S₁ * projNeg S₁) := by noncomm_ring
      _ = (-projNeg S₁) * cayleyRel S₁ S₂ hK * (-projNeg S₁) := by
          rw [projNeg_mul_S h₁, S_mul_projNeg h₁]
      _ = projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by noncomm_ring
  rw [S_mul_cayleyRel_mul_S h₁ h₂ hK] at h1
  have hsum : projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
      projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ = 0 := by
    calc
      projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
          projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁
          = (projNeg S₁ * (-cayleyRel S₁ S₂ hK) * projNeg S₁) +
              projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by rw [← h1]
      _ = -(projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁) +
              projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by noncomm_ring
      _ = 0 := neg_add_cancel _
  have h2 : (2 : A) * (projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁) = 0 := by
    calc
      (2 : A) * (projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁)
          = (1 + 1) * (projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁) := by
            rw [one_add_one_eq_two]
      _ = projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
            projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by noncomm_ring
      _ = 0 := hsum
  have hres := congrArg (fun x => ⅟(2 : A) * x) h2
  simpa [← mul_assoc, invOf_two_mul_two] using hres

theorem cayleyRel_eq_cornerC_add_cornerD {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) (hK : IsUnit (1 + relOp S₁ S₂)) :
    cayleyRel S₁ S₂ hK = cornerC S₁ S₂ hK + cornerD S₁ S₂ hK := by
  dsimp [cornerC, cornerD]
  have hid : (projPos S₁ + projNeg S₁) * cayleyRel S₁ S₂ hK * (projPos S₁ + projNeg S₁) =
      cayleyRel S₁ S₂ hK := by
    rw [projPos_add_projNeg, one_mul, mul_one]
  conv_lhs => rw [← hid]
  calc
    (projPos S₁ + projNeg S₁) * cayleyRel S₁ S₂ hK * (projPos S₁ + projNeg S₁)
        = projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ +
          projPos S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
          projNeg S₁ * cayleyRel S₁ S₂ hK * projPos S₁ +
          projNeg S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ := by noncomm_ring
    _ = 0 + projPos S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
          projNeg S₁ * cayleyRel S₁ S₂ hK * projPos S₁ + 0 := by
        rw [projPos_mul_cayleyRel_mul_projPos h₁ h₂ hK,
          projNeg_mul_cayleyRel_mul_projNeg h₁ h₂ hK]
    _ = projPos S₁ * cayleyRel S₁ S₂ hK * projNeg S₁ +
          projNeg S₁ * cayleyRel S₁ S₂ hK * projPos S₁ := by abel

theorem projPos_mul_cayleyRel {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) (hK : IsUnit (1 + relOp S₁ S₂)) :
    projPos S₁ * cayleyRel S₁ S₂ hK = cornerC S₁ S₂ hK := by
  calc
    projPos S₁ * cayleyRel S₁ S₂ hK
        = projPos S₁ * cayleyRel S₁ S₂ hK * (projPos S₁ + projNeg S₁) := by
          rw [projPos_add_projNeg, mul_one]
    _ = projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ + cornerC S₁ S₂ hK := by
          dsimp [cornerC]; noncomm_ring
    _ = cornerC S₁ S₂ hK := by
          rw [projPos_mul_cayleyRel_mul_projPos h₁ h₂ hK, zero_add]

theorem cayleyRel_mul_projPos {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1) (hK : IsUnit (1 + relOp S₁ S₂)) :
    cayleyRel S₁ S₂ hK * projPos S₁ = cornerD S₁ S₂ hK := by
  calc
    cayleyRel S₁ S₂ hK * projPos S₁
        = (projPos S₁ + projNeg S₁) * cayleyRel S₁ S₂ hK * projPos S₁ := by
          rw [projPos_add_projNeg, one_mul]
    _ = projPos S₁ * cayleyRel S₁ S₂ hK * projPos S₁ + cornerD S₁ S₂ hK := by
          dsimp [cornerD]; noncomm_ring
    _ = cornerD S₁ S₂ hK := by
          rw [projPos_mul_cayleyRel_mul_projPos h₁ h₂ hK, zero_add]

private theorem projPos_mul_projPos_swap_eq {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) :
    projPos S₁ * projPos S₂ = ⅟(2 : A) * (projPos S₁ * (1 + relOp S₂ S₁)) := by
  dsimp [relOp]
  calc
    projPos S₁ * projPos S₂
        = projPos S₁ * (⅟(2 : A) * (1 + S₂)) := rfl
    _ = (projPos S₁ * ⅟(2 : A)) * (1 + S₂) := (mul_assoc _ _ _).symm
    _ = (⅟(2 : A) * projPos S₁) * (1 + S₂) := by rw [← invOf_two_comm (projPos S₁)]
    _ = ⅟(2 : A) * (projPos S₁ + projPos S₁ * S₂) := by noncomm_ring
    _ = ⅟(2 : A) * (projPos S₁ + (projPos S₁ * S₁) * S₂) := by rw [projPos_mul_S h₁]
    _ = ⅟(2 : A) * (projPos S₁ * (1 + S₁ * S₂)) := by noncomm_ring

private theorem projPos_swap_mul_projPos_eq {S₁ S₂ : A} (h₁ : S₁ * S₁ = 1) :
    projPos S₂ * projPos S₁ = ⅟(2 : A) * ((1 + relOp S₁ S₂) * projPos S₁) := by
  dsimp [relOp]
  calc
    projPos S₂ * projPos S₁
        = (⅟(2 : A) * (1 + S₂)) * projPos S₁ := rfl
    _ = ⅟(2 : A) * (projPos S₁ + S₂ * projPos S₁) := by noncomm_ring
    _ = ⅟(2 : A) * (projPos S₁ + S₂ * (S₁ * projPos S₁)) := by rw [S_mul_projPos h₁]
    _ = ⅟(2 : A) * ((1 + S₂ * S₁) * projPos S₁) := by noncomm_ring

private theorem one_add_relOp_rev_mul_upsilon_inv {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    (↑(hΥ.unit⁻¹) : A) * (1 + relOp S₂ S₁) = (2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A) := by
  have hinv : ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A)) = 1 := by
    rw [← mul_assoc, mul_assoc (⅟(2 : A)) (⅟(2 : A)) (2 : A),
      invOf_two_mul_two, mul_one, invOf_two_mul_two]
  have hΥ_eq : upsilon S₁ S₂ * ((2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A)) =
      1 + relOp S₂ S₁ := by
    rw [upsilon_eq_relOp h₁ h₂]
    calc
      ⅟(2 : A) * ⅟(2 : A) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) *
          ((2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A))
          = (⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A))) *
              (((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) * (↑(hK.unit⁻¹) : A)) := by
            set P := (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)
            have hP2 : P * ((2 : A) * (2 : A)) = ((2 : A) * (2 : A)) * P := by
              calc P * ((2 : A) * (2 : A)) = (P * (2 : A)) * (2 : A) := (mul_assoc _ _ _).symm
                _ = ((2 : A) * P) * (2 : A) := by rw [two_comm P]
                _ = (2 : A) * (P * (2 : A)) := mul_assoc _ _ _
                _ = (2 : A) * ((2 : A) * P) := by rw [two_comm P]
                _ = ((2 : A) * (2 : A)) * P := (mul_assoc _ _ _).symm
            calc ⅟(2 : A) * ⅟(2 : A) * P * ((2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A))
                = (⅟(2 : A) * ⅟(2 : A) * (P * ((2 : A) * (2 : A)))) * (↑(hK.unit⁻¹) : A) := by
                    simp only [mul_assoc]
              _ = (⅟(2 : A) * ⅟(2 : A) * (((2 : A) * (2 : A)) * P)) * (↑(hK.unit⁻¹) : A) := by
                    rw [hP2]
              _ = (⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A))) * (P * (↑(hK.unit⁻¹) : A)) := by
                    simp only [mul_assoc]
      _ = (⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A))) *
            (((1 + relOp S₂ S₁) * (1 + relOp S₁ S₂)) * (↑(hK.unit⁻¹) : A)) := by
          rw [one_add_relOp_comm h₁ h₂]
      _ = 1 * ((1 + relOp S₂ S₁) * ((1 + relOp S₁ S₂) * (↑(hK.unit⁻¹) : A))) := by
          rw [hinv, mul_assoc (1 + relOp S₂ S₁)]
      _ = 1 + relOp S₂ S₁ := by rw [one_mul, one_add_relOp_mul_inv hK, mul_one]
  have h1 := congrArg (fun x => (↑(hΥ.unit⁻¹) : A) * x) hΥ_eq
  rw [← mul_assoc, upsilon_inv_mul hΥ, one_mul] at h1
  exact h1.symm

/-- Prop. A.8 (eq. A.7c): `Λ₁₂⁺ = Π₁⁺ + c`. -/
theorem lambdaPos_eq_projPos_add_cornerC {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ = projPos S₁ + cornerC S₁ S₂ hK := by
  dsimp [lambdaPos]
  calc
    projPos S₁ * (↑(hΥ.unit⁻¹) : A) * projPos S₂
        = (↑(hΥ.unit⁻¹) : A) * projPos S₁ * projPos S₂ := by
          rw [← upsilonInv_comm_projPos_left h₁ h₂ hΥ]
    _ = (↑(hΥ.unit⁻¹) : A) * (projPos S₁ * projPos S₂) := mul_assoc _ _ _
    _ = (↑(hΥ.unit⁻¹) : A) * (⅟(2 : A) * (projPos S₁ * (1 + relOp S₂ S₁))) := by
          rw [projPos_mul_projPos_swap_eq h₁]
    _ = (⅟(2 : A) * (↑(hΥ.unit⁻¹) : A)) * (projPos S₁ * (1 + relOp S₂ S₁)) := by
          rw [← mul_assoc, ← invOf_two_comm (↑(hΥ.unit⁻¹) : A)]
    _ = ⅟(2 : A) * (projPos S₁ * ((↑(hΥ.unit⁻¹) : A) * (1 + relOp S₂ S₁))) := by
          rw [mul_assoc (⅟(2 : A)), ← mul_assoc (↑(hΥ.unit⁻¹) : A),
            upsilonInv_comm_projPos_left h₁ h₂ hΥ, mul_assoc (projPos S₁)]
    _ = ⅟(2 : A) * (projPos S₁ * ((2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A))) := by
          rw [one_add_relOp_rev_mul_upsilon_inv h₁ h₂ hΥ hK]
    _ = ⅟(2 : A) * ((2 : A) * (projPos S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A)))) := by
          congr 1
          calc projPos S₁ * ((2 : A) * (2 : A) * (↑(hK.unit⁻¹) : A))
              = projPos S₁ * ((2 : A) * ((2 : A) * (↑(hK.unit⁻¹) : A))) := by
                  rw [mul_assoc (2 : A) (2 : A)]
            _ = (projPos S₁ * (2 : A)) * ((2 : A) * (↑(hK.unit⁻¹) : A)) := (mul_assoc _ _ _).symm
            _ = ((2 : A) * projPos S₁) * ((2 : A) * (↑(hK.unit⁻¹) : A)) := by
                  rw [two_comm (projPos S₁)]
            _ = (2 : A) * (projPos S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A))) := mul_assoc _ _ _
    _ = (⅟(2 : A) * (2 : A)) * (projPos S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A))) := by
          rw [← mul_assoc]
    _ = projPos S₁ * (1 + cayleyRel S₁ S₂ hK) := by
          rw [invOf_two_mul_two, one_mul, two_mul_inv_one_add_relOp hK]
    _ = projPos S₁ + projPos S₁ * cayleyRel S₁ S₂ hK := by noncomm_ring
    _ = projPos S₁ + cornerC S₁ S₂ hK := by rw [projPos_mul_cayleyRel h₁ h₂ hK]

/-- Prop. A.8 (eq. A.7c): `Λ₁₂⁻ = Π₁⁻ - c`. -/
theorem lambdaNeg_eq_projNeg_sub_cornerC {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    lambdaNeg S₁ S₂ hΥ = projNeg S₁ - cornerC S₁ S₂ hK := by
  have h1 := lambdaPos_add_lambdaNeg h₁ h₂ hΥ
  have h2 := projPos_add_projNeg S₁
  have h3 := lambdaPos_eq_projPos_add_cornerC h₁ h₂ hΥ hK
  calc
    lambdaNeg S₁ S₂ hΥ = 1 - lambdaPos S₁ S₂ hΥ := by rw [← h1]; abel
    _ = (projPos S₁ + projNeg S₁) - (projPos S₁ + cornerC S₁ S₂ hK) := by rw [h2, h3]
    _ = projNeg S₁ - cornerC S₁ S₂ hK := by abel

private theorem one_add_relOp_mul_upsilon_inv {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ' : IsUnit (upsilon S₂ S₁)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    (↑(hΥ'.unit⁻¹) : A) * (1 + relOp S₁ S₂) =
      (2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁) := by
  have hconj : S₁ * (1 + relOp S₁ S₂) * S₁ = 1 + relOp S₂ S₁ := by
    calc
      S₁ * (1 + relOp S₁ S₂) * S₁ = S₁ * S₁ + S₁ * relOp S₁ S₂ * S₁ := by noncomm_ring
      _ = 1 + relOp S₂ S₁ := by rw [h₁, relOp_conj_left h₁]
  have hinv : ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A)) = 1 := by
    rw [← mul_assoc, mul_assoc (⅟(2 : A)) (⅟(2 : A)) (2 : A),
      invOf_two_mul_two, mul_one, invOf_two_mul_two]
  have hΥ_eq : upsilon S₂ S₁ * ((2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁)) =
      1 + relOp S₁ S₂ := by
    rw [← upsilon_symm, upsilon_eq_relOp h₁ h₂]
    calc
      ⅟(2 : A) * ⅟(2 : A) * ((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) *
          ((2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁))
          = (⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A))) *
              (((1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁)) := by
            set P := (1 + relOp S₁ S₂) * (1 + relOp S₂ S₁)
            have hP2 : P * ((2 : A) * (2 : A)) = ((2 : A) * (2 : A)) * P := by
              calc P * ((2 : A) * (2 : A)) = (P * (2 : A)) * (2 : A) := (mul_assoc _ _ _).symm
                _ = ((2 : A) * P) * (2 : A) := by rw [two_comm P]
                _ = (2 : A) * (P * (2 : A)) := mul_assoc _ _ _
                _ = (2 : A) * ((2 : A) * P) := by rw [two_comm P]
                _ = ((2 : A) * (2 : A)) * P := (mul_assoc _ _ _).symm
            calc ⅟(2 : A) * ⅟(2 : A) * P * ((2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁))
                = (⅟(2 : A) * ⅟(2 : A) * (P * ((2 : A) * (2 : A)))) *
                    (S₁ * (↑(hK.unit⁻¹) : A) * S₁) := by simp only [mul_assoc]
              _ = (⅟(2 : A) * ⅟(2 : A) * (((2 : A) * (2 : A)) * P)) *
                    (S₁ * (↑(hK.unit⁻¹) : A) * S₁) := by rw [hP2]
              _ = (⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (2 : A))) *
                    (P * (S₁ * (↑(hK.unit⁻¹) : A) * S₁)) := by simp only [mul_assoc]
      _ = 1 * ((1 + relOp S₁ S₂) *
            ((S₁ * (1 + relOp S₁ S₂) * S₁) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁))) := by
          rw [hinv, hconj, mul_assoc (1 + relOp S₁ S₂)]
      _ = (1 + relOp S₁ S₂) * (S₁ * (1 + relOp S₁ S₂) * (S₁ * S₁) * (↑(hK.unit⁻¹) : A) * S₁) := by
          rw [one_mul]; noncomm_ring
      _ = (1 + relOp S₁ S₂) * (S₁ * ((1 + relOp S₁ S₂) * (↑(hK.unit⁻¹) : A)) * S₁) := by
          rw [h₁]; noncomm_ring
      _ = (1 + relOp S₁ S₂) * (S₁ * S₁) := by
          rw [one_add_relOp_mul_inv hK, mul_one]
      _ = 1 + relOp S₁ S₂ := by rw [h₁, mul_one]
  have h1 := congrArg (fun x => (↑(hΥ'.unit⁻¹) : A) * x) hΥ_eq
  rw [← mul_assoc, upsilon_inv_mul hΥ', one_mul] at h1
  exact h1.symm

/-- Prop. A.8 (eq. A.7c): `Λ₂₁⁺ = Π₁⁺ - d`. -/
theorem lambdaPos_swap_eq_projPos_sub_cornerD {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ' : IsUnit (upsilon S₂ S₁)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    lambdaPos S₂ S₁ hΥ' = projPos S₁ - cornerD S₁ S₂ hK := by
  dsimp [lambdaPos]
  calc
    projPos S₂ * (↑(hΥ'.unit⁻¹) : A) * projPos S₁
        = (↑(hΥ'.unit⁻¹) : A) * (projPos S₂ * projPos S₁) := by
          rw [← upsilonInv_comm_projPos_left h₂ h₁ hΥ', mul_assoc]
    _ = (↑(hΥ'.unit⁻¹) : A) * (⅟(2 : A) * ((1 + relOp S₁ S₂) * projPos S₁)) := by
          rw [projPos_swap_mul_projPos_eq h₁]
    _ = (⅟(2 : A) * (↑(hΥ'.unit⁻¹) : A)) * ((1 + relOp S₁ S₂) * projPos S₁) := by
          rw [← mul_assoc, ← invOf_two_comm (↑(hΥ'.unit⁻¹) : A)]
    _ = ⅟(2 : A) * (((↑(hΥ'.unit⁻¹) : A) * (1 + relOp S₁ S₂)) * projPos S₁) := by
          noncomm_ring
    _ = ⅟(2 : A) * (((2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁)) * projPos S₁) := by
          rw [one_add_relOp_mul_upsilon_inv h₁ h₂ hΥ' hK]
    _ = ⅟(2 : A) * ((2 : A) * ((S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A)) * S₁) * projPos S₁)) := by
          congr 1
          calc ((2 : A) * (2 : A) * (S₁ * (↑(hK.unit⁻¹) : A) * S₁)) * projPos S₁
              = (2 : A) * (((2 : A) * S₁) * (↑(hK.unit⁻¹) : A) * S₁ * projPos S₁) := by
                  simp only [mul_assoc]
            _ = (2 : A) * ((S₁ * (2 : A)) * (↑(hK.unit⁻¹) : A) * S₁ * projPos S₁) := by
                  rw [two_comm S₁]
            _ = (2 : A) * ((S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A)) * S₁) * projPos S₁) := by
                  simp only [mul_assoc]
    _ = (⅟(2 : A) * (2 : A)) *
          ((S₁ * ((2 : A) * (↑(hK.unit⁻¹) : A)) * S₁) * projPos S₁) := by rw [← mul_assoc]
    _ = (S₁ * (1 + cayleyRel S₁ S₂ hK) * S₁) * projPos S₁ := by
          rw [invOf_two_mul_two, one_mul, two_mul_inv_one_add_relOp hK]
    _ = (S₁ * S₁ + S₁ * cayleyRel S₁ S₂ hK * S₁) * projPos S₁ := by noncomm_ring
    _ = (1 - cayleyRel S₁ S₂ hK) * projPos S₁ := by
          rw [h₁, S_mul_cayleyRel_mul_S h₁ h₂ hK]; noncomm_ring
    _ = projPos S₁ - cayleyRel S₁ S₂ hK * projPos S₁ := by noncomm_ring
    _ = projPos S₁ - cornerD S₁ S₂ hK := by rw [cayleyRel_mul_projPos h₁ h₂ hK]

/-- Prop. A.8 (eq. A.7c): `Λ₂₁⁻ = Π₁⁻ + d`. -/
theorem lambdaNeg_swap_eq_projNeg_add_cornerD {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ' : IsUnit (upsilon S₂ S₁)) (hK : IsUnit (1 + relOp S₁ S₂)) :
    lambdaNeg S₂ S₁ hΥ' = projNeg S₁ + cornerD S₁ S₂ hK := by
  have h1 := lambdaPos_add_lambdaNeg h₂ h₁ hΥ'
  have h2 := projPos_add_projNeg S₁
  have h3 := lambdaPos_swap_eq_projPos_sub_cornerD h₁ h₂ hΥ' hK
  calc
    lambdaNeg S₂ S₁ hΥ' = 1 - lambdaPos S₂ S₁ hΥ' := by rw [← h1]; abel
    _ = (projPos S₁ + projNeg S₁) - (projPos S₁ - cornerD S₁ S₂ hK) := by rw [h2, h3]
    _ = projNeg S₁ + cornerD S₁ S₂ hK := by abel

/-- Exact in-out vs. out-in projection discrepancy equals the Cayley transform `(1 - K)/(1 + K)`. -/
theorem lambdaPos_sub_lambdaPos_swap {S₁ S₂ : A}
    (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁))
    (hK : IsUnit (1 + relOp S₁ S₂)) :
    lambdaPos S₁ S₂ hΥ - lambdaPos S₂ S₁ hΥ' = cayleyRel S₁ S₂ hK := by
  rw [lambdaPos_eq_projPos_add_cornerC h₁ h₂ hΥ hK,
    lambdaPos_swap_eq_projPos_sub_cornerD h₁ h₂ hΥ' hK,
    cayleyRel_eq_cornerC_add_cornerD h₁ h₂ hK]
  abel

end RingCore

/-! ### 5. Krein-adjoint duality (§2.6 eq. 2.60) -/

section KreinStarBase

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein-space adjoint relative to fundamental symmetry `Q`: `Q * star X * Q`. -/
def kreinAdjoint (Q X : A) : A := Q * star X * Q

theorem kreinAdjoint_one {Q : A} (hQ_sq : Q * Q = 1) : kreinAdjoint Q 1 = 1 := by
  dsimp [kreinAdjoint]
  rw [star_one, mul_one, hQ_sq]

theorem kreinAdjoint_add (Q X Y : A) :
    kreinAdjoint Q (X + Y) = kreinAdjoint Q X + kreinAdjoint Q Y := by
  dsimp [kreinAdjoint]
  rw [star_add]
  noncomm_ring

theorem kreinAdjoint_sub (Q X Y : A) :
    kreinAdjoint Q (X - Y) = kreinAdjoint Q X - kreinAdjoint Q Y := by
  dsimp [kreinAdjoint]
  rw [star_sub]
  noncomm_ring

theorem kreinAdjoint_mul {Q : A} (hQ_sq : Q * Q = 1) (X Y : A) :
    kreinAdjoint Q (X * Y) = kreinAdjoint Q Y * kreinAdjoint Q X := by
  dsimp [kreinAdjoint]
  rw [star_mul]
  calc
    Q * (star Y * star X) * Q = Q * star Y * 1 * star X * Q := by noncomm_ring
    _ = Q * star Y * (Q * Q) * star X * Q := by rw [hQ_sq]
    _ = (Q * star Y * Q) * (Q * star X * Q) := by noncomm_ring

theorem kreinAdjoint_involutive {Q : A} (hQ_star : star Q = Q) (hQ_sq : Q * Q = 1)
    (X : A) : kreinAdjoint Q (kreinAdjoint Q X) = X := by
  dsimp [kreinAdjoint]
  rw [star_mul, star_mul, hQ_star, star_star]
  calc
    Q * (Q * (X * Q)) * Q = (Q * Q) * X * (Q * Q) := by noncomm_ring
    _ = X := by rw [hQ_sq, one_mul, mul_one]

end KreinStarBase

section KreinStar

variable {A : Type*} [Ring A] [StarRing A] [Invertible (2 : A)]

theorem star_invOf_two : star (⅟(2 : A)) = ⅟(2 : A) := by
  have h1 : (2 : A) * star (⅟(2 : A)) = 1 := by
    have h := congrArg star (invOf_two_mul_two (A := A))
    rw [star_mul, star_one, star_ofNat] at h
    exact h
  calc
    star (⅟(2 : A)) = ⅟(2 : A) * (2 : A) * star (⅟(2 : A)) := by
      rw [invOf_two_mul_two, one_mul]
    _ = ⅟(2 : A) * ((2 : A) * star (⅟(2 : A))) := by rw [mul_assoc]
    _ = ⅟(2 : A) := by rw [h1, mul_one]

theorem kreinAdjoint_invOf_two {Q : A} (hQ_sq : Q * Q = 1) :
    kreinAdjoint Q (⅟(2 : A)) = ⅟(2 : A) := by
  dsimp [kreinAdjoint]
  rw [star_invOf_two, ← invOf_two_comm Q, mul_assoc, hQ_sq, mul_one]

theorem kreinAdjoint_projPos {Q S : A} (hQ_sq : Q * Q = 1) (hS : kreinAdjoint Q S = S) :
    kreinAdjoint Q (projPos S) = projPos S := by
  dsimp [projPos]
  rw [kreinAdjoint_mul hQ_sq, kreinAdjoint_add, kreinAdjoint_one hQ_sq, hS,
    kreinAdjoint_invOf_two hQ_sq, invOf_two_comm]

theorem kreinAdjoint_projNeg {Q S : A} (hQ_sq : Q * Q = 1) (hS : kreinAdjoint Q S = S) :
    kreinAdjoint Q (projNeg S) = projNeg S := by
  dsimp [projNeg]
  rw [kreinAdjoint_mul hQ_sq, kreinAdjoint_sub, kreinAdjoint_one hQ_sq, hS,
    kreinAdjoint_invOf_two hQ_sq, invOf_two_comm]

theorem kreinAdjoint_upsilon {Q S₁ S₂ : A} (hQ_sq : Q * Q = 1)
    (hS₁ : kreinAdjoint Q S₁ = S₁) (hS₂ : kreinAdjoint Q S₂ = S₂) :
    kreinAdjoint Q (upsilon S₁ S₂) = upsilon S₂ S₁ := by
  dsimp [upsilon]
  rw [kreinAdjoint_mul hQ_sq, kreinAdjoint_mul hQ_sq, kreinAdjoint_mul hQ_sq,
    kreinAdjoint_add, hS₁, hS₂, kreinAdjoint_invOf_two hQ_sq]
  rw [add_comm S₁ S₂]
  set X := (S₂ + S₁) * (S₂ + S₁)
  calc
    X * (⅟(2 : A) * ⅟(2 : A))
        = (X * ⅟(2 : A)) * ⅟(2 : A) := (mul_assoc _ _ _).symm
    _ = (⅟(2 : A) * X) * ⅟(2 : A) := by rw [← invOf_two_comm X]
    _ = ⅟(2 : A) * (X * ⅟(2 : A)) := mul_assoc _ _ _
    _ = ⅟(2 : A) * (⅟(2 : A) * X) := by rw [← invOf_two_comm X]
    _ = (⅟(2 : A) * ⅟(2 : A)) * X := (mul_assoc _ _ _).symm

theorem kreinAdjoint_upsilonInv {Q S₁ S₂ : A} (hQ_sq : Q * Q = 1)
    (hS₁ : kreinAdjoint Q S₁ = S₁) (hS₂ : kreinAdjoint Q S₂ = S₂)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁)) :
    kreinAdjoint Q (↑(hΥ.unit⁻¹) : A) = (↑(hΥ'.unit⁻¹) : A) := by
  have h1 : upsilon S₂ S₁ * kreinAdjoint Q (↑(hΥ.unit⁻¹) : A) = 1 := by
    rw [← kreinAdjoint_upsilon hQ_sq hS₁ hS₂, ← kreinAdjoint_mul hQ_sq, upsilon_inv_mul hΥ,
      kreinAdjoint_one hQ_sq]
  calc
    kreinAdjoint Q (↑(hΥ.unit⁻¹) : A)
        = (↑(hΥ'.unit⁻¹) : A) * upsilon S₂ S₁ * kreinAdjoint Q (↑(hΥ.unit⁻¹) : A) := by
          rw [upsilon_inv_mul hΥ', one_mul]
    _ = (↑(hΥ'.unit⁻¹) : A) * (upsilon S₂ S₁ * kreinAdjoint Q (↑(hΥ.unit⁻¹) : A)) := by
          rw [mul_assoc]
    _ = (↑(hΥ'.unit⁻¹) : A) := by rw [h1, mul_one]

/-- Eq. (2.60): Krein-adjoint of `Λ₁₂⁺` is `Λ₂₁⁺`. -/
theorem kreinAdjoint_lambdaPos {Q S₁ S₂ : A} (hQ_sq : Q * Q = 1)
    (hS₁ : kreinAdjoint Q S₁ = S₁) (hS₂ : kreinAdjoint Q S₂ = S₂)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁)) :
    kreinAdjoint Q (lambdaPos S₁ S₂ hΥ) = lambdaPos S₂ S₁ hΥ' := by
  dsimp [lambdaPos]
  rw [kreinAdjoint_mul hQ_sq, kreinAdjoint_mul hQ_sq,
    kreinAdjoint_projPos hQ_sq hS₂,
    kreinAdjoint_upsilonInv hQ_sq hS₁ hS₂ hΥ hΥ',
    kreinAdjoint_projPos hQ_sq hS₁]
  rw [mul_assoc]

/-- Eq. (2.60): Krein-adjoint of `Λ₁₂⁻` is `Λ₂₁⁻`. -/
theorem kreinAdjoint_lambdaNeg {Q S₁ S₂ : A} (hQ_sq : Q * Q = 1)
    (hS₁ : kreinAdjoint Q S₁ = S₁) (hS₂ : kreinAdjoint Q S₂ = S₂)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁)) :
    kreinAdjoint Q (lambdaNeg S₁ S₂ hΥ) = lambdaNeg S₂ S₁ hΥ' := by
  dsimp [lambdaNeg]
  rw [kreinAdjoint_mul hQ_sq, kreinAdjoint_mul hQ_sq,
    kreinAdjoint_projNeg hQ_sq hS₁,
    kreinAdjoint_upsilonInv hQ_sq hS₁ hS₂ hΥ hΥ',
    kreinAdjoint_projNeg hQ_sq hS₂]
  rw [mul_assoc]

theorem kreinAdjoint_lambdaPos_self_iff {Q S₁ S₂ : A} (hQ_sq : Q * Q = 1)
    (hS₁ : kreinAdjoint Q S₁ = S₁) (hS₂ : kreinAdjoint Q S₂ = S₂)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁)) :
    kreinAdjoint Q (lambdaPos S₁ S₂ hΥ) = lambdaPos S₁ S₂ hΥ ↔
      lambdaPos S₁ S₂ hΥ = lambdaPos S₂ S₁ hΥ' := by
  rw [kreinAdjoint_lambdaPos hQ_sq hS₁ hS₂ hΥ hΥ', eq_comm]

end KreinStar

end InfoGeometry.Krein.TwoStateInvolutionProjections

