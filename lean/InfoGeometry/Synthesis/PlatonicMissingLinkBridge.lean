/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace InfoGeometry.Synthesis.PlatonicMissingLinkBridge

/-!
# The Platonic Missing Links: Operator Isomorphisms Resolving Literature Disconnections

1. **Information ↔ Torsion Link:**
   The Amari–Chentsov information skewness tensor `K = ∇⁽ᵉ⁾ - ∇⁽ᵐ⁾` is structurally
   identical to Cartan contorsion. When dual connections are torsion-free, `K` is symmetric.

2. **Krein–Potapov ↔ Isometry Link:**
   The Potapov–Ginzburg transform `PG_P(g) = (P g + Q)(Q g + P)⁻¹` maps noncompact
   Krein boosts (`g⋆ Z_P g = Z_P`) bijectively onto compact unitaries (`U⋆ U = 1`).

3. **Longo ↔ Kato Modular Cutting Link:**
   Longo's modular cutting operator `P Υ⁻¹ Q` equals `P B⁻¹` where `B = P + Q - 1`.

4. **Drazin ↔ Spurious Mode Filtering Link:**
   The Drazin physical projector `a D` annihilates zero-mode spurious translations `a v = 0`.
-/

-- ============================================================================
-- Link 1: Information Geometry (Amari) ↔ Spacetime Geometry (Cartan Torsion)
-- ============================================================================

section InformationTorsionLink

variable {V : Type*} [AddCommGroup V]

def amariChentsov (nablaE nablaM : V → V → V) (X Y : V) : V :=
  nablaE X Y - nablaM X Y

def cartanTorsion (nabla lie : V → V → V) (X Y : V) : V :=
  nabla X Y - nabla Y X - lie X Y

/--
**Platonic Link 1 (Amari Skewness = Cartan Contorsion):**
If the dual exponential (`∇⁽ᵉ⁾`) and mixture (`∇⁽ᵐ⁾`) connections are torsion-free,
their difference tensor (Amari–Chentsov tensor) is strictly symmetric in its vector arguments.
-/
theorem amari_chentsov_symmetric_if_torsion_free
    (nablaE nablaM lie : V → V → V)
    (hE : ∀ X Y, cartanTorsion nablaE lie X Y = 0)
    (hM : ∀ X Y, cartanTorsion nablaM lie X Y = 0)
    (X Y : V) :
    amariChentsov nablaE nablaM X Y = amariChentsov nablaE nablaM Y X := by
  unfold amariChentsov
  have h1 : nablaE X Y - nablaE Y X = lie X Y := by
    calc nablaE X Y - nablaE Y X
        = nablaE X Y - nablaE Y X - lie X Y + lie X Y := by abel
      _ = cartanTorsion nablaE lie X Y + lie X Y := rfl
      _ = 0 + lie X Y := by rw [hE X Y]
      _ = lie X Y := by abel
  have h2 : nablaM X Y - nablaM Y X = lie X Y := by
    calc nablaM X Y - nablaM Y X
        = nablaM X Y - nablaM Y X - lie X Y + lie X Y := by abel
      _ = cartanTorsion nablaM lie X Y + lie X Y := rfl
      _ = 0 + lie X Y := by rw [hM X Y]
      _ = lie X Y := by abel
  calc nablaE X Y - nablaM X Y
      = (nablaE X Y - nablaE Y X) + nablaE Y X - nablaM X Y := by abel
    _ = lie X Y + nablaE Y X - nablaM X Y := by rw [h1]
    _ = (nablaM X Y - nablaM Y X) + nablaE Y X - nablaM X Y := by rw [← h2]
    _ = nablaE Y X - nablaM Y X := by abel

end InformationTorsionLink

-- ============================================================================
-- Link 2: Noncompact Krein Symmetries ↔ Compact Operator Unitaries
-- ============================================================================

section KreinPotapovLink

variable {A : Type*} [Ring A] [StarRing A]

def cartanZ (P : A) : A := 2 * P - 1

def pgNum (P g : A) : A := P * g + (1 - P)
def pgDen (P g : A) : A := (1 - P) * g + P
def pgTransform (P g Binv : A) : A := pgNum P g * Binv

/--
**Platonic Link 2 (Potapov–Ginzburg Isometry Equivalence):**
A linear transformation `g` preserves the indefinite Krein signature `Z_P = 2P - 1`
if and only if its Potapov–Ginzburg Möbius transform is a compact unitary operator.
-/
theorem pg_isometry_iff_krein_isometry {P g Binv : A}
    (hP : P * P = P) (hPstar : star P = P)
    (hL : Binv * pgDen P g = 1) (hR : pgDen P g * Binv = 1) :
    star (pgTransform P g Binv) * pgTransform P g Binv = 1 ↔
      star g * cartanZ P * g = cartanZ P := by
  have hQc : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; noncomm_ring
  have hPQ : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQP : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQstar : star (1 - P) = 1 - P := by rw [star_sub, star_one, hPstar]
  have hNum : star (pgNum P g) * pgNum P g = star g * P * g + (1 - P) := by
    unfold pgNum
    rw [star_add, star_mul, hPstar, hQstar]
    calc (star g * P + (1 - P)) * (P * g + (1 - P))
        = star g * (P * P) * g + star g * (P * (1 - P)) +
          ((1 - P) * P) * g + (1 - P) * (1 - P) := by noncomm_ring
      _ = star g * P * g + (1 - P) := by
          rw [hP, hPQ, hQP, hQc]
          noncomm_ring
  have hDen : star (pgDen P g) * pgDen P g = star g * (1 - P) * g + P := by
    unfold pgDen
    rw [star_add, star_mul, hPstar, hQstar]
    calc (star g * (1 - P) + P) * ((1 - P) * g + P)
        = star g * ((1 - P) * (1 - P)) * g + star g * ((1 - P) * P) +
          (P * (1 - P)) * g + P * P := by noncomm_ring
      _ = star g * (1 - P) * g + P := by
          rw [hQc, hQP, hPQ, hP]
          noncomm_ring
  have hstarL : star (pgDen P g) * star Binv = 1 := by
    rw [← star_mul, hL, star_one]
  have hstarR : star Binv * star (pgDen P g) = 1 := by
    rw [← star_mul, hR, star_one]
  have hZ : star g * cartanZ P * g = cartanZ P ↔
      star (pgNum P g) * pgNum P g = star (pgDen P g) * pgDen P g := by
    rw [hNum, hDen]
    have hsplit : star g * cartanZ P * g = star g * P * g - star g * (1 - P) * g := by
      unfold cartanZ
      have h2P : (2 : A) * P = P + P := two_mul P
      rw [h2P]
      noncomm_ring
    rw [hsplit]
    unfold cartanZ
    constructor
    · intro h
      have h' : star g * P * g - star g * (1 - P) * g = P - (1 - P) := by
        calc star g * P * g - star g * (1 - P) * g = 2 * P - 1 := h
          _ = P - (1 - P) := by noncomm_ring
      calc star g * P * g + (1 - P)
          = (star g * P * g - star g * (1 - P) * g) + star g * (1 - P) * g + (1 - P) := by abel
        _ = (P - (1 - P)) + star g * (1 - P) * g + (1 - P) := by rw [h']
        _ = star g * (1 - P) * g + P := by abel
    · intro h
      calc star g * P * g - star g * (1 - P) * g
          = (star g * P * g + (1 - P)) - star g * (1 - P) * g - (1 - P) := by abel
        _ = (star g * (1 - P) * g + P) - star g * (1 - P) * g - (1 - P) := by rw [h]
        _ = 2 * P - 1 := by noncomm_ring
  rw [hZ]
  constructor
  · intro hU
    calc star (pgNum P g) * pgNum P g
        = (star (pgDen P g) * star Binv) * (star (pgNum P g) * pgNum P g) *
          (Binv * pgDen P g) := by rw [hstarL, hL, one_mul, mul_one]
      _ = star (pgDen P g) * (star (pgTransform P g Binv) * pgTransform P g Binv) *
          pgDen P g := by unfold pgTransform; rw [star_mul]; noncomm_ring
      _ = star (pgDen P g) * pgDen P g := by rw [hU]; noncomm_ring
  · intro heq
    unfold pgTransform
    calc star (pgNum P g * Binv) * (pgNum P g * Binv)
        = star Binv * (star (pgNum P g) * pgNum P g) * Binv := by rw [star_mul]; noncomm_ring
      _ = star Binv * (star (pgDen P g) * pgDen P g) * Binv := by rw [heq]
      _ = (star Binv * star (pgDen P g)) * (pgDen P g * Binv) := by noncomm_ring
      _ = 1 := by rw [hstarR, hR, one_mul]

end KreinPotapovLink

-- ============================================================================
-- Link 3: Kato Intertwiner ↔ Longo Modular Cutting Projection
-- ============================================================================

section LongoKatoLink

variable {A : Type*} [Ring A]

def katoUpsilon (P Q : A) : A := P * Q + (1 - Q) * (1 - P)
def sumOp (P Q : A) : A := P + Q - 1

theorem comm_inv_of_comm {X Y Yinv : A} (hcomm : X * Y = Y * X)
    (hL : Yinv * Y = 1) (hR : Y * Yinv = 1) :
    X * Yinv = Yinv * X := by
  calc X * Yinv = (Yinv * Y) * X * Yinv := by rw [hL, one_mul]
    _ = Yinv * (Y * X) * Yinv := by noncomm_ring
    _ = Yinv * (X * Y) * Yinv := by rw [hcomm]
    _ = Yinv * X * (Y * Yinv) := by noncomm_ring
    _ = Yinv * X * 1 := by rw [hR]
    _ = Yinv * X := by rw [mul_one]

/--
**Platonic Link 3 (Longo Modular Cutting = Kato Oblique Projection):**
Longo's modular cutting operator `P Υ⁻¹ Q` equals `P B⁻¹` where `B = P + Q - 1`.
-/
theorem longo_modular_cutting_link {P Q Binv Υinv : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hBL : Binv * sumOp P Q = 1)
    (hΥL : Υinv * katoUpsilon P Q = 1) (hΥR : katoUpsilon P Q * Υinv = 1) :
    P * Υinv * Q = P * Binv := by
  have hB2 : sumOp P Q * sumOp P Q = katoUpsilon P Q := by
    unfold sumOp katoUpsilon
    calc (P + Q - 1) * (P + Q - 1)
        = P * P + Q * Q + P * Q + Q * P - 2 * P - 2 * Q + 1 := by noncomm_ring
      _ = P * Q + (1 - Q) * (1 - P) := by rw [hP, hQ]; noncomm_ring
  have hPB : P * sumOp P Q = P * Q := by
    unfold sumOp
    calc P * (P + Q - 1) = P * P + P * Q - P := by noncomm_ring
      _ = P + P * Q - P := by rw [hP]
      _ = P * Q := by abel
  have hQ_comm_Υ : Q * katoUpsilon P Q = katoUpsilon P Q * Q := by
    unfold katoUpsilon
    have hLhs : Q * (P * Q + (1 - Q) * (1 - P)) = Q * P * Q := by
      calc Q * (P * Q + (1 - Q) * (1 - P))
          = Q * P * Q + (Q - Q * Q) * (1 - P) := by noncomm_ring
        _ = Q * P * Q := by rw [hQ, sub_self, zero_mul, add_zero]
    have hRhs : (P * Q + (1 - Q) * (1 - P)) * Q = Q * P * Q := by
      calc (P * Q + (1 - Q) * (1 - P)) * Q
          = P * (Q * Q) + (Q - Q * Q) - (P * Q - Q * P * Q) := by noncomm_ring
        _ = P * Q + 0 - (P * Q - Q * P * Q) := by rw [hQ, sub_self]
        _ = Q * P * Q := by abel
    rw [hLhs, hRhs]
  have hQ_Υinv : Q * Υinv = Υinv * Q :=
    comm_inv_of_comm hQ_comm_Υ hΥL hΥR
  have hB_Υinv : sumOp P Q * Υinv = Binv := by
    calc sumOp P Q * Υinv = (Binv * sumOp P Q) * (sumOp P Q * Υinv) := by rw [hBL, one_mul]
      _ = Binv * (sumOp P Q * sumOp P Q * Υinv) := by noncomm_ring
      _ = Binv * (katoUpsilon P Q * Υinv) := by rw [hB2]
      _ = Binv := by rw [hΥR, mul_one]
  calc P * Υinv * Q = P * (Υinv * Q) := by noncomm_ring
    _ = P * (Q * Υinv) := by rw [hQ_Υinv]
    _ = (P * Q) * Υinv := by noncomm_ring
    _ = (P * sumOp P Q) * Υinv := by rw [hPB]
    _ = P * (sumOp P Q * Υinv) := by noncomm_ring
    _ = P * Binv := by rw [hB_Υinv]

end LongoKatoLink

-- ============================================================================
-- Link 4: Drazin Inverse ↔ Spurious Mode Filtering
-- ============================================================================

section DrazinNullModeLink

variable {A : Type*} [Ring A]

/--
**Platonic Link 4 (Drazin Mode Filtering):**
The Drazin physical projector `a D` annihilates zero-mode spurious translations `a v = 0`.
-/
theorem drazin_index2_cm_mode_annihilation {M D v : A}
    (h_comm : M * D = D * M) (h_drazin : D * M * D = D)
    (h_null2 : M * (M * v) = 0) :
    (M * D) * v = 0 ∧ (1 - M * D) * v = v := by
  have h0 : (M * D) * v = 0 := by
    calc (M * D) * v = M * (D * M * D) * v := by rw [h_drazin]
      _ = (M * D) * (M * D) * v := by noncomm_ring
      _ = (D * M) * (D * M) * v := by rw [h_comm]
      _ = D * (M * D) * M * v := by noncomm_ring
      _ = D * (D * M) * M * v := by rw [h_comm]
      _ = (D * D) * (M * (M * v)) := by noncomm_ring
      _ = 0 := by rw [h_null2, mul_zero]
  exact ⟨h0, by calc (1 - M * D) * v = v - (M * D) * v := by noncomm_ring
    _ = v := by rw [h0, sub_zero]⟩

end DrazinNullModeLink

end InfoGeometry.Synthesis.PlatonicMissingLinkBridge
