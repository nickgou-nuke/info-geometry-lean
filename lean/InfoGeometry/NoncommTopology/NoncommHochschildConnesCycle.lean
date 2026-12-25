/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Differential Calculus, Grassmann Curvature Bianchi, and Connes' Cyclic 1-Cocycle

All theorems hold over an arbitrary noncommutative unital `[Ring A]` without commutativity:

1. **Noncommutative DG Bimodule Calculus (`NoncommDiffCalc A Ω1 Ω2 Ω3`):**
   * Bimodule actions `(lᵢ, rᵢ)` for degrees `1, 2, 3`, associative wedge products, and graded
     Leibniz differentials `d₀ : A →+ Ω1`, `d₁ : Ω1 →+ Ω2`, `d₂ : Ω2 →+ Ω3` with `d₁ ∘ d₀ = 0`
     and `d₂ (ω ∧ η) = d₁ ω ∧ η - ω ∧ d₁ η`.
2. **Grassmann Connection, Curvature & Noncommutative Bianchi Identity (`P * P = P`):**
   * `idem_l1_d0_r1_idem : l1 P (r1 (d0 P) P) = 0`, `d0_r1_idem`, `idem_l1_d0`.
   * `idem_comm_curvature : l2 P (wedge11 (d0 P) (d0 P)) = r2 (wedge11 (d0 P) (d0 P)) P`.
   * `grassmannCurvature P := l2 P (wedge11 (d0 P) (d0 P))` obeys the noncommutative Bianchi
     identity `l3 P (r3 (d2 (grassmannCurvature P)) P) = 0`.
3. **Connes' Cyclic 1-Cocycle and a Unit-Group Character (`ClosedTrace1`):**
   * `connesCycle1 a₀ a₁ := τ (l1 a₀ (d0 a₁))` is cyclic-skew (`connesCycle1_skew`) and
     Hochschild-closed (`connesCycle1_hochschild_closed`).
   * `connesUnitCharacter u := connesCycle1 u⁻¹ u` is a group homomorphism `(Aˣ) →+ R`,
     annihilating commutators in the unit group. This file does not construct the stabilized
     general linear group or `K₁(A)`, nor prove descent to a `K₁` group.
-/

namespace InfoGeometry.NoncommTopology.NoncommHochschildConnesCycle

/-- Abstract noncommutative differential graded calculus `(A, Ω1, Ω2, Ω3)` over `[Ring A]`. -/
structure NoncommDiffCalc (A Ω1 Ω2 Ω3 : Type*)
    [Ring A] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3] where
  l1 : A → Ω1 → Ω1
  r1 : Ω1 → A → Ω1
  l1_one : ∀ ω, l1 1 ω = ω
  l1_sub_left : ∀ a b ω, l1 (a - b) ω = l1 a ω - l1 b ω
  l1_add_right : ∀ a ω η, l1 a (ω + η) = l1 a ω + l1 a η
  l1_mul : ∀ a b ω, l1 (a * b) ω = l1 a (l1 b ω)
  r1_one : ∀ ω, r1 ω 1 = ω
  r1_sub_right : ∀ ω a b, r1 ω (a - b) = r1 ω a - r1 ω b
  r1_mul : ∀ ω a b, r1 ω (a * b) = r1 (r1 ω a) b
  lr1_assoc : ∀ a ω b, l1 a (r1 ω b) = r1 (l1 a ω) b
  l2 : A → Ω2 → Ω2
  r2 : Ω2 → A → Ω2
  l2_zero_left : ∀ α, l2 0 α = 0
  l2_zero_right : ∀ a, l2 a 0 = 0
  l2_mul : ∀ a b α, l2 (a * b) α = l2 a (l2 b α)
  l3 : A → Ω3 → Ω3
  r3 : Ω3 → A → Ω3
  l3_zero_right : ∀ a, l3 a 0 = 0
  lr3_assoc : ∀ a γ b, l3 a (r3 γ b) = r3 (l3 a γ) b
  wedge11 : Ω1 → Ω1 → Ω2
  wedge11_l1 : ∀ a ω η, wedge11 (l1 a ω) η = l2 a (wedge11 ω η)
  wedge11_mid : ∀ ω a η, wedge11 (r1 ω a) η = wedge11 ω (l1 a η)
  wedge11_r1 : ∀ ω η a, wedge11 ω (r1 η a) = r2 (wedge11 ω η) a
  wedge12 : Ω1 → Ω2 → Ω3
  wedge21 : Ω2 → Ω1 → Ω3
  wedge12_zero_right : ∀ ω, wedge12 ω 0 = 0
  wedge21_zero_left : ∀ η, wedge21 0 η = 0
  wedge12_l1 : ∀ a ω α, wedge12 (l1 a ω) α = l3 a (wedge12 ω α)
  wedge12_mid : ∀ ω a α, wedge12 (r1 ω a) α = wedge12 ω (l2 a α)
  wedge12_r2 : ∀ ω α a, wedge12 ω (r2 α a) = r3 (wedge12 ω α) a
  d0 : A →+ Ω1
  d0_mul : ∀ a b, d0 (a * b) = l1 a (d0 b) + r1 (d0 a) b
  d1 : Ω1 →+ Ω2
  d1_d0 : ∀ a, d1 (d0 a) = 0
  d1_l1 : ∀ a ω, d1 (l1 a ω) = wedge11 (d0 a) ω + l2 a (d1 ω)
  d2 : Ω2 →+ Ω3
  d2_l2 : ∀ a α, d2 (l2 a α) = wedge12 (d0 a) α + l3 a (d2 α)
  d2_wedge11 : ∀ ω η, d2 (wedge11 ω η) = wedge21 (d1 ω) η - wedge12 ω (d1 η)

namespace NoncommDiffCalc

variable {A Ω1 Ω2 Ω3 : Type*}
variable [Ring A] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
variable (C : NoncommDiffCalc A Ω1 Ω2 Ω3)

lemma idem_l1_d0_r1_idem {P : A} (hP : P * P = P) :
    C.l1 P (C.r1 (C.d0 P) P) = 0 := by
  have h1 : C.d0 P = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := by
    calc C.d0 P = C.d0 (P * P) := by rw [hP]
      _ = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := C.d0_mul P P
  have h2 : C.l1 P (C.d0 P) = C.l1 P (C.d0 P) + C.l1 P (C.r1 (C.d0 P) P) := by
    calc C.l1 P (C.d0 P)
        = C.l1 P (C.l1 P (C.d0 P) + C.r1 (C.d0 P) P) := by rw [← h1]
      _ = C.l1 P (C.l1 P (C.d0 P)) + C.l1 P (C.r1 (C.d0 P) P) := C.l1_add_right _ _ _
      _ = C.l1 (P * P) (C.d0 P) + C.l1 P (C.r1 (C.d0 P) P) := by rw [← C.l1_mul]
      _ = C.l1 P (C.d0 P) + C.l1 P (C.r1 (C.d0 P) P) := by rw [hP]
  exact left_eq_add.mp h2

lemma d0_r1_idem {P : A} (hP : P * P = P) :
    C.r1 (C.d0 P) P = C.l1 (1 - P) (C.d0 P) := by
  have h1 : C.d0 P = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := by
    calc C.d0 P = C.d0 (P * P) := by rw [hP]
      _ = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := C.d0_mul P P
  rw [C.l1_sub_left, C.l1_one]
  exact eq_sub_of_add_eq' h1.symm

lemma idem_l1_d0 {P : A} (hP : P * P = P) :
    C.l1 P (C.d0 P) = C.r1 (C.d0 P) (1 - P) := by
  have h1 : C.d0 P = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := by
    calc C.d0 P = C.d0 (P * P) := by rw [hP]
      _ = C.l1 P (C.d0 P) + C.r1 (C.d0 P) P := C.d0_mul P P
  rw [C.r1_sub_right, C.r1_one]
  exact eq_sub_of_add_eq h1.symm

theorem idem_comm_curvature {P : A} (hP : P * P = P) :
    C.l2 P (C.wedge11 (C.d0 P) (C.d0 P)) = C.r2 (C.wedge11 (C.d0 P) (C.d0 P)) P := by
  calc C.l2 P (C.wedge11 (C.d0 P) (C.d0 P))
      = C.wedge11 (C.l1 P (C.d0 P)) (C.d0 P) := by rw [C.wedge11_l1]
    _ = C.wedge11 (C.r1 (C.d0 P) (1 - P)) (C.d0 P) := by rw [C.idem_l1_d0 hP]
    _ = C.wedge11 (C.d0 P) (C.l1 (1 - P) (C.d0 P)) := C.wedge11_mid _ _ _
    _ = C.wedge11 (C.d0 P) (C.r1 (C.d0 P) P) := by rw [← C.d0_r1_idem hP]
    _ = C.r2 (C.wedge11 (C.d0 P) (C.d0 P)) P := C.wedge11_r1 _ _ _

/-- Grassmann connection curvature 2-form `P (d₀P ∧ d₀P)`. -/
def grassmannCurvature (P : A) : Ω2 := C.l2 P (C.wedge11 (C.d0 P) (C.d0 P))

theorem grassmannCurvature_eq_d1 {P : A} :
    C.grassmannCurvature P = C.l2 P (C.d1 (C.l1 P (C.d0 P))) := by
  unfold grassmannCurvature
  rw [C.d1_l1, C.d1_d0, C.l2_zero_right, add_zero]

/-- **Noncommutative Grassmann Bianchi Identity:** `P · d₂(Θ_P) · P = 0` for every idempotent `P`. -/
theorem grassmann_bianchi {P : A} (hP : P * P = P) :
    C.l3 P (C.r3 (C.d2 (C.grassmannCurvature P)) P) = 0 := by
  have hd2_w : C.d2 (C.wedge11 (C.d0 P) (C.d0 P)) = 0 := by
    rw [C.d2_wedge11, C.d1_d0, C.wedge21_zero_left, C.wedge12_zero_right, sub_zero]
  have hd2_curv : C.d2 (C.grassmannCurvature P) =
      C.wedge12 (C.d0 P) (C.wedge11 (C.d0 P) (C.d0 P)) := by
    unfold grassmannCurvature
    rw [C.d2_l2, hd2_w, C.l3_zero_right, add_zero]
  have hzero : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  rw [hd2_curv, C.lr3_assoc, ← C.wedge12_l1, ← C.wedge12_r2]
  rw [C.idem_l1_d0 hP, ← C.idem_comm_curvature hP, C.wedge12_mid, ← C.l2_mul, hzero,
      C.l2_zero_left, C.wedge12_zero_right]

end NoncommDiffCalc

section ConnesCyclic1Cocycle

/-- Closed graded trace of degree 1 over a noncommutative differential calculus. -/
structure ClosedTrace1 {A Ω1 Ω2 Ω3 : Type*}
    [Ring A] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (C : NoncommDiffCalc A Ω1 Ω2 Ω3) (R : Type*) [AddCommGroup R] where
  τ : Ω1 →+ R
  τ_d0 : ∀ a : A, τ (C.d0 a) = 0
  τ_tr : ∀ (a : A) (ω : Ω1), τ (C.l1 a ω) = τ (C.r1 ω a)

namespace ClosedTrace1

variable {A Ω1 Ω2 Ω3 R : Type*}
variable [Ring A] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3] [AddCommGroup R]
variable {C : NoncommDiffCalc A Ω1 Ω2 Ω3} (T : ClosedTrace1 C R)

/-- Connes' cyclic 1-cocycle `φ(a₀, a₁) := τ(a₀ d₀ a₁)`. -/
def connesCycle1 (a₀ a₁ : A) : R := T.τ (C.l1 a₀ (C.d0 a₁))

theorem connesCycle1_skew (a₀ a₁ : A) : T.connesCycle1 a₁ a₀ = -T.connesCycle1 a₀ a₁ := by
  have h0 : T.τ (C.d0 (a₀ * a₁)) = 0 := T.τ_d0 (a₀ * a₁)
  rw [C.d0_mul, map_add, ← T.τ_tr a₁ (C.d0 a₀)] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **Hochschild 1-Cocycle Closure:** `b φ(a₀, a₁, a₂) = φ(a₀ a₁, a₂) - φ(a₀, a₁ a₂) + φ(a₂ a₀, a₁) = 0`. -/
theorem connesCycle1_hochschild_closed (a₀ a₁ a₂ : A) :
    T.connesCycle1 (a₀ * a₁) a₂ - T.connesCycle1 a₀ (a₁ * a₂) + T.connesCycle1 (a₂ * a₀) a₁ = 0 := by
  unfold connesCycle1
  have hsplit : T.τ (C.l1 a₀ (C.d0 (a₁ * a₂))) =
      T.τ (C.l1 (a₀ * a₁) (C.d0 a₂)) + T.τ (C.l1 (a₂ * a₀) (C.d0 a₁)) := by
    rw [C.d0_mul, C.l1_add_right, map_add, ← C.l1_mul, C.lr1_assoc, ← T.τ_tr, ← C.l1_mul]
  rw [hsplit]
  abel

/-- Unit-group character `u ↦ τ(u⁻¹ d₀ u)` defined from the closed trace pairing. -/
def connesUnitCharacter (u : Aˣ) : R := T.connesCycle1 ((u⁻¹ : Aˣ) : A) (u : A)

theorem connesUnitCharacter_mul (u v : Aˣ) :
    T.connesUnitCharacter (u * v) = T.connesUnitCharacter u + T.connesUnitCharacter v := by
  have hc := T.connesCycle1_hochschild_closed (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) (u : A) (v : A)
  have huL : ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) * (u : A) = ((v⁻¹ : Aˣ) : A) := by
    calc ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) * (u : A)
        = ((v⁻¹ : Aˣ) : A) * (((u⁻¹ : Aˣ) : A) * (u : A)) := by noncomm_ring
      _ = ((v⁻¹ : Aˣ) : A) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hvR : (v : A) * (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) = ((u⁻¹ : Aˣ) : A) := by
    calc (v : A) * (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))
        = ((v : A) * ((v⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = ((u⁻¹ : Aˣ) : A) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have huv_inv : (((u * v)⁻¹ : Aˣ) : A) = ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) := by
    rw [mul_inv_rev, Units.val_mul]
  rw [huL, hvR] at hc
  change T.connesUnitCharacter v - T.connesCycle1 (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))
      ((u : A) * (v : A)) + T.connesUnitCharacter u = 0 at hc
  rw [← huv_inv, ← Units.val_mul] at hc
  change T.connesUnitCharacter v - T.connesUnitCharacter (u * v) +
      T.connesUnitCharacter u = 0 at hc
  exact (sub_eq_zero.mp (by rw [← hc]; abel)).symm

theorem connesUnitCharacter_one : T.connesUnitCharacter (1 : Aˣ) = 0 := by
  have h := T.connesUnitCharacter_mul (1 : Aˣ) 1
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem connesUnitCharacter_inv (u : Aˣ) :
    T.connesUnitCharacter u⁻¹ = -T.connesUnitCharacter u := by
  have h := T.connesUnitCharacter_mul u⁻¹ u
  rw [inv_mul_cancel, T.connesUnitCharacter_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The unit-group character vanishes on multiplicative commutators. -/
theorem connesUnitCharacter_commutator (u v : Aˣ) :
    T.connesUnitCharacter (u * v * u⁻¹ * v⁻¹) = 0 := by
  rw [T.connesUnitCharacter_mul, T.connesUnitCharacter_mul, T.connesUnitCharacter_mul,
    T.connesUnitCharacter_inv, T.connesUnitCharacter_inv]
  abel

end ClosedTrace1

end ConnesCyclic1Cocycle

end InfoGeometry.NoncommTopology.NoncommHochschildConnesCycle
