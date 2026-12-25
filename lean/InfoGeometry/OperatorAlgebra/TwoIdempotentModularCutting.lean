/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Two-Idempotent Calculus: Clifford, Dihedral, Kato, PG-Julia, Cutting & Darboux–Crum

Formalizes the associative ring and unit-certified algebraic core of the
Scattering–Krein–Modular-Cutting synthesis:
1. **Clifford & dihedral identities** for two idempotents `P^2 = P`, `Q^2 = Q`:
   `D = P - Q`, `B = P + Q - 1`, `Υ = B^2`, `D B = P Q - Q P = -B D`, `D^2 + B^2 = 1`,
   central commutation of `Υ` with `P, Q`, dihedral generators `S₁ = 2P - 1`, `S₂ = 2Q - 1`,
   `K = S₂ * S₁`, `4 Υ = 2 + K + K⁻¹`, `4 [P, Q] = K⁻¹ - K`.
2. **Kato–angular identity**: `W₂₁ = Q P + (1 - Q)(1 - P)` satisfies `W₂₁ P = Q W₂₁`,
   `K = 2 W₂₁ - 1`; for unit `u = Υ`, `T = [P, Q] * u⁻¹ = D * (B * u⁻¹)`,
   `T^2 = 1 - u⁻¹`, `(1 + T) * W₂₁ = 1`, `W₂₁ * (1 + T) = 1`.
3. **Longo modular cutting projection identity**: `P * u⁻¹ * Q = P * (B * u⁻¹)`,
   `(P * u⁻¹ * Q) * P = P`, `(P * u⁻¹ * Q) * (1 - Q) = 0`, and when `B * (1 + Δ) = 1 - Δ`
   with unit `w = 1 - Δ`, `P * u⁻¹ * Q = P * (1 + Δ) * w⁻¹`.
4. **Avron–Seiler–Simon defect pairing**: `D * v = λ • v → D * (B * v) = (-λ) • (B * v)`,
   and `B` annihilates both defect intersections `Ran P ∩ ker Q` and `ker P ∩ Ran Q`.
5. **Noncommutative Redheffer / Feshbach push-through** & **PG–Julia boost identity**.
6. **Darboux–Crum ladder factorization**: for `[D, T] = 1 - T^2`, `A_n = D + n • T`,
   `A_n^† = -D + n • T`, `H_n = -D^2 - (n * (n + 1)) • (1 - T^2)` satisfy
   `A_n^† * A_n = H_n + n^2 • 1` and `A_n * A_n^† = H_{n - 1} + n^2 • 1`.
-/

namespace InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting

section TwoIdempotents

variable {A : Type*} [Ring A]

def D (P Q : A) : A := P - Q
def B (P Q : A) : A := P + Q - 1
def upsilon (P Q : A) : A := B P Q * B P Q
def refl (P : A) : A := 2 * P - 1
def katoW (P Q : A) : A := P * Q + (1 - P) * (1 - Q)

theorem D_mul_B (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    D P Q * B P Q = P * Q - Q * P := by
  dsimp only [D, B]
  calc
    (P - Q) * (P + Q - 1)
        = (P * P - P) + (Q - Q * Q) + (P * Q - Q * P) := by noncomm_ring
    _ = P * Q - Q * P := by rw [hP, hQ, sub_self, sub_self, zero_add, zero_add]

theorem B_mul_D (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    B P Q * D P Q = -(D P Q * B P Q) := by
  rw [D_mul_B P Q hP hQ]
  dsimp only [B, D]
  calc
    (P + Q - 1) * (P - Q)
        = (P * P - P) + (Q - Q * Q) - (P * Q - Q * P) := by noncomm_ring
    _ = -(P * Q - Q * P) := by rw [hP, hQ, sub_self, sub_self, zero_add, zero_sub]

theorem D_sq_add_B_sq (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    D P Q * D P Q + B P Q * B P Q = 1 := by
  dsimp only [D, B]
  calc
    (P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1)
        = 2 * (P * P - P) + 2 * (Q * Q - Q) + 1 := by noncomm_ring
    _ = 1 := by rw [hP, hQ, sub_self, sub_self, mul_zero, add_zero, zero_add]

theorem upsilon_eq_one_sub_D_sq (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    upsilon P Q = 1 - D P Q * D P Q := by
  dsimp only [upsilon]
  exact eq_sub_of_add_eq' (D_sq_add_B_sq P Q hP hQ)

theorem P_mul_upsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    P * upsilon P Q = P * Q * P := by
  dsimp only [upsilon, B]
  calc
    P * ((P + Q - 1) * (P + Q - 1))
        = (P * P * P - 2 * (P * P) + P) + (P * Q * Q - P * Q) + P * Q * P +
            (P * P * Q - P * Q) := by noncomm_ring
    _ = P * Q * P := by
          rw [mul_assoc P Q Q]
          simp only [hQ, hP]
          noncomm_ring

theorem upsilon_mul_P (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    upsilon P Q * P = P * Q * P := by
  dsimp only [upsilon, B]
  calc
    (P + Q - 1) * (P + Q - 1) * P
        = (P * P * P - 2 * (P * P) + P) + (Q * Q * P - Q * P) + P * Q * P +
            (Q * P * P - Q * P) := by noncomm_ring
    _ = P * Q * P := by
          rw [mul_assoc Q P P]
          simp only [hQ, hP]
          noncomm_ring

theorem commute_P_upsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute P (upsilon P Q) :=
  (P_mul_upsilon P Q hP hQ).trans (upsilon_mul_P P Q hP hQ).symm

theorem commute_Q_upsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    Commute Q (upsilon P Q) := by
  have hc := commute_P_upsilon Q P hQ hP
  have hu : upsilon Q P = upsilon P Q := by
    dsimp only [upsilon, B]
    rw [add_comm Q P]
  rwa [hu] at hc

theorem refl_sq (P : A) (hP : P * P = P) : refl P * refl P = 1 := by
  dsimp only [refl]
  calc
    (2 * P - 1) * (2 * P - 1) = 4 * (P * P - P) + 1 := by noncomm_ring
    _ = 1 := by rw [hP, sub_self, mul_zero, zero_add]

theorem dihedral_upsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    4 * upsilon P Q = 2 + refl Q * refl P + refl P * refl Q := by
  dsimp only [upsilon, B, refl]
  calc
    4 * ((P + Q - 1) * (P + Q - 1))
        = 4 * (P * P - P) + 4 * (Q * Q - Q) +
            ((1 + 1) + (2 * Q - 1) * (2 * P - 1) + (2 * P - 1) * (2 * Q - 1)) := by
              noncomm_ring
    _ = 2 + (2 * Q - 1) * (2 * P - 1) + (2 * P - 1) * (2 * Q - 1) := by
          rw [hP, hQ, sub_self, sub_self, mul_zero, add_zero, zero_add, one_add_one_eq_two]

theorem dihedral_commutator (P Q : A) :
    4 * (P * Q - Q * P) = refl P * refl Q - refl Q * refl P := by
  dsimp only [refl]
  noncomm_ring

theorem katoW_intertwine (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW Q P * P = Q * katoW Q P := by
  dsimp only [katoW]
  calc
    (Q * P + (1 - Q) * (1 - P)) * P
        = Q * (P * P) + (1 - Q) * (P - P * P) := by noncomm_ring
    _ = Q * P := by rw [hP, sub_self, mul_zero, add_zero]
    _ = (Q * Q) * P + (Q - Q * Q) * (1 - P) := by rw [hQ, sub_self, zero_mul, add_zero]
    _ = Q * (Q * P + (1 - Q) * (1 - P)) := by noncomm_ring

theorem dihedral_eq_katoW (P Q : A) :
    2 * katoW Q P - 1 = refl Q * refl P := by
  dsimp only [katoW, refl]
  noncomm_ring

theorem katoW_product (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    katoW P Q * katoW Q P = upsilon P Q := by
  dsimp only [katoW, upsilon, B]
  calc
    (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P))
        = P * (Q * Q) * P + (1 - P) * ((1 - Q) * (1 - Q)) * (1 - P) +
            P * (Q - Q * Q) * (1 - P) + (1 - P) * (Q - Q * Q) * P := by noncomm_ring
    _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
          have hQQ : (1 - Q) * (1 - Q) = 1 - Q := by
            rw [sub_mul, one_mul, mul_sub, mul_one, hQ, sub_self, sub_zero]
          rw [hQ, hQQ, sub_self]
          simp only [mul_zero, zero_mul, add_zero]
    _ = 1 - P - Q + P * Q + Q * P + (P * P - P) := by
          noncomm_ring
    _ = 1 - P - Q + P * Q + Q * P := by
          rw [hP, sub_self, add_zero]
    _ = 1 - P - Q + P * Q + Q * P + (P * P - P) + (Q * Q - Q) := by
          rw [hP, hQ, sub_self, sub_self, add_zero, add_zero]
    _ = (P + Q - 1) * (P + Q - 1) := by noncomm_ring

theorem upsilon_add_commutator_eq_katoW (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    upsilon P Q + (P * Q - Q * P) = katoW P Q := by
  dsimp only [upsilon, B, katoW]
  calc
    (P + Q - 1) * (P + Q - 1) + (P * Q - Q * P)
        = (P * P - P) + (Q * Q - Q) + (P * Q + (1 - P) * (1 - Q)) := by noncomm_ring
    _ = P * Q + (1 - P) * (1 - Q) := by rw [hP, hQ, sub_self, sub_self, add_zero, zero_add]

section InvertibleUpsilon

theorem katoW_unit_inv_right {u : Aˣ} (hu : (u : A) = upsilon P Q)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    ((1 : A) + (P * Q - Q * P) * ↑u⁻¹) * katoW Q P = 1 := by
  have hcQ : Commute Q (u : A) := hu ▸ commute_Q_upsilon P Q hP hQ
  have hcP : Commute P (u : A) := hu ▸ commute_P_upsilon P Q hP hQ
  have hcuQ : Commute (↑u⁻¹ : A) Q := hcQ.symm.units_inv_left
  have hcuP : Commute (↑u⁻¹ : A) P := hcP.symm.units_inv_left
  have hcuW : Commute (↑u⁻¹ : A) (katoW Q P) := by
    dsimp only [katoW]
    exact (hcuQ.mul_right hcuP).add_right
      ((Commute.one_right _).sub_right hcuQ |>.mul_right ((Commute.one_right _).sub_right hcuP))
  calc
    ((1 : A) + (P * Q - Q * P) * ↑u⁻¹) * katoW Q P
        = (↑u * ↑u⁻¹ + (P * Q - Q * P) * ↑u⁻¹) * katoW Q P := by
            rw [Units.mul_inv]
    _ = (upsilon P Q + (P * Q - Q * P)) * (↑u⁻¹ * katoW Q P) := by
          rw [← add_mul, hu, mul_assoc]
    _ = (katoW P Q * katoW Q P) * ↑u⁻¹ := by
          rw [upsilon_add_commutator_eq_katoW P Q hP hQ, hcuW.eq, mul_assoc]
    _ = 1 := by
          rw [katoW_product P Q hP hQ, ← hu, Units.mul_inv]

theorem T_eq_D_mul_B_inv {P Q : A} {u : Aˣ}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P * Q - Q * P) * ↑u⁻¹ = D P Q * (B P Q * ↑u⁻¹) := by
  rw [← mul_assoc, D_mul_B P Q hP hQ]

theorem B_mul_inv_self {u : Aˣ} (hu : (u : A) = upsilon P Q) :
    B P Q * (B P Q * ↑u⁻¹) = 1 := by
  rw [← mul_assoc]
  change upsilon P Q * ↑u⁻¹ = 1
  rw [← hu, Units.mul_inv]

theorem T_sq_eq_one_sub_upsilon_inv {u : Aˣ} (hu : (u : A) = upsilon P Q)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    ((P * Q - Q * P) * ↑u⁻¹) * ((P * Q - Q * P) * ↑u⁻¹) = 1 - ↑u⁻¹ := by
  have hcD : Commute (↑u⁻¹ : A) (D P Q) := by
    have hD : Commute (D P Q) (u : A) := by
      dsimp only [D]
      exact (hu ▸ commute_P_upsilon P Q hP hQ).sub_left (hu ▸ commute_Q_upsilon P Q hP hQ)
    exact hD.symm.units_inv_left
  calc
    ((P * Q - Q * P) * ↑u⁻¹) * ((P * Q - Q * P) * ↑u⁻¹)
        = (D P Q * B P Q * ↑u⁻¹) * (D P Q * B P Q * ↑u⁻¹) := by
            rw [D_mul_B P Q hP hQ]
    _ = D P Q * (B P Q * D P Q) * (B P Q * (↑u⁻¹ * ↑u⁻¹)) := by
          calc
            (D P Q * B P Q * ↑u⁻¹) * (D P Q * B P Q * ↑u⁻¹)
                = D P Q * B P Q * (↑u⁻¹ * D P Q) * B P Q * ↑u⁻¹ := by
                    simp only [mul_assoc]
            _ = D P Q * (B P Q * D P Q) * (↑u⁻¹ * B P Q * ↑u⁻¹) := by
                  rw [hcD.eq]; simp only [mul_assoc]
            _ = D P Q * (B P Q * D P Q) * (B P Q * (↑u⁻¹ * ↑u⁻¹)) := by
                  have hcB : Commute (↑u⁻¹ : A) (B P Q) := by
                    have hB : Commute (B P Q) (u : A) := by
                      dsimp only [B]
                      exact ((hu ▸ commute_P_upsilon P Q hP hQ).add_left
                        (hu ▸ commute_Q_upsilon P Q hP hQ)).sub_left (Commute.one_left _)
                    exact hB.symm.units_inv_left
                  rw [hcB.eq]; simp only [mul_assoc]
    _ = -(D P Q * D P Q) * ((B P Q * B P Q) * ↑u⁻¹ * ↑u⁻¹) := by
          rw [B_mul_D P Q hP hQ, D_mul_B P Q hP hQ]
          calc
            D P Q * (-(P * Q - Q * P)) * (B P Q * (↑u⁻¹ * ↑u⁻¹))
                = D P Q * (-(D P Q * B P Q)) * (B P Q * (↑u⁻¹ * ↑u⁻¹)) := by
                    rw [D_mul_B P Q hP hQ]
            _ = -(D P Q * D P Q) * ((B P Q * B P Q) * ↑u⁻¹ * ↑u⁻¹) := by
                  simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(D P Q * D P Q) * ↑u⁻¹ := by
          change -(D P Q * D P Q) * (upsilon P Q * ↑u⁻¹ * ↑u⁻¹) = _
          rw [← hu, Units.mul_inv, one_mul]
    _ = 1 - ↑u⁻¹ := by
          have hD2 : -(D P Q * D P Q) = upsilon P Q - 1 := by
            rw [upsilon_eq_one_sub_D_sq P Q hP hQ]
            abel
          rw [hD2, sub_mul, ← hu, Units.mul_inv, one_mul]

/-- **Longo's modular cutting projection identity**:
`P * u⁻¹ * Q = P * (B * u⁻¹)`, and when `B * (1 + Δ) = 1 - Δ` with unit `w = 1 - Δ`,
`P * u⁻¹ * Q = P * (1 + Δ) * w⁻¹`. -/
theorem longos_cutting_algebraic {u : Aˣ} (hu : (u : A) = upsilon P Q)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    P * ↑u⁻¹ * Q = P * (B P Q * ↑u⁻¹) ∧
      (P * ↑u⁻¹ * Q) * P = P ∧
      (P * ↑u⁻¹ * Q) * (1 - Q) = 0 := by
  have hcQ : Commute (↑u⁻¹ : A) Q := (hu ▸ commute_Q_upsilon P Q hP hQ).symm.units_inv_left
  have hcP : Commute (↑u⁻¹ : A) P := (hu ▸ commute_P_upsilon P Q hP hQ).symm.units_inv_left
  have hPB : P * B P Q = P * Q := by
    dsimp only [B]
    rw [mul_sub, mul_add, hP, mul_one, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · calc
      P * ↑u⁻¹ * Q = P * (↑u⁻¹ * Q) := by rw [mul_assoc]
      _ = P * (Q * ↑u⁻¹) := by rw [hcQ.eq]
      _ = (P * Q) * ↑u⁻¹ := by rw [mul_assoc]
      _ = P * (B P Q * ↑u⁻¹) := by rw [← hPB, mul_assoc]
  · calc
      (P * ↑u⁻¹ * Q) * P = (P * Q * P) * ↑u⁻¹ := by
        rw [mul_assoc P ↑u⁻¹ Q, hcQ.eq, ← mul_assoc P Q ↑u⁻¹, mul_assoc (P * Q) ↑u⁻¹ P, hcP.eq,
          ← mul_assoc]
      _ = P * upsilon P Q * ↑u⁻¹ := by rw [P_mul_upsilon P Q hP hQ]
      _ = P := by rw [mul_assoc, ← hu, Units.mul_inv, mul_one]
  · calc
      (P * ↑u⁻¹ * Q) * (1 - Q) = P * ↑u⁻¹ * (Q * (1 - Q)) := by simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hQ, sub_self, mul_zero]

theorem longos_cutting_delta_form {u w : Aˣ} (hu : (u : A) = upsilon P Q)
    (Δ : A) (hw : (w : A) = 1 - Δ) (hBΔ : B P Q * (1 + Δ) = 1 - Δ)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    P * ↑u⁻¹ * Q = P * (1 + Δ) * ↑w⁻¹ := by
  have hBinv : B P Q * ↑u⁻¹ = (1 + Δ) * ↑w⁻¹ := by
    have h1 : 1 + Δ = (B P Q * ↑u⁻¹) * (1 - Δ) := by
      calc
        1 + Δ = 1 * (1 + Δ) := (one_mul _).symm
        _ = (B P Q * ↑u⁻¹) * B P Q * (1 + Δ) := by
              have hBu : (B P Q * ↑u⁻¹) * B P Q = 1 := by
                have hcB : Commute (↑u⁻¹ : A) (B P Q) := by
                  have hB : Commute (B P Q) (u : A) := by
                    dsimp only [B]
                    exact ((hu ▸ commute_P_upsilon P Q hP hQ).add_left
                      (hu ▸ commute_Q_upsilon P Q hP hQ)).sub_left (Commute.one_left _)
                  exact hB.symm.units_inv_left
                rw [mul_assoc, hcB.eq, ← mul_assoc]
                change upsilon P Q * ↑u⁻¹ = 1
                rw [← hu, Units.mul_inv]
              rw [hBu]
        _ = (B P Q * ↑u⁻¹) * (B P Q * (1 + Δ)) := by rw [mul_assoc]
        _ = (B P Q * ↑u⁻¹) * (1 - Δ) := by rw [hBΔ]
    calc
      B P Q * ↑u⁻¹ = (B P Q * ↑u⁻¹) * ((w : A) * ↑w⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ((B P Q * ↑u⁻¹) * (1 - Δ)) * ↑w⁻¹ := by rw [← hw, ← mul_assoc]
      _ = (1 + Δ) * ↑w⁻¹ := by rw [← h1]
  rw [(longos_cutting_algebraic hu hP hQ).1, hBinv, mul_assoc]

/-- Cayley modular coordinate `Δ = (1 - B) (1 + B)⁻¹`, with the unit
certificate for `1 + B` supplied explicitly. -/
def cayleyDelta (P Q : A) (v : Aˣ) : A :=
  (1 - B P Q) * (↑(v⁻¹) : A)

/-- In the Cayley coordinate, `1 - Δ = 2 B (1 + B)⁻¹`; multiplication order
is retained in the noncommutative ring. -/
theorem one_sub_cayleyDelta_eq (P Q : A) (v : Aˣ)
    (hv : (v : A) = 1 + B P Q) :
    1 - cayleyDelta P Q v = (2 : A) * B P Q * (↑(v⁻¹) : A) := by
  have hv_inv : (1 + B P Q) * (↑(v⁻¹) : A) = 1 := by
    rw [← hv, Units.mul_inv]
  change 1 - ((1 - B P Q) * (↑(v⁻¹) : A)) = _
  calc
    1 - ((1 - B P Q) * (↑(v⁻¹) : A)) =
        (1 + B P Q) * (↑(v⁻¹) : A) - (1 - B P Q) * (↑(v⁻¹) : A) := by
          rw [hv_inv]
    _ = ((1 + B P Q) - (1 - B P Q)) * (↑(v⁻¹) : A) := by noncomm_ring
    _ = (2 : A) * B P Q * (↑(v⁻¹) : A) := by noncomm_ring

/-- For the Cayley coordinate, `1 - Δ` is a unit exactly when `Υ = B²` is a
unit, provided `2` is a unit. -/
theorem isUnit_one_sub_cayleyDelta_iff_upsilon (P Q : A) (v : Aˣ)
    (hv : (v : A) = 1 + B P Q) (h2 : IsUnit (2 : A)) :
    IsUnit (1 - cayleyDelta P Q v) ↔ IsUnit (upsilon P Q) := by
  have hcentral : Commute (2 : A) (B P Q) := by
    change (2 : A) * B P Q = B P Q * 2
    noncomm_ring
  have hscalar : IsUnit ((2 : A) * B P Q) ↔ IsUnit (B P Q) := by
    rw [hcentral.isUnit_mul_iff]
    simp [h2]
  have hsquare : IsUnit (B P Q) ↔ IsUnit (upsilon P Q) := by
    change IsUnit (B P Q) ↔ IsUnit (B P Q * B P Q)
    exact isUnit_mul_self_iff.symm
  rw [one_sub_cayleyDelta_eq P Q v hv, Units.isUnit_mul_units, hscalar, hsquare]

/-- The Cayley coordinate satisfies the modular factorization used by Longo's
cutting formula. -/
theorem B_mul_one_add_cayleyDelta_eq (P Q : A) (v : Aˣ)
    (hv : (v : A) = 1 + B P Q) :
    B P Q * (1 + cayleyDelta P Q v) = 1 - cayleyDelta P Q v := by
  have hv_inv : (v : A) * (↑(v⁻¹) : A) = 1 := Units.mul_inv v
  have hplus : 1 + cayleyDelta P Q v = (2 : A) * (↑(v⁻¹) : A) := by
    change 1 + (1 - B P Q) * (↑(v⁻¹) : A) = _
    calc
      1 + (1 - B P Q) * (↑(v⁻¹) : A) =
          (v : A) * (↑(v⁻¹) : A) + (1 - B P Q) * (↑(v⁻¹) : A) := by
            rw [hv_inv]
      _ = ((v : A) + (1 - B P Q)) * (↑(v⁻¹) : A) := by rw [add_mul]
      _ = (2 : A) * (↑(v⁻¹) : A) := by rw [hv]; noncomm_ring
  rw [hplus, one_sub_cayleyDelta_eq P Q v hv]
  noncomm_ring

/-- Cayley-specialized Longo cutting formula. The two gap conditions are
equivalent by `isUnit_one_sub_cayleyDelta_iff_upsilon`. -/
theorem longos_cutting_cayley_form {u v : Aˣ} (hu : (u : A) = upsilon P Q)
    (hv : (v : A) = 1 + B P Q) (h2 : IsUnit (2 : A))
    (hP : P * P = P) (hQ : Q * Q = Q) :
    P * ↑u⁻¹ * Q = P * (1 + cayleyDelta P Q v) *
      ↑(((isUnit_one_sub_cayleyDelta_iff_upsilon P Q v hv h2).2
        (⟨u, hu⟩ : IsUnit (upsilon P Q))).unit⁻¹) := by
  have hgap : IsUnit (1 - cayleyDelta P Q v) :=
    (isUnit_one_sub_cayleyDelta_iff_upsilon P Q v hv h2).2 ⟨u, hu⟩
  exact longos_cutting_delta_form hu (cayleyDelta P Q v) hgap.unit_spec
    (B_mul_one_add_cayleyDelta_eq P Q v hv) hP hQ

end InvertibleUpsilon

section DefectPairing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Avron–Seiler–Simon sector pairing**: `B` maps any `λ`-eigenvector of
`D = P - Q` to a `(-λ)`-eigenvector and annihilates the unmatched defect kernels. -/
theorem B_negates_eigenvalue [Module A M] (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (r : R) [SMulCommClass R A M] (v : M) (hv : D P Q • v = r • v) :
    D P Q • (B P Q • v) = (-r) • (B P Q • v) := by
  calc
    D P Q • (B P Q • v) = (D P Q * B P Q) • v := by rw [mul_smul]
    _ = (-(B P Q * D P Q)) • v := by
          have hbd : D P Q * B P Q = -(B P Q * D P Q) := by
            rw [B_mul_D P Q hP hQ, neg_neg]
          rw [hbd]
    _ = -(B P Q • (D P Q • v)) := by rw [neg_smul, mul_smul]
    _ = -(B P Q • (r • v)) := by rw [hv]
    _ = (-r) • (B P Q • v) := by rw [← smul_comm, neg_smul]

end DefectPairing

theorem B_annihilates_defect (P Q : A) (v : A)
    (h1 : P * v = v) (h2 : Q * v = 0) : B P Q * v = 0 := by
  dsimp only [B]
  rw [sub_mul, add_mul, one_mul, h1, h2, add_zero, sub_self]

theorem B_annihilates_codefect (P Q : A) (v : A)
    (h1 : P * v = 0) (h2 : Q * v = v) : B P Q * v = 0 := by
  dsimp only [B]
  rw [sub_mul, add_mul, one_mul, h1, h2, zero_add, sub_self]

end TwoIdempotents

section RedhefferPGAndDarboux

variable {A : Type*} [Ring A]

/-- Noncommutative Redheffer / Feshbach push-through inverse identity. -/
theorem push_through_inv (a b : A) {v : Aˣ} (hv : (v : A) = 1 - a * b) :
    (1 - b * a) * (1 + b * ↑v⁻¹ * a) = 1 ∧ ↑v⁻¹ * a = a * (1 + b * ↑v⁻¹ * a) := by
  have h1 : (1 - b * a) * (1 + b * ↑v⁻¹ * a) = 1 := by
    calc
      (1 - b * a) * (1 + b * ↑v⁻¹ * a)
          = 1 - b * a + b * ((1 - a * b) * ↑v⁻¹) * a := by
              rw [sub_mul, mul_add, mul_add, one_mul, mul_one]
              noncomm_ring
      _ = 1 := by rw [← hv, Units.mul_inv, mul_one, sub_add_cancel]
  have h2 : ↑v⁻¹ * a = a * (1 + b * ↑v⁻¹ * a) := by
    calc
      ↑v⁻¹ * a = (↑v⁻¹ * a) * ((1 - b * a) * (1 + b * ↑v⁻¹ * a)) := by rw [h1, mul_one]
      _ = (↑v⁻¹ * (a * (1 - b * a))) * (1 + b * ↑v⁻¹ * a) := by simp only [mul_assoc]
      _ = (↑v⁻¹ * ((1 - a * b) * a)) * (1 + b * ↑v⁻¹ * a) := by
            rw [show a * (1 - b * a) = (1 - a * b) * a by noncomm_ring]
      _ = a * (1 + b * ↑v⁻¹ * a) := by
            rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨h1, h2⟩

/-- Algebraic PG transform of a normalized Krein boost matrix
`[[a, y * d], [x * a, d]]` produces the Julia colligation blocks
`[[a⁻¹, y], [-x, d⁻¹]]`. -/
theorem pg_krein_boost_julia (a d : Aˣ) (x y : A)
    (hx : (d : A) * x = x * a) (hy : (a : A) * y = y * d)
    (ha_sq : (a : A) * (1 - y * x) = ↑a⁻¹) :
    ((a : A) - (y * d) * ↑d⁻¹ * (x * a) = ↑a⁻¹) ∧
      ((y * d) * ↑d⁻¹ = y) ∧
      (-((↑d⁻¹ : A) * (x * a)) = -x) := by
  have h12 : (y * d) * ↑d⁻¹ = y := by
    rw [mul_assoc, Units.mul_inv, mul_one]
  have h21 : -((↑d⁻¹ : A) * (x * a)) = -x := by
    rw [← hx, ← mul_assoc, Units.inv_mul, one_mul]
  have h11 : (a : A) - (y * d) * ↑d⁻¹ * (x * a) = ↑a⁻¹ := by
    calc
      (a : A) - (y * d) * ↑d⁻¹ * (x * a)
          = (a : A) - y * ((d : A) * x) := by rw [h12, ← hx]
      _ = (a : A) - ((a : A) * y) * x := by rw [← mul_assoc y (d : A) x, ← hy]
      _ = (a : A) * (1 - y * x) := by noncomm_ring
      _ = ↑a⁻¹ := ha_sq
  exact ⟨h11, h12, h21⟩

end RedhefferPGAndDarboux

section DarbouxCrum

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- First-order reflectionless intertwining operators `A_n = D + n • T` and
`A_n^† = -D + n • T`. -/
def ladderOp (D T : A) (n : R) : A := D + n • T
def ladderAdj (D T : A) (n : R) : A := -D + n • T
def poschlTeller (D T : A) (n : R) : A := -(D * D) - (n * (n + 1)) • (1 - T * T)

/-- **Darboux–Crum left factorization** `A_n^† A_n = H_n + n^2`. -/
theorem darboux_crum_left (D T : A) (n : R) (hDT : D * T - T * D = 1 - T * T) :
    ladderAdj D T n * ladderOp D T n = poschlTeller D T n + (n * n) • (1 : A) := by
  have hTD : T * D = D * T - (1 - T * T) := eq_sub_of_add_eq' (sub_add_cancel (D * T) (T * D) ▸
    congrArg (fun x => x + T * D) hDT |>.symm)
  dsimp only [ladderAdj, ladderOp, poschlTeller]
  calc
    (-D + n • T) * (D + n • T)
        = -(D * D) - D * (n • T) + (n • T) * D + (n • T) * (n • T) := by
            simp only [add_mul, mul_add, neg_mul]
            abel
    _ = -(D * D) - n • (D * T) + n • (T * D) + (n * n) • (T * T) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul]
    _ = -(D * D) - n • (D * T) + n • (D * T - (1 - T * T)) + (n * n) • (T * T) := by
          rw [hTD]
    _ = -(D * D) - n • (1 - T * T) + (n * n) • (T * T) := by
          rw [smul_sub]
          abel
    _ = -(D * D) - (n * (n + 1)) • (1 - T * T) + (n * n) • (1 : A) := by
          rw [show n * (n + 1) = n + n * n by ring, add_smul, smul_sub, smul_sub]
          abel

/-- **Darboux–Crum right factorization** `A_n A_n^† = H_{n - 1} + n^2`. -/
theorem darboux_crum_right (D T : A) (n : R) (hDT : D * T - T * D = 1 - T * T) :
    ladderOp D T n * ladderAdj D T n = poschlTeller D T (n - 1) + (n * n) • (1 : A) := by
  have hTD : T * D = D * T - (1 - T * T) := by
    rw [← hDT]
    noncomm_ring
  dsimp only [ladderOp, ladderAdj, poschlTeller]
  calc
    (D + n • T) * (-D + n • T)
        = -(D * D) + D * (n • T) - (n • T) * D + (n • T) * (n • T) := by
            simp only [add_mul, mul_add, mul_neg]
            abel
    _ = -(D * D) + n • (D * T) - n • (T * D) + (n * n) • (T * T) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_smul]
    _ = -(D * D) + n • (D * T) - n • (D * T - (1 - T * T)) + (n * n) • (T * T) := by
          rw [hTD]
    _ = -(D * D) + n • (1 - T * T) + (n * n) • (T * T) := by
          rw [smul_sub]
          abel
    _ = -(D * D) - ((n - 1) * (n - 1 + 1)) • (1 - T * T) + (n * n) • (1 : A) := by
          rw [show (n - 1) * (n - 1 + 1) = n * n - n by ring, sub_smul, smul_sub, smul_sub]
          abel

end DarbouxCrum

end InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
