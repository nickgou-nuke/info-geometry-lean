/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Halmos Central Three-Summand Bruhat Resolution & Kato Direct Rotation

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]` and `*`-rings `[Ring A] [StarRing A]` of Halmos's two-projection central decomposition
applied to two Bogoliubov projectors `P, Q : A`:

1. **Center Membership of Kato's Overlap `Υ = P Q + (1 - Q)(1 - P)`:**
   - `katoUpsilon_eq_sq : katoUpsilon P Q = (P + Q - 1) * (P + Q - 1)`
   - `katoUpsilon_eq_one_sub_diff_sq : katoUpsilon P Q = 1 - (P - Q) * (P - Q)`
   - `katoUpsilon_comm_left` & `katoUpsilon_comm_right`: `Υ` commutes with both `P` and `Q`.

2. **Halmos Central Resolution (`P₀ + P₁ + P₂ = 1`):**
   - `P₀`: Bruhat / Thouless-chart horizon (`P₀ * Q = P₀ * (1 - P)`), annihilating `Υ` (`P₀ * Υ = 0`)
     and carrying unit defect `(P - Q)²` (`P₀ * (P - Q)² = P₀`).
   - `P₁`: coinciding fixed summand (`P₁ * Q = P₁ * P`), where `P₁ * (P - Q) = 0` and `P₁ * Υ = P₁`.
   - `P₂`: generic Type `I₂` summand supporting `0 < Υ < 1`.
   - **Exact Trace & Operator Split:**
     `diff_sq_eq_horizon_add_generic : (P - Q) * (P - Q) = P₀ + P₂ * (1 - katoUpsilon P Q)`
     and `trace_diff_sq_split` for any additive functional `τ : A →+ M`.

3. **Kato Direct Rotation on the Non-Horizon Summand (`P₁ + P₂ = 1 - P₀`):**
   - `katoIntertwiner P Q := Q * P + (1 - Q) * (1 - P)` satisfies
     `katoIntertwiner_intertwine : katoIntertwiner P Q * P = Q * katoIntertwiner P Q` and
     `star W * W = katoUpsilon P Q = W * star W`.
   - Paired with a central self-adjoint inverse square root `S` on `P₁ + P₂`,
     `U_K := katoIntertwiner P Q * S` is a partial isometry on `P₁ + P₂` intertwining `P` and `Q`,
     becoming a full unitary `U_K * P * star U_K = Q` on the open Thouless / Bruhat cell `P₀ = 0`.
-/

namespace InfoGeometry.OperatorAlgebra.HalmosCentralBruhatResolution

section RingCore

variable {A : Type*} [Ring A]

/-- Kato's two-projection overlap operator `Υ(P, Q) = P Q + (1 - Q)(1 - P)`. -/
def katoUpsilon (P Q : A) : A := P * Q + (1 - Q) * (1 - P)

/-- Kato's asymmetric intertwiner `W(P, Q) = Q P + (1 - Q)(1 - P)` mapping `P`-eigenvectors
to `Q`-eigenvectors. -/
def katoIntertwiner (P Q : A) : A := Q * P + (1 - Q) * (1 - P)

theorem katoUpsilon_symm (P Q : A) (_hP : P * P = P) (_hQ : Q * Q = Q) :
    katoUpsilon P Q = katoUpsilon Q P := by
  unfold katoUpsilon
  calc
    P * Q + (1 - Q) * (1 - P) = 1 - P - Q + P * Q + Q * P := by noncomm_ring
    _ = Q * P + (1 - P) * (1 - Q) := by noncomm_ring

theorem katoUpsilon_eq_sq (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    katoUpsilon P Q = (P + Q - 1) * (P + Q - 1) := by
  unfold katoUpsilon
  calc
    P * Q + (1 - Q) * (1 - P) = 1 - P - Q + P * Q + Q * P := by noncomm_ring
    _ = (P * P) + (Q * Q) - P - Q + P * Q + Q * P - P - Q + 1 := by rw [hP, hQ]; noncomm_ring
    _ = (P + Q - 1) * (P + Q - 1) := by noncomm_ring

theorem katoUpsilon_eq_one_sub_diff_sq (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    katoUpsilon P Q = 1 - (P - Q) * (P - Q) := by
  unfold katoUpsilon
  calc
    P * Q + (1 - Q) * (1 - P) = 1 - P - Q + P * Q + Q * P := by noncomm_ring
    _ = 1 - (P * P) - (Q * Q) + P * Q + Q * P := by rw [hP, hQ]
    _ = 1 - (P - Q) * (P - Q) := by noncomm_ring

theorem diff_sq_eq_one_sub_katoUpsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    (P - Q) * (P - Q) = 1 - katoUpsilon P Q := by
  rw [katoUpsilon_eq_one_sub_diff_sq P Q hP hQ]
  noncomm_ring

theorem katoUpsilon_comm_left (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    P * katoUpsilon P Q = katoUpsilon P Q * P := by
  rw [katoUpsilon_eq_one_sub_diff_sq P Q hP hQ]
  have hp1 : P * (1 - (P - Q) * (P - Q)) = P * Q * P := by
    calc
      P * (1 - (P - Q) * (P - Q))
          = P - (P * P) * P + (P * P) * Q + P * Q * P - P * (Q * Q) := by noncomm_ring
      _ = P * Q * P := by rw [hP, hQ, hP]; noncomm_ring
  have hp2 : (1 - (P - Q) * (P - Q)) * P = P * Q * P := by
    calc
      (1 - (P - Q) * (P - Q)) * P
          = P - P * (P * P) + P * Q * P + Q * (P * P) - (Q * Q) * P := by noncomm_ring
      _ = P * Q * P := by rw [hP, hQ, hP]; noncomm_ring
  rw [hp1, hp2]

theorem katoUpsilon_comm_right (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    Q * katoUpsilon P Q = katoUpsilon P Q * Q := by
  rw [katoUpsilon_symm P Q hP hQ]
  exact katoUpsilon_comm_left Q P hQ hP

theorem proj_mul_katoUpsilon (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    P * katoUpsilon P Q = P * Q * P := by
  rw [katoUpsilon_eq_one_sub_diff_sq P Q hP hQ]
  calc
    P * (1 - (P - Q) * (P - Q))
        = P - (P * P) * P + (P * P) * Q + P * Q * P - P * (Q * Q) := by noncomm_ring
    _ = P * Q * P := by rw [hP, hQ, hP]; noncomm_ring

theorem katoIntertwiner_intertwine (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) :
    katoIntertwiner P Q * P = Q * katoIntertwiner P Q := by
  unfold katoIntertwiner
  calc
    (Q * P + (1 - Q) * (1 - P)) * P = Q * (P * P) + (1 - Q) * (P - P * P) := by noncomm_ring
    _ = Q * P := by rw [hP]; noncomm_ring
    _ = (Q * Q) * P + (Q - Q * Q) * (1 - P) := by rw [hQ]; noncomm_ring
    _ = Q * (Q * P + (1 - Q) * (1 - P)) := by noncomm_ring

/-- Abstract Halmos central 3-summand decomposition `P₀ + P₁ + P₂ = 1` for projections `P, Q`,
isolating the Bruhat/Thouless horizon `P₀`, coinciding fixed summand `P₁`, and generic block `P₂`. -/
structure HalmosCentralResolution (P Q : A) where
  P0 : A
  P1 : A
  P2 : A
  P0_idem : P0 * P0 = P0
  P1_idem : P1 * P1 = P1
  P2_idem : P2 * P2 = P2
  orthog_01 : P0 * P1 = 0
  orthog_02 : P0 * P2 = 0
  orthog_10 : P1 * P0 = 0
  orthog_12 : P1 * P2 = 0
  orthog_20 : P2 * P0 = 0
  orthog_21 : P2 * P1 = 0
  complete : P0 + P1 + P2 = 1
  P0_comm_P : P0 * P = P * P0
  P0_comm_Q : P0 * Q = Q * P0
  P1_comm_P : P1 * P = P * P1
  P1_comm_Q : P1 * Q = Q * P1
  P2_comm_P : P2 * P = P * P2
  P2_comm_Q : P2 * Q = Q * P2
  horizon_rel : P0 * Q = P0 * (1 - P)
  coincide_rel : P1 * Q = P1 * P

namespace HalmosCentralResolution

variable {P Q : A} (H : HalmosCentralResolution P Q)

theorem horizon_annihilates_upsilon (hP : P * P = P) (_hQ : Q * Q = Q) :
    H.P0 * katoUpsilon P Q = 0 := by
  unfold katoUpsilon
  calc
    H.P0 * (P * Q + (1 - Q) * (1 - P))
        = (H.P0 * P) * Q + (H.P0 - H.P0 * Q) * (1 - P) := by noncomm_ring
    _ = (P * H.P0) * Q + (H.P0 - H.P0 * (1 - P)) * (1 - P) := by
          rw [H.P0_comm_P, H.horizon_rel]
    _ = P * (H.P0 * Q) + H.P0 * (P - P * P) := by noncomm_ring
    _ = P * (H.P0 * (1 - P)) + H.P0 * (P - P * P) := by rw [H.horizon_rel]
    _ = (P * H.P0) * (1 - P) + H.P0 * (P - P * P) := by noncomm_ring
    _ = (H.P0 * P) * (1 - P) + H.P0 * (P - P * P) := by rw [← H.P0_comm_P]
    _ = H.P0 * (P - P * P) + H.P0 * (P - P * P) := by noncomm_ring
    _ = 0 := by rw [hP]; noncomm_ring

theorem horizon_diff_sq (hP : P * P = P) (hQ : Q * Q = Q) :
    H.P0 * ((P - Q) * (P - Q)) = H.P0 := by
  rw [diff_sq_eq_one_sub_katoUpsilon P Q hP hQ, mul_sub, mul_one,
    H.horizon_annihilates_upsilon hP hQ, sub_zero]

theorem coincide_diff_zero : H.P1 * (P - Q) = 0 := by
  rw [mul_sub, H.coincide_rel, sub_self]

theorem coincide_upsilon (hP : P * P = P) (hQ : Q * Q = Q) :
    H.P1 * katoUpsilon P Q = H.P1 := by
  rw [katoUpsilon_eq_one_sub_diff_sq P Q hP hQ, mul_sub, mul_one, ← mul_assoc,
    H.coincide_diff_zero, zero_mul, sub_zero]

theorem diff_sq_eq_horizon_add_generic (hP : P * P = P) (hQ : Q * Q = Q) :
    (P - Q) * (P - Q) = H.P0 + H.P2 * (1 - katoUpsilon P Q) := by
  have h1 : H.P1 * ((P - Q) * (P - Q)) = 0 := by
    rw [← mul_assoc, H.coincide_diff_zero, zero_mul]
  calc
    (P - Q) * (P - Q) = 1 * ((P - Q) * (P - Q)) := (one_mul _).symm
    _ = (H.P0 + H.P1 + H.P2) * ((P - Q) * (P - Q)) := by rw [H.complete]
    _ = H.P0 * ((P - Q) * (P - Q)) + H.P1 * ((P - Q) * (P - Q)) +
          H.P2 * ((P - Q) * (P - Q)) := by noncomm_ring
    _ = H.P0 + 0 + H.P2 * (1 - katoUpsilon P Q) := by
          rw [H.horizon_diff_sq hP hQ, h1, diff_sq_eq_one_sub_katoUpsilon P Q hP hQ]
    _ = H.P0 + H.P2 * (1 - katoUpsilon P Q) := by rw [add_zero]

/-- **Exact Trace Split of Frobenius Distance `(P - Q)²`**: separates the quantized horizon defect
`τ P₀` from the generic Type `I₂` curvature/overlap contribution `τ (P₂ * (1 - Υ))`. -/
theorem trace_diff_sq_split {M : Type*} [AddCommMonoid M] (τ : A →+ M)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    τ ((P - Q) * (P - Q)) = τ H.P0 + τ (H.P2 * (1 - katoUpsilon P Q)) := by
  rw [H.diff_sq_eq_horizon_add_generic hP hQ, map_add]

theorem one_sub_horizon_eq : 1 - H.P0 = H.P1 + H.P2 := by
  have hc := H.complete
  calc
    1 - H.P0 = (H.P0 + H.P1 + H.P2) - H.P0 := by rw [hc]
    _ = H.P1 + H.P2 := by noncomm_ring

theorem upsilon_mul_one_sub_horizon (hP : P * P = P) (hQ : Q * Q = Q) :
    katoUpsilon P Q * (1 - H.P0) = katoUpsilon P Q := by
  have hcomm0 : H.P0 * katoUpsilon P Q = katoUpsilon P Q * H.P0 := by
    unfold katoUpsilon
    calc
      H.P0 * (P * Q + (1 - Q) * (1 - P))
          = (H.P0 * P) * Q + (H.P0 - H.P0 * Q) * (1 - P) := by noncomm_ring
      _ = (P * H.P0) * Q + (H.P0 - Q * H.P0) * (1 - P) := by
          rw [H.P0_comm_P, H.P0_comm_Q]
      _ = P * (H.P0 * Q) + (1 - Q) * (H.P0 * (1 - P)) := by noncomm_ring
      _ = P * (Q * H.P0) + (1 - Q) * ((1 - P) * H.P0) := by
          rw [H.P0_comm_Q]
          congr 2
          rw [mul_sub, sub_mul, mul_one, one_mul, H.P0_comm_P]
      _ = (P * Q + (1 - Q) * (1 - P)) * H.P0 := by noncomm_ring
  rw [mul_sub, mul_one, ← hcomm0, H.horizon_annihilates_upsilon hP hQ, sub_zero]

end HalmosCentralResolution

end RingCore

section StarRingCore

variable {A : Type*} [Ring A] [StarRing A]

theorem katoUpsilon_star (P Q : A) (hP_sa : star P = P) (hQ_sa : star Q = Q) :
    star (katoUpsilon P Q) = katoUpsilon P Q := by
  unfold katoUpsilon
  simp only [star_add, star_mul, star_sub, star_one, hP_sa, hQ_sa]
  noncomm_ring

theorem katoIntertwiner_star_mul (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q) (hP_sa : star P = P) (hQ_sa : star Q = Q) :
    star (katoIntertwiner P Q) * katoIntertwiner P Q = katoUpsilon P Q := by
  unfold katoIntertwiner katoUpsilon
  simp only [star_add, star_mul, star_sub, star_one, hP_sa, hQ_sa]
  calc
    (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P))
        = P * (Q * Q) * P + P * (Q - Q * Q) * (1 - P) +
            (1 - P) * (Q - Q * Q) * P + (1 - P) * ((1 - Q) * (1 - Q)) * (1 - P) := by
            noncomm_ring
    _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by
          have h1mQ : (1 - Q) * (1 - Q) = 1 - Q := by
            calc
              (1 - Q) * (1 - Q) = 1 - 2 * Q + Q * Q := by noncomm_ring
              _ = 1 - Q := by rw [hQ]; noncomm_ring
          rw [hQ, h1mQ]
          noncomm_ring
    _ = 1 - P - Q + P * Q + Q * P := by
          calc
            P * Q * P + (1 - P) * (1 - Q) * (1 - P)
                = P * Q * P + (1 - P - P + P * P) - (Q - P * Q - Q * P + P * Q * P) := by
                    noncomm_ring
            _ = 1 - P - Q + P * Q + Q * P := by rw [hP]; noncomm_ring
    _ = P * Q + (1 - Q) * (1 - P) := by noncomm_ring

theorem katoIntertwiner_mul_star (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q) (hP_sa : star P = P) (hQ_sa : star Q = Q) :
    katoIntertwiner P Q * star (katoIntertwiner P Q) = katoUpsilon P Q := by
  unfold katoIntertwiner katoUpsilon
  simp only [star_add, star_mul, star_sub, star_one, hP_sa, hQ_sa]
  calc
    (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q))
        = Q * (P * P) * Q + Q * (P - P * P) * (1 - Q) +
            (1 - Q) * (P - P * P) * Q + (1 - Q) * ((1 - P) * (1 - P)) * (1 - Q) := by
            noncomm_ring
    _ = Q * P * Q + (1 - Q) * (1 - P) * (1 - Q) := by
          have h1mP : (1 - P) * (1 - P) = 1 - P := by
            calc
              (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
              _ = 1 - P := by rw [hP]; noncomm_ring
          rw [hP, h1mP]
          noncomm_ring
    _ = 1 - P - Q + P * Q + Q * P := by
          calc
            Q * P * Q + (1 - Q) * (1 - P) * (1 - Q)
                = Q * P * Q + (1 - Q - Q + Q * Q) - (P - Q * P - P * Q + Q * P * Q) := by
                    noncomm_ring
            _ = 1 - P - Q + P * Q + Q * P := by rw [hQ]; noncomm_ring
    _ = P * Q + (1 - Q) * (1 - P) := by noncomm_ring

/-- **Kato Direct Rotation on `(1 - P₀)`**: Given a central self-adjoint inverse square root `S`
of `katoUpsilon P Q` supported on `P_reg = 1 - P₀` (`S * S * Υ = P_reg`, `[S, W] = 0`),
`U_K := katoIntertwiner P Q * S` is a partial isometry on `P_reg` intertwining `P` and `Q`.
On the open Bruhat / Thouless cell (`P₀ = 0`, so `P_reg = 1`), `U_K` is a full unitary
(`star U_K * U_K = 1 = U_K * star U_K`) with `U_K * P * star U_K = Q`. -/
theorem katoDirectRotation_partial_isometry (P Q S P_reg : A)
    (hP : P * P = P) (hQ : Q * Q = Q) (hP_sa : star P = P) (hQ_sa : star Q = Q)
    (hS_sa : star S = S)
    (hS_inv : S * S * katoUpsilon P Q = P_reg)
    (hS_comm_W : S * katoIntertwiner P Q = katoIntertwiner P Q * S)
    (hS_comm_Ws : S * star (katoIntertwiner P Q) = star (katoIntertwiner P Q) * S)
    (hS_comm_P : S * P = P * S) :
    let U_K := katoIntertwiner P Q * S
    star U_K * U_K = P_reg ∧ U_K * star U_K = P_reg ∧ U_K * P = Q * U_K := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc
      star (katoIntertwiner P Q * S) * (katoIntertwiner P Q * S)
          = (S * star (katoIntertwiner P Q)) * (katoIntertwiner P Q * S) := by
              rw [star_mul, hS_sa]
      _ = (S * star (katoIntertwiner P Q)) * (S * katoIntertwiner P Q) := by
              rw [← hS_comm_W]
      _ = S * (star (katoIntertwiner P Q) * S) * katoIntertwiner P Q := by
              noncomm_ring
      _ = S * (S * star (katoIntertwiner P Q)) * katoIntertwiner P Q := by
              rw [← hS_comm_Ws]
      _ = S * S * (star (katoIntertwiner P Q) * katoIntertwiner P Q) := by
              noncomm_ring
      _ = P_reg := by rw [katoIntertwiner_star_mul P Q hP hQ hP_sa hQ_sa, hS_inv]
  · calc
      (katoIntertwiner P Q * S) * star (katoIntertwiner P Q * S)
          = (katoIntertwiner P Q * S) * (S * star (katoIntertwiner P Q)) := by
              rw [star_mul, hS_sa]
      _ = (S * katoIntertwiner P Q) * (S * star (katoIntertwiner P Q)) := by
              rw [← hS_comm_W]
      _ = S * (katoIntertwiner P Q * S) * star (katoIntertwiner P Q) := by
              noncomm_ring
      _ = S * (S * katoIntertwiner P Q) * star (katoIntertwiner P Q) := by
              rw [← hS_comm_W]
      _ = S * S * (katoIntertwiner P Q * star (katoIntertwiner P Q)) := by
              noncomm_ring
      _ = P_reg := by rw [katoIntertwiner_mul_star P Q hP hQ hP_sa hQ_sa, hS_inv]
  · calc
      (katoIntertwiner P Q * S) * P = katoIntertwiner P Q * (S * P) := by noncomm_ring
      _ = katoIntertwiner P Q * (P * S) := by rw [hS_comm_P]
      _ = (katoIntertwiner P Q * P) * S := by noncomm_ring
      _ = (Q * katoIntertwiner P Q) * S := by rw [katoIntertwiner_intertwine P Q hP hQ]
      _ = Q * (katoIntertwiner P Q * S) := by noncomm_ring

theorem katoDirectRotation_conj (P Q U_K : A)
    (h_unit : U_K * star U_K = 1) (h_intertwine : U_K * P = Q * U_K) :
    U_K * P * star U_K = Q := by
  calc
    U_K * P * star U_K = (U_K * P) * star U_K := rfl
    _ = (Q * U_K) * star U_K := by rw [h_intertwine]
    _ = Q * (U_K * star U_K) := by noncomm_ring
    _ = Q := by rw [h_unit, mul_one]

end StarRingCore

end InfoGeometry.OperatorAlgebra.HalmosCentralBruhatResolution
