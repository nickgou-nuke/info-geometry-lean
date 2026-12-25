/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.PeirceSpine.ZitterbewegungVelocity

/-!
# Pure Spinor Ideals, Cartan Involution, and Zitterbewegung Mass Bridge

Connects the Peirce two-sheet minimal ideals (`P * B` and `(1 - P) * B`),
the Cartan involution `θ(X) = invS P * X * invS P`, the off-diagonal mass
coupling `genPhi P A C`, the chiral zitterbewegung velocity `zitterVelocity`,
and the Closed-Loop Metriplectic rotor `omegaRot P (genPhi P A C)`.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceSpine

open InfoGeometry.OperatorAlgebra

section PureSpinorMassZitter

variable {B : Type*} [Ring B]

/-- Cartan involution `θ_P(X) = invS P * X * invS P` associated with an idempotent `P`. -/
def cartanTheta (P X : B) : B :=
  invS P * X * invS P

theorem invS_sq {P : B} (hP : P * P = P) :
    invS P * invS P = 1 := by
  unfold invS
  calc (P - (1 - P)) * (P - (1 - P))
      = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
    _ = 4 * P - 4 * P + 1 := by rw [hP]
    _ = 1 := by noncomm_ring

theorem cartanTheta_involutive {P : B} (hP : P * P = P) (X : B) :
    cartanTheta P (cartanTheta P X) = X := by
  unfold cartanTheta
  have hsq : invS P * invS P = 1 := invS_sq hP
  calc invS P * (invS P * X * invS P) * invS P
      = (invS P * invS P) * X * (invS P * invS P) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hsq]
    _ = X := by noncomm_ring

/-- **Massless Limit (Uncoupled Pure-Spinor Ideals):**
When off-diagonal mass coupling vanishes (`A = 0`, `C = 0`), `genPhi P 0 0 = 0`,
`peirceMassDirac P 0 0 = invS P`, and `zitterVelocity P 0 0 = 0` (no trembling). -/
theorem massless_pure_spinor_ideal_decoupled (P : B) :
    genPhi P (0 : B) 0 = 0 ∧
    peirceMassDirac P (0 : B) 0 = invS P ∧
    zitterVelocity P (0 : B) 0 = 0 := by
  have hphi : genPhi P (0 : B) 0 = 0 := by
    unfold genPhi conePlus coneMinus
    simp
  refine ⟨hphi, ?_, ?_⟩
  · unfold peirceMassDirac
    rw [hphi, add_zero]
  · unfold zitterVelocity peirceMassDirac
    rw [hphi, add_zero]
    unfold comm
    exact sub_self (invS P * invS P)

/-- **Sheet-Purity Breaking by Off-Diagonal Mass:**
`genPhi P A C` has zero diagonal Peirce corners (`P * genPhi * P = 0`,
`(1 - P) * genPhi * (1 - P) = 0`) and maps the positive ideal `(1 - P) * B`
into `P * B` and vice versa. -/
theorem mass_offdiag_sheet_mixing {P : B} (hP : P * P = P) (A C : B) :
    P * genPhi P A C * P = 0 ∧
    (1 - P) * genPhi P A C * (1 - P) = 0 ∧
    P * genPhi P A C * (1 - P) = P * A * (1 - P) ∧
    (1 - P) * genPhi P A C * P = (1 - P) * C * P := by
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - 2 * P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  unfold genPhi conePlus coneMinus
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc P * (P * A * (1 - P) + (1 - P) * C * P) * P
        = (P * P) * A * ((1 - P) * P) + (P * (1 - P)) * C * (P * P) := by noncomm_ring
      _ = P * A * 0 + 0 * C * P := by rw [hP, h1P, hP1]
      _ = 0 := by noncomm_ring
  · calc (1 - P) * (P * A * (1 - P) + (1 - P) * C * P) * (1 - P)
        = ((1 - P) * P) * A * ((1 - P) * (1 - P)) + ((1 - P) * (1 - P)) * C * (P * (1 - P)) := by noncomm_ring
      _ = 0 * A * (1 - P) + (1 - P) * C * 0 := by rw [h1P, h11, hP1]
      _ = 0 := by noncomm_ring
  · calc P * (P * A * (1 - P) + (1 - P) * C * P) * (1 - P)
        = (P * P) * A * ((1 - P) * (1 - P)) + (P * (1 - P)) * C * (P * (1 - P)) := by noncomm_ring
      _ = P * A * (1 - P) + 0 * C * 0 := by rw [hP, h11, hP1]
      _ = P * A * (1 - P) := by noncomm_ring
  · calc (1 - P) * (P * A * (1 - P) + (1 - P) * C * P) * P
        = ((1 - P) * P) * A * ((1 - P) * P) + ((1 - P) * (1 - P)) * C * (P * P) := by noncomm_ring
      _ = 0 * A * 0 + (1 - P) * C * P := by rw [h1P, h11, hP]
      _ = (1 - P) * C * P := by noncomm_ring

/-- **Cartan Boost Parity of Mass (`θ_P(Φ) = -Φ`):**
Under the Cartan involution `θ_P(X) = invS P * X * invS P`, the off-diagonal
mass operator `genPhi P A C` is strictly `θ_P`-odd (lives in `𝔭`). -/
theorem cartanTheta_genPhi_neg {P : B} (hP : P * P = P) (A C : B) :
    cartanTheta P (genPhi P A C) = -(genPhi P A C) := by
  have hinv_P : invS P * P = P := by
    unfold invS
    calc (P - (1 - P)) * P = 2 * (P * P) - P := by noncomm_ring
      _ = 2 * P - P := by rw [hP]
      _ = P := by noncomm_ring
  have hP_inv : P * invS P = P := by
    unfold invS
    calc P * (P - (1 - P)) = 2 * (P * P) - P := by noncomm_ring
      _ = 2 * P - P := by rw [hP]
      _ = P := by noncomm_ring
  have hinv_1P : invS P * (1 - P) = -(1 - P) := by
    unfold invS
    calc (P - (1 - P)) * (1 - P) = 3 * P - 2 * (P * P) - 1 := by noncomm_ring
      _ = 3 * P - 2 * P - 1 := by rw [hP]
      _ = -(1 - P) := by noncomm_ring
  have h1P_inv : (1 - P) * invS P = -(1 - P) := by
    unfold invS
    calc (1 - P) * (P - (1 - P)) = 3 * P - 2 * (P * P) - 1 := by noncomm_ring
      _ = 3 * P - 2 * P - 1 := by rw [hP]
      _ = -(1 - P) := by noncomm_ring
  unfold cartanTheta genPhi conePlus coneMinus
  calc invS P * (P * A * (1 - P) + (1 - P) * C * P) * invS P
      = (invS P * P) * A * ((1 - P) * invS P) + (invS P * (1 - P)) * C * (P * invS P) := by noncomm_ring
    _ = P * A * (-(1 - P)) + (-(1 - P)) * C * P := by rw [hinv_P, h1P_inv, hinv_1P, hP_inv]
    _ = -(P * A * (1 - P) + (1 - P) * C * P) := by noncomm_ring

/-- **Zitterbewegung Velocity = Closed-Loop Metriplectic Rotor:**
`zitterVelocity P A C = -(2 : ℤ) • omegaRot P (genPhi P A C)`.
The metriplectic commutator `[P, M]` is literally `-1/2` of the Zitterbewegung velocity. -/
theorem zitterVelocity_eq_neg_two_omegaRot {P : B} (hP : P * P = P) (A C : B) :
    zitterVelocity P A C = -(2 : ℤ) • (P * genPhi P A C - genPhi P A C * P) := by
  have hP1 : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have h1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - 2 * P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  have h_omega : P * genPhi P A C - genPhi P A C * P = genJ P A C := by
    unfold genPhi genJ conePlus coneMinus
    calc P * (P * A * (1 - P) + (1 - P) * C * P) - (P * A * (1 - P) + (1 - P) * C * P) * P
        = (P * P) * A * (1 - P) + (P * (1 - P)) * C * P -
          (P * A * ((1 - P) * P) + (1 - P) * C * (P * P)) := by noncomm_ring
      _ = P * A * (1 - P) + 0 * C * P - (P * A * 0 + (1 - P) * C * P) := by rw [hP, hP1, h1P]
      _ = P * A * (1 - P) - (1 - P) * C * P := by noncomm_ring
  rw [h_omega]
  have hz : zitterVelocity P A C = -(2 : ℤ) • genJ P A C := by
    unfold zitterVelocity peirceMassDirac comm invS genPhi genJ conePlus coneMinus
    calc (P - (1 - P) + (P * A * (1 - P) + (1 - P) * C * P)) * (P - (1 - P)) -
          (P - (1 - P)) * (P - (1 - P) + (P * A * (1 - P) + (1 - P) * C * P))
        = (P * A * (1 - P) + (1 - P) * C * P) * (P - (1 - P)) -
          (P - (1 - P)) * (P * A * (1 - P) + (1 - P) * C * P) := by noncomm_ring
      _ = 2 * P * A * ((1 - P) * P) - P * A * (1 - P) + 2 * (1 - P) * C * (P * P) - (1 - P) * C * P -
          (2 * (P * P) * A * (1 - P) - P * A * (1 - P) + 2 * (P * (1 - P)) * C * P - (1 - P) * C * P) := by noncomm_ring
      _ = 2 * P * A * 0 - P * A * (1 - P) + 2 * (1 - P) * C * P - (1 - P) * C * P -
          (2 * P * A * (1 - P) - P * A * (1 - P) + 2 * 0 * C * P - (1 - P) * C * P) := by rw [hP, h1P, hP1]
      _ = -(2 : ℤ) • (P * A * (1 - P) - (1 - P) * C * P) := by
          rw [neg_smul, two_zsmul]; noncomm_ring
  exact hz

/-- **Discrete CPT Equivariance (Ring Automorphism):**
If `Θ : B →+* B` commutes with `star` and fixes `R` and `H`, then `Θ` fixes
`Ω = R * H - H * R`, the rational Cayley rotor `C = (1 - G) * inv1pG`,
and the updated projector `R_next = C * R * star C` at finite step size. -/
theorem cpt_auto_cayley_equivariant [Star B]
    (Θ : B →+* B) (hΘ_star : ∀ x : B, Θ (star x) = star (Θ x))
    {R H G inv1pG : B}
    (hR : Θ R = R) (hH : Θ H = H)
    (hG : Θ G = G) (hinv : (1 + G) * inv1pG = 1) (hinvL : inv1pG * (1 + G) = 1) :
    Θ (R * H - H * R) = R * H - H * R ∧
    Θ ((1 - G) * inv1pG) = (1 - G) * inv1pG ∧
    Θ (((1 - G) * inv1pG) * R * star ((1 - G) * inv1pG)) =
      ((1 - G) * inv1pG) * R * star ((1 - G) * inv1pG) := by
  have hΩ : Θ (R * H - H * R) = R * H - H * R := by
    rw [map_sub, map_mul, map_mul, hR, hH]
  have h1pG : Θ (1 + G) = 1 + G := by rw [map_add, map_one, hG]
  have hinv_eq : Θ inv1pG = inv1pG := by
    calc Θ inv1pG = 1 * Θ inv1pG := (one_mul _).symm
      _ = (inv1pG * (1 + G)) * Θ inv1pG := by rw [hinvL]
      _ = inv1pG * (Θ (1 + G) * Θ inv1pG) := by rw [h1pG, mul_assoc]
      _ = inv1pG * Θ ((1 + G) * inv1pG) := by rw [← map_mul]
      _ = inv1pG * Θ 1 := by rw [hinv]
      _ = inv1pG := by rw [map_one, mul_one]
  have hC : Θ ((1 - G) * inv1pG) = (1 - G) * inv1pG := by
    rw [map_mul, map_sub, map_one, hG, hinv_eq]
  refine ⟨hΩ, hC, ?_⟩
  rw [map_mul, map_mul, hC, hR, hΘ_star, hC]

/-- **Anti-Unitary CPT Conjugation Flips Commutator Sign (`t ↦ -t`):**
For `cptConj K X := K * star X * K` (`K² = 1`, `star K = K`), if `R` and `H`
are `cptConj`-invariant, then `cptConj K (R * H - H * R) = -(R * H - H * R)`. -/
theorem cptConj_comm_flip [StarRing B] {K R H : B}
    (hK_sq : K * K = 1)
    (hR : K * star R * K = R) (hH : K * star H * K = H) :
    K * star (R * H - H * R) * K = -(R * H - H * R) := by
  have hmul : ∀ X Y : B, K * star (X * Y) * K = (K * star Y * K) * (K * star X * K) := by
    intro X Y
    rw [star_mul]
    calc K * (star Y * star X) * K
        = K * star Y * 1 * star X * K := by simp only [mul_assoc, mul_one]
      _ = K * star Y * (K * K) * star X * K := by rw [hK_sq]
      _ = (K * star Y * K) * (K * star X * K) := by simp only [mul_assoc]
  rw [star_sub, mul_sub, sub_mul, hmul R H, hmul H R, hR, hH]
  exact neg_sub (R * H) (H * R) |>.symm

/-- **Doubled-Real Krein CPT Equivariance (`Θ * J = -J * Θ`, no complex `i`):**
In a real associative algebra with geometric unit `J` (`J² = -1`) and real CPT
involution `Θ` (`Θ² = 1`, `Θ * J = -J * Θ`), if `Θ` commutes with `G` (`Θ * G = G * Θ`),
then `Θ` commutes with the rational Cayley rotor `C = (1 - G) * inv1pG` and the
conjugated projector `R_next = C * R * C'`. -/
theorem real_cayley_cpt_equivariant
    {J Θ G inv1pG R C_adj : B}
    (hΘ_J : Θ * J = -J * Θ)
    (hG : Θ * G = G * Θ)
    (hinvR : (1 + G) * inv1pG = 1) (hinvL : inv1pG * (1 + G) = 1)
    (hR : Θ * R = R * Θ) (hCadj : Θ * C_adj = C_adj * Θ) :
    Θ * J + J * Θ = 0 ∧
    Θ * ((1 - G) * inv1pG) = ((1 - G) * inv1pG) * Θ ∧
    Θ * (((1 - G) * inv1pG) * R * C_adj) = (((1 - G) * inv1pG) * R * C_adj) * Θ := by
  have hanti : Θ * J + J * Θ = 0 := by
    rw [hΘ_J, neg_mul, neg_add_cancel]
  have h1pG : Θ * (1 + G) = (1 + G) * Θ := by
    calc Θ * (1 + G) = Θ + Θ * G := by noncomm_ring
      _ = Θ + G * Θ := by rw [hG]
      _ = (1 + G) * Θ := by noncomm_ring
  have hinv_comm : Θ * inv1pG = inv1pG * Θ := by
    calc Θ * inv1pG
        = 1 * (Θ * inv1pG) := (one_mul _).symm
      _ = (inv1pG * (1 + G)) * (Θ * inv1pG) := by rw [hinvL]
      _ = inv1pG * ((1 + G) * Θ) * inv1pG := by simp only [mul_assoc]
      _ = inv1pG * (Θ * (1 + G)) * inv1pG := by rw [h1pG]
      _ = inv1pG * Θ * ((1 + G) * inv1pG) := by simp only [mul_assoc]
      _ = inv1pG * Θ * 1 := by rw [hinvR]
      _ = inv1pG * Θ := mul_one _
  have hC : Θ * ((1 - G) * inv1pG) = ((1 - G) * inv1pG) * Θ := by
    calc Θ * ((1 - G) * inv1pG)
        = (Θ - Θ * G) * inv1pG := by noncomm_ring
      _ = (Θ - G * Θ) * inv1pG := by rw [hG]
      _ = (1 - G) * (Θ * inv1pG) := by noncomm_ring
      _ = (1 - G) * (inv1pG * Θ) := by rw [hinv_comm]
      _ = ((1 - G) * inv1pG) * Θ := by simp only [mul_assoc]
  refine ⟨hanti, hC, ?_⟩
  calc Θ * (((1 - G) * inv1pG) * R * C_adj)
      = (Θ * ((1 - G) * inv1pG)) * R * C_adj := by simp only [mul_assoc]
    _ = (((1 - G) * inv1pG) * Θ) * R * C_adj := by rw [hC]
    _ = ((1 - G) * inv1pG) * (Θ * R) * C_adj := by simp only [mul_assoc]
    _ = ((1 - G) * inv1pG) * (R * Θ) * C_adj := by rw [hR]
    _ = ((1 - G) * inv1pG) * R * (Θ * C_adj) := by simp only [mul_assoc]
    _ = ((1 - G) * inv1pG) * R * (C_adj * Θ) := by rw [hCadj]
    _ = (((1 - G) * inv1pG) * R * C_adj) * Θ := by simp only [mul_assoc]

end PureSpinorMassZitter

section DiscreteCPTEquivariance

/-- If a ring hom `Θ` fixes `G` and `(1 + G)` has two-sided inverse `P_inv`,
then `Θ` fixes `P_inv` and the rational Cayley rotor `C = (1 - G) * P_inv`. -/
theorem cpt_equivariant_cayley_rotor
    {B : Type*} [Ring B] (Θ : B →+* B) (G P_inv : B)
    (hG : Θ G = G)
    (hL_inv : P_inv * (1 + G) = 1)
    (hR_inv : (1 + G) * P_inv = 1) :
    Θ P_inv = P_inv ∧ Θ ((1 - G) * P_inv) = (1 - G) * P_inv := by
  have h1G : Θ (1 + G) = 1 + G := by rw [map_add, map_one, hG]
  have hPinv : Θ P_inv = P_inv := by
    calc Θ P_inv = Θ P_inv * 1 := (mul_one _).symm
      _ = Θ P_inv * ((1 + G) * P_inv) := by rw [hR_inv]
      _ = (Θ P_inv * Θ (1 + G)) * P_inv := by rw [h1G, mul_assoc]
      _ = Θ (P_inv * (1 + G)) * P_inv := by rw [← map_mul]
      _ = Θ 1 * P_inv := by rw [hL_inv]
      _ = P_inv := by rw [map_one, one_mul]
  refine ⟨hPinv, ?_⟩
  rw [map_mul, map_sub, map_one, hG, hPinv]

/-- **Discrete CPT Equivariance of the Closed-Loop Cayley Step:**
If an involution/homomorphism `Θ : B →+* B` preserves `R`, `H`, `K`, `star`, and
scalar damping `τ`, then `Θ` commutes with `Ω_rot = [R, -H]`, the Cayley rotor
`C = (1 - τ • Ω_rot) * P_inv`, and the updated state `R' = C * R * (K * star C * K)`. -/
theorem cpt_equivariant_metriplectic_step
    {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]
    (Θ : B →+* B) (K R H P_inv : B) (τ : ℝ)
    (hΘ_star : ∀ x, Θ (star x) = star (Θ x))
    (hΘ_smul : ∀ (c : ℝ) x, Θ (c • x) = c • Θ x)
    (hK : Θ K = K) (hR : Θ R = R) (hH : Θ H = H)
    (hL_inv : P_inv * (1 + τ • (R * (-H) - (-H) * R)) = 1)
    (hR_inv : (1 + τ • (R * (-H) - (-H) * R)) * P_inv = 1) :
    let Ω_rot := R * (-H) - (-H) * R
    let G := τ • Ω_rot
    let C := (1 - G) * P_inv
    let R' := C * R * (K * star C * K)
    Θ Ω_rot = Ω_rot ∧ Θ C = C ∧ Θ R' = R' := by
  intro Ω_rot G C R'
  have hΩ : Θ Ω_rot = Ω_rot := by
    dsimp [Ω_rot]
    rw [map_sub, map_mul, map_mul, map_neg, hR, hH]
  have hG : Θ G = G := by
    dsimp [G]
    rw [hΘ_smul, hΩ]
  have hC : Θ C = C := (cpt_equivariant_cayley_rotor Θ G P_inv hG hL_inv hR_inv).2
  have hR' : Θ R' = R' := by
    dsimp [R']
    simp only [map_mul]
    rw [hC, hR, hK, hΘ_star, hC]
  exact ⟨hΩ, hC, hR'⟩

end DiscreteCPTEquivariance

end InfoGeometry.OperatorAlgebra.PeirceSpine
