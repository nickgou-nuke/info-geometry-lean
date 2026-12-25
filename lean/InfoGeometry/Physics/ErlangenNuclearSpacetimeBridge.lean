/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

/-!
# Deprecated Forwarding Module: Physics Erlangen Nuclear Spacetime Bridge

All definitions and theorems formerly in
`InfoGeometry.Physics.ErlangenNuclearSpacetimeBridge` have been consolidated into:
- `InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge`
- `InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare` (`TripotentFrame`)

This module retains deprecated forwarding aliases for backwards compatibility.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.ErlangenNuclearSpacetimeBridge

open scoped BigOperators
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

noncomputable section

section PoincarePauliLubanski

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 (since := "2026-12-21")]
abbrev dot3 (u v : Fin 3 → ℝ) : ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 u v

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot (since := "2026-12-21")]
abbrev minkDot (a b : Fin 4 → ℝ) : ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot a b

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski (since := "2026-12-21")]
abbrev pauliLubanski (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec (since := "2026-12-21")]
abbrev boostXVec (c s : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s P

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXJ (since := "2026-12-21")]
abbrev boostXJ (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXJ c s J K

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXK (since := "2026-12-21")]
abbrev boostXK (c s : ℝ) (J K : Fin 3 → ℝ) : Fin 3 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXK c s J K

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_orth_momentum (since := "2026-12-21")]
theorem pauliLubanski_orth_momentum (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) P = 0 :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_orth_momentum J K P

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_rest_casimirs (since := "2026-12-21")]
theorem pauliLubanski_rest_casimirs (m : ℝ) (J K : Fin 3 → ℝ) :
    let P : Fin 4 → ℝ := fun i => if i = 0 then m else 0
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P P = m ^ 2 ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) =
      -(m ^ 2 * InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 J J) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_rest_casimirs m J K

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_boostX_covariant (since := "2026-12-21")]
theorem pauliLubanski_boostX_covariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXJ c s J K)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXK c s J K)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s P) =
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_boostX_covariant c s hcs J K P

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot_boostX_invariant (since := "2026-12-21")]
theorem minkDot_boostX_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (a b : Fin 4 → ℝ) :
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s a)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s b) =
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot a b :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot_boostX_invariant c s hcs a b

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.casimirs_boostX_invariant (since := "2026-12-21")]
theorem casimirs_boostX_invariant (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    let P' := InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXVec c s P
    let W' := InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXJ c s J K)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.boostXK c s J K) P'
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P' P' =
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P P ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot W' W' =
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P)
        (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.casimirs_boostX_invariant c s hcs J K P

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_cranked_z_state (since := "2026-12-21")]
theorem pauliLubanski_cranked_z_state (E Px Jz Kx : ℝ) :
    let P : Fin 4 → ℝ := ![E, Px, 0, 0]
    let J : Fin 3 → ℝ := ![0, 0, Jz]
    let K : Fin 3 → ℝ := ![Kx, 0, 0]
    let W := InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski J K P
    W = ![0, 0, 0, E * Jz] ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot W P = 0 ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot P P = E ^ 2 - Px ^ 2 ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.minkDot W W = -(E * Jz) ^ 2 :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauliLubanski_cranked_z_state E Px Jz Kx

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin (since := "2026-12-21")]
abbrev effectiveSpin (lam : ℝ) : ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin lam

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin_spec (since := "2026-12-21")]
theorem effectiveSpin_spec {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin lam ∧
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin lam *
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin lam + 1) = lam ∧
    ∀ s : ℝ, 0 ≤ s → s * (s + 1) = lam →
      s = InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin lam :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.effectiveSpin_spec hlam

end PoincarePauliLubanski

section FiveGradedSuperPoincare

@[deprecated TripotentFrame (since := "2026-12-21")]
abbrev Tripotent5 (A : Type*) [Ring A] := TripotentFrame A

namespace Tripotent5

variable {A : Type*} [Ring A] (F : TripotentFrame A)

@[deprecated TripotentFrame.P0 (since := "2026-12-21")]
abbrev P0 : A := F.P0

@[deprecated TripotentFrame.gradeM2 (since := "2026-12-21")]
abbrev gradeM2 (X : A) : A := F.gradeM2 X

@[deprecated TripotentFrame.gradeM1 (since := "2026-12-21")]
abbrev gradeM1 (X : A) : A := F.gradeM1 X

@[deprecated TripotentFrame.grade0 (since := "2026-12-21")]
abbrev grade0 (X : A) : A := F.grade0 X

@[deprecated TripotentFrame.gradeP1 (since := "2026-12-21")]
abbrev gradeP1 (X : A) : A := F.gradeP1 X

@[deprecated TripotentFrame.gradeP2 (since := "2026-12-21")]
abbrev gradeP2 (X : A) : A := F.gradeP2 X

@[deprecated TripotentFrame.P0_idem (since := "2026-12-21")]
theorem hP0_sq : F.P0 * F.P0 = F.P0 := F.P0_idem

@[deprecated TripotentFrame.Pp_P0 (since := "2026-12-21")]
theorem hPp_P0 : F.Pp * F.P0 = 0 := F.Pp_P0

@[deprecated TripotentFrame.P0_Pp (since := "2026-12-21")]
theorem hP0_Pp : F.P0 * F.Pp = 0 := F.P0_Pp

@[deprecated TripotentFrame.Pm_P0 (since := "2026-12-21")]
theorem hPm_P0 : F.Pm * F.P0 = 0 := F.Pm_P0

@[deprecated TripotentFrame.P0_Pm (since := "2026-12-21")]
theorem hP0_Pm : F.P0 * F.Pm = 0 := F.P0_Pm

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.five_grade_resolution_eq (since := "2026-12-21")]
theorem five_grade_resolution (X : A) :
    F.gradeM2 X + F.gradeM1 X + F.grade0 X + F.gradeP1 X + F.gradeP2 X = X :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.five_grade_resolution_eq F X

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.gradeP1_anticomm_eq_gradeP2 (since := "2026-12-21")]
theorem gradeP1_anticomm_eq_gradeP2 (Q₁ Q₂ : A) :
    F.gradeP1 Q₁ * F.gradeP1 Q₂ + F.gradeP1 Q₂ * F.gradeP1 Q₁ =
      F.gradeP2 (Q₁ * F.P0 * Q₂ + Q₂ * F.P0 * Q₁) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.gradeP1_anticomm_eq_gradeP2 F Q₁ Q₂

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.gradeP2_nilpotent_and_comm (since := "2026-12-21")]
theorem gradeP2_nilpotent_and_comm (Q X Y : A) :
    F.gradeP2 X * F.gradeP2 Y = 0 ∧
    F.gradeP1 Q * F.gradeP2 X = 0 ∧
    F.gradeP2 X * F.gradeP1 Q = 0 :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.gradeP2_nilpotent_and_comm F Q X Y

end Tripotent5

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.tripotentFrame_matrix3_witness (since := "2026-12-21")]
abbrev tripotent5_matrix3_witness : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.tripotentFrame_matrix3_witness

end FiveGradedSuperPoincare

section BerezinianAndPauliBarrier

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE01 (since := "2026-12-21")]
abbrev matE01 : Matrix (Fin 2) (Fin 2) ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE01

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE10 (since := "2026-12-21")]
abbrev matE10 : Matrix (Fin 2) (Fin 2) ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE10

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matrix2_noncommute (since := "2026-12-21")]
theorem matrix2_noncommute :
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE01 *
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE10 ≠
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE10 *
      InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matE01 :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.matrix2_noncommute

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.block_schur_factorization
  +typeChanged (since := "2026-12-21")]
theorem block_schur_factorization {n : ℕ}
    (A B C D Dinv : Matrix (Fin n) (Fin n) ℝ)
    (hDL : Dinv * D = 1) (hDR : D * Dinv = 1) :
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (B * Dinv) 0 1 *
      Matrix.fromBlocks (A - B * Dinv * C) 0 0 D *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (Dinv * C) 1 =
      Matrix.fromBlocks A B C D :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.block_schur_factorization A B C D Dinv hDL hDR

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.berezinian_log_potential_split (since := "2026-12-21")]
theorem berezinian_log_potential_split
    {detSD detD detA detSA : ℝ}
    (hSD : 0 < detSD) (hD : 0 < detD) (hA : 0 < detA) (hSA : 0 < detSA)
    (h_eq : detSD / detD = detA / detSA) :
    -Real.log (detSD / detD) = -Real.log detSD + Real.log detD ∧
    -Real.log (detSD / detD) = -Real.log detA + Real.log detSA :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.berezinian_log_potential_split
    hSD hD hA hSA h_eq

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauli_log_barrier_pos (since := "2026-12-21")]
theorem pauli_log_barrier_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < -Real.log (r * (1 - r)) :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.pauli_log_barrier_pos hr0 hr1

end BerezinianAndPauliBarrier

section KreinAndDrazinCoreIsolation

variable {A : Type*} [Ring A] [StarRing A]

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.kreinAdj (since := "2026-12-21")]
abbrev kreinAdj (K X : A) : A :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.kreinAdj K X

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.krein_outer_zero_leakage (since := "2026-12-21")]
theorem krein_drazin_zero_leakage
    (K M MD H R P_inv τ : A)
    (hK_sq : K * K = 1)
    (h_outer : MD * M * MD = MD)
    (hP_star : star (M * MD) = M * MD)
    (hKP : K * (M * MD) = (M * MD) * K)
    (hτ : τ * (M * MD) = (M * MD) * τ)
    (hR_core : R = (M * MD) * R * (M * MD))
    (hR_inv : (1 + τ * (R * (M * MD * H * (M * MD)) - (M * MD * H * (M * MD)) * R)) * P_inv = 1) :
    let P := M * MD
    let Q := 1 - P
    let Hc := P * H * P
    let Ω := R * Hc - Hc * R
    let G := τ * Ω
    let C := (1 - G) * P_inv
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
    Q * Ω = 0 ∧ Ω * Q = 0 ∧
    Q * (C * R * InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.kreinAdj K C) = 0 ∧
    (C * R * InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.kreinAdj K C) * Q = 0 :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.krein_outer_zero_leakage
    K M MD H R P_inv τ hK_sq h_outer hP_star hKP hτ hR_core hR_inv

end KreinAndDrazinCoreIsolation

section SouriauMomentumMap

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauPair (since := "2026-12-21")]
abbrev souriauPair (β Q : Fin 6 → ℝ) : ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauPair β Q

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauVec (since := "2026-12-21")]
abbrev souriauVec (T : ℝ) (ω : Fin 3 → ℝ) (μp μn : ℝ) : Fin 6 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauVec T ω μp μn

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.nuclearMomentumMap (since := "2026-12-21")]
abbrev nuclearMomentumMap (E : ℝ) (J : Fin 3 → ℝ) (Z N : ℝ) : Fin 6 → ℝ :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.nuclearMomentumMap E J Z N

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriau_pairing_eq_grand_potential (since := "2026-12-21")]
theorem souriau_pairing_eq_grand_potential (T : ℝ) (ω J : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauPair
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauVec T ω μp μn)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.nuclearMomentumMap E J Z N) =
      (E - InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 ω J - μp * Z - μn * N) / T :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriau_pairing_eq_grand_potential
    T ω J E μp μn Z N

@[deprecated InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriau_massieu_free_energy (since := "2026-12-21")]
theorem souriau_massieu_free_energy (T S : ℝ) (hT : T ≠ 0)
    (ω J : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauPair
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriauVec T ω μp μn)
      (InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.nuclearMomentumMap E J Z N) - S) =
      E - T * S - InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 ω J - μp * Z - μn * N :=
  InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.souriau_massieu_free_energy
    T S hT ω J E μp μn Z N

end SouriauMomentumMap

end

end InfoGeometry.Physics.ErlangenNuclearSpacetimeBridge
