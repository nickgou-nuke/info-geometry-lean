/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Symmetry-Adapted Cayley–Metriplectic Flow & Dirac-Sea Topological Lock

This module formalizes the exact star-ring geometry connecting discrete symmetry
sectors, metriplectic evolution, rational Cayley retractions, and relativistic
Dirac-sea orthogonality:

1. **Adjoint Parity of Single vs. Double Commutators**:
   - `comm_skew_adjoint`: for self-adjoint `r, h`, `comm r h = r * h - h * r` is skew-adjoint.
   - `doubleComm_self_adjoint`: the metriplectic dissipative velocity `comm r (comm r g)`
     is **self-adjoint** (`star (doubleComm r g) = doubleComm r g`), not skew-adjoint.

2. **Commutant Closure & Symmetry-Adapted Cayley Retraction**:
   - `comm_preserves_symmetry` and `doubleComm_preserves_symmetry`.
   - `cayleyTransform_comm_inv`: `(1 - K) * (1 + K)⁻¹ = (1 + K)⁻¹ * (1 - K)`.
   - `cayleyTransform_unitary`: for skew-adjoint `K`, `cayleyTransform K inv1pK` is unitary.
   - `cayleyTransform_comm_symmetry`: discrete symmetry `S` commuting with `K` commutes
     with the rational Cayley update `(1 - K) * (1 + K)⁻¹`.
   - `cayley_conjugation_preserves_symmetry_and_grassmannian`: unitary Cayley conjugation
     `C * ρ * star C` preserves `S`-commutation, idempotency, and self-adjointness without
     re-projection.
   - `cayley_dirac_sea_orthogonality_lock`: invariance of Dirac-sea orthogonality
     `ρ * P_sea = 0` under symmetry-commuting transformations `C`.
-/

namespace InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic

variable {A : Type*} [Ring A] [StarRing A]

/-- Ring commutator `[a, b] = a * b - b * a`. -/
def comm (a b : A) : A := a * b - b * a

/-- Nested double commutator `[r, [r, g]]`. -/
def doubleComm (r g : A) : A := comm r (comm r g)

/-- Rational Cayley transform `(1 - K) * inv1pK` where `inv1pK = (1 + K)⁻¹`. -/
def cayleyTransform (K inv1pK : A) : A := (1 - K) * inv1pK

/-- Single commutator of self-adjoint operators is skew-adjoint. -/
theorem comm_skew_adjoint {r h : A} (hr : star r = r) (hh : star h = h) :
    star (comm r h) = -comm r h := by
  unfold comm
  calc
    star (r * h - h * r) = star (r * h) - star (h * r) := star_sub _ _
    _ = star h * star r - star r * star h := by rw [star_mul, star_mul]
    _ = h * r - r * h := by rw [hh, hr]
    _ = -(r * h - h * r) := by abel

/-- Metriplectic double commutator `[r, [r, g]]` of self-adjoint operators is self-adjoint. -/
theorem doubleComm_self_adjoint {r g : A} (hr : star r = r) (hg : star g = g) :
    star (doubleComm r g) = doubleComm r g := by
  unfold doubleComm
  have h_inner : star (comm r g) = -comm r g := comm_skew_adjoint hr hg
  unfold comm
  calc
    star (r * comm r g - comm r g * r)
        = star (r * comm r g) - star (comm r g * r) := star_sub _ _
    _ = star (comm r g) * star r - star r * star (comm r g) := by rw [star_mul, star_mul]
    _ = (-comm r g) * r - r * (-comm r g) := by rw [h_inner, hr]
    _ = r * comm r g - comm r g * r := by noncomm_ring

omit [StarRing A] in
/-- Any symmetry `S` commuting with `a` and `b` commutes with `comm a b`. -/
theorem comm_preserves_symmetry {S a b : A}
    (ha : S * a = a * S) (hb : S * b = b * S) :
    S * comm a b = comm a b * S := by
  unfold comm
  calc
    S * (a * b - b * a) = (S * a) * b - (S * b) * a := by noncomm_ring
    _ = (a * S) * b - (b * S) * a := by rw [ha, hb]
    _ = a * (S * b) - b * (S * a) := by noncomm_ring
    _ = a * (b * S) - b * (a * S) := by rw [hb, ha]
    _ = (a * b - b * a) * S := by noncomm_ring

omit [StarRing A] in
/-- Any symmetry `S` commuting with `r` and `g` commutes with `doubleComm r g`. -/
theorem doubleComm_preserves_symmetry {S r g : A}
    (hr : S * r = r * S) (hg : S * g = g * S) :
    S * doubleComm r g = doubleComm r g * S :=
  comm_preserves_symmetry hr (comm_preserves_symmetry hr hg)

omit [StarRing A] in
/-- Left and right rational Cayley forms coincide: `(1 - K) * (1 + K)⁻¹ = (1 + K)⁻¹ * (1 - K)`. -/
theorem cayleyTransform_comm_inv {K inv1pK : A}
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) :
    (1 - K) * inv1pK = inv1pK * (1 - K) := by
  have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
  calc
    (1 - K) * inv1pK = 1 * ((1 - K) * inv1pK) := by noncomm_ring
    _ = (inv1pK * (1 + K)) * ((1 - K) * inv1pK) := by rw [hL]
    _ = inv1pK * ((1 + K) * (1 - K)) * inv1pK := by noncomm_ring
    _ = inv1pK * ((1 - K) * (1 + K)) * inv1pK := by rw [h1]
    _ = inv1pK * (1 - K) * ((1 + K) * inv1pK) := by noncomm_ring
    _ = inv1pK * (1 - K) * 1 := by rw [hR]
    _ = inv1pK * (1 - K) := by noncomm_ring

/-- For skew-adjoint `K` (`star K = -K`), `cayleyTransform K inv1pK` is unitary. -/
theorem cayleyTransform_unitary {K inv1pK : A}
    (hK : star K = -K) (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) :
    cayleyTransform K inv1pK * star (cayleyTransform K inv1pK) = 1 ∧
    star (cayleyTransform K inv1pK) * cayleyTransform K inv1pK = 1 := by
  have hstar_1pK : star (1 + K) = 1 - K := by
    rw [star_add, star_one, hK, sub_eq_add_neg]
  have hstar_1mK : star (1 - K) = 1 + K := by
    rw [star_sub, star_one, hK, sub_neg_eq_add]
  have hstar_L : (1 - K) * star inv1pK = 1 := by
    calc
      (1 - K) * star inv1pK = star (1 + K) * star inv1pK := by rw [hstar_1pK]
      _ = star (inv1pK * (1 + K)) := (star_mul _ _).symm
      _ = star 1 := by rw [hL]
      _ = 1 := star_one A
  have hstar_R : star inv1pK * (1 - K) = 1 := by
    calc
      star inv1pK * (1 - K) = star inv1pK * star (1 + K) := by rw [hstar_1pK]
      _ = star ((1 + K) * inv1pK) := (star_mul _ _).symm
      _ = star 1 := by rw [hR]
      _ = 1 := star_one A
  have hstar_C : star (cayleyTransform K inv1pK) = star inv1pK * (1 + K) := by
    unfold cayleyTransform
    rw [star_mul, hstar_1mK]
  have hcomm_inv : cayleyTransform K inv1pK = inv1pK * (1 - K) :=
    cayleyTransform_comm_inv hL hR
  refine ⟨?_, ?_⟩
  · calc
      cayleyTransform K inv1pK * star (cayleyTransform K inv1pK)
          = (inv1pK * (1 - K)) * (star inv1pK * (1 + K)) := by rw [hstar_C, hcomm_inv]
      _ = inv1pK * ((1 - K) * star inv1pK) * (1 + K) := by simp only [mul_assoc]
      _ = inv1pK * 1 * (1 + K) := by rw [hstar_L]
      _ = inv1pK * (1 + K) := by rw [mul_one]
      _ = 1 := hL
  · calc
      star (cayleyTransform K inv1pK) * cayleyTransform K inv1pK
          = (star inv1pK * (1 + K)) * (inv1pK * (1 - K)) := by rw [hstar_C, hcomm_inv]
      _ = star inv1pK * ((1 + K) * inv1pK) * (1 - K) := by simp only [mul_assoc]
      _ = star inv1pK * 1 * (1 - K) := by rw [hR]
      _ = star inv1pK * (1 - K) := by rw [mul_one]
      _ = 1 := hstar_R

omit [StarRing A] in
/-- Any symmetry `S` commuting with `K` commutes with `cayleyTransform K inv1pK`. -/
theorem cayleyTransform_comm_symmetry {S K inv1pK : A}
    (hK : S * K = K * S) (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) :
    S * cayleyTransform K inv1pK = cayleyTransform K inv1pK * S := by
  have h_1pK : (1 + K) * S = S * (1 + K) := by
    calc
      (1 + K) * S = S + K * S := by noncomm_ring
      _ = S + S * K := by rw [← hK]
      _ = S * (1 + K) := by noncomm_ring
  have h_inv : S * inv1pK = inv1pK * S := by
    calc
      S * inv1pK = 1 * S * inv1pK := by noncomm_ring
      _ = (inv1pK * (1 + K)) * S * inv1pK := by rw [hL]
      _ = inv1pK * ((1 + K) * S) * inv1pK := by simp only [mul_assoc]
      _ = inv1pK * (S * (1 + K)) * inv1pK := by rw [h_1pK]
      _ = inv1pK * S * ((1 + K) * inv1pK) := by simp only [mul_assoc]
      _ = inv1pK * S * 1 := by rw [hR]
      _ = inv1pK * S := by noncomm_ring
  have h_1mK : S * (1 - K) = (1 - K) * S := by
    calc
      S * (1 - K) = S - S * K := by noncomm_ring
      _ = S - K * S := by rw [hK]
      _ = (1 - K) * S := by noncomm_ring
  unfold cayleyTransform
  calc
    S * ((1 - K) * inv1pK) = (S * (1 - K)) * inv1pK := by simp only [mul_assoc]
    _ = ((1 - K) * S) * inv1pK := by rw [h_1mK]
    _ = (1 - K) * (S * inv1pK) := by simp only [mul_assoc]
    _ = (1 - K) * (inv1pK * S) := by rw [h_inv]
    _ = ((1 - K) * inv1pK) * S := by simp only [mul_assoc]

/-- Unitary Cayley conjugation preserves discrete symmetry sectors, idempotency,
and self-adjointness on the Grassmannian without re-projection. -/
theorem cayley_conjugation_preserves_symmetry_and_grassmannian {S C ρ : A}
    (huC : star C * C = 1)
    (hSC : S * C = C * S) (hSstar : star S = S)
    (hSρ : S * ρ = ρ * S) (hρidem : ρ * ρ = ρ) (hρstar : star ρ = ρ) :
    S * (C * ρ * star C) = (C * ρ * star C) * S ∧
    (C * ρ * star C) * (C * ρ * star C) = C * ρ * star C ∧
    star (C * ρ * star C) = C * ρ * star C := by
  have hSCstar : star C * S = S * star C := by
    calc
      star C * S = star C * star S := by rw [hSstar]
      _ = star (S * C) := (star_mul S C).symm
      _ = star (C * S) := by rw [hSC]
      _ = star S * star C := star_mul C S
      _ = S * star C := by rw [hSstar]
  refine ⟨?_, ?_, ?_⟩
  · calc
      S * (C * ρ * star C) = (S * C) * ρ * star C := by simp only [mul_assoc]
      _ = (C * S) * ρ * star C := by rw [hSC]
      _ = C * (S * ρ) * star C := by simp only [mul_assoc]
      _ = C * (ρ * S) * star C := by rw [hSρ]
      _ = C * ρ * (S * star C) := by simp only [mul_assoc]
      _ = C * ρ * (star C * S) := by rw [← hSCstar]
      _ = (C * ρ * star C) * S := by simp only [mul_assoc]
  · calc
      (C * ρ * star C) * (C * ρ * star C)
          = C * ρ * (star C * C) * ρ * star C := by simp only [mul_assoc]
      _ = C * ρ * 1 * ρ * star C := by rw [huC]
      _ = C * (ρ * ρ) * star C := by simp only [mul_one, mul_assoc]
      _ = C * ρ * star C := by rw [hρidem]
  · calc
      star (C * ρ * star C) = star (star C) * star (C * ρ) := star_mul (C * ρ) (star C)
      _ = C * (star ρ * star C) := by rw [star_star, star_mul]
      _ = C * ρ * star C := by rw [hρstar, mul_assoc]

/-- Topological Dirac-sea orthogonality lock: any transformation `C` commuting with
the negative-energy sea projector `P_sea` preserves `ρ * P_sea = 0`. -/
theorem cayley_dirac_sea_orthogonality_lock {P_sea C ρ : A}
    (hPC : P_sea * C = C * P_sea) (hPstar : star P_sea = P_sea)
    (h_orth : ρ * P_sea = 0) :
    (C * ρ * star C) * P_sea = 0 := by
  have hCstar_P : star C * P_sea = P_sea * star C := by
    calc
      star C * P_sea = star C * star P_sea := by rw [hPstar]
      _ = star (P_sea * C) := (star_mul P_sea C).symm
      _ = star (C * P_sea) := by rw [hPC]
      _ = star P_sea * star C := star_mul C P_sea
      _ = P_sea * star C := by rw [hPstar]
  calc
    (C * ρ * star C) * P_sea = C * ρ * (star C * P_sea) := by simp only [mul_assoc]
    _ = C * (ρ * P_sea) * star C := by rw [hCstar_P]; simp only [mul_assoc]
    _ = C * 0 * star C := by rw [h_orth]
    _ = 0 := by simp

section KreinBoostToRotorCayleyUnification

/-- Krein adjoint `X^♯ := J * star X * J` induced by an indefinite fundamental symmetry `J` (`J² = 1`, `star J = J`). -/
def kreinAdjoint (J X : A) : A := J * star X * J

theorem kreinAdjoint_involutive {J : A} (hJsq : J * J = 1) (hJstar : star J = J) (X : A) :
    kreinAdjoint J (kreinAdjoint J X) = X := by
  unfold kreinAdjoint
  rw [star_mul, star_mul, hJstar, star_star]
  calc
    J * (J * (X * J)) * J = (J * J) * X * (J * J) := by simp only [mul_assoc]
    _ = 1 * X * 1 := by rw [hJsq]
    _ = X := by noncomm_ring

theorem kreinAdjoint_mul {J : A} (hJsq : J * J = 1) (X Y : A) :
    kreinAdjoint J (X * Y) = kreinAdjoint J Y * kreinAdjoint J X := by
  unfold kreinAdjoint
  rw [star_mul]
  calc
    J * (star Y * star X) * J = J * star Y * 1 * (star X * J) := by noncomm_ring
    _ = J * star Y * (J * J) * (star X * J) := by rw [hJsq]
    _ = (J * star Y * J) * (J * star X * J) := by simp only [mul_assoc]

@[simp]
theorem kreinAdjoint_one {J : A} (hJsq : J * J = 1) : kreinAdjoint J (1 : A) = 1 := by
  unfold kreinAdjoint
  rw [star_one]
  calc
    J * 1 * J = J * J := by noncomm_ring
    _ = 1 := hJsq

theorem kreinAdjoint_add (J X Y : A) :
    kreinAdjoint J (X + Y) = kreinAdjoint J X + kreinAdjoint J Y := by
  unfold kreinAdjoint
  rw [star_add]
  noncomm_ring

theorem kreinAdjoint_neg (J X : A) :
    kreinAdjoint J (-X) = -kreinAdjoint J X := by
  unfold kreinAdjoint
  rw [star_neg]
  noncomm_ring

theorem kreinAdjoint_sub (J X Y : A) :
    kreinAdjoint J (X - Y) = kreinAdjoint J X - kreinAdjoint J Y := by
  unfold kreinAdjoint
  rw [star_sub]
  noncomm_ring

/-- **Krein-Parity Flip (Boost → Rotor)**:
Given a Krein-symmetric Grassmannian projector `R` (`R^♯ = R`) and a Krein-symmetric
boost/Hamiltonian `H` (`H^♯ = H`), the commutator `Ω_eff := [R, H]` is strictly
Krein-skew (`Ω_eff^♯ = -Ω_eff`). -/
theorem krein_boost_comm_is_skew {J R H : A}
    (hJsq : J * J = 1) (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H) :
    kreinAdjoint J (comm R H) = -comm R H := by
  unfold comm
  rw [kreinAdjoint_sub, kreinAdjoint_mul hJsq, kreinAdjoint_mul hJsq, hR, hH]
  noncomm_ring

/-- **Unified Metriplectic Rotor Identity**:
For a Krein-skew Hamiltonian generator `K` (`K^♯ = -K`), Krein-symmetric `R, H`,
and central Krein-symmetric coupling `α`, `Ω_tot := K - α * [R, H]` is Krein-skew and
satisfies `[R, Ω_tot] = [R, K] + α * [[R, H], R]` (where `+[[R, H], R] = -[R, [R, H]]`
is the Brockett energy-descent bracket for `cayleyTransform`). -/
theorem krein_metriplectic_rotor_unification {J K R H α : A}
    (hJsq : J * J = 1) (hK : kreinAdjoint J K = -K)
    (hR : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H)
    (hα : kreinAdjoint J α = α) (hα_comm : ∀ X : A, α * X = X * α) :
    let Ω_tot := K - α * comm R H
    kreinAdjoint J Ω_tot = -Ω_tot ∧
    comm R Ω_tot = comm R K + α * comm (comm R H) R := by
  intro Ω_tot
  refine ⟨?_, ?_⟩
  · dsimp [Ω_tot]
    rw [kreinAdjoint_sub, hK, kreinAdjoint_mul hJsq, krein_boost_comm_is_skew hJsq hR hH, hα]
    rw [neg_mul, ← hα_comm (comm R H)]
    noncomm_ring
  · dsimp [Ω_tot, comm]
    have hRα : R * α = α * R := (hα_comm R).symm
    calc
      R * (K - α * (R * H - H * R)) - (K - α * (R * H - H * R)) * R
          = (R * K - K * R) + (α * (R * H - H * R) * R - (R * α) * (R * H - H * R)) := by
              noncomm_ring
      _ = (R * K - K * R) + (α * (R * H - H * R) * R - (α * R) * (R * H - H * R)) := by
              rw [hRα]
      _ = (R * K - K * R) + α * ((R * H - H * R) * R - R * (R * H - H * R)) := by
              noncomm_ring

/-- Any Krein-skew generator `Ω` (`Ω^♯ = -Ω`) maps via the rational Cayley transform
`C = (1 - Ω) * (1 + Ω)⁻¹` to a Krein-unitary operator (`C * C^♯ = 1` and `C^♯ * C = 1`). -/
theorem cayleyTransform_krein_unitary {J Ω inv1pΩ : A}
    (hJsq : J * J = 1) (hΩ : kreinAdjoint J Ω = -Ω)
    (hL : inv1pΩ * (1 + Ω) = 1) (hR : (1 + Ω) * inv1pΩ = 1) :
    cayleyTransform Ω inv1pΩ * kreinAdjoint J (cayleyTransform Ω inv1pΩ) = 1 ∧
    kreinAdjoint J (cayleyTransform Ω inv1pΩ) * cayleyTransform Ω inv1pΩ = 1 := by
  have hkd_1pΩ : kreinAdjoint J (1 + Ω) = 1 - Ω := by
    rw [kreinAdjoint_add, kreinAdjoint_one hJsq, hΩ, sub_eq_add_neg]
  have hkd_1mΩ : kreinAdjoint J (1 - Ω) = 1 + Ω := by
    rw [kreinAdjoint_sub, kreinAdjoint_one hJsq, hΩ, sub_neg_eq_add]
  have hkd_L : (1 - Ω) * kreinAdjoint J inv1pΩ = 1 := by
    calc
      (1 - Ω) * kreinAdjoint J inv1pΩ
          = kreinAdjoint J (1 + Ω) * kreinAdjoint J inv1pΩ := by rw [hkd_1pΩ]
      _ = kreinAdjoint J (inv1pΩ * (1 + Ω)) := (kreinAdjoint_mul hJsq _ _).symm
      _ = kreinAdjoint J 1 := by rw [hL]
      _ = 1 := kreinAdjoint_one hJsq
  have hkd_R : kreinAdjoint J inv1pΩ * (1 - Ω) = 1 := by
    calc
      kreinAdjoint J inv1pΩ * (1 - Ω)
          = kreinAdjoint J inv1pΩ * kreinAdjoint J (1 + Ω) := by rw [hkd_1pΩ]
      _ = kreinAdjoint J ((1 + Ω) * inv1pΩ) := (kreinAdjoint_mul hJsq _ _).symm
      _ = kreinAdjoint J 1 := by rw [hR]
      _ = 1 := kreinAdjoint_one hJsq
  have hkd_C : kreinAdjoint J (cayleyTransform Ω inv1pΩ) = kreinAdjoint J inv1pΩ * (1 + Ω) := by
    unfold cayleyTransform
    rw [kreinAdjoint_mul hJsq, hkd_1mΩ]
  have hcomm_inv : cayleyTransform Ω inv1pΩ = inv1pΩ * (1 - Ω) :=
    cayleyTransform_comm_inv hL hR
  refine ⟨?_, ?_⟩
  · calc
      cayleyTransform Ω inv1pΩ * kreinAdjoint J (cayleyTransform Ω inv1pΩ)
          = (inv1pΩ * (1 - Ω)) * (kreinAdjoint J inv1pΩ * (1 + Ω)) := by rw [hkd_C, hcomm_inv]
      _ = inv1pΩ * ((1 - Ω) * kreinAdjoint J inv1pΩ) * (1 + Ω) := by simp only [mul_assoc]
      _ = inv1pΩ * 1 * (1 + Ω) := by rw [hkd_L]
      _ = inv1pΩ * (1 + Ω) := by rw [mul_one]
      _ = 1 := hL
  · have hc : (1 - Ω) * inv1pΩ = inv1pΩ * (1 - Ω) := hcomm_inv
    have h1 : (1 + Ω) * ((1 - Ω) * inv1pΩ) = ((1 + Ω) * inv1pΩ) * (1 - Ω) := by
      rw [hc, mul_assoc]
    calc
      kreinAdjoint J (cayleyTransform Ω inv1pΩ) * cayleyTransform Ω inv1pΩ
          = kreinAdjoint J inv1pΩ * (1 + Ω) * ((1 - Ω) * inv1pΩ) := by rw [hkd_C]; rfl
      _ = kreinAdjoint J inv1pΩ * ((1 + Ω) * ((1 - Ω) * inv1pΩ)) := by simp only [mul_assoc]
      _ = kreinAdjoint J inv1pΩ * ((1 + Ω) * inv1pΩ * (1 - Ω)) := by rw [h1]
      _ = kreinAdjoint J inv1pΩ * (1 * (1 - Ω)) := by rw [hR]
      _ = kreinAdjoint J inv1pΩ * (1 - Ω) := by rw [one_mul]
      _ = 1 := hkd_R

/-- Krein-unitary Cayley conjugation `R' := C * R * C^♯` preserves Grassmannian idempotency
(`R'^2 = R'`), Krein-symmetry (`R'^♯ = R'`), `[J, R'] = 0`, and Dirac-sea orthogonality `R' * P_sea = 0`
automatically without SVD or Gram–Schmidt re-projection. -/
theorem krein_cayley_preserves_grassmannian_and_seagap {J C R P_sea : A}
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hCuR : kreinAdjoint J C * C = 1)
    (hRidem : R * R = R) (hRksym : kreinAdjoint J R = R)
    (hJC : J * C = C * J) (hJR : J * R = R * J)
    (hPC : P_sea * C = C * P_sea) (hPksym : kreinAdjoint J P_sea = P_sea) (hRsea : R * P_sea = 0) :
    let R' := C * R * kreinAdjoint J C
    R' * R' = R' ∧
    kreinAdjoint J R' = R' ∧
    J * R' = R' * J ∧
    R' * P_sea = 0 := by
  intro R'
  have hJCstar : J * star C = star C * J := by
    calc
      J * star C = star J * star C := by rw [hJstar]
      _ = star (C * J) := (star_mul C J).symm
      _ = star (J * C) := by rw [hJC]
      _ = star C * star J := star_mul J C
      _ = star C * J := by rw [hJstar]
  have hJCd : J * kreinAdjoint J C = kreinAdjoint J C * J := by
    unfold kreinAdjoint
    calc
      J * (J * star C * J) = (J * (J * star C)) * J := by simp only [mul_assoc]
      _ = (J * (star C * J)) * J := by rw [hJCstar]
      _ = (J * star C * J) * J := by simp only [mul_assoc]
  have hCdP : kreinAdjoint J C * P_sea = P_sea * kreinAdjoint J C := by
    calc
      kreinAdjoint J C * P_sea
          = kreinAdjoint J C * kreinAdjoint J P_sea := by rw [hPksym]
      _ = kreinAdjoint J (P_sea * C) := (kreinAdjoint_mul hJsq P_sea C).symm
      _ = kreinAdjoint J (C * P_sea) := by rw [hPC]
      _ = kreinAdjoint J P_sea * kreinAdjoint J C := kreinAdjoint_mul hJsq C P_sea
      _ = P_sea * kreinAdjoint J C := by rw [hPksym]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [R']
    calc
      (C * R * kreinAdjoint J C) * (C * R * kreinAdjoint J C)
          = C * R * (kreinAdjoint J C * C) * R * kreinAdjoint J C := by simp only [mul_assoc]
      _ = C * R * 1 * R * kreinAdjoint J C := by rw [hCuR]
      _ = C * (R * R) * kreinAdjoint J C := by simp only [mul_one, mul_assoc]
      _ = C * R * kreinAdjoint J C := by rw [hRidem]
  · dsimp [R']
    rw [kreinAdjoint_mul hJsq, kreinAdjoint_mul hJsq, kreinAdjoint_involutive hJsq hJstar, hRksym,
      mul_assoc]
  · dsimp [R']
    calc
      J * (C * R * kreinAdjoint J C)
          = (J * C) * R * kreinAdjoint J C := by simp only [mul_assoc]
      _ = (C * J) * R * kreinAdjoint J C := by rw [hJC]
      _ = C * (J * R) * kreinAdjoint J C := by simp only [mul_assoc]
      _ = C * (R * J) * kreinAdjoint J C := by rw [hJR]
      _ = C * R * (J * kreinAdjoint J C) := by simp only [mul_assoc]
      _ = C * R * (kreinAdjoint J C * J) := by rw [hJCd]
      _ = (C * R * kreinAdjoint J C) * J := by simp only [mul_assoc]
  · dsimp [R']
    calc
      (C * R * kreinAdjoint J C) * P_sea
          = C * R * (kreinAdjoint J C * P_sea) := by simp only [mul_assoc]
      _ = C * (R * P_sea) * kreinAdjoint J C := by rw [hCdP]; simp only [mul_assoc]
      _ = C * 0 * kreinAdjoint J C := by rw [hRsea]
      _ = 0 := by simp

/-- **Brockett Rotor Energy-Descent Identity (`Ė = Tr(H [[R, H], R]) ≤ 0`)**:
For any cyclic trace `τ : A →+ ℝ` with `0 ≤ τ (star X * X)` and self-adjoint `R, H`,
the Brockett descent tangent `[[R, H], R] = -doubleComm R H` decreases `τ (H * R)` monotonically. -/
theorem brockett_rotor_trace_nonpos (τ : A →+ ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {R H : A} (hR : star R = R) (hH : star H = H) :
    τ (H * comm (comm R H) R) = -τ (star (comm R H) * comm R H) ∧
    τ (H * comm (comm R H) R) ≤ 0 := by
  have h1 : τ (H * comm (comm R H) R) = τ (comm R H * comm R H) := by
    unfold comm
    have ha : H * ((R * H - H * R) * R - R * (R * H - H * R)) =
        (H * (R * H - H * R)) * R - (H * R) * (R * H - H * R) := by noncomm_ring
    rw [ha, map_sub, hcyc (H * (R * H - H * R)) R, ← map_sub]
    have hb : R * (H * (R * H - H * R)) - H * R * (R * H - H * R) =
        (R * H - H * R) * (R * H - H * R) := by noncomm_ring
    rw [hb]
  have hskew : star (comm R H) = -comm R H := comm_skew_adjoint hR hH
  have h2 : τ (comm R H * comm R H) = -τ (star (comm R H) * comm R H) := by
    rw [hskew]
    have hc : -(comm R H) * comm R H = -(comm R H * comm R H) := by noncomm_ring
    rw [hc, map_neg, neg_neg]
  have h3 : τ (H * comm (comm R H) R) = -τ (star (comm R H) * comm R H) := h1.trans h2
  refine ⟨h3, ?_⟩
  rw [h3]
  exact neg_nonpos.mpr (hpos (comm R H))

/-- **Dirac-Sea `J`-Commutant Guard**:
Symmetrizing `H_even = H + J * H * J` ensures `Ω = [R, H_even]` is simultaneously Krein-skew,
Euclidean skew-Hermitian (`star Ω = -Ω`), and strictly `J`-commuting (`[Ω, J] = 0`). -/
theorem krein_jEven_commutator_sea_safe
    (J R H : A) (hJ_sq : J * J = 1) (hJ_star : star J = J)
    (hR_adj : kreinAdjoint J R = R) (hR_comm : R * J = J * R)
    (hH_adj : kreinAdjoint J H = H) :
    let H_even := H + J * H * J
    let Ω := R * H_even - H_even * R
    kreinAdjoint J Ω = -Ω ∧ Ω * J = J * Ω ∧ star Ω = -Ω := by
  intro H_even Ω
  have hHe_comm : H_even * J = J * H_even := by
    dsimp [H_even]
    calc (H + J * H * J) * J
        = 1 * H * J + J * H * (J * J) := by noncomm_ring
      _ = (J * J) * H * J + J * H * 1 := by rw [hJ_sq]
      _ = J * (H + J * H * J) := by noncomm_ring
  have hJHJ_adj : kreinAdjoint J (J * H * J) = J * H * J := by
    calc kreinAdjoint J (J * H * J)
        = J * (star J * (star H * star J)) * J := by
            unfold kreinAdjoint; rw [star_mul, star_mul]
      _ = J * (J * star H * J) * J := by rw [hJ_star]; noncomm_ring
      _ = J * kreinAdjoint J H * J := rfl
      _ = J * H * J := by rw [hH_adj]
  have hHe_adj : kreinAdjoint J H_even = H_even := by
    dsimp [H_even]; rw [kreinAdjoint_add, hH_adj, hJHJ_adj]
  have hΩ_adj : kreinAdjoint J Ω = -Ω :=
    krein_boost_comm_is_skew hJ_sq hR_adj hHe_adj
  have hΩ_comm : Ω * J = J * Ω := by
    dsimp [Ω]
    calc (R * H_even - H_even * R) * J
        = R * (H_even * J) - H_even * (R * J) := by noncomm_ring
      _ = R * (J * H_even) - H_even * (J * R) := by rw [hHe_comm, hR_comm]
      _ = (R * J) * H_even - (H_even * J) * R := by noncomm_ring
      _ = (J * R) * H_even - (J * H_even) * R := by rw [hR_comm, hHe_comm]
      _ = J * (R * H_even - H_even * R) := by noncomm_ring
  have hΩ_star : star Ω = -Ω := by
    have hΩ_adj' : J * star Ω * J = -Ω := hΩ_adj
    calc star Ω = 1 * star Ω * 1 := by noncomm_ring
      _ = (J * J) * star Ω * (J * J) := by rw [hJ_sq]
      _ = J * (J * star Ω * J) * J := by noncomm_ring
      _ = J * (-Ω) * J := by rw [hΩ_adj']
      _ = -(J * (Ω * J)) := by noncomm_ring
      _ = -(J * (J * Ω)) := by rw [hΩ_comm]
      _ = -((J * J) * Ω) := by noncomm_ring
      _ = -(1 * Ω) := by rw [hJ_sq]
      _ = -Ω := by noncomm_ring
  exact ⟨hΩ_adj, hΩ_comm, hΩ_star⟩

/-- **Universal Cayley Defect Identity**:
For `C = (1 - G) * (1 + G)⁻¹`, `1 - C^♯ * C = P_inv^♯ * (2 * (G + G^♯)) * P_inv`. -/
theorem cayley_defect_identity
    (J G P_inv : A) (hJ_sq : J * J = 1)
    (hR_inv : (1 + G) * P_inv = 1) :
    let C := (1 - G) * P_inv
    1 - kreinAdjoint J C * C =
      kreinAdjoint J P_inv * (2 * (G + kreinAdjoint J G)) * P_inv := by
  intro C
  have hR_adj : kreinAdjoint J P_inv * (1 + kreinAdjoint J G) = 1 := by
    calc kreinAdjoint J P_inv * (1 + kreinAdjoint J G)
        = kreinAdjoint J P_inv * kreinAdjoint J (1 + G) := by
            rw [kreinAdjoint_add, kreinAdjoint_one hJ_sq]
      _ = kreinAdjoint J ((1 + G) * P_inv) := (kreinAdjoint_mul hJ_sq (1 + G) P_inv).symm
      _ = kreinAdjoint J 1 := by rw [hR_inv]
      _ = 1 := kreinAdjoint_one hJ_sq
  have h1_expand :
      (kreinAdjoint J P_inv * (1 + kreinAdjoint J G)) * ((1 + G) * P_inv) = 1 := by
    rw [hR_adj, hR_inv, mul_one]
  have hC_adj : kreinAdjoint J C = kreinAdjoint J P_inv * (1 - kreinAdjoint J G) := by
    dsimp [C]
    rw [kreinAdjoint_mul hJ_sq (1 - G) P_inv, kreinAdjoint_sub, kreinAdjoint_one hJ_sq]
  calc 1 - kreinAdjoint J C * C
      = (kreinAdjoint J P_inv * (1 + kreinAdjoint J G)) * ((1 + G) * P_inv) -
        (kreinAdjoint J P_inv * (1 - kreinAdjoint J G)) * ((1 - G) * P_inv) := by
          dsimp [C]; rw [hC_adj, h1_expand]
    _ = kreinAdjoint J P_inv * (2 * (G + kreinAdjoint J G)) * P_inv := by noncomm_ring

end KreinBoostToRotorCayleyUnification

section CantorCRTPeirceGEMM

omit [StarRing A] in
/-- **Ozaki-II Cantor CRT Peirce Cross-Channel Orthogonality**:
Central orthogonal CRT Peirce idempotents kill all `j ≠ k` cross-channel matrix products. -/
theorem crt_peirce_cross_channel_zero
    {B ι : Type*} [Ring B] [DecidableEq ι]
    (e : ι → B) (X Y : B) {j k : ι} (hjk : j ≠ k)
    (h_orth : ∀ a b : ι, e a * e b = if a = b then e a else 0)
    (h_comm : ∀ a : ι, ∀ Z : B, e a * Z = Z * e a) :
    (e j * X) * (e k * Y) = 0 := by
  calc (e j * X) * (e k * Y)
      = e j * (X * e k) * Y := by noncomm_ring
    _ = e j * (e k * X) * Y := by rw [← h_comm k X]
    _ = (e j * e k) * X * Y := by noncomm_ring
    _ = 0 := by rw [h_orth j k]; simp [hjk]

omit [StarRing A] in
/-- **Ozaki-II Cantor CRT Peirce Parallel GEMM Reconstruction**:
Reconstructs `X * Y` from `|ι|` independent residue-channel GEMMs. -/
theorem crt_peirce_parallel_gemm
    {B ι : Type*} [Ring B] [Fintype ι] [DecidableEq ι]
    (e : ι → B) (X Y : B)
    (h_sum : (∑ j : ι, e j) = 1)
    (h_orth : ∀ a b : ι, e a * e b = if a = b then e a else 0)
    (h_comm : ∀ a : ι, ∀ Z : B, e a * Z = Z * e a) :
    (∑ j : ι, e j * ((e j * X) * (e j * Y))) = X * Y := by
  have h_diag : ∀ j : ι, e j * ((e j * X) * (e j * Y)) = e j * (X * Y) := by
    intro j
    have h_ej : e j * e j = e j := by simpa using h_orth j j
    calc e j * ((e j * X) * (e j * Y))
        = e j * (e j * (X * e j) * Y) := by noncomm_ring
      _ = e j * (e j * (e j * X) * Y) := by rw [← h_comm j X]
      _ = (e j * e j) * e j * (X * Y) := by noncomm_ring
      _ = e j * (X * Y) := by simp [h_ej]
  calc (∑ j : ι, e j * ((e j * X) * (e j * Y)))
      = ∑ j : ι, e j * (X * Y) := by
          apply Finset.sum_congr rfl
          intro j _
          exact h_diag j
    _ = (∑ j : ι, e j) * (X * Y) := by rw [← Finset.sum_mul]
    _ = 1 * (X * Y) := by rw [h_sum]
    _ = X * Y := one_mul (X * Y)

omit [StarRing A] in
/-- **Ozaki-I Radix Band Expansion**: requires `|α| × |β|` cross-band products. -/
theorem ozaki1_cantor_band_gemm
    {B α β : Type*} [Ring B] [Fintype α] [Fintype β]
    (X_band : α → B) (Y_band : β → B) :
    (∑ a : α, X_band a) * (∑ b : β, Y_band b) =
    ∑ a : α, ∑ b : β, X_band a * Y_band b := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

end CantorCRTPeirceGEMM

section SiegelCayleyDikinShilov

omit [StarRing A] in
/-- **Siegel–Cayley Dikin-Interior to Shilov-Boundary Identity**:
`1 - (2 R - 1)² = 4 (R - R²)`: strictly positive on `T > 0` Dikin interior and zero on `R² = R`. -/
theorem shilov_dikin_defect_identity {B : Type*} [Ring B] (R : B) :
    1 - (2 * R - 1) * (2 * R - 1) = 4 * (R - R * R) := by
  noncomm_ring

end SiegelCayleyDikinShilov

/-! ## Section: $D_2$ Signature Coset & Parity Involutions Under Cayley–Metriplectic Cooling -/

section D2ParitySignatureCosetBridge

/-- Triple of commuting self-adjoint involutions `(S_P, S_R1, S_R3)` representing spatial parity
and the `D₂ ≅ ℤ₂ × ℤ₂` signature coset generators in an associative `⋆`-ring `A`. -/
structure D2ParitySignatureSystem (A : Type*) [Ring A] [StarRing A] where
  S_P : A
  S_R1 : A
  S_R3 : A
  S_P_sq : S_P * S_P = 1
  S_R1_sq : S_R1 * S_R1 = 1
  S_R3_sq : S_R3 * S_R3 = 1
  S_P_star : star S_P = S_P
  S_R1_star : star S_R1 = S_R1
  S_R3_star : star S_R3 = S_R3
  comm_P_R1 : S_P * S_R1 = S_R1 * S_P
  comm_P_R3 : S_P * S_R3 = S_R3 * S_P
  comm_R1_R3 : S_R1 * S_R3 = S_R3 * S_R1

/-- Third `D₂` signature generator `S_R2 := S_R1 * S_R3`. -/
def D2ParitySignatureSystem.S_R2 {A : Type*} [Ring A] [StarRing A]
    (sys : D2ParitySignatureSystem A) : A :=
  sys.S_R1 * sys.S_R3

theorem D2ParitySignatureSystem.S_R2_sq {A : Type*} [Ring A] [StarRing A]
    (sys : D2ParitySignatureSystem A) :
    sys.S_R2 * sys.S_R2 = 1 := by
  dsimp [D2ParitySignatureSystem.S_R2]
  calc (sys.S_R1 * sys.S_R3) * (sys.S_R1 * sys.S_R3)
      = sys.S_R1 * (sys.S_R3 * sys.S_R1) * sys.S_R3 := by simp only [mul_assoc]
    _ = sys.S_R1 * (sys.S_R1 * sys.S_R3) * sys.S_R3 := by rw [← sys.comm_R1_R3]
    _ = (sys.S_R1 * sys.S_R1) * (sys.S_R3 * sys.S_R3) := by simp only [mul_assoc]
    _ = 1 * 1 := by rw [sys.S_R1_sq, sys.S_R3_sq]
    _ = 1 := mul_one 1

theorem D2ParitySignatureSystem.S_R2_star {A : Type*} [Ring A] [StarRing A]
    (sys : D2ParitySignatureSystem A) :
    star sys.S_R2 = sys.S_R2 := by
  dsimp [D2ParitySignatureSystem.S_R2]
  rw [star_mul, sys.S_R3_star, sys.S_R1_star, ← sys.comm_R1_R3]

/-- Element `X` lies in the `(S_P, S_R1, S_R3)` symmetry sector (`[S, X] = 0`). -/
def CommutesWithD2Parity {A : Type*} [Ring A] [StarRing A]
    (sys : D2ParitySignatureSystem A) (X : A) : Prop :=
  sys.S_P * X = X * sys.S_P ∧ sys.S_R1 * X = X * sys.S_R1 ∧ sys.S_R3 * X = X * sys.S_R3

theorem CommutesWithD2Parity.comm_S_R2 {A : Type*} [Ring A] [StarRing A]
    {sys : D2ParitySignatureSystem A} {X : A} (hX : CommutesWithD2Parity sys X) :
    sys.S_R2 * X = X * sys.S_R2 := by
  dsimp [D2ParitySignatureSystem.S_R2]
  calc (sys.S_R1 * sys.S_R3) * X = sys.S_R1 * (sys.S_R3 * X) := by rw [mul_assoc]
    _ = sys.S_R1 * (X * sys.S_R3) := by rw [hX.2.2]
    _ = (sys.S_R1 * X) * sys.S_R3 := by rw [← mul_assoc]
    _ = (X * sys.S_R1) * sys.S_R3 := by rw [hX.2.1]
    _ = X * (sys.S_R1 * sys.S_R3) := by rw [mul_assoc]

theorem CommutesWithD2Parity.add {A : Type*} [Ring A] [StarRing A]
    {sys : D2ParitySignatureSystem A} {X Y : A}
    (hX : CommutesWithD2Parity sys X) (hY : CommutesWithD2Parity sys Y) :
    CommutesWithD2Parity sys (X + Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_add, add_mul, hX.1, hY.1]
  · rw [mul_add, add_mul, hX.2.1, hY.2.1]
  · rw [mul_add, add_mul, hX.2.2, hY.2.2]

theorem CommutesWithD2Parity.mul {A : Type*} [Ring A] [StarRing A]
    {sys : D2ParitySignatureSystem A} {X Y : A}
    (hX : CommutesWithD2Parity sys X) (hY : CommutesWithD2Parity sys Y) :
    CommutesWithD2Parity sys (X * Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, hX.1, mul_assoc, hY.1, ← mul_assoc]
  · rw [← mul_assoc, hX.2.1, mul_assoc, hY.2.1, ← mul_assoc]
  · rw [← mul_assoc, hX.2.2, mul_assoc, hY.2.2, ← mul_assoc]

theorem CommutesWithD2Parity.comm {A : Type*} [Ring A] [StarRing A]
    {sys : D2ParitySignatureSystem A} {X Y : A}
    (hX : CommutesWithD2Parity sys X) (hY : CommutesWithD2Parity sys Y) :
    CommutesWithD2Parity sys (comm X Y) :=
  ⟨comm_preserves_symmetry hX.1 hY.1,
   comm_preserves_symmetry hX.2.1 hY.2.1,
   comm_preserves_symmetry hX.2.2 hY.2.2⟩

theorem CommutesWithD2Parity.smul {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {sys : D2ParitySignatureSystem A} (c : ℝ) {X : A}
    (hX : CommutesWithD2Parity sys X) :
    CommutesWithD2Parity sys (c • X) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Algebra.mul_smul_comm, hX.1, Algebra.smul_mul_assoc]
  · rw [Algebra.mul_smul_comm, hX.2.1, Algebra.smul_mul_assoc]
  · rw [Algebra.mul_smul_comm, hX.2.2, Algebra.smul_mul_assoc]

/-- Evenized Hamiltonian `H_even = (1 / 2) • (H + J * H * J)` for fundamental symmetry `J` (`J² = 1`). -/
noncomputable def evenizeByFundamentalSymmetry {A : Type*} [Ring A] [Algebra ℝ A] (J H : A) : A :=
  (1 / 2 : ℝ) • (H + J * H * J)

/-- Cooling generator `Ω_cool(R, H_even) = [R, H_even]` on the Grassmannian. -/
def coolingGenerator {A : Type*} [Ring A] (R H_even : A) : A :=
  comm R H_even

/-- Cayley–Metriplectic retraction step `C(τ) = (1 - (τ / 2) • Ω_cool) * inv`. -/
noncomputable def cayleyCoolingStep {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : ℝ) (Ω_cool inv : A) : A :=
  cayleyTransform ((τ / 2 : ℝ) • Ω_cool) inv

theorem evenizeByFundamentalSymmetry_props {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] {J H : A}
    (hJsq : J * J = 1) (hJstar : star J = J) (hH_ksym : kreinAdjoint J H = H) :
    let H_even := evenizeByFundamentalSymmetry J H
    J * H_even = H_even * J ∧
    kreinAdjoint J H_even = H_even ∧
    star H_even = H_even := by
  intro H_even
  have hcomm : J * H_even = H_even * J := by
    dsimp [H_even, evenizeByFundamentalSymmetry]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    calc J * (H + J * H * J) = J * H + (J * J) * H * J := by noncomm_ring
      _ = J * H + 1 * H * J := by rw [hJsq]
      _ = H * J + J * H * (J * J) := by rw [hJsq]; noncomm_ring
      _ = (H + J * H * J) * J := by noncomm_ring
  have hJHJ_ksym : kreinAdjoint J (J * H * J) = J * H * J := by
    calc kreinAdjoint J (J * H * J)
        = J * (star J * (star H * star J)) * J := by
            unfold kreinAdjoint; rw [star_mul, star_mul]
      _ = J * (J * star H * J) * J := by rw [hJstar]; noncomm_ring
      _ = J * kreinAdjoint J H * J := rfl
      _ = J * H * J := by rw [hH_ksym]
  have hksym : kreinAdjoint J H_even = H_even := by
    dsimp [H_even, evenizeByFundamentalSymmetry]
    unfold kreinAdjoint
    rw [star_smul, star_trivial, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    change kreinAdjoint J (H + J * H * J) = H + J * H * J
    rw [kreinAdjoint_add, hH_ksym, hJHJ_ksym]
  have hstar_H : star H = J * H * J := by
    have h1 : J * (J * star H * J) * J = J * H * J := congrArg (fun X => J * X * J) hH_ksym
    calc star H = 1 * star H * 1 := by noncomm_ring
      _ = (J * J) * star H * (J * J) := by rw [hJsq]
      _ = J * (J * star H * J) * J := by noncomm_ring
      _ = J * H * J := h1
  have hstar : star H_even = H_even := by
    dsimp [H_even, evenizeByFundamentalSymmetry]
    rw [star_smul, star_trivial, star_add, star_mul, star_mul, hJstar, hstar_H]
    congr 1
    calc J * H * J + J * (J * H * J * J)
        = J * H * J + (J * J) * H * (J * J) := by noncomm_ring
      _ = J * H * J + 1 * H * 1 := by rw [hJsq]
      _ = H + J * H * J := by noncomm_ring
  exact ⟨hcomm, hksym, hstar⟩

theorem commutesWithD2Parity_evenize {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {sys : D2ParitySignatureSystem A} {J H : A}
    (hJ : CommutesWithD2Parity sys J) (hH : CommutesWithD2Parity sys H) :
    CommutesWithD2Parity sys (evenizeByFundamentalSymmetry J H) := by
  unfold evenizeByFundamentalSymmetry
  exact (hH.add ((hJ.mul hH).mul hJ)).smul (1 / 2 : ℝ)

/-- `[S, R_k] = 0` and `[S, H_even] = 0` imply `[S, Ω_cool] = 0`. -/
theorem coolingGenerator_comm_d2Parity {A : Type*} [Ring A] [StarRing A]
    {sys : D2ParitySignatureSystem A} {R H_even : A}
    (hR : CommutesWithD2Parity sys R) (hHe : CommutesWithD2Parity sys H_even) :
    CommutesWithD2Parity sys (coolingGenerator R H_even) :=
  hR.comm hHe

/-- `[S, Ω_cool] = 0` implies `[S, C(τ)] = 0` for the rational Cayley step `C(τ)`. -/
theorem cayleyCoolingStep_comm_d2Parity {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {sys : D2ParitySignatureSystem A} (τ : ℝ) {Ω_cool inv : A}
    (hΩ : CommutesWithD2Parity sys Ω_cool)
    (hL : inv * (1 + (τ / 2 : ℝ) • Ω_cool) = 1)
    (hR : (1 + (τ / 2 : ℝ) • Ω_cool) * inv = 1) :
    CommutesWithD2Parity sys (cayleyCoolingStep τ Ω_cool inv) := by
  have hK : CommutesWithD2Parity sys ((τ / 2 : ℝ) • Ω_cool) := hΩ.smul (τ / 2)
  refine ⟨?_, ?_, ?_⟩
  · exact cayleyTransform_comm_symmetry hK.1 hL hR
  · exact cayleyTransform_comm_symmetry hK.2.1 hL hR
  · exact cayleyTransform_comm_symmetry hK.2.2 hL hR

/-- **Symmetry-Adapted Cayley–Metriplectic Bridge on `O(2N)/U(N)`:**
If `(S_P, S_R1, S_R3)` commute with the fundamental symmetry `J`, the Hamiltonian `H`,
and the current density `R_k` on `O(2N)/U(N)` (`R_k² = R_k`, `R_k⋆ = R_k`,
`Σₓ R_k Σₓ = 1 - R_k`, `[J, R_k] = 0`), then for `H_even = (1 / 2)(H + J H J)` and
`Ω_cool = [R_k, H_even]`:
1. `[S, Ω_cool] = 0` for `S ∈ {S_P, S_R1, S_R3}` (and `S_R2`), and `Ω_cool⋆ = -Ω_cool`,
2. `[S, C(τ)] = 0` and `C(τ)` is unitary (`C(τ) C(τ)⋆ = 1 = C(τ)⋆ C(τ)`),
3. `R_{k+1} = C(τ) R_k C(τ)⋆` satisfies `[S, R_{k+1}] = 0` and remains on `O(2N)/U(N)`
   (`R_{k+1}² = R_{k+1}`, `R_{k+1}⋆ = R_{k+1}`, `Σₓ R_{k+1} Σₓ = 1 - R_{k+1}`, `[J, R_{k+1}] = 0`)
   without any inner-loop re-projection. -/
theorem cayley_metriplectic_d2_coset_one_step {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A]
    (sys : D2ParitySignatureSystem A) {J Sigma_x H R_k inv : A} (τ : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hSig_sq : Sigma_x * Sigma_x = 1) (hSig_star : star Sigma_x = Sigma_x)
    (hSig_J : Sigma_x * J = J * Sigma_x)
    (hH_ksym : kreinAdjoint J H = H)
    (hH_ph : Sigma_x * H * Sigma_x = -H)
    (hR_idem : R_k * R_k = R_k) (hR_star : star R_k = R_k)
    (hR_ph : Sigma_x * R_k * Sigma_x = 1 - R_k) (hR_J : J * R_k = R_k * J)
    (hSJ : CommutesWithD2Parity sys J)
    (hSH : CommutesWithD2Parity sys H)
    (hSR : CommutesWithD2Parity sys R_k)
    (hL : inv * (1 + (τ / 2 : ℝ) • coolingGenerator R_k (evenizeByFundamentalSymmetry J H)) = 1)
    (hR_inv :
      (1 + (τ / 2 : ℝ) • coolingGenerator R_k (evenizeByFundamentalSymmetry J H)) * inv = 1) :
    let H_even := evenizeByFundamentalSymmetry J H
    let Ω_cool := coolingGenerator R_k H_even
    let C := cayleyCoolingStep τ Ω_cool inv
    let R_next := C * R_k * star C
    CommutesWithD2Parity sys Ω_cool ∧
    star Ω_cool = -Ω_cool ∧
    CommutesWithD2Parity sys C ∧
    (C * star C = 1 ∧ star C * C = 1) ∧
    CommutesWithD2Parity sys R_next ∧
    R_next * R_next = R_next ∧
    star R_next = R_next ∧
    Sigma_x * R_next * Sigma_x = 1 - R_next ∧
    J * R_next = R_next * J := by
  intro H_even Ω_cool C R_next
  have hHe_props := evenizeByFundamentalSymmetry_props hJsq hJstar hH_ksym
  have hHe_comm_J : J * H_even = H_even * J := hHe_props.1
  have hHe_star : star H_even = H_even := hHe_props.2.2
  have hSHe : CommutesWithD2Parity sys H_even := commutesWithD2Parity_evenize hSJ hSH
  have hSΩ : CommutesWithD2Parity sys Ω_cool := coolingGenerator_comm_d2Parity hSR hSHe
  have hΩ_skew : star Ω_cool = -Ω_cool := comm_skew_adjoint hR_star hHe_star
  have hK_skew : star ((τ / 2 : ℝ) • Ω_cool) = -((τ / 2 : ℝ) • Ω_cool) := by
    rw [star_smul, star_trivial, hΩ_skew, smul_neg]
  have hCu : C * star C = 1 ∧ star C * C = 1 :=
    cayleyTransform_unitary hK_skew hL hR_inv
  have hSC : CommutesWithD2Parity sys C :=
    cayleyCoolingStep_comm_d2Parity τ hSΩ hL hR_inv
  have hJΩ : J * Ω_cool = Ω_cool * J :=
    comm_preserves_symmetry hR_J hHe_comm_J
  have hJK : J * ((τ / 2 : ℝ) • Ω_cool) = ((τ / 2 : ℝ) • Ω_cool) * J := by
    rw [Algebra.mul_smul_comm, hJΩ, Algebra.smul_mul_assoc]
  have hJC : J * C = C * J :=
    cayleyTransform_comm_symmetry hJK hL hR_inv
  have hSig_He : Sigma_x * H_even * Sigma_x = -H_even := by
    dsimp [H_even, evenizeByFundamentalSymmetry]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_neg]
    congr 1
    have hSigJHJ : Sigma_x * (J * H * J) * Sigma_x = -(J * H * J) := by
      calc Sigma_x * (J * H * J) * Sigma_x
          = (Sigma_x * J) * H * (J * Sigma_x) := by noncomm_ring
        _ = (J * Sigma_x) * H * (Sigma_x * J) := by rw [hSig_J]
        _ = J * (Sigma_x * H * Sigma_x) * J := by noncomm_ring
        _ = J * (-H) * J := by rw [hH_ph]
        _ = -(J * H * J) := by noncomm_ring
    calc Sigma_x * (H + J * H * J) * Sigma_x
        = Sigma_x * H * Sigma_x + Sigma_x * (J * H * J) * Sigma_x := by noncomm_ring
      _ = -H + -(J * H * J) := by rw [hH_ph, hSigJHJ]
      _ = -(H + J * H * J) := by abel
  have hSig_Ω_conj : Sigma_x * Ω_cool * Sigma_x = Ω_cool := by
    dsimp [Ω_cool, coolingGenerator, comm]
    calc Sigma_x * (R_k * H_even - H_even * R_k) * Sigma_x
        = (Sigma_x * R_k * (Sigma_x * Sigma_x) * H_even * Sigma_x) -
          (Sigma_x * H_even * (Sigma_x * Sigma_x) * R_k * Sigma_x) := by
            rw [hSig_sq]; noncomm_ring
      _ = (Sigma_x * R_k * Sigma_x) * (Sigma_x * H_even * Sigma_x) -
          (Sigma_x * H_even * Sigma_x) * (Sigma_x * R_k * Sigma_x) := by noncomm_ring
      _ = (1 - R_k) * (-H_even) - (-H_even) * (1 - R_k) := by rw [hR_ph, hSig_He]
      _ = R_k * H_even - H_even * R_k := by noncomm_ring
  have hSig_Ω : Sigma_x * Ω_cool = Ω_cool * Sigma_x := by
    calc Sigma_x * Ω_cool = (Sigma_x * Ω_cool) * 1 := (mul_one _).symm
      _ = (Sigma_x * Ω_cool) * (Sigma_x * Sigma_x) := by rw [hSig_sq]
      _ = (Sigma_x * Ω_cool * Sigma_x) * Sigma_x := by noncomm_ring
      _ = Ω_cool * Sigma_x := by rw [hSig_Ω_conj]
  have hSig_K : Sigma_x * ((τ / 2 : ℝ) • Ω_cool) = ((τ / 2 : ℝ) • Ω_cool) * Sigma_x := by
    rw [Algebra.mul_smul_comm, hSig_Ω, Algebra.smul_mul_assoc]
  have hSig_C : Sigma_x * C = C * Sigma_x :=
    cayleyTransform_comm_symmetry hSig_K hL hR_inv
  have hSig_Cstar : Sigma_x * star C = star C * Sigma_x := by
    calc Sigma_x * star C = star Sigma_x * star C := by rw [hSig_star]
      _ = star (C * Sigma_x) := (star_mul C Sigma_x).symm
      _ = star (Sigma_x * C) := by rw [hSig_C]
      _ = star C * star Sigma_x := star_mul Sigma_x C
      _ = star C * Sigma_x := by rw [hSig_star]
  have hP := cayley_conjugation_preserves_symmetry_and_grassmannian hCu.2 hSC.1 sys.S_P_star
    hSR.1 hR_idem hR_star
  have hR1 := cayley_conjugation_preserves_symmetry_and_grassmannian hCu.2 hSC.2.1 sys.S_R1_star
    hSR.2.1 hR_idem hR_star
  have hR3 := cayley_conjugation_preserves_symmetry_and_grassmannian hCu.2 hSC.2.2 sys.S_R3_star
    hSR.2.2 hR_idem hR_star
  have hJ_next := cayley_conjugation_preserves_symmetry_and_grassmannian hCu.2 hJC hJstar
    hR_J hR_idem hR_star
  have hSig_next : Sigma_x * R_next * Sigma_x = 1 - R_next := by
    dsimp [R_next]
    calc Sigma_x * (C * R_k * star C) * Sigma_x
        = (Sigma_x * C) * R_k * (star C * Sigma_x) := by simp only [mul_assoc]
      _ = (C * Sigma_x) * R_k * (Sigma_x * star C) := by rw [hSig_C, ← hSig_Cstar]
      _ = C * (Sigma_x * R_k * Sigma_x) * star C := by simp only [mul_assoc]
      _ = C * (1 - R_k) * star C := by rw [hR_ph]
      _ = C * star C - C * R_k * star C := by noncomm_ring
      _ = 1 - C * R_k * star C := by rw [hCu.1]
  refine ⟨hSΩ, hΩ_skew, hSC, hCu, ⟨hP.1, hR1.1, hR3.1⟩, hP.2.1, hP.2.2, hSig_next, hJ_next.1⟩

/-- Inductive `k`-step Cayley–Metriplectic trajectory on `O(2N)/U(N)` preserving
`(S_P, S_R1, S_R3)` symmetry, idempotency, self-adjointness, Bogoliubov coset `Σₓ R Σₓ = 1 - R`,
and `[J, R] = 0` at every step without inner-loop re-projection. -/
noncomputable def cayleyMetriplecticSeq {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
    (J H R₀ : A) (τ : ℕ → ℝ) (inv : ℕ → A) : ℕ → A
  | 0 => R₀
  | k + 1 =>
      let Rk := cayleyMetriplecticSeq J H R₀ τ inv k
      let Ωk := coolingGenerator Rk (evenizeByFundamentalSymmetry J H)
      let Ck := cayleyCoolingStep (τ k) Ωk (inv k)
      Ck * Rk * star Ck

theorem cayley_metriplectic_d2_coset_trajectory {A : Type*} [Ring A] [StarRing A]
    [Algebra ℝ A] [StarModule ℝ A]
    (sys : D2ParitySignatureSystem A) {J Sigma_x H R₀ : A} (τ : ℕ → ℝ) (inv : ℕ → A)
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hSig_sq : Sigma_x * Sigma_x = 1) (hSig_star : star Sigma_x = Sigma_x)
    (hSig_J : Sigma_x * J = J * Sigma_x)
    (hH_ksym : kreinAdjoint J H = H)
    (hH_ph : Sigma_x * H * Sigma_x = -H)
    (hR0_idem : R₀ * R₀ = R₀) (hR0_star : star R₀ = R₀)
    (hR0_ph : Sigma_x * R₀ * Sigma_x = 1 - R₀) (hR0_J : J * R₀ = R₀ * J)
    (hSJ : CommutesWithD2Parity sys J)
    (hSH : CommutesWithD2Parity sys H)
    (hSR0 : CommutesWithD2Parity sys R₀)
    (hInv : ∀ k : ℕ,
      let Rk := cayleyMetriplecticSeq J H R₀ τ inv k
      let Ωk := coolingGenerator Rk (evenizeByFundamentalSymmetry J H)
      inv k * (1 + (τ k / 2 : ℝ) • Ωk) = 1 ∧
      (1 + (τ k / 2 : ℝ) • Ωk) * inv k = 1) :
    ∀ k : ℕ,
      let Rk := cayleyMetriplecticSeq J H R₀ τ inv k
      CommutesWithD2Parity sys Rk ∧
      Rk * Rk = Rk ∧
      star Rk = Rk ∧
      Sigma_x * Rk * Sigma_x = 1 - Rk ∧
      J * Rk = Rk * J
  | 0 => ⟨hSR0, hR0_idem, hR0_star, hR0_ph, hR0_J⟩
  | k + 1 => by
      have ih := cayley_metriplectic_d2_coset_trajectory sys τ inv hJsq hJstar hSig_sq
        hSig_star hSig_J hH_ksym hH_ph hR0_idem hR0_star hR0_ph hR0_J hSJ hSH hSR0 hInv k
      have hk := cayley_metriplectic_d2_coset_one_step sys (τ k) hJsq hJstar hSig_sq hSig_star
        hSig_J hH_ksym hH_ph ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2 hSJ hSH ih.1
        (hInv k).1 (hInv k).2
      exact ⟨hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1,
        hk.2.2.2.2.2.2.2.2⟩

/-- Concrete nontrivial witness inhabiting `D2ParitySignatureSystem (Matrix (Fin 8) (Fin 8) ℝ)`
representing the 3 independent `(Π, R₁, R₃)` involutions generating `ℤ₂ × D₂`. -/
def d2ParitySignatureWitness8 : D2ParitySignatureSystem (Matrix (Fin 8) (Fin 8) ℝ) where
  S_P := Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]
  S_R1 := Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1]
  S_R3 := Matrix.diagonal ![1, -1, 1, -1, 1, -1, 1, -1]
  S_P_sq := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  S_R1_sq := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  S_R3_sq := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  S_P_star := by
    ext i j; by_cases hij : i = j; · simp [hij]
    · simp [hij, Ne.symm hij]
  S_R1_star := by
    ext i j; by_cases hij : i = j; · simp [hij]
    · simp [hij, Ne.symm hij]
  S_R3_star := by
    ext i j; by_cases hij : i = j; · simp [hij]
    · simp [hij, Ne.symm hij]
  comm_P_R1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  comm_P_R3 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  comm_R1_R3 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring

theorem d2ParitySignatureWitness8_distinct :
    d2ParitySignatureWitness8.S_P ≠ d2ParitySignatureWitness8.S_R1 ∧
    d2ParitySignatureWitness8.S_P ≠ d2ParitySignatureWitness8.S_R3 ∧
    d2ParitySignatureWitness8.S_R1 ≠ d2ParitySignatureWitness8.S_R3 ∧
    d2ParitySignatureWitness8.S_P ≠ d2ParitySignatureWitness8.S_R2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := congrFun (congrFun h 2) 2
    simp [d2ParitySignatureWitness8] at h2
    norm_num at h2
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [d2ParitySignatureWitness8] at h1
    norm_num at h1
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [d2ParitySignatureWitness8] at h1
    norm_num at h1
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [d2ParitySignatureWitness8, D2ParitySignatureSystem.S_R2] at h1
    norm_num at h1

end D2ParitySignatureCosetBridge

end InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
