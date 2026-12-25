/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Günaydin & Pavlyk (2006): Minimal Unitary Realizations via 5-Graded Quasiconformal Groups

Formalizes in native Mathlib v4.36.0 from `arXiv:hep-th/0604077v2` (Sections 2–3, Eqs. 2.1, 3.1–3.13):
1. **Conformal / Quasiconformal `sl(2, ℝ)` Subalgebra with Inverse-Square Casimir Potential (Eq. 3.5):**
   For `E = half • y²`, `F = half • p² + c * yInv²`, `Δ = -(half * I) • (y * p + p * y)`
   with `[y, p] = I`, `I² = -1`, `2 * half = 1`, `y * yInv = yInv * y = 1`, and `[c, y] = [c, yInv] = [c, p] = 0`,
   proves the exact `sl(2, ℝ)` closure:
   - `[Δ, E] = -(2 : R) • E`
   - `[Δ, F] = (2 : R) • F`
   - `[E, F] = -Δ`
2. **5-Graded Heisenberg Subalgebra `g_{-1} ⊕ g_{-2}` (Eqs. 3.1c, 3.1e, 3.1f, 3.3):**
   Proves `[y * ξ_α, y * ξ_β] = (2 * Ω_αβ) • (half • y²)`, `[y * ξ_α, half • y²] = 0`,
   and `[half • y², (I • p) * ξ_α] = -(y * ξ_α)`.
3. **Casimir Normalization Closure (Eq. 3.13):**
   `3 * κ * C_ρ / (1 + N) - 1/2 = 0` for `κ = (N + 1) / (6 * C_ρ)`.
4. **Concrete `Fin 2 × Fin 2` `sl(2, ℝ)` Witness:**
   `sl2E`, `sl2F`, `sl2Delta` with exact brackets and `sl2E * sl2F ≠ sl2F * sl2E`.
-/

namespace InfoGeometry.Superalgebra

open Matrix

section QuasiconformalSL2

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Grade `-2` quasiconformal generator `E = (1/2) y²` (Eq. 3.3). -/
def qcE (half : R) (y : A) : A := half • (y * y)

/-- Grade `+2` quasiconformal generator `F = (1/2) p² + c (y⁻¹)²` (Eq. 3.5). -/
def qcF (half : R) (p c yInv : A) : A := half • (p * p) + c * (yInv * yInv)

/-- Dilatation generator `Δ = -(i/2) (y p + p y)` (Eq. 3.12). -/
def qcDelta (half I : R) (y p : A) : A := -(half * I) • (y * p + p * y)

private lemma comm_y_p_sq (I : R) (y p : A) (hyp : y * p - p * y = algebraMap R A I) :
    y * y * p - p * (y * y) = (2 * I) • y := by
  have h1 : y * p = algebraMap R A I + p * y := sub_eq_iff_eq_add.mp hyp
  have h2 : y * y * p = y * (algebraMap R A I + p * y) := by rw [mul_assoc, h1]
  have h3 : y * (p * y) = (algebraMap R A I + p * y) * y := by rw [← mul_assoc, h1]
  rw [h2, mul_add, h3]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one]
  have htwo : (2 * I) • y = I • y + I • y := by rw [two_mul, add_smul]
  rw [htwo]
  simp only [mul_assoc]
  abel

private lemma comm_y_p_sq_right (I : R) (y p : A) (hyp : y * p - p * y = algebraMap R A I) :
    y * (p * p) - p * p * y = (2 * I) • p := by
  have h1 : y * p = algebraMap R A I + p * y := sub_eq_iff_eq_add.mp hyp
  have h2 : y * (p * p) = (algebraMap R A I + p * y) * p := by rw [← mul_assoc, h1]
  have h3 : p * y * p = p * (algebraMap R A I + p * y) := by rw [mul_assoc, h1]
  rw [h2, add_mul, h3]
  simp only [Algebra.algebraMap_eq_smul_one, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  have htwo : (2 * I) • p = I • p + I • p := by rw [two_mul, add_smul]
  rw [htwo]
  simp only [mul_assoc]
  abel

private lemma comm_p_yInv (I : R) (y yInv p : A)
    (hyL : yInv * y = 1) (hyR : y * yInv = 1)
    (hyp : y * p - p * y = algebraMap R A I) :
    p * yInv - yInv * p = I • (yInv * yInv) := by
  have h0 : yInv * (y * p - p * y) * yInv = yInv * algebraMap R A I * yInv := by rw [hyp]
  have hl : yInv * (y * p - p * y) * yInv = p * yInv - yInv * p := by
    calc yInv * (y * p - p * y) * yInv
        = (yInv * y) * p * yInv - yInv * p * (y * yInv) := by noncomm_ring
      _ = p * yInv - yInv * p := by rw [hyL, hyR, one_mul, mul_one]
  have hr : yInv * algebraMap R A I * yInv = I • (yInv * yInv) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hl] at h0
  rw [h0, hr]

private lemma comm_p_yInv_sq (I : R) (y yInv p : A)
    (hyL : yInv * y = 1) (hyR : y * yInv = 1)
    (hyp : y * p - p * y = algebraMap R A I) :
    p * (yInv * yInv) - (yInv * yInv) * p = (2 * I) • (yInv * yInv * yInv) := by
  have hp := comm_p_yInv I y yInv p hyL hyR hyp
  have h1 : p * (yInv * yInv) - (yInv * yInv) * p =
      (p * yInv - yInv * p) * yInv + yInv * (p * yInv - yInv * p) := by noncomm_ring
  rw [h1, hp]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc, ← smul_add]
  have h2 : yInv * (yInv * yInv) + yInv * (yInv * yInv) = (2 : R) • (yInv * (yInv * yInv)) := by
    rw [two_smul]
  rw [h2, smul_smul, mul_comm I 2]

/-- Eq. (3.1f): `[Δ, E] = -2 • E` for `E = (1/2) y²`. -/
theorem sl2_conformal_Delta_E (half I : R) (h_half : 2 * half = 1) (hI : I * I = -1)
    (y p : A) (hyp : y * p - p * y = algebraMap R A I) :
    qcDelta half I y p * qcE half y - qcE half y * qcDelta half I y p =
      -(2 : R) • qcE half y := by
  unfold qcDelta qcE
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm half (-(half * I))]
  rw [← smul_sub]
  have hcomm : (y * p + p * y) * (y * y) - (y * y) * (y * p + p * y) =
      -(4 * I) • (y * y) := by
    have hyp_sq := comm_y_p_sq I y p hyp
    have h1 : (y * p + p * y) * (y * y) - (y * y) * (y * p + p * y) =
        y * (p * (y * y) - y * y * p) + (p * (y * y) - y * y * p) * y := by noncomm_ring
    have hneg : p * (y * y) - y * y * p = -(2 * I) • y := by
      rw [← neg_sub, hyp_sq, ← neg_smul]
    rw [h1, hneg]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    have h2 : y * y + y * y = (2 : R) • (y * y) := (two_smul R (y * y)).symm
    rw [h2, smul_smul]
    have h4 : -(2 * I) * 2 = -(4 * I) := by ring
    rw [h4]
  rw [hcomm, smul_smul]
  have hcoeff : -(half * I) * half * -(4 * I) = -2 * half := by
    calc -(half * I) * half * -(4 * I)
        = (2 * half) * (2 * half) * (I * I) := by ring
      _ = 1 * 1 * (-1) := by rw [h_half, hI]
      _ = -(2 * half) := by rw [h_half]; ring
      _ = -2 * half := by ring
  rw [hcoeff, ← smul_smul, neg_smul]

/-- Eq. (3.1f): `[Δ, F] = 2 • F` for `F = (1/2) p² + c (y⁻¹)²`. -/
theorem sl2_conformal_Delta_F (half I : R) (h_half : 2 * half = 1) (hI : I * I = -1)
    (y yInv p c : A) (hyL : yInv * y = 1) (hyR : y * yInv = 1)
    (hyp : y * p - p * y = algebraMap R A I)
    (hcy : c * y = y * c) (hcp : c * p = p * c) :
    qcDelta half I y p * qcF half p c yInv - qcF half p c yInv * qcDelta half I y p =
      (2 : R) • qcF half p c yInv := by
  unfold qcDelta qcF
  have hpart1 : -(half * I) • (y * p + p * y) * (half • (p * p)) -
      (half • (p * p)) * (-(half * I) • (y * p + p * y)) = (2 : R) • (half • (p * p)) := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm half (-(half * I))]
    rw [← smul_sub]
    have hcomm : (y * p + p * y) * (p * p) - (p * p) * (y * p + p * y) = (4 * I) • (p * p) := by
      have hyp_sq := comm_y_p_sq_right I y p hyp
      have h1 : (y * p + p * y) * (p * p) - (p * p) * (y * p + p * y) =
          (y * (p * p) - p * p * y) * p + p * (y * (p * p) - p * p * y) := by noncomm_ring
      rw [h1, hyp_sq]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
      have h2 : p * p + p * p = (2 : R) • (p * p) := (two_smul R (p * p)).symm
      rw [h2, smul_smul]
      have h4 : (2 * I) * 2 = 4 * I := by ring
      rw [h4]
    rw [hcomm, smul_smul]
    have hcoeff : -(half * I) * half * (4 * I) = 2 * half := by
      calc -(half * I) * half * (4 * I)
          = -(2 * half) * (2 * half) * (I * I) := by ring
        _ = -1 * 1 * (-1) := by rw [h_half, hI]
        _ = 2 * half := by rw [h_half]; ring
    rw [hcoeff, ← smul_smul]
  have hpart2 : -(half * I) • (y * p + p * y) * (c * (yInv * yInv)) -
      (c * (yInv * yInv)) * (-(half * I) • (y * p + p * y)) = (2 : R) • (c * (yInv * yInv)) := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← smul_sub]
    have hc_comm : (y * p + p * y) * (c * (yInv * yInv)) -
        (c * (yInv * yInv)) * (y * p + p * y) =
        c * (y * (p * (yInv * yInv) - yInv * yInv * p) +
          (p * (yInv * yInv) - yInv * yInv * p) * y) := by
      have h1 : y * p * c = c * (y * p) := by
        calc y * p * c = y * (p * c) := by noncomm_ring
          _ = y * (c * p) := by rw [hcp]
          _ = (y * c) * p := by noncomm_ring
          _ = (c * y) * p := by rw [← hcy]
          _ = c * (y * p) := by noncomm_ring
      have h2 : p * y * c = c * (p * y) := by
        calc p * y * c = p * (y * c) := by noncomm_ring
          _ = p * (c * y) := by rw [← hcy]
          _ = (p * c) * y := by noncomm_ring
          _ = (c * p) * y := by rw [← hcp]
          _ = c * (p * y) := by noncomm_ring
      have hy1 : yInv * yInv * y = y * (yInv * yInv) := by
        calc yInv * yInv * y = yInv * (yInv * y) := by noncomm_ring
          _ = yInv * 1 := by rw [hyL]
          _ = 1 * yInv := by simp
          _ = (y * yInv) * yInv := by rw [hyR]
          _ = y * (yInv * yInv) := by noncomm_ring
      calc (y * p + p * y) * (c * (yInv * yInv)) - (c * (yInv * yInv)) * (y * p + p * y)
          = (y * p * c + p * y * c) * (yInv * yInv) -
            c * (yInv * yInv * y * p + yInv * yInv * p * y) := by noncomm_ring
        _ = (c * (y * p) + c * (p * y)) * (yInv * yInv) -
            c * (y * (yInv * yInv) * p + yInv * yInv * p * y) := by rw [h1, h2, hy1]
        _ = c * (y * (p * (yInv * yInv)) - y * (yInv * yInv) * p +
            (p * (y * (yInv * yInv)) - yInv * yInv * p * y)) := by noncomm_ring
        _ = c * (y * (p * (yInv * yInv)) - y * (yInv * yInv) * p +
            (p * (yInv * yInv * y) - yInv * yInv * p * y)) := by rw [← hy1]
        _ = c * (y * (p * (yInv * yInv) - yInv * yInv * p) +
            (p * (yInv * yInv) - yInv * yInv * p) * y) := by noncomm_ring
    rw [hc_comm, comm_p_yInv_sq I y yInv p hyL hyR hyp]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    have hsimp : y * (yInv * yInv * yInv) + yInv * yInv * yInv * y = (2 : R) • (yInv * yInv) := by
      have hl : y * (yInv * yInv * yInv) = yInv * yInv := by
        calc y * (yInv * yInv * yInv) = (y * yInv) * (yInv * yInv) := by noncomm_ring
          _ = yInv * yInv := by rw [hyR, one_mul]
      have hr : yInv * yInv * yInv * y = yInv * yInv := by
        calc yInv * yInv * yInv * y = (yInv * yInv) * (yInv * y) := by noncomm_ring
          _ = yInv * yInv := by rw [hyL, mul_one]
      rw [hl, hr, two_smul]
    rw [hsimp]
    simp only [Algebra.mul_smul_comm, smul_smul]
    have hcoeff : -(half * I) * (2 * I * 2) = 2 := by
      calc -(half * I) * (2 * I * 2) = -2 * (2 * half) * (I * I) := by ring
        _ = -2 * 1 * (-1) := by rw [h_half, hI]
        _ = 2 := by ring
    rw [hcoeff]
  have h_reassoc : -(half * I) • (y * p + p * y) * (half • (p * p) + c * (yInv * yInv)) -
      (half • (p * p) + c * (yInv * yInv)) * (-(half * I) • (y * p + p * y)) =
      (-(half * I) • (y * p + p * y) * (half • (p * p)) -
          (half • (p * p)) * (-(half * I) • (y * p + p * y))) +
        (-(half * I) • (y * p + p * y) * (c * (yInv * yInv)) -
          (c * (yInv * yInv)) * (-(half * I) • (y * p + p * y))) := by
    simp only [mul_add, add_mul]; abel
  rw [h_reassoc, hpart1, hpart2, ← smul_add]

/-- Eq. (3.1f): `[E, F] = -Δ` for `E = (1/2) y²` and `F = (1/2) p² + c (y⁻¹)²`. -/
theorem sl2_conformal_E_F (half I : R) (h_half : 2 * half = 1)
    (y yInv p c : A) (hyL : yInv * y = 1) (hyR : y * yInv = 1)
    (hyp : y * p - p * y = algebraMap R A I)
    (hcy : c * y = y * c) :
    qcE half y * qcF half p c yInv - qcF half p c yInv * qcE half y =
      -qcDelta half I y p := by
  unfold qcE qcF qcDelta
  have hpart1 : half • (y * y) * (half • (p * p)) - half • (p * p) * (half • (y * y)) =
      (half * I) • (y * p + p * y) := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← smul_sub]
    have hcomm : y * y * (p * p) - p * p * (y * y) = (2 * I) • (y * p + p * y) := by
      have hyp_sq := comm_y_p_sq_right I y p hyp
      have h1 : y * y * (p * p) - p * p * (y * y) =
          y * (y * (p * p) - p * p * y) + (y * (p * p) - p * p * y) * y := by noncomm_ring
      rw [h1, hyp_sq]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    rw [hcomm, smul_smul]
    have hcoeff : half * half * (2 * I) = half * I := by
      calc half * half * (2 * I) = half * (2 * half) * I := by ring
        _ = half * 1 * I := by rw [h_half]
        _ = half * I := by ring
    rw [hcoeff]
  have hpart2 : half • (y * y) * (c * (yInv * yInv)) - c * (yInv * yInv) * (half • (y * y)) = 0 := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have hcomm : y * y * (c * (yInv * yInv)) - c * (yInv * yInv) * (y * y) = 0 := by
      have hl : y * y * (c * (yInv * yInv)) = c := by
        calc y * y * (c * (yInv * yInv)) = y * (y * c) * (yInv * yInv) := by noncomm_ring
          _ = y * (c * y) * (yInv * yInv) := by rw [← hcy]
          _ = (y * c) * (y * yInv) * yInv := by noncomm_ring
          _ = (c * y) * 1 * yInv := by rw [← hcy, hyR]
          _ = c * (y * yInv) := by noncomm_ring
          _ = c := by rw [hyR, mul_one]
      have hr : c * (yInv * yInv) * (y * y) = c := by
        calc c * (yInv * yInv) * (y * y) = c * yInv * (yInv * y) * y := by noncomm_ring
          _ = c := by rw [hyL, mul_one, mul_assoc, hyL, mul_one]
      rw [hl, hr, sub_self]
    rw [hcomm, smul_zero]
  have h_reassoc : half • (y * y) * (half • (p * p) + c * (yInv * yInv)) -
      (half • (p * p) + c * (yInv * yInv)) * (half • (y * y)) =
      (half • (y * y) * (half • (p * p)) - half • (p * p) * (half • (y * y))) +
        (half • (y * y) * (c * (yInv * yInv)) - c * (yInv * yInv) * (half • (y * y))) := by
    simp only [mul_add, add_mul]; abel
  rw [h_reassoc, hpart1, hpart2, add_zero, neg_smul, neg_neg]

end QuasiconformalSL2

section HeisenbergAndCasimir

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Eq. (3.1c): `[y ξ_α, y ξ_β] = Ω • E * 2` (`= 2 Ω E`) when `y` commutes with `ξ_α, ξ_β`. -/
theorem heisenberg_gradeM1_comm (half Ω : R) (h_half : 2 * half = 1) (y ξα ξβ : A)
    (hyα : y * ξα = ξα * y) (hyβ : y * ξβ = ξβ * y)
    (hΩ : ξα * ξβ - ξβ * ξα = algebraMap R A Ω) :
    (y * ξα) * (y * ξβ) - (y * ξβ) * (y * ξα) = (2 * Ω) • qcE half y := by
  unfold qcE
  have h1 : (y * ξα) * (y * ξβ) - (y * ξβ) * (y * ξα) =
      (y * y) * (ξα * ξβ - ξβ * ξα) := by
    calc (y * ξα) * (y * ξβ) - (y * ξβ) * (y * ξα)
        = y * (ξα * y) * ξβ - y * (ξβ * y) * ξα := by noncomm_ring
      _ = y * (y * ξα) * ξβ - y * (y * ξβ) * ξα := by rw [hyα, hyβ]
      _ = (y * y) * (ξα * ξβ - ξβ * ξα) := by noncomm_ring
  rw [h1, hΩ, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, smul_smul]
  have hcoeff : (2 * Ω) * half = Ω := by
    calc (2 * Ω) * half = (2 * half) * Ω := by ring
      _ = 1 * Ω := by rw [h_half]
      _ = Ω := one_mul Ω
  rw [hcoeff]

/-- Eq. (3.1e): `[y ξ_α, E] = 0` (`E` is central in `g_{-1} ⊕ g_{-2}`). -/
theorem heisenberg_central_E (half : R) (y ξα : A) (hyα : y * ξα = ξα * y) :
    (y * ξα) * qcE half y - qcE half y * (y * ξα) = 0 := by
  unfold qcE
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have h1 : (y * ξα) * (y * y) - (y * y) * (y * ξα) = 0 := by
    calc (y * ξα) * (y * y) - (y * y) * (y * ξα)
        = y * (ξα * y) * y - y * (y * (y * ξα)) := by noncomm_ring
      _ = y * (y * ξα) * y - y * (y * (ξα * y)) := by rw [hyα]
      _ = y * (y * (ξα * y)) - y * (y * (ξα * y)) := by noncomm_ring
      _ = 0 := sub_self _
  rw [h1, smul_zero]

/-- Eq. (3.1f): `[E, i p ξ_α] = -y ξ_α` (`[E, F^α] = E^α` up to sign). -/
theorem gradeP1_back_to_gradeM1 (half I : R) (h_half : 2 * half = 1) (hI : I * I = -1)
    (y p ξα : A) (hyp : y * p - p * y = algebraMap R A I) (hyα : y * ξα = ξα * y) :
    qcE half y * ((I • p) * ξα) - ((I • p) * ξα) * qcE half y = -(y * ξα) := by
  unfold qcE
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm I half]
  rw [← smul_sub]
  have h1 : y * y * (p * ξα) - p * ξα * (y * y) = (y * y * p - p * (y * y)) * ξα := by
    calc y * y * (p * ξα) - p * ξα * (y * y)
        = y * y * p * ξα - p * (ξα * y) * y := by noncomm_ring
      _ = y * y * p * ξα - p * (y * ξα) * y := by rw [← hyα]
      _ = y * y * p * ξα - p * y * (ξα * y) := by noncomm_ring
      _ = y * y * p * ξα - p * y * (y * ξα) := by rw [← hyα]
      _ = (y * y * p - p * (y * y)) * ξα := by noncomm_ring
  rw [h1, comm_y_p_sq I y p hyp, Algebra.smul_mul_assoc, smul_smul]
  have hcoeff : half * I * (2 * I) = -1 := by
    calc half * I * (2 * I) = (2 * half) * (I * I) := by ring
      _ = 1 * (-1) := by rw [h_half, hI]
      _ = -1 := one_mul (-1)
  rw [hcoeff, neg_one_smul]

/-- Eq. (3.13): Casimir normalization closure `3 κ C_ρ / (1 + N) - 1/2 = 0`. -/
theorem minUR_kappa_closure {F : Type*} [Field F] [CharZero F]
    (N Cρ : F) (hN : 1 + N ≠ 0) (hC : Cρ ≠ 0) :
    let κ := (N + 1) / (6 * Cρ)
    3 * κ * Cρ / (1 + N) - (1 / 2 : F) = 0 := by
  intro κ
  dsimp only [κ]
  field_simp [hN, hC]
  ring

end HeisenbergAndCasimir

section ConcreteSL2Witness

/-- Concrete `2×2` `sl(2, ℝ)` matrix realization over `ℤ`:
`E = [[0, 1], [0, 0]]`, `F = [[0, 0], [-1, 0]]`, `Δ = [[1, 0], [0, -1]]`. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
def sl2F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = 1 ∧ j = 0 then -1 else 0
def sl2Delta : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

theorem sl2_concrete_brackets :
    (sl2Delta * sl2E - sl2E * sl2Delta = (2 : ℤ) • sl2E) ∧
      (sl2Delta * sl2F - sl2F * sl2Delta = -(2 : ℤ) • sl2F) ∧
      (sl2E * sl2F - sl2F * sl2E = -sl2Delta) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2E, sl2F, sl2Delta, Matrix.mul_apply])

theorem sl2_noncomm_witness :
    sl2E * sl2F ≠ sl2F * sl2E := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [sl2E, sl2F, Matrix.mul_apply] at h00

end ConcreteSL2Witness

section WignerDiracAndSplitUnit

/-- Günaydin (1999, `arXiv:hep-th/0005168`, Eqs. 5-5–5-9) Wigner-vs.-Dirac intertwining:
if `W` rotates the compact energy annihilator `g_minus` to the non-compact dilatation
annihilator `n_minus = W * g_minus * W_inv`, then `g_minus * Ω = 0` implies
`n_minus * (W * Ω) = 0`. -/
theorem wigner_dirac_primary_intertwining
    {A : Type*} [Ring A] (W W_inv g_minus n_minus Ω : A)
    (hWinv : W_inv * W = 1) (hrot : n_minus = W * g_minus * W_inv)
    (hlw : g_minus * Ω = 0) :
    n_minus * (W * Ω) = 0 := by
  calc n_minus * (W * Ω)
      = (W * g_minus * W_inv) * (W * Ω) := by rw [hrot]
    _ = W * g_minus * (W_inv * W) * Ω := by noncomm_ring
    _ = W * (g_minus * Ω) := by rw [hWinv]; noncomm_ring
    _ = 0 := by rw [hlw, mul_zero]

/-- In `End_ℝ(𝕆ₛ)` (or any `[Ring A]`), right-composing a complex structure `I_a`
(`I_a² = -1`) with an anticommuting split unit `L` (`L² = 1`, `L * I_a + I_a * L = 0`)
yields a hyperbolic / para-complex structure (`(I_a * L)² = 1`), while conjugating
by `L` reverses its sign (`L * I_a * L = -I_a`). -/
theorem fourth_split_unit_maps_complex_to_hyperbolic
    {A : Type*} [Ring A] (I_a L : A)
    (hI : I_a * I_a = -1) (hL : L * L = 1) (hanti : L * I_a + I_a * L = 0) :
    (I_a * L) * (I_a * L) = 1 ∧ L * I_a * L = -I_a := by
  have hswap : L * I_a = -(I_a * L) := by
    calc L * I_a = (L * I_a + I_a * L) - I_a * L := by abel
      _ = -(I_a * L) := by rw [hanti, zero_sub]
  refine ⟨?_, ?_⟩
  · calc (I_a * L) * (I_a * L)
        = I_a * (L * I_a) * L := by noncomm_ring
      _ = I_a * (-(I_a * L)) * L := by rw [hswap]
      _ = -((I_a * I_a) * (L * L)) := by noncomm_ring
      _ = -((-1) * 1) := by rw [hI, hL]
      _ = 1 := by noncomm_ring
  · calc L * I_a * L = (L * I_a) * L := rfl
      _ = (-(I_a * L)) * L := by rw [hswap]
      _ = -(I_a * (L * L)) := by noncomm_ring
      _ = -(I_a * 1) := by rw [hL]
      _ = -I_a := by rw [mul_one]

end WignerDiracAndSplitUnit

end InfoGeometry.Superalgebra
