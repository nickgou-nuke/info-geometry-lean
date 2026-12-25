/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Noncommutative Super-DGA, Gauge Covariance, Bianchi Identity, and Grassmannian Curvature

This module formalizes noncommutative differential-geometric gauge theory and
idempotent Grassmannian connections over an **arbitrary noncommutative ring `[Ring Ω]`**
with a graded involution `γ` and graded differential `d`:

1. **Super-DGA Calculus (`NoncommSuperDGA`)**:
   Graded Leibniz rule `d (x * y) = d x * y + γ x * d y`, nilpotency `d (d x) = 0`,
   parity flip `γ (d x) = - d (γ x)`, `d 1 = 0`, and unit inverse derivative
   `d (u⁻¹) = - u⁻¹ * d u * u⁻¹` for even units `u`.
2. **Noncommutative Connections, Curvature, Bianchi & Gauge Action**:
   Curvature `F(ω) = d ω + ω * ω`, noncommutative Bianchi identity
   `d F + ω * F - F * ω = 0`, gauge group action `gaugeAct u ω = u * ω * u⁻¹ - d u * u⁻¹`,
   gauge covariance `curvature (gaugeAct u ω) = u * curvature ω * u⁻¹`, and the
   covariant derivative commutator identity `∇_ω² x = [F(ω), x]` for even `x`.
3. **Grassmannian / Levi-Civita Idempotent Connection**:
   For any even idempotent `p` (`p * p = p`, `γ p = p`),
   `grassmannConn p = (p + p - 1) * d p` is odd, makes `p` parallel (`∇ p = 0`),
   has curvature `d p * d p`, and its projected Chern powers
   `(p * d p * d p * p)^n` satisfy `p * d ((p * d p * d p * p)^n) * p = 0`.
-/

namespace InfoGeometry.Noncommutative.NoncommutativeGaugeBianchi

/-- A characteristic-free noncommutative `ℤ/2`-graded differential algebra (super-DGA)
with parity involution `γ` and graded differential `d`. -/
structure NoncommSuperDGA (Ω : Type*) [Ring Ω] where
  /-- Parity involution (`+1` on even forms, `-1` on odd forms). -/
  γ : Ω →+* Ω
  /-- `γ` is an involution. -/
  γ_invol : ∀ x : Ω, γ (γ x) = x
  /-- Graded differential. -/
  d : Ω →+ Ω
  /-- Differential squares to zero. -/
  d_sq : ∀ x : Ω, d (d x) = 0
  /-- `d` reverses parity. -/
  γ_d : ∀ x : Ω, γ (d x) = - d (γ x)
  /-- Graded Leibniz rule. -/
  d_mul : ∀ x y : Ω, d (x * y) = d x * y + γ x * d y

namespace NoncommSuperDGA

variable {Ω : Type*} [Ring Ω] (D : NoncommSuperDGA Ω)

@[simp]
theorem d_one : D.d 1 = 0 := by
  have h : D.d (1 * (1 : Ω)) = D.d 1 * 1 + D.γ 1 * D.d 1 := D.d_mul 1 1
  simp only [one_mul, mul_one, map_one] at h
  have h0 : D.d 1 + 0 = D.d 1 + D.d 1 := by
    calc
      D.d 1 + 0 = D.d 1 := add_zero _
      _ = D.d 1 + D.d 1 := h
  exact (add_left_cancel h0).symm

theorem γ_inv_of_even {u : Ωˣ} (hu : D.γ (u : Ω) = (u : Ω)) :
    D.γ (↑u⁻¹ : Ω) = (↑u⁻¹ : Ω) := by
  have hmul : D.γ (↑u⁻¹ : Ω) * (u : Ω) = 1 := by
    calc
      D.γ (↑u⁻¹ : Ω) * (u : Ω) = D.γ (↑u⁻¹ : Ω) * D.γ (u : Ω) := by rw [hu]
      _ = D.γ ((↑u⁻¹ : Ω) * (u : Ω)) := by rw [← map_mul]
      _ = D.γ 1 := by rw [u.inv_mul]
      _ = 1 := map_one D.γ
  calc
    D.γ (↑u⁻¹ : Ω) = D.γ (↑u⁻¹ : Ω) * ((u : Ω) * (↑u⁻¹ : Ω)) := by rw [u.mul_inv, mul_one]
    _ = (D.γ (↑u⁻¹ : Ω) * (u : Ω)) * (↑u⁻¹ : Ω) := by noncomm_ring
    _ = (↑u⁻¹ : Ω) := by rw [hmul, one_mul]

theorem d_inv_of_even {u : Ωˣ} (hu : D.γ (u : Ω) = (u : Ω)) :
    D.d (↑u⁻¹ : Ω) = -(↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) := by
  have hprod : D.d ((u : Ω) * (↑u⁻¹ : Ω)) = 0 := by rw [u.mul_inv, D.d_one]
  rw [D.d_mul, hu] at hprod
  have hleft : (u : Ω) * D.d (↑u⁻¹ : Ω) = - D.d (u : Ω) * (↑u⁻¹ : Ω) := by
    apply eq_of_sub_eq_zero
    calc
      (u : Ω) * D.d (↑u⁻¹ : Ω) - (- D.d (u : Ω) * (↑u⁻¹ : Ω))
          = D.d (u : Ω) * (↑u⁻¹ : Ω) + (u : Ω) * D.d (↑u⁻¹ : Ω) := by noncomm_ring
      _ = 0 := hprod
  calc
    D.d (↑u⁻¹ : Ω) = ((↑u⁻¹ : Ω) * (u : Ω)) * D.d (↑u⁻¹ : Ω) := by rw [u.inv_mul, one_mul]
    _ = (↑u⁻¹ : Ω) * ((u : Ω) * D.d (↑u⁻¹ : Ω)) := by noncomm_ring
    _ = (↑u⁻¹ : Ω) * (- D.d (u : Ω) * (↑u⁻¹ : Ω)) := by rw [hleft]
    _ = -(↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) := by noncomm_ring

/-- Curvature of a noncommutative connection `ω`: `F(ω) = d ω + ω * ω`. -/
def curvature (ω : Ω) : Ω :=
  D.d ω + ω * ω

theorem curvature_even {ω : Ω} (hω : D.γ ω = -ω) :
    D.γ (D.curvature ω) = D.curvature ω := by
  dsimp [curvature]
  rw [map_add, map_mul, D.γ_d, hω, map_neg]
  noncomm_ring

/-- **Noncommutative Bianchi Identity**: for any odd connection `ω` (`γ ω = -ω`),
`d F + ω * F - F * ω = 0`. -/
theorem bianchi_identity {ω : Ω} (hω : D.γ ω = -ω) :
    D.d (D.curvature ω) + ω * D.curvature ω - D.curvature ω * ω = 0 := by
  dsimp [curvature]
  rw [map_add, D.d_sq, zero_add, D.d_mul, hω]
  noncomm_ring

/-- Gauge action of an even unit `u` on a connection `ω`:
`u • ω = u * ω * u⁻¹ - d u * u⁻¹`. -/
def gaugeAct (u : Ωˣ) (ω : Ω) : Ω :=
  (u : Ω) * ω * (↑u⁻¹ : Ω) - D.d (u : Ω) * (↑u⁻¹ : Ω)

theorem gaugeAct_odd {u : Ωˣ} (hu : D.γ (u : Ω) = (u : Ω)) {ω : Ω} (hω : D.γ ω = -ω) :
    D.γ (D.gaugeAct u ω) = - D.gaugeAct u ω := by
  dsimp [gaugeAct]
  have huinv := D.γ_inv_of_even hu
  rw [map_sub, map_mul, map_mul, map_mul, hu, hω, huinv, D.γ_d, hu]
  noncomm_ring

@[simp]
theorem gaugeAct_one (ω : Ω) : D.gaugeAct 1 ω = ω := by
  dsimp [gaugeAct]
  simp

theorem gaugeAct_mul {u v : Ωˣ} (hu : D.γ (u : Ω) = (u : Ω))
    (ω : Ω) : D.gaugeAct (u * v) ω = D.gaugeAct u (D.gaugeAct v ω) := by
  dsimp [gaugeAct]
  have huv_inv : ((↑(u * v)⁻¹ : Ω)) = (↑v⁻¹ : Ω) * (↑u⁻¹ : Ω) := by
    rw [mul_inv_rev, Units.val_mul]
  rw [huv_inv, D.d_mul, hu]
  calc
    (u : Ω) * (v : Ω) * ω * ((↑v⁻¹ : Ω) * (↑u⁻¹ : Ω)) -
        (D.d (u : Ω) * (v : Ω) + (u : Ω) * D.d (v : Ω)) * ((↑v⁻¹ : Ω) * (↑u⁻¹ : Ω))
        = (u : Ω) * ((v : Ω) * ω * (↑v⁻¹ : Ω) - D.d (v : Ω) * (↑v⁻¹ : Ω)) * (↑u⁻¹ : Ω) -
          D.d (u : Ω) * ((v : Ω) * (↑v⁻¹ : Ω)) * (↑u⁻¹ : Ω) := by noncomm_ring
    _ = (u : Ω) * ((v : Ω) * ω * (↑v⁻¹ : Ω) - D.d (v : Ω) * (↑v⁻¹ : Ω)) * (↑u⁻¹ : Ω) -
          D.d (u : Ω) * (↑u⁻¹ : Ω) := by rw [v.mul_inv]; noncomm_ring

/-- **Gauge Covariance of Noncommutative Curvature**:
`F(u • ω) = u * F(ω) * u⁻¹` for any even unit `u` and odd connection `ω`. -/
theorem curvature_gaugeAct {u : Ωˣ} (hu : D.γ (u : Ω) = (u : Ω))
    {ω : Ω} (hω : D.γ ω = -ω) :
    D.curvature (D.gaugeAct u ω) = (u : Ω) * D.curvature ω * (↑u⁻¹ : Ω) := by
  have hdinv := D.d_inv_of_even hu
  have h1 : D.d ((u : Ω) * ω * (↑u⁻¹ : Ω)) =
      D.d (u : Ω) * ω * (↑u⁻¹ : Ω) + (u : Ω) * D.d ω * (↑u⁻¹ : Ω) +
        (u : Ω) * ω * (↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) := by
    rw [D.d_mul, D.d_mul, map_mul, hu, hω, hdinv]
    noncomm_ring
  have h2 : D.d (D.d (u : Ω) * (↑u⁻¹ : Ω)) =
      D.d (u : Ω) * (↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) := by
    rw [D.d_mul, D.d_sq, zero_mul, zero_add, D.γ_d, hu, hdinv]
    noncomm_ring
  dsimp [curvature, gaugeAct]
  rw [map_sub, h1, h2]
  have hmul :
      ((u : Ω) * ω * (↑u⁻¹ : Ω) - D.d (u : Ω) * (↑u⁻¹ : Ω)) *
        ((u : Ω) * ω * (↑u⁻¹ : Ω) - D.d (u : Ω) * (↑u⁻¹ : Ω)) =
      (u : Ω) * ω * ((↑u⁻¹ : Ω) * (u : Ω)) * ω * (↑u⁻¹ : Ω) -
        (u : Ω) * ω * (↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) -
        D.d (u : Ω) * ((↑u⁻¹ : Ω) * (u : Ω)) * ω * (↑u⁻¹ : Ω) +
        D.d (u : Ω) * (↑u⁻¹ : Ω) * D.d (u : Ω) * (↑u⁻¹ : Ω) := by
    noncomm_ring
  rw [hmul, u.inv_mul]
  noncomm_ring

/-- Graded covariant derivative `∇_ω x = d x + ω * x - γ x * ω`. -/
def covDeriv (ω x : Ω) : Ω :=
  D.d x + ω * x - D.γ x * ω

theorem covDeriv_odd {ω x : Ω} (hω : D.γ ω = -ω) (hx : D.γ x = x) :
    D.γ (D.covDeriv ω x) = - D.covDeriv ω x := by
  dsimp [covDeriv]
  rw [hx, map_sub, map_add, map_mul, map_mul, D.γ_d, hx, hω]
  noncomm_ring

/-- **Ricci / Curvature Commutator Identity**: for an even element `x` and odd connection `ω`,
`∇_ω (∇_ω x) = F(ω) * x - x * F(ω)`. -/
theorem covDeriv_sq {ω x : Ω} (hω : D.γ ω = -ω) (hx : D.γ x = x) :
    D.covDeriv ω (D.covDeriv ω x) = D.curvature ω * x - x * D.curvature ω := by
  have hodd := D.covDeriv_odd hω hx
  rw [covDeriv, hodd]
  dsimp [covDeriv, curvature]
  rw [hx, map_sub, map_add, D.d_sq, zero_add, D.d_mul, D.d_mul, hω, hx]
  noncomm_ring

section Grassmannian

theorem idem_mul_d_mul_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    p * D.d p * p = 0 := by
  have hdp : D.d p = D.d p * p + p * D.d p := by
    conv_lhs => rw [← hp, D.d_mul, hγ]
  have h2 : p * D.d p * p = p * D.d p * p + p * D.d p * p := by
    calc
      p * D.d p * p = p * (D.d p * p + p * D.d p) * p := by rw [← hdp]
      _ = p * D.d p * (p * p) + (p * p) * D.d p * p := by noncomm_ring
      _ = p * D.d p * p + p * D.d p * p := by rw [hp]
  have hzero : p * D.d p * p + 0 = p * D.d p * p + p * D.d p * p := by
    simpa [add_zero] using h2
  exact (add_left_cancel hzero).symm

theorem d_idem_mul_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    D.d p * p = (1 - p) * D.d p := by
  have hdp : D.d p = D.d p * p + p * D.d p := by
    conv_lhs => rw [← hp, D.d_mul, hγ]
  calc
    D.d p * p = D.d p - p * D.d p := by
      conv_rhs => lhs; rw [hdp]
      noncomm_ring
    _ = (1 - p) * D.d p := by noncomm_ring

theorem idem_mul_d_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    p * D.d p = D.d p * (1 - p) := by
  have hdp : D.d p = D.d p * p + p * D.d p := by
    conv_lhs => rw [← hp, D.d_mul, hγ]
  calc
    p * D.d p = D.d p - D.d p * p := by
      conv_rhs => lhs; rw [hdp]
      noncomm_ring
    _ = D.d p * (1 - p) := by noncomm_ring

theorem symm_anticomm_d_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    (p + p - 1) * D.d p = - D.d p * (p + p - 1) := by
  have hid := D.idem_mul_d_idem hp hγ
  calc
    (p + p - 1) * D.d p = p * D.d p + p * D.d p - D.d p := by noncomm_ring
    _ = D.d p * (1 - p) + D.d p * (1 - p) - D.d p := by rw [hid]
    _ = - D.d p * (p + p - 1) := by noncomm_ring

theorem symm_sq_eq_one {p : Ω} (hp : p * p = p) :
    (p + p - 1) * (p + p - 1) = 1 := by
  calc
    (p + p - 1) * (p + p - 1) = 4 * (p * p) - 4 * p + 1 := by noncomm_ring
    _ = 1 := by rw [hp]; noncomm_ring

/-- The Grassmannian / Levi-Civita connection of an even idempotent `p`:
`ω_p = (2p - 1) * dp`. -/
def grassmannConn (p : Ω) : Ω :=
  (p + p - 1) * D.d p

theorem grassmannConn_odd {p : Ω} (hγ : D.γ p = p) :
    D.γ (D.grassmannConn p) = - D.grassmannConn p := by
  dsimp [grassmannConn]
  rw [map_mul, map_sub, map_add, map_one, hγ, D.γ_d, hγ]
  noncomm_ring

/-- **Parallelism of the Idempotent**: `∇_{ω_p} p = 0`. -/
theorem grassmannConn_parallel {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    D.covDeriv (D.grassmannConn p) p = 0 := by
  dsimp [covDeriv, grassmannConn]
  rw [hγ]
  have hpdp : p * D.d p * p = 0 := D.idem_mul_d_mul_idem hp hγ
  have hdp : D.d p = D.d p * p + p * D.d p := by
    conv_lhs => rw [← hp, D.d_mul, hγ]
  calc
    D.d p + (p + p - 1) * D.d p * p - p * ((p + p - 1) * D.d p)
        = D.d p + (p * D.d p * p + p * D.d p * p - D.d p * p) -
            ((p * p) * D.d p + (p * p) * D.d p - p * D.d p) := by noncomm_ring
    _ = D.d p - D.d p * p - p * D.d p := by
          rw [hpdp, hp]
          noncomm_ring
    _ = 0 := by
          conv_lhs => lhs; lhs; rw [hdp]
          noncomm_ring

/-- **Curvature of the Grassmannian Connection**:
`F(ω_p) = d p * d p`. -/
theorem curvature_grassmannConn {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    D.curvature (D.grassmannConn p) = D.d p * D.d p := by
  dsimp [curvature, grassmannConn]
  have hd_term : D.d ((p + p - 1) * D.d p) = D.d p * D.d p + D.d p * D.d p := by
    rw [D.d_mul, D.d_sq, mul_zero, add_zero, map_sub, map_add, D.d_one, sub_zero]
    noncomm_ring
  have hsq_term : ((p + p - 1) * D.d p) * ((p + p - 1) * D.d p) = - (D.d p * D.d p) := by
    calc
      ((p + p - 1) * D.d p) * ((p + p - 1) * D.d p)
          = (p + p - 1) * (D.d p * (p + p - 1)) * D.d p := by noncomm_ring
      _ = (p + p - 1) * (- ((p + p - 1) * D.d p)) * D.d p := by
            have ha := D.symm_anticomm_d_idem hp hγ
            have ha' : D.d p * (p + p - 1) = - ((p + p - 1) * D.d p) := by
              calc
                D.d p * (p + p - 1) = - (- D.d p * (p + p - 1)) := by noncomm_ring
                _ = - ((p + p - 1) * D.d p) := by rw [← ha]
            rw [ha']
      _ = - (((p + p - 1) * (p + p - 1)) * (D.d p * D.d p)) := by noncomm_ring
      _ = - (D.d p * D.d p) := by rw [symm_sq_eq_one hp, one_mul]
  rw [hd_term, hsq_term]
  abel

/-- The projected Grassmannian / Chern curvature `p * d p * d p * p`. -/
def grassmannCurv (p : Ω) : Ω :=
  p * D.d p * D.d p * p

theorem d_p_sq_comm_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    p * (D.d p * D.d p) = (D.d p * D.d p) * p := by
  have h1 := D.idem_mul_d_idem hp hγ
  have h2 := D.d_idem_mul_idem hp hγ
  calc
    p * (D.d p * D.d p) = (p * D.d p) * D.d p := by noncomm_ring
    _ = (D.d p * (1 - p)) * D.d p := by rw [h1]
    _ = D.d p * ((1 - p) * D.d p) := by noncomm_ring
    _ = D.d p * (D.d p * p) := by rw [← h2]
    _ = (D.d p * D.d p) * p := by noncomm_ring

theorem grassmannCurv_eq_left {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) :
    D.grassmannCurv p = p * (D.d p * D.d p) := by
  dsimp [grassmannCurv]
  calc
    p * D.d p * D.d p * p = (p * (D.d p * D.d p)) * p := by noncomm_ring
    _ = ((D.d p * D.d p) * p) * p := by rw [D.d_p_sq_comm_idem hp hγ]
    _ = (D.d p * D.d p) * (p * p) := by noncomm_ring
    _ = (D.d p * D.d p) * p := by rw [hp]
    _ = p * (D.d p * D.d p) := (D.d_p_sq_comm_idem hp hγ).symm

theorem grassmannCurv_comm_idem {p : Ω} (hp : p * p = p) :
    D.grassmannCurv p * p = p * D.grassmannCurv p := by
  dsimp [grassmannCurv]
  calc
    (p * D.d p * D.d p * p) * p = p * D.d p * D.d p * (p * p) := by noncomm_ring
    _ = p * (p * D.d p * D.d p * p) := by
          rw [hp]
          calc
            p * D.d p * D.d p * p = (p * p) * D.d p * D.d p * p := by rw [hp]
            _ = p * (p * D.d p * D.d p * p) := by noncomm_ring

theorem d_p_sq_pow_comm_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) (k : ℕ) :
    p * (D.d p * D.d p) ^ k = (D.d p * D.d p) ^ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        p * (D.d p * D.d p) ^ (k + 1)
            = (p * (D.d p * D.d p) ^ k) * (D.d p * D.d p) := by
                rw [pow_succ]; noncomm_ring
        _ = ((D.d p * D.d p) ^ k * p) * (D.d p * D.d p) := by rw [ih]
        _ = (D.d p * D.d p) ^ k * (p * (D.d p * D.d p)) := by noncomm_ring
        _ = (D.d p * D.d p) ^ k * ((D.d p * D.d p) * p) := by
              rw [D.d_p_sq_comm_idem hp hγ]
        _ = (D.d p * D.d p) ^ (k + 1) * p := by rw [pow_succ]; noncomm_ring

theorem grassmannCurv_pow {p : Ω} (hp : p * p = p) (hγ : D.γ p = p) (n : ℕ) (hn : 0 < n) :
    D.grassmannCurv p ^ n = p * (D.d p * D.d p) ^ n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
      induction m with
      | zero => simpa [pow_one] using D.grassmannCurv_eq_left hp hγ
      | succ m ih =>
          have hpow := ih (Nat.succ_pos m)
          calc
            D.grassmannCurv p ^ (m + 2)
                = D.grassmannCurv p ^ (m + 1) * D.grassmannCurv p := by rw [pow_succ]
            _ = (p * (D.d p * D.d p) ^ (m + 1)) * (p * (D.d p * D.d p)) := by
                  rw [hpow, D.grassmannCurv_eq_left hp hγ]
            _ = p * ((D.d p * D.d p) ^ (m + 1) * p) * (D.d p * D.d p) := by noncomm_ring
            _ = p * (p * (D.d p * D.d p) ^ (m + 1)) * (D.d p * D.d p) := by
                  rw [← D.d_p_sq_pow_comm_idem hp hγ (m + 1)]
            _ = (p * p) * ((D.d p * D.d p) ^ (m + 1) * (D.d p * D.d p)) := by noncomm_ring
            _ = p * (D.d p * D.d p) ^ (m + 2) := by rw [hp, ← pow_succ]

theorem d_p_sq_pow_closed {p : Ω} (hγ : D.γ p = p) (k : ℕ) :
    D.d ((D.d p * D.d p) ^ k) = 0 ∧ D.γ ((D.d p * D.d p) ^ k) = (D.d p * D.d p) ^ k := by
  induction k with
  | zero => simp [D.d_one]
  | succ k ih =>
      rcases ih with ⟨ihd, ihγ⟩
      have hd2 : D.d (D.d p * D.d p) = 0 := by
        rw [D.d_mul, D.d_sq, zero_mul, mul_zero, add_zero]
      have hγ2 : D.γ (D.d p * D.d p) = D.d p * D.d p := by
        rw [map_mul, D.γ_d, hγ, neg_mul_neg]
      refine ⟨?_, ?_⟩
      · rw [pow_succ, D.d_mul, ihd, hd2, zero_mul, mul_zero, add_zero]
      · rw [pow_succ, map_mul, ihγ, hγ2]

/-- Projected Bianchi closedness of every Chern power of the Grassmannian curvature:
`p * d (F_p ^ n) * p = 0` for all `n ≥ 1`. -/
theorem idem_d_grassmannCurv_pow_idem {p : Ω} (hp : p * p = p) (hγ : D.γ p = p)
    {n : ℕ} (hn : 0 < n) :
    p * D.d (D.grassmannCurv p ^ n) * p = 0 := by
  rw [D.grassmannCurv_pow hp hγ n hn, D.d_mul, (D.d_p_sq_pow_closed hγ n).1, mul_zero, add_zero]
  calc
    p * (D.d p * (D.d p * D.d p) ^ n) * p
        = p * D.d p * ((D.d p * D.d p) ^ n * p) := by noncomm_ring
    _ = p * D.d p * (p * (D.d p * D.d p) ^ n) := by
          rw [← D.d_p_sq_pow_comm_idem hp hγ n]
    _ = (p * D.d p * p) * (D.d p * D.d p) ^ n := by noncomm_ring
    _ = 0 := by rw [D.idem_mul_d_mul_idem hp hγ, zero_mul]

end Grassmannian

end NoncommSuperDGA

end InfoGeometry.Noncommutative.NoncommutativeGaugeBianchi
