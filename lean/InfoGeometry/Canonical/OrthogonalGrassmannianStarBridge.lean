/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
set_option autoImplicit false

/-!
# Oblique Idempotents vs. Orthogonal Grassmannian of Self-Adjoint Projections

This module formalizes the structural boundary between oblique idempotents and the
orthogonal Grassmannian of self-adjoint projections, including the unitary orbit
structure, tangent self-adjointness, and skew-adjoint generator law.

All statements are algebraic; no analytic completion, distributional forms, or
hidden proof-carrying packet is introduced.
-/

namespace InfoGeometry.Canonical.OrthogonalGrassmannianStarBridge

variable {B : Type*} [Ring B]

/-- Oblique algebraic idempotent: `e² = e`. -/
def IsIdempotent (e : B) : Prop := e * e = e

/-- Lie commutator `[X, Y] = X Y - Y X`. -/
def lieComm (X Y : B) : B := X * Y - Y * X

variable [StarRing B]

/-- Genuine orthogonal projection: idempotent AND self-adjoint (`p² = p` and `p* = p`). -/
def IsOrthogonalProjection (p : B) : Prop :=
  p * p = p ∧ star p = p

/-- **Theorem 1 (Unitary Conjugation Preserves Orthogonal Projections)**:
    If `p` is an orthogonal projection and `u` is unitary (`u * star u = 1` and `star u * u = 1`),
    then `u * p * star u` is an orthogonal projection.
    (Non-unitary elements `g ∈ GL(B)` preserve only `IsIdempotent`, not `IsOrthogonalProjection`). -/
theorem unitary_preserves_orthogonal_projection
    (p u : B) (hp : IsOrthogonalProjection p)
    (h_u_inv : star u * u = 1) :
    IsOrthogonalProjection (u * p * star u) := by
  rcases hp with ⟨h_idem, h_selfadj⟩
  constructor
  · calc (u * p * star u) * (u * p * star u)
        = u * p * (star u * u) * p * star u := by noncomm_ring
      _ = u * p * 1 * p * star u := by rw [h_u_inv]
      _ = u * (p * p) * star u := by noncomm_ring
      _ = u * p * star u := by rw [h_idem]
  · calc star (u * p * star u)
        = star (star u) * star p * star u := by simp only [star_mul, mul_assoc]
      _ = u * p * star u := by rw [star_star, h_selfadj]

/-- **Theorem 2 (Orthogonal Grassmannian Tangent Vectors are Self-Adjoint and Pure Soul)**:
    Let `p` be an orthogonal projection (`p² = p` and `p* = p`).
    For any *-derivation `δ : B → B` preserving star:
    1. Tangent formula: `δ(p) = p * δ(p) + δ(p) * p`.
    2. Off-diagonal vanishing: `p * δ(p) * p = 0` and `(1 - p) * δ(p) * (1 - p) = 0`.
    3. **Hermitian Tangency**: `star (δ p) = δ p` (the tangent vector is strictly self-adjoint!). -/
theorem orthogonal_tangent_is_self_adjoint_and_pure_soul
    (p : B) (hp : IsOrthogonalProjection p)
    (δ : B → B)
    (hδ_leibniz : ∀ x y, δ (x * y) = δ x * y + x * δ y)
    (hδ_star : ∀ x, δ (star x) = star (δ x)) :
    let dp := δ p
    (dp = p * dp + dp * p) ∧
    (p * dp * p = 0) ∧
    ((1 - p) * dp * (1 - p) = 0) ∧
    (star dp = dp) := by
  rcases hp with ⟨h_idem, h_selfadj⟩
  dsimp
  have hTan : δ p = δ p * p + p * δ p := by
    calc δ p = δ (p * p) := by rw [h_idem]
      _ = δ p * p + p * δ p := hδ_leibniz p p
  have hTan' : δ p = p * δ p + δ p * p := hTan.trans (add_comm _ _)
  have h_pdp : p * δ p * p = 0 := by
    have h1 : p * δ p = p * (δ p * p + p * δ p) := congrArg (p * ·) hTan
    have h2 : p * (δ p * p + p * δ p) = p * δ p * p + (p * p) * δ p := by noncomm_ring
    rw [h_idem] at h2
    have h3 : p * δ p = p * δ p * p + p * δ p := h1.trans h2
    have hcancel : p * δ p * p + p * δ p = 0 + p * δ p := by
      calc p * δ p * p + p * δ p = p * δ p := h3.symm
        _ = 0 + p * δ p := by simp
    exact add_right_cancel hcancel
  have h_qdq : (1 - p) * δ p * (1 - p) = 0 := by
    have hQP : (1 - p) * p = 0 := by
      calc (1 - p) * p = 1 * p - p * p := sub_mul 1 p p
        _ = p - p := by rw [one_mul, h_idem]
        _ = 0 := sub_self p
    have hPQ : p * (1 - p) = 0 := by
      calc p * (1 - p) = p * 1 - p * p := mul_sub p 1 p
        _ = p - p := by rw [mul_one, h_idem]
        _ = 0 := sub_self p
    calc (1 - p) * δ p * (1 - p)
        = (1 - p) * (p * δ p + δ p * p) * (1 - p) := by rw [← hTan']
      _ = ((1 - p) * p) * δ p * (1 - p) + (1 - p) * δ p * (p * (1 - p)) := by noncomm_ring
      _ = 0 * δ p * (1 - p) + (1 - p) * δ p * 0 := by rw [hQP, hPQ]
      _ = 0 := by noncomm_ring
  have h_selfadj_dp : star (δ p) = δ p := by
    calc star (δ p) = δ (star p) := by rw [← hδ_star p]
      _ = δ p := by rw [h_selfadj]
  exact ⟨hTan', h_pdp, h_qdq, h_selfadj_dp⟩

/-- **Theorem 3 (Skew-Adjoint Generators Produce Self-Adjoint Tangents)**:
    For an orthogonal projection `p* = p`, the inner commutator `[h, p]` is self-adjoint
    (`star [h, p] = [h, p]`) if `h` is skew-adjoint (`star h = -h`). -/
theorem skew_adjoint_generator_produces_self_adjoint_tangent
    (p h : B) (hp : star p = p) (hh : star h = -h) :
    star (h * p - p * h) = h * p - p * h := by
  calc star (h * p - p * h)
      = star p * star h - star h * star p := by simp only [star_sub, star_mul]
    _ = p * (-h) - (-h) * p := by rw [hp, hh]
    _ = -(p * h) + h * p := by noncomm_ring
    _ = h * p - p * h := by abel

/-- **Theorem 4**: `star e ≠ e` implies `e` is not an orthogonal projection. -/
theorem idempotent_not_orthogonal
    (e : B) (hstar : star e ≠ e) :
    ¬ IsOrthogonalProjection e := by
  rintro ⟨_, hself⟩
  exact hstar hself

end InfoGeometry.Canonical.OrthogonalGrassmannianStarBridge
