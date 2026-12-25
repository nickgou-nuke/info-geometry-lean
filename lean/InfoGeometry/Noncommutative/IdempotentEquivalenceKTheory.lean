/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Noncommutative Idempotent Equivalence, Intertwiners, and Murray–von Neumann K₀ Core

This module develops foundational noncommutative ring and `*`-ring algebraic `K₀`
machinery over arbitrary associative noncommutative rings `[Ring A]` and `[StarRing A]`:

1. **Idempotent Equivalence (`IdemEquiv`)**:
   Equivalence relation on idempotents (`p * p = p`), invariance under similarity
   conjugation `u * p * u⁻¹`, and orthogonal additivity.
2. **Sz.-Nagy / Algebraic Intertwiner**:
   `intertwiner q p := q * p + (1 - q) * (1 - p)` satisfies
   `intertwiner q p * p = q * intertwiner q p` and
   `intertwiner q p * intertwiner p q = 1 - (p - q)^2`, yielding an explicit unit
   conjugating `p` to `q` whenever `IsUnit (1 - (p - q)^2)`.
3. **Noncommutative Jacobson Unit Transfer & One-Sided Shift Defect Tower**:
   `IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)` with explicit inverse, and for any
   one-sided inverse `a * b = 1`, pairwise orthogonal equivalent idempotents
   `shiftDefect a b n := b^n * (1 - b * a) * a^n`.
4. **Murray–von Neumann Equivalence (`MvNEquiv`)** on projections (`p * p = p ∧ star p = p`)
   over `[Ring A] [StarRing A]`: equivalence relation, orthogonal additivity, unitary
   invariance, embedding into `IdemEquiv`, and right-support alignment under faithful star.
-/

namespace InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory

section RingCore

variable {A : Type*} [Ring A]

/-- An idempotent element in a noncommutative ring. -/
def IsIdempotent (p : A) : Prop :=
  p * p = p

/-- Algebraic (`K₀`) equivalence of idempotents over an arbitrary noncommutative ring. -/
def IdemEquiv (p q : A) : Prop :=
  ∃ x y : A, x * y = p ∧ y * x = q ∧ p * x * q = x ∧ q * y * p = y

theorem idemEquiv_of_mul {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q)
    (h : ∃ x y : A, x * y = p ∧ y * x = q) : IdemEquiv p q := by
  rcases h with ⟨x, y, hxy, hyx⟩
  refine ⟨p * x * q, q * y * p, ?_, ?_, ?_, ?_⟩
  · calc
      (p * x * q) * (q * y * p)
          = p * x * (q * q) * y * p := by noncomm_ring
      _ = p * (x * q * y) * p := by rw [hq]; noncomm_ring
      _ = p * (x * (y * x) * y) * p := by rw [← hyx]
      _ = p * ((x * y) * (x * y)) * p := by noncomm_ring
      _ = (p * p) * (p * p) := by rw [hxy]; noncomm_ring
      _ = p := by rw [hp, hp]
  · calc
      (q * y * p) * (p * x * q)
          = q * y * (p * p) * x * q := by noncomm_ring
      _ = q * (y * p * x) * q := by rw [hp]; noncomm_ring
      _ = q * (y * (x * y) * x) * q := by rw [← hxy]
      _ = q * ((y * x) * (y * x)) * q := by noncomm_ring
      _ = (q * q) * (q * q) := by rw [hyx]; noncomm_ring
      _ = q := by rw [hq, hq]
  · calc
      p * (p * x * q) * q = (p * p) * x * (q * q) := by noncomm_ring
      _ = p * x * q := by rw [hp, hq]
  · calc
      q * (q * y * p) * p = (q * q) * y * (p * p) := by noncomm_ring
      _ = q * y * p := by rw [hq, hp]

theorem idemEquiv_refl {p : A} (hp : IsIdempotent p) : IdemEquiv p p :=
  ⟨p, p, hp, hp, by rw [hp, hp], by rw [hp, hp]⟩

theorem idemEquiv_symm {p q : A} (h : IdemEquiv p q) : IdemEquiv q p := by
  rcases h with ⟨x, y, hxy, hyx, hpxq, hqyp⟩
  exact ⟨y, x, hyx, hxy, hqyp, hpxq⟩

theorem idemEquiv_trans {p q r : A} (hq : IsIdempotent q)
    (hpq : IdemEquiv p q) (hqr : IdemEquiv q r) : IdemEquiv p r := by
  rcases hpq with ⟨x₁, y₁, hx₁y₁, _, hpx₁q, hqy₁p⟩
  rcases hqr with ⟨x₂, y₂, hx₂y₂, hy₂x₂, hqx₂r, hry₂q⟩
  have hp : IsIdempotent p := by
    dsimp [IsIdempotent]
    calc
      p * p = (x₁ * y₁) * (x₁ * y₁) := by rw [hx₁y₁]
      _ = x₁ * (y₁ * x₁) * y₁ := by noncomm_ring
      _ = (p * x₁ * q) * q * y₁ := by rw [‹y₁ * x₁ = q›, hpx₁q]
      _ = p * x₁ * (q * q) * y₁ := by noncomm_ring
      _ = (p * x₁ * q) * y₁ := by rw [hq]
      _ = x₁ * y₁ := by rw [hpx₁q]
      _ = p := hx₁y₁
  have hr : IsIdempotent r := by
    dsimp [IsIdempotent]
    calc
      r * r = (y₂ * x₂) * (y₂ * x₂) := by rw [hy₂x₂]
      _ = y₂ * (x₂ * y₂) * x₂ := by noncomm_ring
      _ = (r * y₂ * q) * q * x₂ := by rw [hx₂y₂, hry₂q]
      _ = r * y₂ * (q * q) * x₂ := by noncomm_ring
      _ = (r * y₂ * q) * x₂ := by rw [hq]
      _ = y₂ * x₂ := by rw [hry₂q]
      _ = r := hy₂x₂
  refine ⟨x₁ * x₂, y₂ * y₁, ?_, ?_, ?_, ?_⟩
  · calc
      (x₁ * x₂) * (y₂ * y₁) = x₁ * (x₂ * y₂) * y₁ := by noncomm_ring
      _ = (p * x₁ * q) * q * y₁ := by rw [hx₂y₂, hpx₁q]
      _ = p * x₁ * (q * q) * y₁ := by noncomm_ring
      _ = (p * x₁ * q) * y₁ := by rw [hq]
      _ = x₁ * y₁ := by rw [hpx₁q]
      _ = p := hx₁y₁
  · calc
      (y₂ * y₁) * (x₁ * x₂) = y₂ * (y₁ * x₁) * x₂ := by noncomm_ring
      _ = y₂ * q * x₂ := by rw [‹y₁ * x₁ = q›]
      _ = (r * y₂ * q) * q * x₂ := by rw [hry₂q]
      _ = r * y₂ * (q * q) * x₂ := by noncomm_ring
      _ = (r * y₂ * q) * x₂ := by rw [hq]
      _ = y₂ * x₂ := by rw [hry₂q]
      _ = r := hy₂x₂
  · calc
      p * (x₁ * x₂) * r = p * ((p * x₁ * q) * (q * x₂ * r)) * r := by rw [hpx₁q, hqx₂r]
      _ = (p * p) * x₁ * (q * q) * x₂ * (r * r) := by noncomm_ring
      _ = (p * x₁ * q) * (q * x₂ * r) := by rw [hp, hr]; noncomm_ring
      _ = x₁ * x₂ := by rw [hpx₁q, hqx₂r]
  · calc
      r * (y₂ * y₁) * p = r * ((r * y₂ * q) * (q * y₁ * p)) * p := by rw [hry₂q, hqy₁p]
      _ = (r * r) * y₂ * (q * q) * y₁ * (p * p) := by noncomm_ring
      _ = (r * y₂ * q) * (q * y₁ * p) := by rw [hr, hp]; noncomm_ring
      _ = y₂ * y₁ := by rw [hry₂q, hqy₁p]

theorem isIdempotent_conj {p : A} (hp : IsIdempotent p) (u : Aˣ) :
    IsIdempotent ((u : A) * p * (↑u⁻¹ : A)) := by
  dsimp [IsIdempotent]
  calc
    ((u : A) * p * (↑u⁻¹ : A)) * ((u : A) * p * (↑u⁻¹ : A))
        = (u : A) * p * ((↑u⁻¹ : A) * (u : A)) * p * (↑u⁻¹ : A) := by noncomm_ring
    _ = (u : A) * (p * p) * (↑u⁻¹ : A) := by rw [u.inv_mul]; noncomm_ring
    _ = (u : A) * p * (↑u⁻¹ : A) := by rw [hp]

theorem idemEquiv_of_similar {p : A} (hp : IsIdempotent p) (u : Aˣ) :
    IdemEquiv p ((u : A) * p * (↑u⁻¹ : A)) := by
  refine idemEquiv_of_mul hp (isIdempotent_conj hp u) ⟨p * (↑u⁻¹ : A), (u : A) * p, ?_, ?_⟩
  · calc
      (p * (↑u⁻¹ : A)) * ((u : A) * p)
          = p * ((↑u⁻¹ : A) * (u : A)) * p := by noncomm_ring
      _ = p * p := by rw [u.inv_mul]; noncomm_ring
      _ = p := hp
  · calc
      ((u : A) * p) * (p * (↑u⁻¹ : A))
          = (u : A) * (p * p) * (↑u⁻¹ : A) := by noncomm_ring
      _ = (u : A) * p * (↑u⁻¹ : A) := by rw [hp]

theorem isIdempotent_add_of_orth {p₁ p₂ : A}
    (hp₁ : IsIdempotent p₁) (hp₂ : IsIdempotent p₂)
    (h12 : p₁ * p₂ = 0) (h21 : p₂ * p₁ = 0) : IsIdempotent (p₁ + p₂) := by
  dsimp [IsIdempotent]
  calc
    (p₁ + p₂) * (p₁ + p₂) = p₁ * p₁ + p₁ * p₂ + p₂ * p₁ + p₂ * p₂ := by noncomm_ring
    _ = p₁ + p₂ := by rw [hp₁, hp₂, h12, h21]; abel

theorem idemEquiv_add_of_orth {p₁ p₂ q₁ q₂ : A}
    (hp12 : p₁ * p₂ = 0) (hp21 : p₂ * p₁ = 0)
    (hq12 : q₁ * q₂ = 0) (hq21 : q₂ * q₁ = 0)
    (heq₁ : IdemEquiv p₁ q₁) (heq₂ : IdemEquiv p₂ q₂) :
    IdemEquiv (p₁ + p₂) (q₁ + q₂) := by
  rcases heq₁ with ⟨x₁, y₁, hx₁y₁, hy₁x₁, hpx₁q, hqy₁p⟩
  rcases heq₂ with ⟨x₂, y₂, hx₂y₂, hy₂x₂, hpx₂q, hqy₂p⟩
  have hx1y2 : x₁ * y₂ = 0 := by
    calc
      x₁ * y₂ = (p₁ * x₁ * q₁) * (q₂ * y₂ * p₂) := by rw [hpx₁q, hqy₂p]
      _ = p₁ * x₁ * (q₁ * q₂) * y₂ * p₂ := by noncomm_ring
      _ = 0 := by rw [hq12]; noncomm_ring
  have hx2y1 : x₂ * y₁ = 0 := by
    calc
      x₂ * y₁ = (p₂ * x₂ * q₂) * (q₁ * y₁ * p₁) := by rw [hpx₂q, hqy₁p]
      _ = p₂ * x₂ * (q₂ * q₁) * y₁ * p₁ := by noncomm_ring
      _ = 0 := by rw [hq21]; noncomm_ring
  have hy1x2 : y₁ * x₂ = 0 := by
    calc
      y₁ * x₂ = (q₁ * y₁ * p₁) * (p₂ * x₂ * q₂) := by rw [hqy₁p, hpx₂q]
      _ = q₁ * y₁ * (p₁ * p₂) * x₂ * q₂ := by noncomm_ring
      _ = 0 := by rw [hp12]; noncomm_ring
  have hy2x1 : y₂ * x₁ = 0 := by
    calc
      y₂ * x₁ = (q₂ * y₂ * p₂) * (p₁ * x₁ * q₁) := by rw [hqy₂p, hpx₁q]
      _ = q₂ * y₂ * (p₂ * p₁) * x₁ * q₁ := by noncomm_ring
      _ = 0 := by rw [hp21]; noncomm_ring
  have hp1x2 : p₁ * x₂ = 0 := by
    calc
      p₁ * x₂ = p₁ * (p₂ * x₂ * q₂) := by rw [hpx₂q]
      _ = (p₁ * p₂) * x₂ * q₂ := by noncomm_ring
      _ = 0 := by rw [hp12]; noncomm_ring
  have hp2x1 : p₂ * x₁ = 0 := by
    calc
      p₂ * x₁ = p₂ * (p₁ * x₁ * q₁) := by rw [hpx₁q]
      _ = (p₂ * p₁) * x₁ * q₁ := by noncomm_ring
      _ = 0 := by rw [hp21]; noncomm_ring
  have hx1q2 : x₁ * q₂ = 0 := by
    calc
      x₁ * q₂ = (p₁ * x₁ * q₁) * q₂ := by rw [hpx₁q]
      _ = p₁ * x₁ * (q₁ * q₂) := by noncomm_ring
      _ = 0 := by rw [hq12]; noncomm_ring
  have hx2q1 : x₂ * q₁ = 0 := by
    calc
      x₂ * q₁ = (p₂ * x₂ * q₂) * q₁ := by rw [hpx₂q]
      _ = p₂ * x₂ * (q₂ * q₁) := by noncomm_ring
      _ = 0 := by rw [hq21]; noncomm_ring
  have hq1y2 : q₁ * y₂ = 0 := by
    calc
      q₁ * y₂ = q₁ * (q₂ * y₂ * p₂) := by rw [hqy₂p]
      _ = (q₁ * q₂) * y₂ * p₂ := by noncomm_ring
      _ = 0 := by rw [hq12]; noncomm_ring
  have hq2y1 : q₂ * y₁ = 0 := by
    calc
      q₂ * y₁ = q₂ * (q₁ * y₁ * p₁) := by rw [hqy₁p]
      _ = (q₂ * q₁) * y₁ * p₁ := by noncomm_ring
      _ = 0 := by rw [hq21]; noncomm_ring
  have hy1p2 : y₁ * p₂ = 0 := by
    calc
      y₁ * p₂ = (q₁ * y₁ * p₁) * p₂ := by rw [hqy₁p]
      _ = q₁ * y₁ * (p₁ * p₂) := by noncomm_ring
      _ = 0 := by rw [hp12]; noncomm_ring
  have hy2p1 : y₂ * p₁ = 0 := by
    calc
      y₂ * p₁ = (q₂ * y₂ * p₂) * p₁ := by rw [hqy₂p]
      _ = q₂ * y₂ * (p₂ * p₁) := by noncomm_ring
      _ = 0 := by rw [hp21]; noncomm_ring
  refine ⟨x₁ + x₂, y₁ + y₂, ?_, ?_, ?_, ?_⟩
  · calc
      (x₁ + x₂) * (y₁ + y₂) = x₁ * y₁ + x₁ * y₂ + x₂ * y₁ + x₂ * y₂ := by noncomm_ring
      _ = p₁ + p₂ := by rw [hx₁y₁, hx1y2, hx2y1, hx₂y₂]; abel
  · calc
      (y₁ + y₂) * (x₁ + x₂) = y₁ * x₁ + y₁ * x₂ + y₂ * x₁ + y₂ * x₂ := by noncomm_ring
      _ = q₁ + q₂ := by rw [hy₁x₁, hy1x2, hy2x1, hy₂x₂]; abel
  · calc
      (p₁ + p₂) * (x₁ + x₂) * (q₁ + q₂)
          = (p₁ * x₁ * q₁) + (p₁ * x₁ * q₂) + (p₁ * x₂ * q₁) + (p₁ * x₂ * q₂) +
            (p₂ * x₁ * q₁) + (p₂ * x₁ * q₂) + (p₂ * x₂ * q₁) + (p₂ * x₂ * q₂) := by noncomm_ring
      _ = x₁ + (p₁ * (x₁ * q₂)) + ((p₁ * x₂) * q₁) + ((p₁ * x₂) * q₂) +
          ((p₂ * x₁) * q₁) + ((p₂ * x₁) * q₂) + (p₂ * (x₂ * q₁)) + x₂ := by
            rw [hpx₁q, hpx₂q]; noncomm_ring
      _ = x₁ + x₂ := by
            rw [hx1q2, hp1x2, hp2x1, hx2q1]
            noncomm_ring
  · calc
      (q₁ + q₂) * (y₁ + y₂) * (p₁ + p₂)
          = (q₁ * y₁ * p₁) + (q₁ * y₁ * p₂) + (q₁ * y₂ * p₁) + (q₁ * y₂ * p₂) +
            (q₂ * y₁ * p₁) + (q₂ * y₁ * p₂) + (q₂ * y₂ * p₁) + (q₂ * y₂ * p₂) := by noncomm_ring
      _ = y₁ + (q₁ * (y₁ * p₂)) + ((q₁ * y₂) * p₁) + ((q₁ * y₂) * p₂) +
          ((q₂ * y₁) * p₁) + ((q₂ * y₁) * p₂) + (q₂ * (y₂ * p₁)) + y₂ := by
            rw [hqy₁p, hqy₂p]; noncomm_ring
      _ = y₁ + y₂ := by
            rw [hy1p2, hq1y2, hq2y1, hy2p1]
            noncomm_ring

section Intertwiner

/-- The algebraic Sz.-Nagy / Kato intertwiner between two idempotents `p` and `q`. -/
def intertwiner (q p : A) : A :=
  q * p + (1 - q) * (1 - p)

theorem intertwiner_mul_idem {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    intertwiner q p * p = q * intertwiner q p := by
  dsimp [intertwiner]
  calc
    (q * p + (1 - q) * (1 - p)) * p
        = q * (p * p) + (1 - q) * (p - p * p) := by noncomm_ring
    _ = q * p := by rw [hp]; noncomm_ring
    _ = (q * q) * p + (q - q * q) * (1 - p) := by rw [hq]; noncomm_ring
    _ = q * (q * p + (1 - q) * (1 - p)) := by noncomm_ring

theorem intertwiner_mul_swap {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    intertwiner q p * intertwiner p q = 1 - (p - q) * (p - q) := by
  dsimp [intertwiner]
  have hpq_expand :
      1 - (p - q) * (p - q) = 1 - p * p - q * q + p * q + q * p := by
    noncomm_ring
  rw [hpq_expand, hp, hq]
  have h1 :
      (q * p + (1 - q) * (1 - p)) * (p * q + (1 - p) * (1 - q))
          = q * (p * p) * q + q * (p - p * p) * (1 - q) +
            (1 - q) * (p - p * p) * q + (1 - q) * (1 - p - p + p * p) * (1 - q) := by
    noncomm_ring
  rw [h1, hp]
  have h2 :
      q * p * q + q * (p - p) * (1 - q) +
          (1 - q) * (p - p) * q + (1 - q) * (1 - p - p + p) * (1 - q)
          = 1 - q - q + (q * q) - p + p * q + q * p := by
    noncomm_ring
  rw [h2, hq]
  noncomm_ring

theorem intertwiner_swap_mul {p q : A} (hp : IsIdempotent p) (hq : IsIdempotent q) :
    intertwiner p q * intertwiner q p = 1 - (p - q) * (p - q) := by
  rw [intertwiner_mul_swap hq hp]
  have hsq : (q - p) * (q - p) = (p - q) * (p - q) := by noncomm_ring
  rw [hsq]

theorem isUnit_intertwiner_of_isUnit_one_sub_sq {p q : A}
    (hp : IsIdempotent p) (hq : IsIdempotent q)
    (hunit : IsUnit (1 - (p - q) * (p - q))) :
    ∃ u : Aˣ, (u : A) = intertwiner q p ∧ (u : A) * p * (↑u⁻¹ : A) = q := by
  rcases hunit with ⟨d, hd⟩
  have hLR : intertwiner q p * (intertwiner p q * (↑d⁻¹ : A)) = 1 := by
    calc
      intertwiner q p * (intertwiner p q * (↑d⁻¹ : A))
          = (intertwiner q p * intertwiner p q) * (↑d⁻¹ : A) := by noncomm_ring
      _ = (1 - (p - q) * (p - q)) * (↑d⁻¹ : A) := by rw [intertwiner_mul_swap hp hq]
      _ = (d : A) * (↑d⁻¹ : A) := by rw [hd]
      _ = 1 := d.mul_inv
  have hRL : ((↑d⁻¹ : A) * intertwiner p q) * intertwiner q p = 1 := by
    calc
      ((↑d⁻¹ : A) * intertwiner p q) * intertwiner q p
          = (↑d⁻¹ : A) * (intertwiner p q * intertwiner q p) := by noncomm_ring
      _ = (↑d⁻¹ : A) * (1 - (p - q) * (p - q)) := by rw [intertwiner_swap_mul hp hq]
      _ = (↑d⁻¹ : A) * (d : A) := by rw [hd]
      _ = 1 := d.inv_mul
  have hcomm_inv : intertwiner p q * (↑d⁻¹ : A) = (↑d⁻¹ : A) * intertwiner p q := by
    calc
      intertwiner p q * (↑d⁻¹ : A)
          = 1 * (intertwiner p q * (↑d⁻¹ : A)) := by rw [one_mul]
      _ = ((↑d⁻¹ : A) * intertwiner p q * intertwiner q p) *
            (intertwiner p q * (↑d⁻¹ : A)) := by rw [hRL]
      _ = (↑d⁻¹ : A) * intertwiner p q *
            (intertwiner q p * (intertwiner p q * (↑d⁻¹ : A))) := by noncomm_ring
      _ = (↑d⁻¹ : A) * intertwiner p q * 1 := by rw [hLR]
      _ = (↑d⁻¹ : A) * intertwiner p q := by rw [mul_one]
  let u : Aˣ :=
    { val := intertwiner q p
      inv := intertwiner p q * (↑d⁻¹ : A)
      val_inv := hLR
      inv_val := by rw [hcomm_inv]; exact hRL }
  refine ⟨u, rfl, ?_⟩
  calc
    (u : A) * p * (↑u⁻¹ : A)
        = (q * (u : A)) * (↑u⁻¹ : A) := by
            change (intertwiner q p * p) * (↑u⁻¹ : A) = (q * intertwiner q p) * (↑u⁻¹ : A)
            rw [intertwiner_mul_idem hp hq]
    _ = q * ((u : A) * (↑u⁻¹ : A)) := by noncomm_ring
    _ = q := by rw [u.mul_inv, mul_one]

theorem idemEquiv_of_isUnit_one_sub_sq {p q : A}
    (hp : IsIdempotent p) (hq : IsIdempotent q)
    (hunit : IsUnit (1 - (p - q) * (p - q))) : IdemEquiv p q := by
  rcases isUnit_intertwiner_of_isUnit_one_sub_sq hp hq hunit with ⟨u, -, hconj⟩
  rw [← hconj]
  exact idemEquiv_of_similar hp u

end Intertwiner

section JacobsonAndShift

/-- Noncommutative Jacobson `1 - ab` unit transfer:
`IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)` over any noncommutative ring. -/
theorem isUnit_one_sub_mul_comm (a b : A) :
    IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) := by
  suffices h : ∀ x y : A, IsUnit (1 - x * y) → IsUnit (1 - y * x) from
    ⟨h a b, h b a⟩
  intro x y ⟨u, hu⟩
  have hL : (1 - y * x) * (1 + y * (↑u⁻¹ : A) * x) = 1 := by
    have huxy : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
    have hxy_u : x * y = 1 - (u : A) := by
      calc
        x * y = 1 - (1 - x * y) := by noncomm_ring
        _ = 1 - (u : A) := by rw [hu]
    calc
      (1 - y * x) * (1 + y * (↑u⁻¹ : A) * x)
          = 1 - y * x + y * (↑u⁻¹ : A) * x - y * (x * y) * (↑u⁻¹ : A) * x := by noncomm_ring
      _ = 1 - y * x + y * (↑u⁻¹ : A) * x - y * (1 - (u : A)) * (↑u⁻¹ : A) * x := by
            rw [hxy_u]
      _ = 1 - y * x + y * ((u : A) * (↑u⁻¹ : A)) * x := by noncomm_ring
      _ = 1 := by rw [huxy]; noncomm_ring
  have hR : (1 + y * (↑u⁻¹ : A) * x) * (1 - y * x) = 1 := by
    have huxy : (↑u⁻¹ : A) * (u : A) = 1 := u.inv_mul
    have hxy_u : x * y = 1 - (u : A) := by
      calc
        x * y = 1 - (1 - x * y) := by noncomm_ring
        _ = 1 - (u : A) := by rw [hu]
    calc
      (1 + y * (↑u⁻¹ : A) * x) * (1 - y * x)
          = 1 - y * x + y * (↑u⁻¹ : A) * x - y * (↑u⁻¹ : A) * (x * y) * x := by noncomm_ring
      _ = 1 - y * x + y * (↑u⁻¹ : A) * x - y * (↑u⁻¹ : A) * (1 - (u : A)) * x := by
            rw [hxy_u]
      _ = 1 - y * x + y * ((↑u⁻¹ : A) * (u : A)) * x := by noncomm_ring
      _ = 1 := by rw [huxy]; noncomm_ring
  exact ⟨⟨1 - y * x, 1 + y * (↑u⁻¹ : A) * x, hL, hR⟩, rfl⟩

/-- The defect idempotent `1 - b * a` attached to a one-sided inverse `a * b = 1`. -/
def defect (a b : A) : A :=
  1 - b * a

/-- The `n`-th shift defect idempotent `b^n * (1 - b * a) * a^n` attached to `a * b = 1`. -/
def shiftDefect (a b : A) (n : ℕ) : A :=
  b ^ n * defect a b * a ^ n

theorem pow_mul_pow_eq_one {a b : A} (hab : a * b = 1) :
    ∀ n : ℕ, a ^ n * b ^ n = 1
  | 0 => by simp
  | n + 1 => by
      calc
        a ^ (n + 1) * b ^ (n + 1) = (a ^ n * a) * (b * b ^ n) := by
          rw [pow_succ, pow_succ']
        _ = a ^ n * (a * b) * b ^ n := by noncomm_ring
        _ = a ^ n * b ^ n := by rw [hab, mul_one]
        _ = 1 := pow_mul_pow_eq_one hab n

theorem pow_mul_pow_lt {a b : A} (hab : a * b = 1) :
    ∀ {m n : ℕ}, m < n → a ^ m * b ^ n = b ^ (n - m)
  | 0, n, _ => by simp
  | m + 1, n + 1, hmn => by
      have hm_lt : m < n := Nat.succ_lt_succ_iff.mp hmn
      calc
        a ^ (m + 1) * b ^ (n + 1) = (a ^ m * a) * (b * b ^ n) := by
          rw [pow_succ, pow_succ']
        _ = a ^ m * (a * b) * b ^ n := by noncomm_ring
        _ = a ^ m * b ^ n := by rw [hab, mul_one]
        _ = b ^ (n - m) := pow_mul_pow_lt hab hm_lt
        _ = b ^ ((n + 1) - (m + 1)) := by rw [Nat.succ_sub_succ]

theorem pow_mul_pow_gt {a b : A} (hab : a * b = 1) :
    ∀ {m n : ℕ}, n < m → a ^ m * b ^ n = a ^ (m - n)
  | m, 0, _ => by simp
  | m + 1, n + 1, hnm => by
      have hn_lt : n < m := Nat.succ_lt_succ_iff.mp hnm
      calc
        a ^ (m + 1) * b ^ (n + 1) = (a ^ m * a) * (b * b ^ n) := by
          rw [pow_succ, pow_succ']
        _ = a ^ m * (a * b) * b ^ n := by noncomm_ring
        _ = a ^ m * b ^ n := by rw [hab, mul_one]
        _ = a ^ (m - n) := pow_mul_pow_gt hab hn_lt
        _ = a ^ ((m + 1) - (n + 1)) := by rw [Nat.succ_sub_succ]

theorem isIdempotent_defect {a b : A} (hab : a * b = 1) :
    IsIdempotent (defect a b) := by
  dsimp [IsIdempotent, defect]
  calc
    (1 - b * a) * (1 - b * a) = 1 - 2 * (b * a) + b * (a * b) * a := by noncomm_ring
    _ = 1 - 2 * (b * a) + b * a := by rw [hab, mul_one]
    _ = 1 - b * a := by noncomm_ring

theorem mul_defect_eq_zero {a b : A} (hab : a * b = 1) : a * defect a b = 0 := by
  dsimp [defect]
  calc
    a * (1 - b * a) = a - (a * b) * a := by noncomm_ring
    _ = 0 := by rw [hab, one_mul, sub_self]

theorem defect_mul_eq_zero {a b : A} (hab : a * b = 1) : defect a b * b = 0 := by
  dsimp [defect]
  calc
    (1 - b * a) * b = b - b * (a * b) := by noncomm_ring
    _ = 0 := by rw [hab, mul_one, sub_self]

theorem isIdempotent_shiftDefect {a b : A} (hab : a * b = 1) (n : ℕ) :
    IsIdempotent (shiftDefect a b n) := by
  dsimp [IsIdempotent, shiftDefect]
  calc
    (b ^ n * defect a b * a ^ n) * (b ^ n * defect a b * a ^ n)
        = b ^ n * defect a b * (a ^ n * b ^ n) * defect a b * a ^ n := by noncomm_ring
    _ = b ^ n * (defect a b * defect a b) * a ^ n := by
          rw [pow_mul_pow_eq_one hab n]; noncomm_ring
    _ = b ^ n * defect a b * a ^ n := by rw [isIdempotent_defect hab]

theorem shiftDefect_orth {a b : A} (hab : a * b = 1) {m n : ℕ} (hmn : m ≠ n) :
    shiftDefect a b m * shiftDefect a b n = 0 := by
  dsimp [shiftDefect]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hk_sub : n - m = k + 1 := by omega
    calc
      (b ^ m * defect a b * a ^ m) * (b ^ n * defect a b * a ^ n)
          = b ^ m * defect a b * (a ^ m * b ^ n) * defect a b * a ^ n := by noncomm_ring
      _ = b ^ m * (defect a b * b ^ (n - m)) * defect a b * a ^ n := by
            rw [pow_mul_pow_lt hab hlt]; noncomm_ring
      _ = b ^ m * ((defect a b * b) * b ^ k) * defect a b * a ^ n := by
            rw [hk_sub, pow_succ']; noncomm_ring
      _ = 0 := by rw [defect_mul_eq_zero hab]; noncomm_ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    have hk_sub : m - n = k + 1 := by omega
    calc
      (b ^ m * defect a b * a ^ m) * (b ^ n * defect a b * a ^ n)
          = b ^ m * defect a b * (a ^ m * b ^ n) * defect a b * a ^ n := by noncomm_ring
      _ = b ^ m * defect a b * (a ^ (m - n) * defect a b) * a ^ n := by
            rw [pow_mul_pow_gt hab hgt]; noncomm_ring
      _ = b ^ m * defect a b * (a ^ k * (a * defect a b)) * a ^ n := by
            rw [hk_sub, pow_succ]; noncomm_ring
      _ = 0 := by rw [mul_defect_eq_zero hab]; noncomm_ring

theorem shiftDefect_idemEquiv {a b : A} (hab : a * b = 1) (m n : ℕ) :
    IdemEquiv (shiftDefect a b m) (shiftDefect a b n) := by
  refine idemEquiv_of_mul (isIdempotent_shiftDefect hab m) (isIdempotent_shiftDefect hab n) ?_
  refine ⟨b ^ m * defect a b * a ^ n, b ^ n * defect a b * a ^ m, ?_, ?_⟩
  · calc
      (b ^ m * defect a b * a ^ n) * (b ^ n * defect a b * a ^ m)
          = b ^ m * defect a b * (a ^ n * b ^ n) * defect a b * a ^ m := by noncomm_ring
      _ = b ^ m * (defect a b * defect a b) * a ^ m := by
            rw [pow_mul_pow_eq_one hab n]; noncomm_ring
      _ = shiftDefect a b m := by rw [isIdempotent_defect hab]; rfl
  · calc
      (b ^ n * defect a b * a ^ m) * (b ^ m * defect a b * a ^ n)
          = b ^ n * defect a b * (a ^ m * b ^ m) * defect a b * a ^ n := by noncomm_ring
      _ = b ^ n * (defect a b * defect a b) * a ^ n := by
            rw [pow_mul_pow_eq_one hab m]; noncomm_ring
      _ = shiftDefect a b n := by rw [isIdempotent_defect hab]; rfl

end JacobsonAndShift

end RingCore

section StarCore

variable {A : Type*} [Ring A] [StarRing A]

/-- A self-adjoint idempotent (projection) in a noncommutative `*`-ring. -/
def IsProj (p : A) : Prop :=
  p * p = p ∧ star p = p

theorem isProj_isIdempotent {p : A} (hp : IsProj p) : IsIdempotent p :=
  hp.1

/-- Murray–von Neumann equivalence of projections in a noncommutative `*`-ring. -/
def MvNEquiv (p q : A) : Prop :=
  ∃ v : A, star v * v = p ∧ v * star v = q ∧ q * v * p = v

theorem mvnEquiv_refl {p : A} (hp : IsProj p) : MvNEquiv p p :=
  ⟨p, by rw [hp.2, hp.1], by rw [hp.2, hp.1], by rw [hp.1, hp.1]⟩

theorem mvnEquiv_symm {p q : A} (h : MvNEquiv p q) : MvNEquiv q p := by
  rcases h with ⟨v, hvv, hvs, hqvp⟩
  have hp_star : star p = p := by
    rw [← hvv, star_mul, star_star]
  have hq_star : star q = q := by
    rw [← hvs, star_mul, star_star]
  refine ⟨star v, by rw [star_star, hvs], by rw [star_star, hvv], ?_⟩
  calc
    p * star v * q = star p * star v * star q := by rw [hp_star, hq_star]
    _ = star (q * v * p) := by simp [star_mul, mul_assoc]
    _ = star v := by rw [hqvp]

theorem mvnEquiv_implies_idemEquiv {p q : A} (h : MvNEquiv p q) : IdemEquiv p q := by
  rcases h with ⟨v, hvv, hvs, hqvp⟩
  have hp_star : star p = p := by rw [← hvv, star_mul, star_star]
  have hq_star : star q = q := by rw [← hvs, star_mul, star_star]
  refine ⟨star v, v, hvv, hvs, ?_, hqvp⟩
  calc
    p * star v * q = star p * star v * star q := by rw [hp_star, hq_star]
    _ = star (q * v * p) := by simp [star_mul, mul_assoc]
    _ = star v := by rw [hqvp]

theorem mvnEquiv_trans {p q r : A} (hq : IsIdempotent q)
    (hpq : MvNEquiv p q) (hqr : MvNEquiv q r) : MvNEquiv p r := by
  rcases hpq with ⟨v₁, hv11, hv1s, hqv1p⟩
  rcases hqr with ⟨v₂, hv22, hv2s, hrv2q⟩
  have hp_star : star p = p := by rw [← hv11, star_mul, star_star]
  have hq_star : star q = q := by rw [← hv1s, star_mul, star_star]
  have hr_star : star r = r := by rw [← hv2s, star_mul, star_star]
  have hv1_star : p * star v₁ * q = star v₁ := by
    calc
      p * star v₁ * q = star p * star v₁ * star q := by rw [hp_star, hq_star]
      _ = star (q * v₁ * p) := by simp [star_mul, mul_assoc]
      _ = star v₁ := by rw [hqv1p]
  have hv2_star : q * star v₂ * r = star v₂ := by
    calc
      q * star v₂ * r = star q * star v₂ * star r := by rw [hq_star, hr_star]
      _ = star (r * v₂ * q) := by simp [star_mul, mul_assoc]
      _ = star v₂ := by rw [hrv2q]
  have hr : IsIdempotent r := by
    dsimp [IsIdempotent]
    calc
      r * r = (v₂ * star v₂) * (v₂ * star v₂) := by rw [hv2s]
      _ = v₂ * (star v₂ * v₂) * star v₂ := by noncomm_ring
      _ = (r * v₂ * q) * q * star v₂ := by rw [hv22, hrv2q]
      _ = r * v₂ * (q * q) * star v₂ := by noncomm_ring
      _ = (r * v₂ * q) * star v₂ := by rw [hq]
      _ = v₂ * star v₂ := by rw [hrv2q]
      _ = r := hv2s
  have hp : IsIdempotent p := by
    dsimp [IsIdempotent]
    calc
      p * p = (star v₁ * v₁) * (star v₁ * v₁) := by rw [hv11]
      _ = star v₁ * (v₁ * star v₁) * v₁ := by noncomm_ring
      _ = (p * star v₁ * q) * q * v₁ := by rw [hv1s, hv1_star]
      _ = p * star v₁ * (q * q) * v₁ := by noncomm_ring
      _ = (p * star v₁ * q) * v₁ := by rw [hq]
      _ = star v₁ * v₁ := by rw [hv1_star]
      _ = p := hv11
  refine ⟨v₂ * v₁, ?_, ?_, ?_⟩
  · calc
      star (v₂ * v₁) * (v₂ * v₁) = star v₁ * (star v₂ * v₂) * v₁ := by
        rw [star_mul]; noncomm_ring
      _ = (p * star v₁ * q) * q * v₁ := by rw [hv22, hv1_star]
      _ = p * star v₁ * (q * q) * v₁ := by noncomm_ring
      _ = (p * star v₁ * q) * v₁ := by rw [hq]
      _ = star v₁ * v₁ := by rw [hv1_star]
      _ = p := hv11
  · calc
      (v₂ * v₁) * star (v₂ * v₁) = v₂ * (v₁ * star v₁) * star v₂ := by
        rw [star_mul]; noncomm_ring
      _ = (r * v₂ * q) * q * star v₂ := by rw [hv1s, hrv2q]
      _ = r * v₂ * (q * q) * star v₂ := by noncomm_ring
      _ = (r * v₂ * q) * star v₂ := by rw [hq]
      _ = v₂ * star v₂ := by rw [hrv2q]
      _ = r := hv2s
  · calc
      r * (v₂ * v₁) * p = r * ((r * v₂ * q) * (q * v₁ * p)) * p := by rw [hrv2q, hqv1p]
      _ = (r * r) * v₂ * (q * q) * v₁ * (p * p) := by noncomm_ring
      _ = (r * v₂ * q) * (q * v₁ * p) := by rw [hr, hp]; noncomm_ring
      _ = v₂ * v₁ := by rw [hrv2q, hqv1p]

theorem mvnEquiv_add_of_orth {p₁ p₂ q₁ q₂ : A}
    (hp12 : p₁ * p₂ = 0) (hq12 : q₁ * q₂ = 0)
    (heq₁ : MvNEquiv p₁ q₁) (heq₂ : MvNEquiv p₂ q₂) :
    MvNEquiv (p₁ + p₂) (q₁ + q₂) := by
  rcases heq₁ with ⟨v₁, hv11, hv1s, hqv1p⟩
  rcases heq₂ with ⟨v₂, hv22, hv2s, hqv2p⟩
  have hp₁s : star p₁ = p₁ := by rw [← hv11, star_mul, star_star]
  have hp₂s : star p₂ = p₂ := by rw [← hv22, star_mul, star_star]
  have hq₁s : star q₁ = q₁ := by rw [← hv1s, star_mul, star_star]
  have hq₂s : star q₂ = q₂ := by rw [← hv2s, star_mul, star_star]
  have hp21 : p₂ * p₁ = 0 := by
    calc
      p₂ * p₁ = star p₂ * star p₁ := by rw [hp₁s, hp₂s]
      _ = star (p₁ * p₂) := by rw [star_mul]
      _ = 0 := by rw [hp12, star_zero]
  have hq21 : q₂ * q₁ = 0 := by
    calc
      q₂ * q₁ = star q₂ * star q₁ := by rw [hq₁s, hq₂s]
      _ = star (q₁ * q₂) := by rw [star_mul]
      _ = 0 := by rw [hq12, star_zero]
  have hv1_star_v2 : star v₁ * v₂ = 0 := by
    have hv1_star : p₁ * star v₁ * q₁ = star v₁ := by
      calc
        p₁ * star v₁ * q₁ = star p₁ * star v₁ * star q₁ := by rw [hp₁s, hq₁s]
        _ = star (q₁ * v₁ * p₁) := by simp [star_mul, mul_assoc]
        _ = star v₁ := by rw [hqv1p]
    calc
      star v₁ * v₂ = (p₁ * star v₁ * q₁) * (q₂ * v₂ * p₂) := by rw [hv1_star, hqv2p]
      _ = p₁ * star v₁ * (q₁ * q₂) * v₂ * p₂ := by noncomm_ring
      _ = 0 := by rw [hq12]; noncomm_ring
  have hv2_star_v1 : star v₂ * v₁ = 0 := by
    calc
      star v₂ * v₁ = star v₂ * star (star v₁) := by rw [star_star]
      _ = star (star v₁ * v₂) := by rw [star_mul]
      _ = 0 := by rw [hv1_star_v2, star_zero]
  have hv1_v2_star : v₁ * star v₂ = 0 := by
    have hv2_star : p₂ * star v₂ * q₂ = star v₂ := by
      calc
        p₂ * star v₂ * q₂ = star p₂ * star v₂ * star q₂ := by rw [hp₂s, hq₂s]
        _ = star (q₂ * v₂ * p₂) := by simp [star_mul, mul_assoc]
        _ = star v₂ := by rw [hqv2p]
    calc
      v₁ * star v₂ = (q₁ * v₁ * p₁) * (p₂ * star v₂ * q₂) := by rw [hqv1p, hv2_star]
      _ = q₁ * v₁ * (p₁ * p₂) * star v₂ * q₂ := by noncomm_ring
      _ = 0 := by rw [hp12]; noncomm_ring
  have hv2_v1_star : v₂ * star v₁ = 0 := by
    calc
      v₂ * star v₁ = star (star v₂) * star v₁ := by rw [star_star]
      _ = star (v₁ * star v₂) := by rw [star_mul]
      _ = 0 := by rw [hv1_v2_star, star_zero]
  have hq1_v2 : q₁ * v₂ = 0 := by
    calc
      q₁ * v₂ = q₁ * (q₂ * v₂ * p₂) := by rw [hqv2p]
      _ = (q₁ * q₂) * v₂ * p₂ := by noncomm_ring
      _ = 0 := by rw [hq12]; noncomm_ring
  have hq2_v1 : q₂ * v₁ = 0 := by
    calc
      q₂ * v₁ = q₂ * (q₁ * v₁ * p₁) := by rw [hqv1p]
      _ = (q₂ * q₁) * v₁ * p₁ := by noncomm_ring
      _ = 0 := by rw [hq21]; noncomm_ring
  have hv1_p2 : v₁ * p₂ = 0 := by
    calc
      v₁ * p₂ = (q₁ * v₁ * p₁) * p₂ := by rw [hqv1p]
      _ = q₁ * v₁ * (p₁ * p₂) := by noncomm_ring
      _ = 0 := by rw [hp12]; noncomm_ring
  have hv2_p1 : v₂ * p₁ = 0 := by
    calc
      v₂ * p₁ = (q₂ * v₂ * p₂) * p₁ := by rw [hqv2p]
      _ = q₂ * v₂ * (p₂ * p₁) := by noncomm_ring
      _ = 0 := by rw [hp21]; noncomm_ring
  refine ⟨v₁ + v₂, ?_, ?_, ?_⟩
  · calc
      star (v₁ + v₂) * (v₁ + v₂)
          = (star v₁ + star v₂) * (v₁ + v₂) := by rw [star_add]
      _ = star v₁ * v₁ + star v₁ * v₂ + star v₂ * v₁ + star v₂ * v₂ := by noncomm_ring
      _ = p₁ + p₂ := by rw [hv11, hv1_star_v2, hv2_star_v1, hv22]; abel
  · calc
      (v₁ + v₂) * star (v₁ + v₂)
          = (v₁ + v₂) * (star v₁ + star v₂) := by rw [star_add]
      _ = v₁ * star v₁ + v₁ * star v₂ + v₂ * star v₁ + v₂ * star v₂ := by noncomm_ring
      _ = q₁ + q₂ := by rw [hv1s, hv1_v2_star, hv2_v1_star, hv2s]; abel
  · calc
      (q₁ + q₂) * (v₁ + v₂) * (p₁ + p₂)
          = (q₁ * v₁ * p₁) + (q₁ * v₁ * p₂) + (q₁ * v₂ * p₁) + (q₁ * v₂ * p₂) +
            (q₂ * v₁ * p₁) + (q₂ * v₁ * p₂) + (q₂ * v₂ * p₁) + (q₂ * v₂ * p₂) := by noncomm_ring
      _ = v₁ + (q₁ * (v₁ * p₂)) + ((q₁ * v₂) * p₁) + ((q₁ * v₂) * p₂) +
          ((q₂ * v₁) * p₁) + ((q₂ * v₁) * p₂) + (q₂ * (v₂ * p₁)) + v₂ := by
            rw [hqv1p, hqv2p]; noncomm_ring
      _ = v₁ + v₂ := by
            rw [hv1_p2, hq1_v2, hq2_v1, hv2_p1]
            noncomm_ring

theorem isProj_unitary_conj {p u : A} (hp : IsProj p)
    (hu₁ : star u * u = 1) : IsProj (u * p * star u) := by
  refine ⟨?_, ?_⟩
  · calc
      (u * p * star u) * (u * p * star u)
          = u * p * (star u * u) * p * star u := by noncomm_ring
      _ = u * (p * p) * star u := by rw [hu₁]; noncomm_ring
      _ = u * p * star u := by rw [hp.1]
  · calc
      star (u * p * star u) = star (star u) * star p * star u := by simp [star_mul, mul_assoc]
      _ = u * p * star u := by rw [star_star, hp.2]

theorem mvnEquiv_of_unitary {p u : A} (hp : IsProj p)
    (hu₁ : star u * u = 1) : MvNEquiv p (u * p * star u) := by
  refine ⟨u * p, ?_, ?_, ?_⟩
  · calc
      star (u * p) * (u * p) = star p * (star u * u) * p := by rw [star_mul]; noncomm_ring
      _ = p * p := by rw [hp.2, hu₁]; noncomm_ring
      _ = p := hp.1
  · calc
      (u * p) * star (u * p) = (u * p) * (star p * star u) := by rw [star_mul]
      _ = u * (p * p) * star u := by rw [hp.2]; noncomm_ring
      _ = u * p * star u := by rw [hp.1]
  · calc
      (u * p * star u) * (u * p) * p
          = u * p * (star u * u) * (p * p) := by noncomm_ring
      _ = u * p * (p * p) := by rw [hu₁]; noncomm_ring
      _ = u * p := by rw [hp.1, mul_assoc, hp.1]

theorem partialIsom_right_support_of_star_faithful
    (hfaithful : ∀ x : A, star x * x = 0 → x = 0)
    {p v : A} (hp : IsProj p) (hvv : star v * v = p) : v * p = v := by
  have hzero : star (v * (1 - p)) * (v * (1 - p)) = 0 := by
    calc
      star (v * (1 - p)) * (v * (1 - p))
          = (1 - star p) * (star v * v) * (1 - p) := by
              rw [star_mul, star_sub, star_one]; noncomm_ring
      _ = (1 - p) * p * (1 - p) := by rw [hp.2, hvv]
      _ = (p - p * p) * (1 - p) := by noncomm_ring
      _ = 0 := by rw [hp.1, sub_self, zero_mul]
  have hvp : v * (1 - p) = 0 := hfaithful _ hzero
  calc
    v * p = v - v * (1 - p) := by noncomm_ring
    _ = v := by rw [hvp, sub_zero]

end StarCore

end InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
