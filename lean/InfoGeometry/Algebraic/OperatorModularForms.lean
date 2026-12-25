/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Star.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.FiniteAbelianFourierTransform
import InfoGeometry.Algebraic.PeircePotapovGinzburgCayley

set_option autoImplicit false

namespace InfoGeometry.Algebraic.OperatorModularForms

section NoncommutativeSp2

variable {A : Type*} [Ring A] [StarRing A]

/-- Two-sided noncommutative symplectic group `Sp₂(A)` preserving `J_symp = [[0, -i], [i, 0]]`
    on both sides (`g* J g = J` and `g J g* = J`). -/
@[ext]
structure Sp2 (A : Type*) [Ring A] [StarRing A] where
  a : A
  b : A
  c : A
  d : A
  h_ac : star a * c = star c * a
  h_bd : star b * d = star d * b
  h_ad_cb : star a * d - star c * b = 1
  h_ab : a * star b = b * star a
  h_cd : c * star d = d * star c
  h_ad_bc : a * star d - b * star c = 1

namespace Sp2

theorem h_da_bc (g : Sp2 A) : star g.d * g.a - star g.b * g.c = 1 := by
  have h := congrArg star g.h_ad_cb
  simpa [star_sub, star_mul, star_star, star_one] using h

theorem h_da_cb (g : Sp2 A) : g.d * star g.a - g.c * star g.b = 1 := by
  have h := congrArg star g.h_ad_bc
  simpa [star_sub, star_mul, star_star, star_one] using h

def one : Sp2 A where
  a := 1; b := 0; c := 0; d := 1
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

def mul (g₁ g₂ : Sp2 A) : Sp2 A where
  a := g₁.a * g₂.a + g₁.b * g₂.c
  b := g₁.a * g₂.b + g₁.b * g₂.d
  c := g₁.c * g₂.a + g₁.d * g₂.c
  d := g₁.c * g₂.b + g₁.d * g₂.d
  h_ac := by
    apply sub_eq_zero.mp
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (star g₂.a * star g₁.a + star g₂.c * star g₁.b) * (g₁.c * g₂.a + g₁.d * g₂.c) -
          (star g₂.a * star g₁.c + star g₂.c * star g₁.d) * (g₁.a * g₂.a + g₁.b * g₂.c)
        = star g₂.a * (star g₁.a * g₁.c - star g₁.c * g₁.a) * g₂.a +
          star g₂.c * (star g₁.b * g₁.d - star g₁.d * g₁.b) * g₂.c +
          star g₂.a * (star g₁.a * g₁.d - star g₁.c * g₁.b) * g₂.c -
          star g₂.c * (star g₁.d * g₁.a - star g₁.b * g₁.c) * g₂.a := by noncomm_ring
      _ = star g₂.a * g₂.c - star g₂.c * g₂.a := by
            rw [g₁.h_ac, g₁.h_bd, g₁.h_ad_cb, g₁.h_da_bc]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr g₂.h_ac
  h_bd := by
    apply sub_eq_zero.mp
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (star g₂.b * star g₁.a + star g₂.d * star g₁.b) * (g₁.c * g₂.b + g₁.d * g₂.d) -
          (star g₂.b * star g₁.c + star g₂.d * star g₁.d) * (g₁.a * g₂.b + g₁.b * g₂.d)
        = star g₂.b * (star g₁.a * g₁.c - star g₁.c * g₁.a) * g₂.b +
          star g₂.d * (star g₁.b * g₁.d - star g₁.d * g₁.b) * g₂.d +
          star g₂.b * (star g₁.a * g₁.d - star g₁.c * g₁.b) * g₂.d -
          star g₂.d * (star g₁.d * g₁.a - star g₁.b * g₁.c) * g₂.b := by noncomm_ring
      _ = star g₂.b * g₂.d - star g₂.d * g₂.b := by
            rw [g₁.h_ac, g₁.h_bd, g₁.h_ad_cb, g₁.h_da_bc]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr g₂.h_bd
  h_ad_cb := by
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (star g₂.a * star g₁.a + star g₂.c * star g₁.b) * (g₁.c * g₂.b + g₁.d * g₂.d) -
          (star g₂.a * star g₁.c + star g₂.c * star g₁.d) * (g₁.a * g₂.b + g₁.b * g₂.d)
        = star g₂.a * (star g₁.a * g₁.c - star g₁.c * g₁.a) * g₂.b +
          star g₂.c * (star g₁.b * g₁.d - star g₁.d * g₁.b) * g₂.d +
          star g₂.a * (star g₁.a * g₁.d - star g₁.c * g₁.b) * g₂.d -
          star g₂.c * (star g₁.d * g₁.a - star g₁.b * g₁.c) * g₂.b := by noncomm_ring
      _ = star g₂.a * g₂.d - star g₂.c * g₂.b := by
            rw [g₁.h_ac, g₁.h_bd, g₁.h_ad_cb, g₁.h_da_bc]; noncomm_ring
      _ = 1 := g₂.h_ad_cb
  h_ab := by
    apply sub_eq_zero.mp
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (g₁.a * g₂.a + g₁.b * g₂.c) * (star g₂.b * star g₁.a + star g₂.d * star g₁.b) -
          (g₁.a * g₂.b + g₁.b * g₂.d) * (star g₂.a * star g₁.a + star g₂.c * star g₁.b)
        = g₁.a * (g₂.a * star g₂.b - g₂.b * star g₂.a) * star g₁.a +
          g₁.b * (g₂.c * star g₂.d - g₂.d * star g₂.c) * star g₁.b +
          g₁.a * (g₂.a * star g₂.d - g₂.b * star g₂.c) * star g₁.b -
          g₁.b * (g₂.d * star g₂.a - g₂.c * star g₂.b) * star g₁.a := by noncomm_ring
      _ = g₁.a * star g₁.b - g₁.b * star g₁.a := by
            rw [g₂.h_ab, g₂.h_cd, g₂.h_ad_bc, g₂.h_da_cb]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr g₁.h_ab
  h_cd := by
    apply sub_eq_zero.mp
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (g₁.c * g₂.a + g₁.d * g₂.c) * (star g₂.b * star g₁.c + star g₂.d * star g₁.d) -
          (g₁.c * g₂.b + g₁.d * g₂.d) * (star g₂.a * star g₁.c + star g₂.c * star g₁.d)
        = g₁.c * (g₂.a * star g₂.b - g₂.b * star g₂.a) * star g₁.c +
          g₁.d * (g₂.c * star g₂.d - g₂.d * star g₂.c) * star g₁.d +
          g₁.c * (g₂.a * star g₂.d - g₂.b * star g₂.c) * star g₁.d -
          g₁.d * (g₂.d * star g₂.a - g₂.c * star g₂.b) * star g₁.c := by noncomm_ring
      _ = g₁.c * star g₁.d - g₁.d * star g₁.c := by
            rw [g₂.h_ab, g₂.h_cd, g₂.h_ad_bc, g₂.h_da_cb]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr g₁.h_cd
  h_ad_bc := by
    rw [star_add, star_mul, star_mul, star_add, star_mul, star_mul]
    calc (g₁.a * g₂.a + g₁.b * g₂.c) * (star g₂.b * star g₁.c + star g₂.d * star g₁.d) -
          (g₁.a * g₂.b + g₁.b * g₂.d) * (star g₂.a * star g₁.c + star g₂.c * star g₁.d)
        = g₁.a * (g₂.a * star g₂.b - g₂.b * star g₂.a) * star g₁.c +
          g₁.b * (g₂.c * star g₂.d - g₂.d * star g₂.c) * star g₁.d +
          g₁.a * (g₂.a * star g₂.d - g₂.b * star g₂.c) * star g₁.d -
          g₁.b * (g₂.d * star g₂.a - g₂.c * star g₂.b) * star g₁.c := by noncomm_ring
      _ = g₁.a * star g₁.d - g₁.b * star g₁.c := by
            rw [g₂.h_ab, g₂.h_cd, g₂.h_ad_bc, g₂.h_da_cb]; noncomm_ring
      _ = 1 := g₁.h_ad_bc

def inv (g : Sp2 A) : Sp2 A where
  a := star g.d
  b := -star g.b
  c := -star g.c
  d := star g.a
  h_ac := by
    rw [star_star, star_neg, star_star]
    calc g.d * -star g.c = -(g.d * star g.c) := by noncomm_ring
      _ = -(g.c * star g.d) := by rw [g.h_cd]
      _ = -g.c * star g.d := by noncomm_ring
  h_bd := by
    rw [star_neg, star_star, star_star]
    calc -g.b * star g.a = -(g.b * star g.a) := by noncomm_ring
      _ = -(g.a * star g.b) := by rw [g.h_ab]
      _ = g.a * -star g.b := by noncomm_ring
  h_ad_cb := by rw [star_star, star_neg, star_star]; simpa [neg_mul, mul_neg] using g.h_da_cb
  h_ab := by
    rw [star_neg, star_star, star_star]
    calc star g.d * -g.b = -(star g.d * g.b) := by noncomm_ring
      _ = -(star g.b * g.d) := by rw [g.h_bd]
      _ = -star g.b * g.d := by noncomm_ring
  h_cd := by
    rw [star_neg, star_star, star_star]
    calc -star g.c * g.a = -(star g.c * g.a) := by noncomm_ring
      _ = -(star g.a * g.c) := by rw [g.h_ac]
      _ = star g.a * -g.c := by noncomm_ring
  h_ad_bc := by rw [star_star, star_neg, star_star]; simpa [neg_mul, mul_neg] using g.h_da_bc

instance : Group (Sp2 A) where
  mul := mul
  one := one
  inv := inv
  mul_assoc g₁ g₂ g₃ := by
    ext
    · change (g₁.a * g₂.a + g₁.b * g₂.c) * g₃.a + (g₁.a * g₂.b + g₁.b * g₂.d) * g₃.c =
        g₁.a * (g₂.a * g₃.a + g₂.b * g₃.c) + g₁.b * (g₂.c * g₃.a + g₂.d * g₃.c)
      noncomm_ring
    · change (g₁.a * g₂.a + g₁.b * g₂.c) * g₃.b + (g₁.a * g₂.b + g₁.b * g₂.d) * g₃.d =
        g₁.a * (g₂.a * g₃.b + g₂.b * g₃.d) + g₁.b * (g₂.c * g₃.b + g₂.d * g₃.d)
      noncomm_ring
    · change (g₁.c * g₂.a + g₁.d * g₂.c) * g₃.a + (g₁.c * g₂.b + g₁.d * g₂.d) * g₃.c =
        g₁.c * (g₂.a * g₃.a + g₂.b * g₃.c) + g₁.d * (g₂.c * g₃.a + g₂.d * g₃.c)
      noncomm_ring
    · change (g₁.c * g₂.a + g₁.d * g₂.c) * g₃.b + (g₁.c * g₂.b + g₁.d * g₂.d) * g₃.d =
        g₁.c * (g₂.a * g₃.b + g₂.b * g₃.d) + g₁.d * (g₂.c * g₃.b + g₂.d * g₃.d)
      noncomm_ring
  one_mul g := by
    ext
    · change 1 * g.a + 0 * g.c = g.a; simp
    · change 1 * g.b + 0 * g.d = g.b; simp
    · change 0 * g.a + 1 * g.c = g.c; simp
    · change 0 * g.b + 1 * g.d = g.d; simp
  mul_one g := by
    ext
    · change g.a * 1 + g.b * 0 = g.a; simp
    · change g.a * 0 + g.b * 1 = g.b; simp
    · change g.c * 1 + g.d * 0 = g.c; simp
    · change g.c * 0 + g.d * 1 = g.d; simp
  inv_mul_cancel g := by
    ext
    · change star g.d * g.a + -star g.b * g.c = 1
      simpa [neg_mul, sub_eq_add_neg] using g.h_da_bc
    · change star g.d * g.b + -star g.b * g.d = 0
      rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero, g.h_bd]
    · change -star g.c * g.a + star g.a * g.c = 0
      rw [neg_mul, add_comm, ← sub_eq_add_neg, sub_eq_zero, g.h_ac]
    · change -star g.c * g.b + star g.a * g.d = 1
      rw [neg_mul, add_comm, ← sub_eq_add_neg]; exact g.h_ad_cb

/-- Noncommutative automorphy factor `j(g, Z) = c Z + d`. -/
def j (g : Sp2 A) (Z : A) : A := g.c * Z + g.d

/-- Noncommutative Möbius action `(a Z + b) * (c Z + d)⁻¹`. -/
def mobius (g : Sp2 A) (Z : A) (u : Aˣ) : A := (g.a * Z + g.b) * (↑u⁻¹ : A)

/-- Noncommutative 1-cocycle law: `j(g₁ g₂, Z) = j(g₁, g₂ • Z) * j(g₂, Z)`. -/
theorem automorphyCocycle_mul (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : j g₂ Z = u₂) (hu₁ : j g₁ (mobius g₂ Z u₂) = u₁) :
    j (g₁ * g₂) Z = (u₁ * u₂ : Aˣ) := by
  calc j (g₁ * g₂) Z
      = g₁.c * (g₂.a * Z + g₂.b) + g₁.d * (g₂.c * Z + g₂.d) := by
          change (g₁.c * g₂.a + g₁.d * g₂.c) * Z + (g₁.c * g₂.b + g₁.d * g₂.d) = _
          noncomm_ring
    _ = g₁.c * ((g₂.a * Z + g₂.b) * ((↑u₂⁻¹ : A) * (u₂ : A))) + g₁.d * (u₂ : A) := by
          rw [Units.inv_mul, mul_one, ← hu₂]; rfl
    _ = (g₁.c * mobius g₂ Z u₂ + g₁.d) * (u₂ : A) := by unfold mobius; noncomm_ring
    _ = (u₁ * u₂ : Aˣ) := by
          change j g₁ (mobius g₂ Z u₂) * (u₂ : A) = (u₁ : A) * (u₂ : A)
          rw [hu₁]

/-- Associativity of the noncommutative Möbius action. -/
theorem mobius_mul (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : j g₂ Z = u₂) :
    mobius g₁ (mobius g₂ Z u₂) u₁ = mobius (g₁ * g₂) Z (u₁ * u₂) := by
  unfold mobius
  calc (g₁.a * ((g₂.a * Z + g₂.b) * (↑u₂⁻¹ : A)) + g₁.b) * (↑u₁⁻¹ : A)
      = (g₁.a * ((g₂.a * Z + g₂.b) * (↑u₂⁻¹ : A)) + g₁.b * ((u₂ : A) * (↑u₂⁻¹ : A))) * (↑u₁⁻¹ : A) := by
          rw [Units.mul_inv, mul_one]
    _ = (g₁.a * (g₂.a * Z + g₂.b) + g₁.b * (g₂.c * Z + g₂.d)) * ((↑u₂⁻¹ : A) * (↑u₁⁻¹ : A)) := by
          rw [← hu₂]; unfold j; noncomm_ring
    _ = ((g₁ * g₂).a * Z + (g₁ * g₂).b) * (↑(u₁ * u₂)⁻¹ : A) := by
          rw [mul_inv_rev, Units.val_mul]
          change _ = ((g₁.a * g₂.a + g₁.b * g₂.c) * Z + (g₁.a * g₂.b + g₁.b * g₂.d)) * _
          congr 1; noncomm_ring

/-- Composition law for two-sided operator-valued modular covariance.

The left automorphy factors compose in their usual order, while the right
factors compose in reverse order. This is the order forced by the
anti-multiplicativity of `star`; no commutativity of `A` or of the values of
`F` is assumed. The hypotheses state covariance for the two successive
transformations, and the conclusion gives covariance for their composite. -/
theorem bimodule_covariance_mul
    (F : A → A) (k₁ k₂ : ℕ) (g₁ g₂ : Sp2 A) (Z : A)
    (u₂ u₁ : Aˣ) (hu₂ : j g₂ Z = u₂)
    (hu₁ : j g₁ (mobius g₂ Z u₂) = u₁)
    (hF₂ : F (mobius g₂ Z u₂) =
      (u₂ : A) ^ k₁ * F Z * star (u₂ : A) ^ k₂)
    (hF₁ : F (mobius g₁ (mobius g₂ Z u₂) u₁) =
      (u₁ : A) ^ k₁ * F (mobius g₂ Z u₂) * star (u₁ : A) ^ k₂) :
    F (mobius (g₁ * g₂) Z (u₁ * u₂)) =
        (u₁ : A) ^ k₁ * (u₂ : A) ^ k₁ * F Z *
          star (u₂ : A) ^ k₂ * star (u₁ : A) ^ k₂ ∧
      j (g₁ * g₂) Z = u₁ * u₂ := by
  constructor
  · rw [← mobius_mul g₁ g₂ Z u₂ u₁ hu₂, hF₁, hF₂]
    noncomm_ring
  · exact automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁

/-- Polarized two-point kernel transformation law over any noncommutative `[StarRing A]`. -/
theorem polarized_diff_mobius_eq (g : Sp2 A) (Z₁ Z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : j g Z₁ = u₁) (hu₂ : j g Z₂ = u₂) :
    mobius g Z₁ u₁ - star (mobius g Z₂ u₂) =
      star (↑u₂⁻¹ : A) * (Z₁ - star Z₂) * (↑u₁⁻¹ : A) := by
  have hu₁' : (g.c * Z₁ + g.d) * (↑u₁⁻¹ : A) = 1 := by
    change j g Z₁ * (↑u₁⁻¹ : A) = 1; rw [hu₁, Units.mul_inv]
  have hu₂' : star (↑u₂⁻¹ : A) * (star Z₂ * star g.c + star g.d) = 1 := by
    have h : (g.c * Z₂ + g.d) * (↑u₂⁻¹ : A) = 1 := by
      change j g Z₂ * (↑u₂⁻¹ : A) = 1; rw [hu₂, Units.mul_inv]
    have hs := congrArg star h
    simpa [star_mul, star_add, star_one] using hs
  have hW₂ : star (mobius g Z₂ u₂) = star (↑u₂⁻¹ : A) * (star Z₂ * star g.a + star g.b) := by
    unfold mobius; simp [star_mul, star_add]
  calc mobius g Z₁ u₁ - star (mobius g Z₂ u₂)
      = (star (↑u₂⁻¹ : A) * (star Z₂ * star g.c + star g.d)) * ((g.a * Z₁ + g.b) * (↑u₁⁻¹ : A)) -
        (star (↑u₂⁻¹ : A) * (star Z₂ * star g.a + star g.b)) * ((g.c * Z₁ + g.d) * (↑u₁⁻¹ : A)) := by
          unfold mobius; rw [hu₂', one_mul, hu₁', mul_one, ← hW₂]; rfl
    _ = star (↑u₂⁻¹ : A) *
          (star Z₂ * (star g.c * g.a - star g.a * g.c) * Z₁ +
           star Z₂ * (star g.c * g.b - star g.a * g.d) +
           (star g.d * g.a - star g.b * g.c) * Z₁ +
           (star g.d * g.b - star g.b * g.d)) * (↑u₁⁻¹ : A) := by noncomm_ring
    _ = star (↑u₂⁻¹ : A) * (Z₁ - star Z₂) * (↑u₁⁻¹ : A) := by
          rw [← g.h_ac, sub_self, mul_zero, zero_mul, zero_add,
              show star g.c * g.b - star g.a * g.d = -(star g.a * g.d - star g.c * g.b) by
                noncomm_ring,
              g.h_ad_cb, g.h_da_bc, ← g.h_bd, sub_self]
          noncomm_ring

/-- Souriau momentum `Q = (Z - Z*)⁻¹` transforms by the left congruence representation
    `ρ(j)(Q) = j Q j*`: `j Q j*` is the exact two-sided inverse of `g • Z - (g • Z)*`. -/
theorem souriau_momentum_modular_law (g : Sp2 A) (Z Q : A) (u : Aˣ)
    (hu : j g Z = u) (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    let jZ := j g Z
    let W := mobius g Z u
    (jZ * Q * star jZ) * (W - star W) = 1 ∧ (W - star W) * (jZ * Q * star jZ) = 1 := by
  intro jZ W
  have hW : W - star W = star (↑u⁻¹ : A) * (Z - star Z) * (↑u⁻¹ : A) :=
    polarized_diff_mobius_eq g Z Z u u hu hu
  have hjU : jZ * (↑u⁻¹ : A) = 1 := by
    dsimp [jZ]; rw [hu, Units.mul_inv]
  have hUj : (↑u⁻¹ : A) * jZ = 1 := by
    dsimp [jZ]; rw [hu, Units.inv_mul]
  have hstar_jU : star jZ * star (↑u⁻¹ : A) = 1 := by
    have h := congrArg star hUj
    simpa [star_mul, star_one] using h
  have hstar_Uj : star (↑u⁻¹ : A) * star jZ = 1 := by
    have h := congrArg star hjU
    simpa [star_mul, star_one] using h
  rw [hW]
  constructor
  · calc (jZ * Q * star jZ) * (star (↑u⁻¹ : A) * (Z - star Z) * (↑u⁻¹ : A))
        = jZ * Q * (star jZ * star (↑u⁻¹ : A)) * (Z - star Z) * (↑u⁻¹ : A) := by noncomm_ring
      _ = jZ * (Q * (Z - star Z)) * (↑u⁻¹ : A) := by rw [hstar_jU]; noncomm_ring
      _ = jZ * (↑u⁻¹ : A) := by rw [hQL]; noncomm_ring
      _ = 1 := hjU
  · calc (star (↑u⁻¹ : A) * (Z - star Z) * (↑u⁻¹ : A)) * (jZ * Q * star jZ)
        = star (↑u⁻¹ : A) * (Z - star Z) * ((↑u⁻¹ : A) * jZ) * Q * star jZ := by noncomm_ring
      _ = star (↑u⁻¹ : A) * ((Z - star Z) * Q) * star jZ := by rw [hUj]; noncomm_ring
      _ = star (↑u⁻¹ : A) * star jZ := by rw [hQR]; noncomm_ring
      _ = 1 := hstar_Uj

/-- Noncommutative slash action `(F |_ρ g)(Z) = ρ(j(g, Z))⁻¹ • F(g • Z)`. -/
def slashAction {G V : Type*} [Group G] [MulAction G V]
    (ρ : Aˣ →* G) (F : A → V) (g : Sp2 A) (Z : A) (u : Aˣ) : V :=
  (ρ u)⁻¹ • F (mobius g Z u)

/-- Right group action law: `(F |_ρ g₁) |_ρ g₂ = F |_ρ (g₁ g₂)`. -/
theorem slashAction_mul {G V : Type*} [Group G] [MulAction G V]
    (ρ : Aˣ →* G) (F : A → V) (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : j g₂ Z = u₂) :
    (ρ u₂)⁻¹ • slashAction ρ F g₁ (mobius g₂ Z u₂) u₁ =
      slashAction ρ F (g₁ * g₂) Z (u₁ * u₂) := by
  unfold slashAction
  rw [smul_smul, ← mul_inv_rev, ← map_mul, mobius_mul g₁ g₂ Z u₂ u₁ hu₂]

end Sp2

end NoncommutativeSp2

section ComplexOperatorHalfPlane

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Polarized operator Bergman / para-Kähler kernel `(Z₁ - Z₂*) / (2i)`. -/
noncomputable def opKernel (Z₁ Z₂ : A) : A := (-(Complex.I / 2 : ℂ)) • (Z₁ - star Z₂)

/-- Operator imaginary part `Im Z = (Z - Z*) / (2i)`. -/
noncomputable def opIm (Z : A) : A := opKernel Z Z

/-- Polarized operator Bergman kernel automorphy law under `Sp₂(A)`. -/
theorem opKernel_mobius_eq (g : Sp2 A) (Z₁ Z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : Sp2.j g Z₁ = u₁) (hu₂ : Sp2.j g Z₂ = u₂) :
    opKernel (Sp2.mobius g Z₁ u₁) (Sp2.mobius g Z₂ u₂) =
      star (↑u₂⁻¹ : A) * opKernel Z₁ Z₂ * (↑u₁⁻¹ : A) := by
  unfold opKernel
  rw [Sp2.polarized_diff_mobius_eq g Z₁ Z₂ u₁ u₂ hu₁ hu₂,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Operator imaginary-part law: `Im(g • Z) = (j(g,Z)⁻¹)* (Im Z) (j(g,Z)⁻¹)`. -/
theorem im_mobius_eq (g : Sp2 A) (Z : A) (u : Aˣ) (hu : Sp2.j g Z = u) :
    opIm (Sp2.mobius g Z u) = star (↑u⁻¹ : A) * opIm Z * (↑u⁻¹ : A) :=
  opKernel_mobius_eq g Z Z u u hu hu

/-- Exact noncommutative Cayley identity: `1 - W* W = 4 ((Z + i)⁻¹)* (Im Z) ((Z + i)⁻¹)`. -/
theorem cayley_one_sub_star_mul_eq [StarModule ℂ A] (Z v : A)
    (hv : (Z + Complex.I • (1 : A)) * v = 1) :
    let W := (Z - Complex.I • (1 : A)) * v
    1 - star W * W = (4 : ℂ) • (star v * opIm Z * v) := by
  intro W
  have hvs : star v * (star Z - Complex.I • (1 : A)) = 1 := by
    have h := congrArg star hv
    rw [star_mul, star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
        star_one, ← sub_eq_add_neg] at h
    exact h
  have hWs : star W = star v * (star Z + Complex.I • (1 : A)) := by
    dsimp [W]
    rw [star_mul, star_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
        star_one, sub_neg_eq_add]
  have hmid :
      (star Z - Complex.I • (1 : A)) * (Z + Complex.I • (1 : A)) -
      (star Z + Complex.I • (1 : A)) * (Z - Complex.I • (1 : A)) =
      (4 : ℂ) • opIm Z := by
    unfold opIm opKernel
    rw [smul_smul, show (4 : ℂ) * -(Complex.I / 2 : ℂ) = -(2 * Complex.I) by ring,
        show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring]
    simp only [sub_mul, add_mul, mul_add, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      one_mul, mul_one, smul_sub, smul_add, neg_smul, add_smul]
    abel
  calc (1 : A) - star W * W
      = (star v * (star Z - Complex.I • (1 : A))) * ((Z + Complex.I • (1 : A)) * v) -
        star W * W := by rw [hvs, hv, mul_one]
    _ = star v *
          ((star Z - Complex.I • (1 : A)) * (Z + Complex.I • (1 : A)) -
           (star Z + Complex.I • (1 : A)) * (Z - Complex.I • (1 : A))) * v := by
          rw [hWs]; dsimp [W]; noncomm_ring
    _ = star v * ((4 : ℂ) • opIm Z) * v := by rw [hmid]
    _ = (4 : ℂ) • (star v * opIm Z * v) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

end ComplexOperatorHalfPlane

section FiniteWeilSL2Z

open InfoGeometry.Algebraic.FiniteAbelianFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unitary normalization factor `|G|^{-1/2}` for the finite Weil `S`-transform. -/
noncomputable def weilScale (G : Type*) [Fintype G] : ℂ :=
  (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)

omit [AddCommGroup G] in
lemma weilScale_mul_self [Nonempty G] :
    weilScale G * weilScale G = (Fintype.card G : ℂ)⁻¹ := by
  unfold weilScale
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]

omit [AddCommGroup G] in
lemma star_weilScale : star (weilScale G) = weilScale G := by
  unfold weilScale
  exact Complex.conj_ofReal _

/-- Finite Weil `S`-generator (`|G|^{-1/2} ℱ`) via a symmetric self-dual identification
    `ι : G ≃+ AddChar G ℂ`. -/
noncomputable def weilS (ι : G ≃+ AddChar G ℂ) (f : G → ℂ) (x : G) : ℂ :=
  weilScale G * fourierTransform f (ι x)

/-- Parity / charge-conjugation operator `(P f)(x) = f(-x)`. -/
def weilP (f : G → ℂ) (x : G) : ℂ := f (-x)

/-- Diagonal quadratic-phase `T`-generator `(T_q f)(x) = q(x) f(x)`. -/
def weilT (q : G → ℂ) (f : G → ℂ) (x : G) : ℂ := q x * f x

/-- Exact `S² = P` law: applying the finite Weil `S`-transform twice yields parity `f(-x)`. -/
theorem weilS_sq [DecidableEq G] [Nonempty G] (ι : G ≃+ AddChar G ℂ)
    (hSymm : ∀ x y : G, ι x y = ι y x) (f : G → ℂ) (x : G) :
    weilS ι (weilS ι f) x = weilP f x := by
  unfold weilS weilP
  have hLinear :
      fourierTransform (fun y => weilScale G * fourierTransform f (ι y)) (ι x) =
        weilScale G * ∑ y : G, fourierTransform f (ι y) * (ι y) (-x) := by
    unfold fourierTransform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hConj : (ι y) (-x) = star (ι x y) := by
      rw [hSymm x y, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      rfl
    rw [hConj]
    ring
  rw [hLinear, ← mul_assoc, weilScale_mul_self]
  have hReindex :
      ∑ y : G, fourierTransform f (ι y) * (ι y) (-x) =
        ∑ ψ : AddChar G ℂ, fourierTransform f ψ * ψ (-x) :=
    Equiv.sum_comp ι.toEquiv (fun ψ => fourierTransform f ψ * ψ (-x))
  rw [hReindex]
  exact fourier_inversion f (-x)

/-- Exact `S⁴ = I` law for the finite Weil `S`-generator. -/
theorem weilS_four [DecidableEq G] [Nonempty G] (ι : G ≃+ AddChar G ℂ)
    (hSymm : ∀ x y : G, ι x y = ι y x) (f : G → ℂ) (x : G) :
    weilS ι (weilS ι (weilS ι (weilS ι f))) x = f x := by
  rw [weilS_sq ι hSymm, weilP, weilS_sq ι hSymm, weilP, neg_neg]

/-- Exact `ℓ²(G)`-unitarity of `weilS` via Plancherel's theorem. -/
theorem weilS_unitary [DecidableEq G] [Nonempty G] (ι : G ≃+ AddChar G ℂ)
    (f h : G → ℂ) :
    l2Inner (weilS ι f) (weilS ι h) = l2Inner f h := by
  have hCard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold l2Inner weilS
  have hExpand :
      ∑ x : G, star (weilScale G * fourierTransform f (ι x)) *
          (weilScale G * fourierTransform h (ι x)) =
        (weilScale G * weilScale G) *
          ∑ x : G, star (fourierTransform f (ι x)) * fourierTransform h (ι x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul, star_weilScale]
    ring
  rw [hExpand, weilScale_mul_self]
  have hReindex :
      ∑ x : G, star (fourierTransform f (ι x)) * fourierTransform h (ι x) =
        ∑ ψ : AddChar G ℂ, star (fourierTransform f ψ) * fourierTransform h ψ :=
    Equiv.sum_comp ι.toEquiv (fun ψ => star (fourierTransform f ψ) * fourierTransform h ψ)
  rw [hReindex, plancherel_inner f h, ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]
  rfl

omit [AddCommGroup G] in
/-- Exact `ℓ²(G)`-unitarity of `weilT` for any unimodular phase `q`. -/
theorem weilT_unitary (q : G → ℂ) (hq : ∀ x : G, star (q x) * q x = 1) (f h : G → ℂ) :
    l2Inner (weilT q f) (weilT q h) = l2Inner f h := by
  unfold l2Inner weilT
  refine Finset.sum_congr rfl fun x _ => ?_
  calc star (q x * f x) * (q x * h x)
      = (star (q x) * q x) * (star (f x) * h x) := by rw [star_mul]; ring
    _ = star (f x) * h x := by rw [hq x, one_mul]

omit [Fintype G] in
/-- Even quadratic phases commute with parity `S² = P` (`T_q P = P T_q`). -/
theorem weilT_comm_weilP (q : G → ℂ) (hqEven : ∀ x : G, q (-x) = q x) (f : G → ℂ) :
    weilT q (weilP f) = weilP (weilT q f) := by
  funext x
  change q x * f (-x) = q (-x) * f (-x)
  rw [hqEven x]

/-- Normalized quadratic Gauss sum `γ(q) = |G|^{-1/2} ∑_{w ∈ G} q(w)`. -/
noncomputable def weilGaussSum (q : G → ℂ) : ℂ :=
  weilScale G * ∑ w : G, q w

/-- Quadratic-form `STS` braiding identity:
    `S T_q S = γ(q) T_q⁻¹ S T_q⁻¹` for any symmetric self-dual `ι` and even quadratic phase `q`. -/
theorem weilS_T_S [DecidableEq G] [Nonempty G] (ι : G ≃+ AddChar G ℂ)
    (hSymm : ∀ x y : G, ι x y = ι y x)
    (q : G → ℂ) (hqUnim : ∀ x : G, star (q x) * q x = 1)
    (hqEven : ∀ x : G, q (-x) = q x)
    (hqQuad : ∀ x y : G, q (x + y) = q x * q y * ι x y)
    (f : G → ℂ) (x : G) :
    weilS ι (weilT q (weilS ι f)) x =
      weilGaussSum q *
        weilT (fun z => star (q z)) (weilS ι (weilT (fun z => star (q z)) f)) x := by
  have hqUnimR : ∀ w : G, q w * star (q w) = 1 := fun w => by
    rw [mul_comm]; exact hqUnim w
  have hInner : ∀ z : G,
      ∑ y : G, q y * star (ι (x + z) y) = (∑ w : G, q w) * star (q (x + z)) := by
    intro z
    have hTerm : ∀ y : G, q y * star (ι (x + z) y) = q (y - (x + z)) * star (q (x + z)) := by
      intro y
      have h1 : q (y - (x + z)) = q y * q (-(x + z)) * ι y (-(x + z)) := by
        rw [sub_eq_add_neg]; exact hqQuad y (-(x + z))
      have h2 : ι y (-(x + z)) = star (ι (x + z) y) := by
        rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, hSymm y (x + z)]
        rfl
      symm
      calc q (y - (x + z)) * star (q (x + z))
          = (q y * q (x + z) * star (ι (x + z) y)) * star (q (x + z)) := by rw [h1, hqEven (x + z), h2]
        _ = q y * (q (x + z) * star (q (x + z))) * star (ι (x + z) y) := by ring
        _ = q y * star (ι (x + z) y) := by rw [hqUnimR (x + z), mul_one]
    simp_rw [hTerm, ← Finset.sum_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight (x + z)) q
  unfold weilS weilT weilGaussSum fourierTransform
  calc weilScale G * ∑ y : G, q y * (weilScale G * ∑ z : G, f z * star (ι y z)) * star (ι x y)
      = (weilScale G * weilScale G) *
          ∑ z : G, f z * ∑ y : G, q y * star (ι (x + z) y) := by
        rw [Finset.mul_sum]
        have hSwap :
            ∑ y : G, weilScale G * (q y * (weilScale G * ∑ z : G, f z * star (ι y z)) * star (ι x y)) =
              (weilScale G * weilScale G) *
                ∑ y : G, ∑ z : G, f z * (q y * (star (ι y z) * star (ι x y))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show weilScale G * (q y * (weilScale G * ∑ z : G, f z * star (ι y z)) * star (ι x y)) =
              ∑ z : G, weilScale G * (q y * (weilScale G * (f z * star (ι y z))) * star (ι x y)) by
            simp only [Finset.mul_sum, Finset.sum_mul], Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
        rw [hSwap, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hMulChar : star (ι y z) * star (ι x y) = star (ι (x + z) y) := by
          rw [hSymm x y, ← star_mul, ← AddChar.map_add_eq_mul (ι y) x z, hSymm y (x + z)]
        rw [hMulChar]
    _ = (weilScale G * weilScale G * ∑ w : G, q w) *
          ∑ z : G, f z * star (q (x + z)) := by
        have hL : ∑ z : G, weilScale G * weilScale G * (f z * ∑ y : G, q y * star (ι (x + z) y)) =
            ∑ z : G, (weilScale G * weilScale G * ∑ w : G, q w) * (f z * star (q (x + z))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hInner z]; ring
        rw [Finset.mul_sum, hL, ← Finset.mul_sum]
    _ = (weilScale G * ∑ w : G, q w) *
          (star (q x) * (weilScale G * ∑ z : G, (star (q z) * f z) * star (ι x z))) := by
        have hR1 :
            star (q x) * (weilScale G * ∑ z : G, (star (q z) * f z) * star (ι x z)) =
              ∑ z : G, star (q x) * (weilScale G * ((star (q z) * f z) * star (ι x z))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
        have hL1 :
            (weilScale G * weilScale G * ∑ w : G, q w) * ∑ z : G, f z * star (q (x + z)) =
              ∑ z : G, (weilScale G * weilScale G * ∑ w : G, q w) * (f z * star (q (x + z))) :=
          Finset.mul_sum _ _ _
        have hR2 :
            (weilScale G * ∑ w : G, q w) *
                ∑ z : G, star (q x) * (weilScale G * ((star (q z) * f z) * star (ι x z))) =
              ∑ z : G, (weilScale G * ∑ w : G, q w) *
                (star (q x) * (weilScale G * ((star (q z) * f z) * star (ι x z)))) :=
          Finset.mul_sum _ _ _
        rw [hL1, hR1, hR2]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hqStar : star (q (x + z)) = star (q x) * star (q z) * star (ι x z) := by
          rw [hqQuad x z, star_mul, star_mul]; ring
        rw [hqStar]
        ring

/-- Projective `SL(2, ℤ)` relation `(S T_q)³ = γ(q) S² = γ(q) P` on `G → ℂ`. -/
theorem weilST_cubed [DecidableEq G] [Nonempty G] (ι : G ≃+ AddChar G ℂ)
    (hSymm : ∀ x y : G, ι x y = ι y x)
    (q : G → ℂ) (hqUnim : ∀ x : G, star (q x) * q x = 1)
    (hqEven : ∀ x : G, q (-x) = q x)
    (hqQuad : ∀ x y : G, q (x + y) = q x * q y * ι x y)
    (f : G → ℂ) (x : G) :
    weilS ι (weilT q (weilS ι (weilT q (weilS ι (weilT q f))))) x =
      weilGaussSum q * weilP f x := by
  have hInvL : ∀ h : G → ℂ, weilT (fun z => star (q z)) (weilT q h) = h := fun h => by
    funext z; unfold weilT; rw [← mul_assoc, hqUnim z, one_mul]
  have hInvR : ∀ h : G → ℂ, weilT q (weilT (fun z => star (q z)) h) = h := fun h => by
    funext z; unfold weilT; rw [← mul_assoc, mul_comm (q z) (star (q z)), hqUnim z, one_mul]
  have hMid :
      weilS ι (weilT q (weilS ι (weilT q f))) =
        fun y => weilGaussSum q * weilT (fun z => star (q z)) (weilS ι f) y := by
    funext y
    rw [weilS_T_S ι hSymm q hqUnim hqEven hqQuad (weilT q f) y, hInvL f]
  have hOuter :
      weilS ι (weilT q (weilS ι (weilT q (weilS ι (weilT q f))))) x =
        weilS ι (fun y => weilGaussSum q * weilS ι f y) x := by
    congr 1
    rw [hMid]
    funext y
    have hqCancel : q y * (weilGaussSum q * weilT (fun z => star (q z)) (weilS ι f) y) =
        weilGaussSum q * weilS ι f y := by
      have h := congrFun (hInvR (weilS ι f)) y
      unfold weilT at h ⊢
      calc q y * (weilGaussSum q * (star (q y) * weilS ι f y))
          = weilGaussSum q * (q y * (star (q y) * weilS ι f y)) := by ring
        _ = weilGaussSum q * weilS ι f y := by rw [h]
    exact hqCancel
  rw [hOuter]
  have hScale :
      weilS ι (fun y => weilGaussSum q * weilS ι f y) x =
        weilGaussSum q * weilS ι (weilS ι f) x := by
    unfold weilS fourierTransform
    calc weilScale G * ∑ y : G, (weilGaussSum q * weilS ι f y) * star (ι x y)
        = weilScale G * (weilGaussSum q * ∑ y : G, weilS ι f y * star (ι x y)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = weilGaussSum q * (weilScale G * ∑ y : G, weilS ι f y * star (ι x y)) := by ring
  rw [hScale, weilS_sq ι hSymm f x]

end FiniteWeilSL2Z

section PeircePotapovGinzburgBridge

open InfoGeometry.Core.PeirceDecomposition InfoGeometry.Algebraic.SouriauPeirce
  InfoGeometry.Algebraic.PeircePotapovGinzburg

/-- Polarized Potapov–Ginzburg defect identity:
    `1 - (PG_P(g))* PG_P(g) = (u⁻¹)* (Z_P - g* Z_P g) u⁻¹`
    over any `[Ring A] [StarRing A]` for any star projection `P` (`Z_P = P - (1 - P)`). -/
theorem pgTransform_defect_eq {A : Type*} [Ring A] [StarRing A]
    (P g : A) (hP : IsStarProjection P) (u : Aˣ)
    (hu : (u : A) = complementIdempotent P * g + P) :
    1 - star (pgTransform P g u) * pgTransform P g u =
      star (↑u⁻¹ : A) * (cartanInvolution P - star g * cartanInvolution P * g) * (↑u⁻¹ : A) := by
  let N : A := P * g + complementIdempotent P
  let B : A := complementIdempotent P * g + P
  have hU : pgTransform P g u = N * (↑u⁻¹ : A) := rfl
  have hBuInv : (u : A) * (↑u⁻¹ : A) = 1 := Units.mul_inv u
  have hStarBuInv : star (↑u⁻¹ : A) * star (u : A) = 1 := by
    rw [← star_mul, hBuInv, star_one]
  have hNB : star B * B - star N * N = cartanInvolution P - star g * cartanInvolution P * g := by
    rw [show star N * N = star g * P * g + complementIdempotent P from
          pg_num_star_mul_self P g hP,
        show star B * B = star g * complementIdempotent P * g + P from
          pg_denom_star_mul_self P g hP]
    unfold cartanInvolution complementIdempotent
    noncomm_ring
  calc 1 - star (pgTransform P g u) * pgTransform P g u
      = star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A) -
        star (↑u⁻¹ : A) * (star N * N) * (↑u⁻¹ : A) := by
        rw [hU, star_mul]
        calc 1 - (star (↑u⁻¹ : A) * star N) * (N * (↑u⁻¹ : A))
            = (star (↑u⁻¹ : A) * star (u : A)) * ((u : A) * (↑u⁻¹ : A)) -
              star (↑u⁻¹ : A) * (star N * N) * (↑u⁻¹ : A) := by
              rw [hStarBuInv, hBuInv, mul_one]; noncomm_ring
          _ = _ := by noncomm_ring
    _ = star (↑u⁻¹ : A) * (star B * B - star N * N) * (↑u⁻¹ : A) := by
        dsimp only [B]; rw [← hu]; noncomm_ring
    _ = star (↑u⁻¹ : A) * (cartanInvolution P - star g * cartanInvolution P * g) * (↑u⁻¹ : A) := by
        rw [hNB]

/-- Combined Cayley–Siegel contraction equivariance under `Sp₂(A)`:
    if `W = C(g · Z)` is the Cayley transform of `g · Z`, then
    `1 - W* W = 4 (((g · Z + i) * j(g, Z))⁻¹)* (Im Z) (((g · Z + i) * j(g, Z))⁻¹)`. -/
theorem cayley_mobius_defect_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : Sp2 A) (Z : A) (u v : Aˣ)
    (hu : Sp2.j g Z = u) (hv : (v : A) = Sp2.mobius g Z u + Complex.I • (1 : A)) :
    let W := (Sp2.mobius g Z u - Complex.I • (1 : A)) * (↑v⁻¹ : A)
    1 - star W * W =
      (4 : ℂ) • (star (↑(v * u)⁻¹ : A) * opIm Z * (↑(v * u)⁻¹ : A)) := by
  intro W
  have hvR : (Sp2.mobius g Z u + Complex.I • (1 : A)) * (↑v⁻¹ : A) = 1 := by
    rw [← hv, Units.mul_inv]
  have hC := cayley_one_sub_star_mul_eq (Sp2.mobius g Z u) (↑v⁻¹ : A) hvR
  dsimp only at hC
  change 1 - star W * W = _
  rw [hC, im_mobius_eq g Z u hu]
  have hMulInv : (↑(v * u)⁻¹ : A) = (↑u⁻¹ : A) * (↑v⁻¹ : A) := by
    rw [mul_inv_rev, Units.val_mul]
  have hStarMulInv : star (↑(v * u)⁻¹ : A) = star (↑v⁻¹ : A) * star (↑u⁻¹ : A) := by
    rw [hMulInv, star_mul]
  rw [hStarMulInv, hMulInv]
  congr 1
  noncomm_ring

end PeircePotapovGinzburgBridge

section ConcreteZModWeilWitness

open InfoGeometry.Algebraic.FiniteAbelianFourier

/-- Symmetry of the canonical `ZMod c` pairing `(m, x) ↦ exp(2πi m x / c)`. -/
theorem zmodAddEquiv_symm (c : ℕ) [NeZero c] (x y : ZMod c) :
    AddChar.zmodAddEquiv x y = AddChar.zmodAddEquiv y x := by
  have hx : x = x.val • (1 : ZMod c) := by simp
  have hy : y = y.val • (1 : ZMod c) := by simp
  conv_lhs => rw [hx, hy, AddChar.map_nsmul_eq_pow, map_nsmul, AddChar.nsmul_apply, ← pow_mul]
  conv_rhs => rw [hx, hy, AddChar.map_nsmul_eq_pow, map_nsmul, AddChar.nsmul_apply, ← pow_mul]
  rw [mul_comm x.val y.val]

/-- Modular inverse of `2` in `ZMod (2 * k + 1)`. -/
def zmodInv2 (k : ℕ) : ZMod (2 * k + 1) := ((k + 1 : ℕ) : ZMod (2 * k + 1))

lemma two_mul_zmodInv2 (k : ℕ) : (2 : ZMod (2 * k + 1)) * zmodInv2 k = 1 := by
  unfold zmodInv2
  have h : (2 * (k + 1) : ℕ) = (2 * k + 1) + 1 := by ring
  change ((2 : ℕ) : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1
  rw [← Nat.cast_mul, h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Canonical quadratic phase `q(x) = χ_{2⁻¹ x}(x)` on `ZMod (2 * k + 1)`. -/
noncomputable def zmodQuadPhase (k : ℕ) (x : ZMod (2 * k + 1)) : ℂ :=
  AddChar.zmodAddEquiv (zmodInv2 k * x) x

lemma zmodQuadPhase_unimodular (k : ℕ) (x : ZMod (2 * k + 1)) :
    star (zmodQuadPhase k x) * zmodQuadPhase k x = 1 := by
  unfold zmodQuadPhase
  have hConj : star ((AddChar.zmodAddEquiv (zmodInv2 k * x)) x : ℂ) =
      (AddChar.zmodAddEquiv (zmodInv2 k * x)) (-x) := by
    rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]; rfl
  rw [hConj, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

lemma zmodQuadPhase_even (k : ℕ) (x : ZMod (2 * k + 1)) :
    zmodQuadPhase k (-x) = zmodQuadPhase k x := by
  unfold zmodQuadPhase
  rw [mul_neg, AddChar.map_neg_eq_inv, zmodAddEquiv_symm, AddChar.map_neg_eq_inv, inv_inv,
      zmodAddEquiv_symm]

lemma zmodQuadPhase_quad (k : ℕ) (x y : ZMod (2 * k + 1)) :
    zmodQuadPhase k (x + y) =
      zmodQuadPhase k x * zmodQuadPhase k y * AddChar.zmodAddEquiv x y := by
  unfold zmodQuadPhase
  simp only [mul_add, map_add, AddChar.add_apply, AddChar.map_add_eq_mul]
  have hCross :
      (AddChar.zmodAddEquiv (zmodInv2 k * x)) y * (AddChar.zmodAddEquiv (zmodInv2 k * y)) x =
        (AddChar.zmodAddEquiv x) y := by
    have h1 : zmodInv2 k * x = (zmodInv2 k).val • x := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    have h2 : zmodInv2 k * y = (zmodInv2 k).val • y := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hSymmY : (AddChar.zmodAddEquiv (zmodInv2 k * y)) x =
        (AddChar.zmodAddEquiv x) (zmodInv2 k * y) := by
      rw [zmodAddEquiv_symm]
    rw [hSymmY, h1, h2, map_nsmul, AddChar.nsmul_apply, AddChar.map_nsmul_eq_pow,
        ← pow_add, ← two_mul, ← AddChar.nsmul_apply, ← map_nsmul]
    have hTwo : (2 * (zmodInv2 k).val) • x = x := by
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
          two_mul_zmodInv2, one_mul]
    rw [hTwo]
  rw [← hCross]
  ring

/-- Concrete `ZMod (2 * k + 1)` witness of the projective `SL(2, ℤ)` relation
    `(S T_q)³ = γ(q) P` on `ZMod (2 * k + 1) → ℂ`. -/
theorem zmod_weilST_cubed (k : ℕ) (f : ZMod (2 * k + 1) → ℂ) (x : ZMod (2 * k + 1)) :
    weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase k)
      (weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase k)
        (weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase k) f))))) x =
      weilGaussSum (zmodQuadPhase k) * weilP f x := by
  let ι : ZMod (2 * k + 1) ≃+ AddChar (ZMod (2 * k + 1)) ℂ := AddChar.zmodAddEquiv
  let q : ZMod (2 * k + 1) → ℂ := zmodQuadPhase k
  exact weilST_cubed ι (zmodAddEquiv_symm (2 * k + 1)) q
    (zmodQuadPhase_unimodular k) (zmodQuadPhase_even k) (zmodQuadPhase_quad k) f x

end ConcreteZModWeilWitness

#print axioms Sp2.automorphyCocycle_mul
#print axioms Sp2.mobius_mul
#print axioms Sp2.bimodule_covariance_mul
#print axioms Sp2.polarized_diff_mobius_eq
#print axioms Sp2.souriau_momentum_modular_law
#print axioms Sp2.slashAction_mul
#print axioms opKernel_mobius_eq
#print axioms im_mobius_eq
#print axioms cayley_one_sub_star_mul_eq
#print axioms weilS_sq
#print axioms weilS_four
#print axioms weilS_unitary
#print axioms weilT_unitary
#print axioms weilS_T_S
#print axioms weilST_cubed
#print axioms pgTransform_defect_eq
#print axioms cayley_mobius_defect_eq
#print axioms zmod_weilST_cubed

end InfoGeometry.Algebraic.OperatorModularForms
