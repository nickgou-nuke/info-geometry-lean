/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
public import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Von Neumann Regular Rings and Moore–Penrose `*`-Inverses

This module formalizes von Neumann regularity, reflexive generalized inverses,
Dedekind finiteness of unit-regular rings, and uniqueness of Moore–Penrose
inverses over **arbitrary noncommutative rings `[Ring A]` and `[StarRing A]`**:

1. **Von Neumann Regularity**:
   `IsVNRegular a ↔ ∃ x, a * x * a = a`, construction of reflexive generalized inverses
   `y = x * a * x`, idempotents `a * x` and `x * a` with `IdemEquiv (a * x) (x * a)`,
   semiprimitivity (`jacobsonRad = {0}`), and Dedekind finiteness (`a * b = 1 → b * a = 1`)
   of unit-regular rings.
2. **Moore–Penrose Inverse in Noncommutative `*`-Rings**:
   `IsMoorePenrose a y` (`a y a = a`, `y a y = y`, `(a y)* = a y`, `(y a)* = y a`),
   full algebraic **Penrose uniqueness (`moorePenrose_unique`)**, symmetry, star
   invariance, support projections `IsProj (a * y)` and `IsProj (y * a)`, partial
   isometries, and unit specialization.
-/

namespace InfoGeometry.Noncommutative.VonNeumannRegularAndBaerRings

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
open InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity

section VonNeumannRegular

variable {A : Type*} [Ring A]

/-- Von Neumann regularity of an element in an arbitrary noncommutative ring. -/
def IsVNRegular (a : A) : Prop :=
  ∃ x : A, a * x * a = a

/-- From any von Neumann regular witness `a * x * a = a`, `y = x * a * x` is a reflexive
generalized inverse satisfying both `a * y * a = a` and `y * a * y = y`. -/
theorem exists_reflexive_genInv {a x : A} (h : a * x * a = a) :
    ∃ y : A, a * y * a = a ∧ y * a * y = y := by
  refine ⟨x * a * x, ?_, ?_⟩
  · calc
      a * (x * a * x) * a = (a * x * a) * x * a := by noncomm_ring
      _ = a * x * a := by conv_lhs => rw [h]
      _ = a := h
  · calc
      (x * a * x) * a * (x * a * x) = x * (a * x * a) * x * a * x := by noncomm_ring
      _ = x * (a * x * a) * x := by
            conv_lhs => rw [h]
            noncomm_ring
      _ = x * a * x := by conv_lhs => rw [h]

theorem isIdempotent_mul_genInv {a x : A} (h : a * x * a = a) :
    IsIdempotent (a * x) := by
  dsimp [IsIdempotent]
  calc
    (a * x) * (a * x) = (a * x * a) * x := by noncomm_ring
    _ = a * x := by rw [h]

theorem isIdempotent_genInv_mul {a x : A} (h : a * x * a = a) :
    IsIdempotent (x * a) := by
  dsimp [IsIdempotent]
  calc
    (x * a) * (x * a) = x * (a * x * a) := by noncomm_ring
    _ = x * a := by rw [h]

/-- The left and right support idempotents `a * x` and `x * a` are `IdemEquiv` in `K₀`. -/
theorem idemEquiv_genInv_idempotents {a x : A} (h : a * x * a = a) :
    IdemEquiv (a * x) (x * a) :=
  idemEquiv_of_mul (isIdempotent_mul_genInv h) (isIdempotent_genInv_mul h) ⟨a, x, rfl, rfl⟩

/-- Any von Neumann regular ring is semiprimitive (`jacobsonRad A = {0}`). -/
theorem jacobsonRad_eq_zero_of_vnRegular (hvn : ∀ a : A, IsVNRegular a) :
    ∀ a ∈ jacobsonRad A, a = 0 := by
  intro a ha
  rcases hvn a with ⟨x, haxa⟩
  have hax_idem : IsIdempotent (a * x) := isIdempotent_mul_genInv haxa
  have hax_rad : a * x ∈ jacobsonRad A := right_mul_mem_jacobsonRad ha x
  have hax_zero : a * x = 0 := eq_zero_of_isIdempotent_mem_jacobsonRad hax_idem hax_rad
  calc
    a = (a * x) * a := haxa.symm
    _ = 0 := by rw [hax_zero, zero_mul]

/-- Every unit-regular noncommutative ring is Dedekind-finite (`a * b = 1 → b * a = 1`). -/
theorem dedekindFinite_of_unitRegular
    (hreg : ∀ a : A, ∃ u : Aˣ, a * (u : A) * a = a)
    {a b : A} (hab : a * b = 1) : b * a = 1 := by
  rcases hreg b with ⟨u, hbub⟩
  have hub : (u : A) * b = 1 := by
    calc
      (u : A) * b = (a * b) * (u : A) * b := by rw [hab, one_mul]
      _ = a * (b * (u : A) * b) := by noncomm_ring
      _ = a * b := by rw [hbub]
      _ = 1 := hab
  have hb_eq : b = (↑u⁻¹ : A) := by
    calc
      b = ((↑u⁻¹ : A) * (u : A)) * b := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * ((u : A) * b) := by noncomm_ring
      _ = (↑u⁻¹ : A) := by rw [hub, mul_one]
  have ha_eq : a = (u : A) := by
    calc
      a = a * ((↑u⁻¹ : A) * (u : A)) := by rw [u.inv_mul, mul_one]
      _ = (a * b) * (u : A) := by rw [← hb_eq]; noncomm_ring
      _ = (u : A) := by rw [hab, one_mul]
  rw [hb_eq, ha_eq]
  exact u.inv_mul

end VonNeumannRegular

section MoorePenrose

variable {A : Type*} [Ring A] [StarRing A]

/-- Penrose's four axioms for a Moore–Penrose generalized inverse `y` of `a` in an
arbitrary noncommutative `*`-ring. -/
def IsMoorePenrose (a y : A) : Prop :=
  a * y * a = a ∧ y * a * y = y ∧ star (a * y) = a * y ∧ star (y * a) = y * a

/-- **Penrose Uniqueness Theorem**: in an arbitrary noncommutative `*`-ring, any element
`a` has at most one Moore–Penrose inverse. -/
theorem moorePenrose_unique {a y₁ y₂ : A}
    (h₁ : IsMoorePenrose a y₁) (h₂ : IsMoorePenrose a y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨haya1, hyay1, hsay1, hsya1⟩
  rcases h₂ with ⟨haya2, hyay2, hsay2, hsya2⟩
  have hya_eq : y₁ * a = y₂ * a * (y₁ * a) := by
    calc
      y₁ * a = star (y₁ * a) := hsya1.symm
      _ = star (y₁ * (a * y₂ * a)) := by rw [haya2]
      _ = star ((y₁ * a) * (y₂ * a)) := by noncomm_ring
      _ = star (y₂ * a) * star (y₁ * a) := by rw [star_mul]
      _ = (y₂ * a) * (y₁ * a) := by rw [hsya2, hsya1]
  have hay_eq : a * y₂ = (a * y₂) * (a * y₁) := by
    calc
      a * y₂ = star (a * y₂) := hsay2.symm
      _ = star ((a * y₁ * a) * y₂) := by rw [haya1]
      _ = star ((a * y₁) * (a * y₂)) := by noncomm_ring
      _ = star (a * y₂) * star (a * y₁) := by rw [star_mul]
      _ = (a * y₂) * (a * y₁) := by rw [hsay2, hsay1]
  have hy1_mid : y₁ = y₂ * a * y₁ := by
    calc
      y₁ = (y₁ * a) * y₁ := hyay1.symm
      _ = (y₂ * a * (y₁ * a)) * y₁ := by conv_lhs => rw [hya_eq]
      _ = y₂ * a * (y₁ * a * y₁) := by noncomm_ring
      _ = y₂ * a * y₁ := by rw [hyay1]
  have hy2_mid : y₂ = y₂ * a * y₁ := by
    calc
      y₂ = y₂ * (a * y₂) := by rw [← mul_assoc, hyay2]
      _ = y₂ * ((a * y₂) * (a * y₁)) := by conv_lhs => rw [hay_eq]
      _ = (y₂ * a * y₂) * a * y₁ := by noncomm_ring
      _ = y₂ * a * y₁ := by rw [hyay2]
  exact hy1_mid.trans hy2_mid.symm

theorem isMoorePenrose_symm {a y : A} (h : IsMoorePenrose a y) :
    IsMoorePenrose y a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem isMoorePenrose_star {a y : A} (h : IsMoorePenrose a y) :
    IsMoorePenrose (star a) (star y) := by
  rcases h with ⟨haya, hyay, hsay, hsya⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      star a * star y * star a = star (a * y * a) := by simp [star_mul, mul_assoc]
      _ = star a := by rw [haya]
  · calc
      star y * star a * star y = star (y * a * y) := by simp [star_mul, mul_assoc]
      _ = star y := by rw [hyay]
  · rw [← star_mul, hsya]; exact hsya
  · rw [← star_mul, hsay]; exact hsay

theorem isProj_of_moorePenrose {a y : A} (h : IsMoorePenrose a y) :
    IsProj (a * y) ∧ IsProj (y * a) :=
  ⟨⟨isIdempotent_mul_genInv h.1, h.2.2.1⟩, ⟨isIdempotent_genInv_mul h.1, h.2.2.2⟩⟩

theorem isMoorePenrose_of_partialIsom {v : A} (hv : v * star v * v = v) :
    IsMoorePenrose v (star v) := by
  refine ⟨hv, ?_, ?_, ?_⟩
  · calc
      star v * v * star v = star (v * star v * v) := by
        simp [star_mul, mul_assoc]
      _ = star v := by rw [hv]
  · rw [star_mul, star_star]
  · rw [star_mul, star_star]

theorem isMoorePenrose_of_unit (u : Aˣ) :
    IsMoorePenrose (u : A) (↑u⁻¹ : A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u.mul_inv, one_mul]
  · rw [u.inv_mul, one_mul]
  · rw [u.mul_inv, star_one]
  · rw [u.inv_mul, star_one]

end MoorePenrose

end InfoGeometry.Noncommutative.VonNeumannRegularAndBaerRings
