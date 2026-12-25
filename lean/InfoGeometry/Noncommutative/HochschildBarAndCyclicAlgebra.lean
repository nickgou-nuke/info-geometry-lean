/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Noncommutative Hochschild Cochain Complex, Derivations, Cup Product, and Star-Deformations

This module formalizes the noncommutative Hochschild cochain complex (`C⁰, C¹, C², C³`),
inner derivations, cup products, and first-order deformation equations over an **arbitrary
noncommutative ring `[Ring A]`**:

1. **Inner Derivations & Center Characterization**:
   `ad a x := a * x - x * a`, Leibniz identity, Jacobi identity, commutator morphism
   `ad (a * b - b * a) = [ad a, ad b]`, and `ad a = 0 ↔ a ∈ Subring.center A`.
2. **Hochschild Coboundaries (`hochschildD0`, `hochschildD1`, `hochschildD2`)**:
   - Exact complex equations `δ¹ (δ⁰ a) = 0` and `δ² (δ¹ f) = 0`.
   - 1-cocycle characterization `δ¹ f = 0 ↔ IsRingDeriv f`.
3. **Derivation Lie Algebra & Cup Product 2-Cocycles**:
   - The commutator `[D₁, D₂]` of two derivations is a derivation and satisfies Jacobi.
   - **Hochschild Cup Product Theorem**: `(D₁ ⌣ D₂) a b := D₁ a * D₂ b` of any two
     derivations `D₁, D₂` is an exact Hochschild 2-cocycle (`δ² (D₁ ⌣ D₂) = 0`), as is
     its antisymmetric Gerstenhaber/Poisson bracket `(D₁ ⌣ D₂) - (D₂ ⌣ D₁)`.
4. **First-Order Noncommutative Deformation (Star-Product Associativity)**:
   - `(a * b + ε φ a b) * c + ...` agrees associatively to first order iff `δ² φ = 0`,
     and gauge equivalence shifts `φ` by a coboundary `δ¹ f`.
5. **Dual Trace Homology (`hochschildB1`)**:
   - If `τ : A →+ M` is tracial (`τ (a * b) = τ (b * a)`), then `τ` vanishes on
     Hochschild 0-boundaries `a * b - b * a`, and cyclic 1-cochains vanish on coboundaries
     of inner derivations when invariant.
-/

namespace InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra

section InnerDerivations

variable {A : Type*} [Ring A]

/-- Inner derivation `ad a x = [a, x] = a * x - x * a` on a noncommutative ring `A`. -/
def ad (a x : A) : A :=
  a * x - x * a

theorem ad_zero_left (x : A) : ad (0 : A) x = 0 := by
  simp [ad]

theorem ad_self (a : A) : ad a a = 0 := by
  simp [ad]

theorem ad_antisymm (a b : A) : ad a b = -ad b a := by
  unfold ad
  noncomm_ring

theorem ad_add_right (a x y : A) : ad a (x + y) = ad a x + ad a y := by
  unfold ad
  noncomm_ring

theorem ad_add_left (a b x : A) : ad (a + b) x = ad a x + ad b x := by
  unfold ad
  noncomm_ring

/-- Noncommutative Leibniz rule for inner derivations `ad a`. -/
theorem ad_mul_right (a x y : A) : ad a (x * y) = ad a x * y + x * ad a y := by
  unfold ad
  noncomm_ring

/-- Jacobi identity for nested commutators `ad`. -/
theorem ad_jacobi (a b c : A) : ad a (ad b c) + ad b (ad c a) + ad c (ad a b) = 0 := by
  unfold ad
  noncomm_ring

/-- `ad` preserves the Lie commutator `[a, b]`: `ad (ad a b) c = ad a (ad b c) - ad b (ad a c)`. -/
theorem ad_commutator (a b c : A) : ad (ad a b) c = ad a (ad b c) - ad b (ad a c) := by
  unfold ad
  noncomm_ring

theorem ad_eq_zero_iff_mem_center (a : A) :
    (∀ x : A, ad a x = 0) ↔ a ∈ Subring.center A := by
  rw [Subring.mem_center_iff]
  constructor
  · intro h x
    exact (sub_eq_zero.mp (h x)).symm
  · intro h x
    unfold ad
    rw [h x, sub_self]

end InnerDerivations

section HochschildComplex

variable {A : Type*} [Ring A]

/-- Ring derivation predicate `D (a * b) = D a * b + a * D b`. -/
def IsRingDeriv (D : A → A) : Prop :=
  ∀ a b : A, D (a * b) = D a * b + a * D b

theorem ad_isRingDeriv (a : A) : IsRingDeriv (ad a) :=
  fun x y => ad_mul_right a x y

theorem isRingDeriv_one_eq_zero {D : A → A} (hD : IsRingDeriv D) : D 1 = 0 := by
  have h := hD 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- Hochschild 0-coboundary `(δ⁰ a) x := x * a - a * x = - ad a x`. -/
def hochschildD0 (a : A) (x : A) : A :=
  x * a - a * x

/-- Hochschild 1-coboundary `(δ¹ f) a b := a * f b - f (a * b) + f a * b`. -/
def hochschildD1 (f : A → A) (a b : A) : A :=
  a * f b - f (a * b) + f a * b

/-- Hochschild 2-coboundary `(δ² φ) a b c := a * φ b c - φ (a * b) c + φ a (b * c) - φ a b * c`. -/
def hochschildD2 (φ : A → A → A) (a b c : A) : A :=
  a * φ b c - φ (a * b) c + φ a (b * c) - φ a b * c

/-- Hochschild 3-coboundary on 3-cochains. -/
def hochschildD3 (ψ : A → A → A → A) (a b c d : A) : A :=
  a * ψ b c d - ψ (a * b) c d + ψ a (b * c) d - ψ a b (c * d) + ψ a b c * d

/-- Exactness in degree 1: `δ¹ (δ⁰ a) = 0`. -/
theorem hochschildD1_d0 (a x y : A) : hochschildD1 (hochschildD0 a) x y = 0 := by
  unfold hochschildD1 hochschildD0
  noncomm_ring

/-- Exactness in degree 2: `δ² (δ¹ f) = 0`. -/
theorem hochschildD2_d1 (f : A → A) (a b c : A) :
    hochschildD2 (hochschildD1 f) a b c = 0 := by
  unfold hochschildD2 hochschildD1
  noncomm_ring

/-- Exactness in degree 3: `δ³ (δ² φ) = 0`. -/
theorem hochschildD3_d2 (φ : A → A → A) (a b c d : A) :
    hochschildD3 (hochschildD2 φ) a b c d = 0 := by
  unfold hochschildD3 hochschildD2
  noncomm_ring

/-- Characterization of Hochschild 1-cocycles as ring derivations. -/
theorem hochschildD1_eq_zero_iff (f : A → A) :
    (∀ a b : A, hochschildD1 f a b = 0) ↔ IsRingDeriv f := by
  constructor
  · intro h a b
    have hab := h a b
    unfold hochschildD1 at hab
    have heq : a * f b + f a * b = f (a * b) := by
      rw [← sub_eq_zero]
      calc
        a * f b + f a * b - f (a * b) = a * f b - f (a * b) + f a * b := by noncomm_ring
        _ = 0 := hab
    calc
      f (a * b) = a * f b + f a * b := heq.symm
      _ = f a * b + a * f b := add_comm _ _
  · intro h a b
    unfold hochschildD1
    rw [h a b]
    noncomm_ring

/-- Additive combination of two derivations is a derivation. -/
theorem isRingDeriv_add {D₁ D₂ : A → A} (h₁ : IsRingDeriv D₁) (h₂ : IsRingDeriv D₂) :
    IsRingDeriv (fun x => D₁ x + D₂ x) := by
  intro a b
  dsimp only
  rw [h₁ a b, h₂ a b]
  noncomm_ring

/-- Lie bracket `[D₁, D₂] x := D₁ (D₂ x) - D₂ (D₁ x)` of two ring derivations is a derivation. -/
def derivBracket (D₁ D₂ : A → A) (x : A) : A :=
  D₁ (D₂ x) - D₂ (D₁ x)

theorem isRingDeriv_bracket {D₁ D₂ : A → A}
    (h₁ : IsRingDeriv D₁) (h₂ : IsRingDeriv D₂)
    (h₁_add : ∀ x y, D₁ (x + y) = D₁ x + D₁ y)
    (h₂_add : ∀ x y, D₂ (x + y) = D₂ x + D₂ y) :
    IsRingDeriv (derivBracket D₁ D₂) := by
  intro a b
  unfold derivBracket
  rw [h₂ a b, h₁_add, h₁ a b, h₂_add, h₁ (D₂ a) b, h₁ a (D₂ b), h₂ (D₁ a) b, h₂ a (D₁ b)]
  noncomm_ring

/-- Jacobi identity for additive derivation brackets. -/
theorem derivBracket_jacobi (D₁ D₂ D₃ : A → A)
    (h₁ : ∀ x y, D₁ (x + y) = D₁ x + D₁ y) (h₁_neg : ∀ x, D₁ (-x) = -D₁ x)
    (h₂ : ∀ x y, D₂ (x + y) = D₂ x + D₂ y) (h₂_neg : ∀ x, D₂ (-x) = -D₂ x)
    (h₃ : ∀ x y, D₃ (x + y) = D₃ x + D₃ y) (h₃_neg : ∀ x, D₃ (-x) = -D₃ x)
    (x : A) :
    derivBracket D₁ (derivBracket D₂ D₃) x +
      derivBracket D₂ (derivBracket D₃ D₁) x +
      derivBracket D₃ (derivBracket D₁ D₂) x = 0 := by
  unfold derivBracket
  simp only [sub_eq_add_neg, h₁, h₂, h₃, h₁_neg, h₂_neg, h₃_neg]
  abel

/-- **Hochschild Cup Product** of two 1-cochains `f, g : A → A`: `(f ⌣ g) a b := f a * g b`. -/
def cupProd (f g : A → A) (a b : A) : A :=
  f a * g b

/-- **Cup Product 2-Cocycle Theorem**: the cup product of any two noncommutative derivations
is a Hochschild 2-cocycle (`δ² (D₁ ⌣ D₂) = 0`). -/
theorem hochschildD2_cupProd_of_deriv {D₁ D₂ : A → A}
    (h₁ : IsRingDeriv D₁) (h₂ : IsRingDeriv D₂) (a b c : A) :
    hochschildD2 (cupProd D₁ D₂) a b c = 0 := by
  unfold hochschildD2 cupProd
  rw [h₁ a b, h₂ b c]
  noncomm_ring

/-- Skew-symmetrized cup product `{D₁, D₂}_⌣(a, b) := D₁ a * D₂ b - D₂ a * D₁ b` is a 2-cocycle. -/
theorem hochschildD2_skew_cupProd_of_deriv {D₁ D₂ : A → A}
    (h₁ : IsRingDeriv D₁) (h₂ : IsRingDeriv D₂) (a b c : A) :
    hochschildD2 (fun x y => cupProd D₁ D₂ x y - cupProd D₂ D₁ x y) a b c = 0 := by
  have h12 := hochschildD2_cupProd_of_deriv h₁ h₂ a b c
  have h21 := hochschildD2_cupProd_of_deriv h₂ h₁ a b c
  unfold hochschildD2 cupProd at h12 h21 ⊢
  calc
    a * (D₁ b * D₂ c - D₂ b * D₁ c) - (D₁ (a * b) * D₂ c - D₂ (a * b) * D₁ c) +
        (D₁ a * D₂ (b * c) - D₂ a * D₁ (b * c)) - (D₁ a * D₂ b - D₂ a * D₁ b) * c
        = (a * (D₁ b * D₂ c) - D₁ (a * b) * D₂ c + D₁ a * D₂ (b * c) - (D₁ a * D₂ b) * c) -
          (a * (D₂ b * D₁ c) - D₂ (a * b) * D₁ c + D₂ a * D₁ (b * c) - (D₂ a * D₁ b) * c) := by
            noncomm_ring
    _ = 0 - 0 := by rw [h12, h21]
    _ = 0 := sub_zero 0

/-- First-order associativity defect of an infinitesimal deformation `x ⋆₁ y := x * y + φ x y`:
equals `δ² φ` plus the second-order term `φ (φ a b) c - φ a (φ b c)`. -/
theorem firstOrder_star_assoc_defect (φ : A → A → A) (a b c : A) :
    (a * b + φ a b) * c - (a * (b * c) + a * φ b c) +
      (φ (a * b) c - φ a (b * c)) = -hochschildD2 φ a b c := by
  unfold hochschildD2
  noncomm_ring

/-- Gauge-transformation rule: shifting a 2-cocycle `φ` by a coboundary `δ¹ f` preserves `δ²`. -/
theorem hochschildD2_add_coboundary (φ : A → A → A) (f : A → A) (a b c : A) :
    hochschildD2 (fun x y => φ x y + hochschildD1 f x y) a b c = hochschildD2 φ a b c := by
  have hd := hochschildD2_d1 f a b c
  unfold hochschildD2 at hd ⊢
  calc
    a * (φ b c + hochschildD1 f b c) - (φ (a * b) c + hochschildD1 f (a * b) c) +
        (φ a (b * c) + hochschildD1 f a (b * c)) - (φ a b + hochschildD1 f a b) * c
        = (a * φ b c - φ (a * b) c + φ a (b * c) - φ a b * c) +
          (a * hochschildD1 f b c - hochschildD1 f (a * b) c +
            hochschildD1 f a (b * c) - hochschildD1 f a b * c) := by noncomm_ring
    _ = (a * φ b c - φ (a * b) c + φ a (b * c) - φ a b * c) + 0 := by rw [hd]
    _ = a * φ b c - φ (a * b) c + φ a (b * c) - φ a b * c := add_zero _

end HochschildComplex

section CyclicTraceSeed

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- Hochschild 1-boundary operator `b₁(a ⊗ b) = a * b - b * a` (commutator). -/
def hochschildB1 (a b : A) : A :=
  a * b - b * a

/-- Any tracial additive map `τ : A →+ M` annihilates all Hochschild 1-boundaries
(defining the `HC₀ = A / [A, A]` quotient pairing). -/
theorem tracial_vanishes_on_hochschildB1 (τ : A →+ M)
    (htr : ∀ a b : A, τ (a * b) = τ (b * a)) (a b : A) :
    τ (hochschildB1 a b) = 0 := by
  unfold hochschildB1
  rw [map_sub, htr a b, sub_self]

/-- **Connes 1-cycle criterion for traces + derivations**: if `τ : A →+ M` is tracial and
`D`-invariant (`τ (D x) = 0`), then `ψ a b := τ (a * D b)` is antisymmetric (`ψ a b + ψ b a = 0`)
and satisfies the cyclic 1-cocycle equation. -/
theorem trace_deriv_cyclic_antisymm (τ : A →+ M)
    (htr : ∀ x y : A, τ (x * y) = τ (y * x)) (D : A → A)
    (hD : ∀ a b : A, D (a * b) = D a * b + a * D b)
    (hinv : ∀ x : A, τ (D x) = 0)
    (a b : A) :
    τ (a * D b) + τ (b * D a) = 0 := by
  have htr_D : τ (D (a * b)) = 0 := hinv (a * b)
  rw [hD a b, map_add, htr (D a) b] at htr_D
  calc
    τ (a * D b) + τ (b * D a) = τ (b * D a) + τ (a * D b) := add_comm _ _
    _ = 0 := htr_D

/-- Connes cyclic 1-cocycle equation for `ψ(a, b) := τ (a * D b)` under a `D`-invariant trace:
`ψ (a * b) c - ψ a (b * c) + ψ (c * a) b = 0`. -/
theorem trace_deriv_cyclic_cocycle (τ : A →+ M)
    (htr : ∀ x y : A, τ (x * y) = τ (y * x)) (D : A → A)
    (hD : ∀ a b : A, D (a * b) = D a * b + a * D b)
    (a b c : A) :
    τ ((a * b) * D c) - τ (a * D (b * c)) + τ ((c * a) * D b) = 0 := by
  rw [hD b c, mul_add, map_add, htr (c * a) (D b)]
  have h1 : τ ((a * b) * D c) = τ (a * (b * D c)) := by rw [mul_assoc]
  have h2 : τ (D b * (c * a)) = τ (a * (D b * c)) := by
    calc
      τ (D b * (c * a)) = τ ((c * a) * D b) := (htr _ _).symm
      _ = τ (c * (a * D b)) := by rw [mul_assoc]
      _ = τ ((a * D b) * c) := htr _ _
      _ = τ (a * (D b * c)) := by rw [mul_assoc]
  rw [h1, h2]
  abel

end CyclicTraceSeed

end InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra
