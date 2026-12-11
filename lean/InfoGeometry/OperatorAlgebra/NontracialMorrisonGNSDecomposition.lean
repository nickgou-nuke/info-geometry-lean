/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Algebra.Star.Basic
set_option autoImplicit false

/-!
# Algebraic split of the commutator GNS pairing

For `X = [K,a]` and `Y = [K,b]`, the sesquilinear-form candidate
`-ω(XY)` splits into a symmetric-product component and a commutator component.
The identity is algebraic and does not assert positivity, reality, or a Kähler
form on an arbitrary linear functional. Traciality removes the
commutator component and makes the form symmetric.
-/

namespace InfoGeometry.OperatorAlgebra.NontracialMorrisonGNSDecomposition

variable {A : Type*} [Ring A] [Module ℂ A]

/-- Algebra commutator, with the convention `[x,y] = xy - yx`. -/
def commutator (x y : A) : A := x * y - y * x

/-- Scalar-valued commutator pairing used in the Morrison/GNS contract. -/
def commutatorPairing (ω : A →ₗ[ℂ] ℂ) (K a b : A) : ℂ :=
  -ω (commutator K a * commutator K b)

/-- Symmetric-product component of the commutator pairing. -/
noncomputable def symmetricComponent (ω : A →ₗ[ℂ] ℂ) (K a b : A) : ℂ :=
  -((1 / 2 : ℂ) * ω
    (commutator K a * commutator K b + commutator K b * commutator K a))

/-- Skew-product component of the commutator pairing. -/
noncomputable def skewComponent (ω : A →ₗ[ℂ] ℂ) (K a b : A) : ℂ :=
  -((1 / 2 : ℂ) * ω
    (commutator K a * commutator K b - commutator K b * commutator K a))

/-- Exact polarization identity; no tracial or positivity hypothesis is used. -/
theorem commutatorPairing_eq_components
    (ω : A →ₗ[ℂ] ℂ) (K a b : A) :
    commutatorPairing ω K a b =
      symmetricComponent ω K a b + skewComponent ω K a b := by
  simp only [commutatorPairing, symmetricComponent, skewComponent,
    commutator, map_add, map_sub]
  ring

/-- On a tracial linear functional, the commutator pairing is symmetric. -/
theorem commutatorPairing_symmetric_of_trace
    (ω : A →ₗ[ℂ] ℂ)
    (htrace : ∀ x y : A, ω (x * y) = ω (y * x))
    (K a b : A) :
    commutatorPairing ω K a b = commutatorPairing ω K b a := by
  simp only [commutatorPairing]
  rw [htrace (commutator K a) (commutator K b)]

/-- A trace annihilates the skew-product component. -/
theorem skewComponent_eq_zero_of_trace
    (ω : A →ₗ[ℂ] ℂ)
    (htrace : ∀ x y : A, ω (x * y) = ω (y * x))
    (K a b : A) :
    skewComponent ω K a b = 0 := by
  unfold skewComponent
  rw [map_sub, htrace (commutator K a) (commutator K b)]
  simp

end InfoGeometry.OperatorAlgebra.NontracialMorrisonGNSDecomposition
