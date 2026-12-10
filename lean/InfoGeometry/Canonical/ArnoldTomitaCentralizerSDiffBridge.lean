/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge

/-!
# Star-compatible consequences of state preservation

This file records two algebraic facts relevant to the GNS form. A state-preserving
star algebra equivalence is an isometry of the symmetric star form, and a
star-compatible derivation annihilated by the state is skew for that form.

These facts do not identify volume-preserving diffeomorphisms with GNS isometries
or with a modular centralizer. In the fluid owner, the Killing Lie algebra is a
strict subalgebra of the divergence-free Lie algebra. The algebraic state
centralizer and its inner-Killing consequence are already owned by
`NoncommutativeOperatorErlangenGrothendieckBridge`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ArnoldTomitaCentralizerSDiffBridge

open InfoGeometry.Canonical.NoncommutativeOperatorBridge

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]

/-- The symmetric star form induced by a real-linear functional. It need not be
positive or nondegenerate, so no Riemannian interpretation is assumed here. -/
def gnsSymmetricForm (ω : A →ₗ[ℝ] ℝ) (x y : A) : ℝ :=
  (1 / 2 : ℝ) * (ω (star x * y) + ω (star y * x))

theorem gnsSymmetricForm_symm (ω : A →ₗ[ℝ] ℝ) (x y : A) :
    gnsSymmetricForm ω x y = gnsSymmetricForm ω y x := by
  unfold gnsSymmetricForm
  rw [add_comm]

/-- A real star-algebra equivalence preserving `ω` preserves the symmetric star
form. This is an algebraic isometry statement; positivity is not asserted. -/
theorem starAlgEquiv_preserves_form_of_preserves_functional
    (ω : A →ₗ[ℝ] ℝ) (α : A ≃⋆ₐ[ℝ] A)
    (hω : ∀ x, ω (α x) = ω x) (x y : A) :
    gnsSymmetricForm ω (α x) (α y) = gnsSymmetricForm ω x y := by
  unfold gnsSymmetricForm
  have hsx : star (α x) = α (star x) := (map_star α x).symm
  have hsy : star (α y) = α (star y) := (map_star α y).symm
  have hxy : star (α x) * α y = α (star x * y) := by
    rw [hsx, map_mul]
  have hyx : star (α y) * α x = α (star y * x) := by
    rw [hsy, map_mul]
  rw [hxy, hyx, hω, hω]

/-- State-annihilating star derivations are skew for the symmetric star form.
The assumptions are stated directly on the function to avoid introducing a
second derivation structure alongside Mathlib and the repository's owners. -/
theorem starDerivation_annihilated_by_functional_is_skew
    (ω : A →ₗ[ℝ] ℝ) (δ : A → A)
    (h_mul : ∀ x y, δ (x * y) = δ x * y + x * δ y)
    (h_star : ∀ x, δ (star x) = star (δ x))
    (hω : ∀ x, ω (δ x) = 0) (x y : A) :
    gnsSymmetricForm ω (δ x) y + gnsSymmetricForm ω x (δ y) = 0 := by
  unfold gnsSymmetricForm
  have hδx : star (δ x) = δ (star x) := (h_star x).symm
  have hδy : star (δ y) = δ (star y) := (h_star y).symm
  have hxy : δ (star x * y) = star (δ x) * y + star x * δ y := by
    rw [h_mul, hδx]
  have hyx : δ (star y * x) = star (δ y) * x + star y * δ x := by
    rw [h_mul, hδy]
  calc
    (1 / 2 : ℝ) * (ω (star (δ x) * y) + ω (star y * δ x)) +
        (1 / 2 : ℝ) * (ω (star x * δ y) + ω (star (δ y) * x))
        = (1 / 2 : ℝ) *
            (ω (star (δ x) * y + star x * δ y) +
             ω (star (δ y) * x + star y * δ x)) := by
          rw [map_add, map_add]
          ring
    _ = (1 / 2 : ℝ) *
          (ω (δ (star x * y)) + ω (δ (star y * x))) := by
          rw [← hxy, ← hyx]
    _ = 0 := by rw [hω, hω]; ring

/-- The existing state-centralizer theorem supplies inner-derivation state
annihilation. This theorem gives its additional consequence for the symmetric
star form without identifying the centralizer carrier with fluid fields. -/
theorem centralizer_inner_derivation_is_skew_for_symmetric_form
    (ω : A →ₗ[ℝ] ℝ) {h : A}
    (hh : h ∈ stateCentralizer ℝ A ω)
    (hstar : star h = -h) (x y : A) :
    gnsSymmetricForm ω (h * x - x * h) y +
      gnsSymmetricForm ω x (h * y - y * h) = 0 := by
  let δ : A → A := fun a => h * a - a * h
  apply starDerivation_annihilated_by_functional_is_skew ω δ
  · intro a b
    dsimp [δ]
    noncomm_ring
  · intro a
    dsimp [δ]
    rw [star_sub, star_mul, star_mul, hstar]
    noncomm_ring
  · intro a
    dsimp [δ]
    change ω (h * a - a * h) = 0
    have hcentral : ω (h * a) = ω (a * h) := hh a
    rw [map_sub, hcentral, sub_self]

end InfoGeometry.Canonical.ArnoldTomitaCentralizerSDiffBridge
