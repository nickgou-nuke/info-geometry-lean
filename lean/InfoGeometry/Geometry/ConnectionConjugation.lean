/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Dual connection and curvature conjugation

The carrier is the native endomorphism algebra of an arbitrary module, not a
matrix of pointwise coefficients. Specialization to real section spaces is
therefore possible when the differential operators and invertible section map
have separately been constructed. This file does not construct a connection,
a manifold, a metric signature, or an adjoint identification with the dual.

The algebraic identities correspond to the paired-operator, primal/dual
deformation, and metricity-defect formulas (279)--(283) and (286) of Fernandez--Rodrigues,
arXiv:0909.4472v4. Curvature retains the direction-bracket correction.
Neither the source connection nor the transformed one is assumed flat.
-/

namespace InfoGeometry.Geometry.ConnectionConjugation

variable {R V W : Type*} [CommRing R]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The contragredient map preserves the evaluation pairing. -/
theorem contragredient_pairing (h : V ≃ₗ[R] W) (φ : Module.Dual R V) (x : V) :
    h.dualMap.symm φ (h x) = φ x := by
  change φ (h.symm (h x)) = φ x
  rw [h.symm_apply_apply]

/-- Transposition reverses the primal conjugation into the dual conjugation.
No finite-dimensionality or choice of inner product is used. -/
theorem dualMap_conj (h : V ≃ₗ[R] W) (D : Module.End R W) :
    (h.symm.conj D).dualMap = h.dualMap.conj D.dualMap := by
  ext φ x
  simp only [LinearMap.dualMap_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.dualMap_apply, LinearEquiv.dualMap_symm, LinearEquiv.symm_symm]

/-- The transported primal operator and transported dual operator have
exactly the congruent metricity defect. The two operators are explicit data;
no compatibility law is hidden in a structure field. -/
theorem metricityDefect_conj
    (h : V ≃ₗ[R] W) (D : Module.End R W)
    (Dminus : Module.End R (Module.Dual R W))
    (η : W →ₗ[R] Module.Dual R W) :
    (h.dualMap.conj Dminus).comp
          (h.dualMap.toLinearMap.comp (η.comp h.toLinearMap)) -
        (h.dualMap.toLinearMap.comp (η.comp h.toLinearMap)).comp
          (h.symm.conj D) =
      h.dualMap.toLinearMap.comp
        ((Dminus.comp η - η.comp D).comp h.toLinearMap) := by
  ext x y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, map_sub, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_symm]

/-- Invertibility makes vanishing of the metricity defect an equivalence.
The pullback metric need not be positive definite or nondegenerate. -/
theorem metricityDefect_conj_eq_zero_iff
    (h : V ≃ₗ[R] W) (D : Module.End R W)
    (Dminus : Module.End R (Module.Dual R W))
    (η : W →ₗ[R] Module.Dual R W) :
    (h.dualMap.conj Dminus).comp
          (h.dualMap.toLinearMap.comp (η.comp h.toLinearMap)) -
        (h.dualMap.toLinearMap.comp (η.comp h.toLinearMap)).comp
          (h.symm.conj D) = 0 ↔
      Dminus.comp η - η.comp D = 0 := by
  rw [metricityDefect_conj]
  constructor
  · intro hz
    apply LinearMap.ext
    intro x
    apply h.dualMap.injective
    have hx := LinearMap.congr_fun hz (h.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.zero_apply, map_zero] using hx
  · intro hz
    simp only [hz, LinearMap.zero_comp, LinearMap.comp_zero]

section Pairing

variable {F : Type*} [AddCommGroup F] [Module R F]

/-- The full pairing Leibniz defect of two operators is transported by a change of frame.
The value module `F` may be a space of functions: the value operator `δ`
is retained, and no identification with the scalar algebraic dual is made.
Actual derivatives and their domains remain explicit inputs. -/
theorem pairingLeibnizDefect_conj
    (h : V ≃ₗ[R] W) (β : LinearMap.BilinMap R W F)
    (δ : Module.End R F) (D E : Module.End R W) (x y : V) :
    δ ((β.compl₁₂ h.toLinearMap h.toLinearMap) x y) -
        (β.compl₁₂ h.toLinearMap h.toLinearMap) (h.symm.conj D x) y -
        (β.compl₁₂ h.toLinearMap h.toLinearMap) x (h.symm.conj E y) =
      δ (β (h x) (h y)) - β (D (h x)) (h y) - β (h x) (E (h y)) := by
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply]

/-- Compatibility of two operators with a function-valued or module-valued
pairing is equivalent before and after the frame isomorphism. The reverse
implication uses surjectivity of the frame on both pairing inputs. -/
theorem pairingLeibnizDefect_conj_eq_zero_iff
    (h : V ≃ₗ[R] W) (β : LinearMap.BilinMap R W F)
    (δ : Module.End R F) (D E : Module.End R W) :
    (∀ x y : V,
      δ ((β.compl₁₂ h.toLinearMap h.toLinearMap) x y) -
        (β.compl₁₂ h.toLinearMap h.toLinearMap) (h.symm.conj D x) y -
        (β.compl₁₂ h.toLinearMap h.toLinearMap) x (h.symm.conj E y) = 0) ↔
    ∀ u v : W, δ (β u v) - β (D u) v - β u (E v) = 0 := by
  simp only [pairingLeibnizDefect_conj]
  constructor
  · intro hz u v
    obtain ⟨x, rfl⟩ := h.surjective u
    obtain ⟨y, rfl⟩ := h.surjective v
    exact hz x y
  · intro hz x y
    exact hz (h x) (h y)

end Pairing

section Curvature

variable {L : Type*} [LieRing L] [Module R L] [LieAlgebra R L]

/-- Conjugation of the full operator curvature, including the derivative in
the bracket direction. No direction commutativity is assumed. -/
theorem curvature_conj (h : V ≃ₗ[R] W) (D : L →ₗ[R] Module.End R W)
    (a b : L) :
    h.symm.conj (D a * D b - D b * D a - D ⁅a, b⁆) =
      h.symm.conj (D a) * h.symm.conj (D b) -
        h.symm.conj (D b) * h.symm.conj (D a) - h.symm.conj (D ⁅a, b⁆) := by
  change h.symm.conjRingEquiv (D a * D b - D b * D a - D ⁅a, b⁆) =
    h.symm.conjRingEquiv (D a) * h.symm.conjRingEquiv (D b) -
      h.symm.conjRingEquiv (D b) * h.symm.conjRingEquiv (D a) -
        h.symm.conjRingEquiv (D ⁅a, b⁆)
  simp only [map_sub, map_mul]

/-- A change of frame cannot convert zero curvature into nonzero curvature. -/
theorem curvature_conj_eq_zero_iff
    (h : V ≃ₗ[R] W) (D : L →ₗ[R] Module.End R W) (a b : L) :
    h.symm.conj (D a) * h.symm.conj (D b) -
        h.symm.conj (D b) * h.symm.conj (D a) - h.symm.conj (D ⁅a, b⁆) = 0 ↔
      D a * D b - D b * D a - D ⁅a, b⁆ = 0 := by
  rw [← curvature_conj]
  exact h.symm.conj.map_eq_zero_iff

/-- The entire bracket-corrected curvature vanishes after transport exactly
when it vanished before transport. -/
theorem flat_conj_iff (h : V ≃ₗ[R] W) (D : L →ₗ[R] Module.End R W) :
    (∀ a b, h.symm.conj (D a) * h.symm.conj (D b) -
      h.symm.conj (D b) * h.symm.conj (D a) - h.symm.conj (D ⁅a, b⁆) = 0) ↔
    ∀ a b, D a * D b - D b * D a - D ⁅a, b⁆ = 0 := by
  simp only [curvature_conj_eq_zero_iff]

end Curvature

end InfoGeometry.Geometry.ConnectionConjugation
