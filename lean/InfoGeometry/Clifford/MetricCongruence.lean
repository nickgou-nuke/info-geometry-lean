/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RealMetricTransport
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Clifford algebra transport from matrix metric congruence

The actual invertible frame matrix determines an isometry between the
quadratic forms of `hᵀ * η * h` and `η`. Its native Clifford algebra
equivalence is the Golden Rule in Fernández--Rodrigues,
arXiv:0909.4472v4, equation (103). No algebra equivalence is assumed as data.

All finite real matrix sizes are allowed, including degenerate reference
forms. A Lorentz signature, orientation, or differential connection is not
inferred from the existence of this algebraic transport.
-/

noncomputable section

namespace InfoGeometry.Clifford.MetricCongruence

open Matrix
open InfoGeometry.OperatorAlgebra.RealMetricTransport

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix congruence is the pullback of the native quadratic form. -/
theorem toQuadraticMap_congruence (η h : Matrix n n ℝ) :
    (hᵀ * η * h).toBilin'.toQuadraticMap =
      η.toBilin'.toQuadraticMap.comp h.toLin' := by
  ext x
  exact direct_congruence_toBilin' η h x x

/-- The frame itself, with its given inverse, realizes the metric isometry. -/
def congruenceIsometry (η : Matrix n n ℝ) (h : (Matrix n n ℝ)ˣ) :
    QuadraticMap.IsometryEquiv
      (((h : Matrix n n ℝ)ᵀ * η * (h : Matrix n n ℝ)).toBilin'.toQuadraticMap)
      η.toBilin'.toQuadraticMap where
  toLinearEquiv := Matrix.toLin'OfInv (Units.inv_mul h) (Units.mul_inv h)
  map_app' := by
    intro x
    exact (direct_congruence_toBilin' η (h : Matrix n n ℝ) x x).symm

/-- The noncommutative Clifford product is transported by a constructed
native algebra equivalence, rather than a supplied product-preservation field. -/
def congruenceCliffordEquiv (η : Matrix n n ℝ) (h : (Matrix n n ℝ)ˣ) :
    CliffordAlgebra
        (((h : Matrix n n ℝ)ᵀ * η * (h : Matrix n n ℝ)).toBilin'.toQuadraticMap)
      ≃ₐ[ℝ] CliffordAlgebra η.toBilin'.toQuadraticMap :=
  CliffordAlgebra.equivOfIsometry (congruenceIsometry η h)

@[simp]
theorem congruenceCliffordEquiv_ι
    (η : Matrix n n ℝ) (h : (Matrix n n ℝ)ˣ) (x : n → ℝ) :
    congruenceCliffordEquiv η h (CliffordAlgebra.ι _ x) =
      CliffordAlgebra.ι _ ((h : Matrix n n ℝ) *ᵥ x) := by
  change CliffordAlgebra.map (congruenceIsometry η h).toIsometry
    (CliffordAlgebra.ι _ x) = _
  rw [CliffordAlgebra.map_apply_ι]
  rfl

@[simp]
theorem congruenceCliffordEquiv_symm_ι
    (η : Matrix n n ℝ) (h : (Matrix n n ℝ)ˣ) (x : n → ℝ) :
    (congruenceCliffordEquiv η h).symm (CliffordAlgebra.ι _ x) =
      CliffordAlgebra.ι _ ((↑h⁻¹ : Matrix n n ℝ) *ᵥ x) := by
  apply (congruenceCliffordEquiv η h).injective
  rw [AlgEquiv.apply_symm_apply, congruenceCliffordEquiv_ι,
    Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

end InfoGeometry.Clifford.MetricCongruence
