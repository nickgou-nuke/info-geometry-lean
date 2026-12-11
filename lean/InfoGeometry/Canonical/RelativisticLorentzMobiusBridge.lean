/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle
import InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Loxodromic Lorentz boosts as operator-ring Möbius symmetries

The existing finite Lorentz boost is invertible, so conjugation by it gives a
ring automorphism of the full real operator matrix algebra.  The shared
naturality theorem for noncommutative Möbius and Cayley fractions then applies
without commuting or scalarizing their operator entries.

This is an algebraic inner-automorphism flow on `M₄(ℝ)`.  It is not asserted to
be a Tomita modular flow, a *-automorphism for the Euclidean transpose, or an
action on the closed GNS modular form.  Those stronger identifications require
additional state, adjoint, and representation compatibility.
-/

noncomputable section

namespace InfoGeometry.Canonical.RelativisticLorentzMobiusBridge

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle
open InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge

/-- The longitudinal Rindler boost at unit flow parameter. -/
def lorentzBoost (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  loxodromicFlow 1 ζ 0

private theorem lorentzBoost_reparam (ζ : ℝ) :
    lorentzBoost ζ = loxodromicFlow ζ 1 0 := by
  ext i j
  simp [lorentzBoost, loxodromicFlow, mul_comm]

/-- Rapidity composition for the longitudinal Lorentz boost. -/
theorem lorentzBoost_add (ζ ξ : ℝ) :
    lorentzBoost (ζ + ξ) = lorentzBoost ζ * lorentzBoost ξ := by
  rw [lorentzBoost_reparam, lorentzBoost_reparam, lorentzBoost_reparam]
  exact loxodromicFlow_add ζ ξ 1 0

/-- The zero-rapidity boost is the identity matrix. -/
theorem lorentzBoost_zero : lorentzBoost 0 = 1 := by
  rw [lorentzBoost_reparam]
  exact loxodromicFlow_zero 1 0

/-- A boost matrix packaged as a unit, with inverse the opposite-rapidity boost. -/
def lorentzBoostUnit (ζ : ℝ) : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := lorentzBoost ζ
  inv := lorentzBoost (-ζ)
  val_inv := by
    rw [← lorentzBoost_add, add_neg_cancel, lorentzBoost_zero]
  inv_val := by
    rw [← lorentzBoost_add, neg_add_cancel, lorentzBoost_zero]

@[simp] theorem lorentzBoostUnit_val (ζ : ℝ) :
    (lorentzBoostUnit ζ : Matrix (Fin 4) (Fin 4) ℝ) = lorentzBoost ζ := rfl

@[simp] theorem lorentzBoostUnit_inv_val (ζ : ℝ) :
    (↑((lorentzBoostUnit ζ)⁻¹) : Matrix (Fin 4) (Fin 4) ℝ) = lorentzBoost (-ζ) := by
  change (lorentzBoostUnit ζ).inv = lorentzBoost (-ζ)
  rfl

/-- The boost preserves the Minkowski metric; this is the vector representation
law inherited from the existing loxodromic flow. -/
theorem lorentzBoost_preserves_eta (ζ : ℝ) :
    (lorentzBoost ζ)ᵀ * eta4 * lorentzBoost ζ = eta4 := by
  exact loxodromicFlow_preserves_eta 1 ζ 0

/-- Inner ring automorphism induced by the finite Lorentz boost. -/
def lorentzInnerEquiv (ζ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ ≃+* Matrix (Fin 4) (Fin 4) ℝ :=
  conjInnerEquiv (lorentzBoostUnit ζ)

/-- Pointwise action of the induced operator-algebra automorphism. -/
@[simp] theorem lorentzInnerEquiv_apply (ζ : ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    lorentzInnerEquiv ζ X = lorentzBoost ζ * X * lorentzBoost (-ζ) := rfl

/-- The boost-induced inner automorphisms compose with rapidity addition. -/
theorem lorentzInnerEquiv_add (ζ ξ : ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    lorentzInnerEquiv (ζ + ξ) X = lorentzInnerEquiv ζ (lorentzInnerEquiv ξ X) := by
  change lorentzBoost (ζ + ξ) * X * lorentzBoost (-(ζ + ξ)) =
    lorentzBoost ζ * (lorentzBoost ξ * X * lorentzBoost (-ξ)) * lorentzBoost (-ζ)
  rw [lorentzBoost_add]
  have hinv : lorentzBoost (-(ζ + ξ)) = lorentzBoost (-ξ) * lorentzBoost (-ζ) := by
    rw [← lorentzBoost_add]
    congr 1
    ring
  rw [hinv]
  simp only [mul_assoc]

/-- Noncommutative operator-ring Möbius transforms are equivariant under the
Lorentz-induced inner automorphism, with all denominator invertibility
hypotheses retained explicitly. -/
theorem lorentzInnerEquiv_ringMobius (ζ : ℝ)
    (A B C D X : Matrix (Fin 4) (Fin 4) ℝ)
    [Invertible (C * X + D)]
    [Invertible (lorentzInnerEquiv ζ C * lorentzInnerEquiv ζ X +
      lorentzInnerEquiv ζ D)] :
    lorentzInnerEquiv ζ (ringMobius A B C D X) =
      ringMobius (lorentzInnerEquiv ζ A) (lorentzInnerEquiv ζ B)
        (lorentzInnerEquiv ζ C) (lorentzInnerEquiv ζ D) (lorentzInnerEquiv ζ X) := by
  exact ringEquiv_ringMobius (lorentzInnerEquiv ζ) A B C D X

/-- The same Lorentz-induced automorphism commutes with the noncommutative
Cayley squashing wherever both denominator inverses exist. -/
theorem lorentzInnerEquiv_ringCayleySquash (ζ : ℝ)
    (X : Matrix (Fin 4) (Fin 4) ℝ)
    [Invertible (X + 1)] [Invertible (lorentzInnerEquiv ζ X + 1)] :
    lorentzInnerEquiv ζ (ringCayleySquash X) =
      ringCayleySquash (lorentzInnerEquiv ζ X) := by
  exact ringEquiv_ringCayleySquash (lorentzInnerEquiv ζ) X

/-- The Lorentz-induced operator action preserves the noncommutative trace
pairing `Tr(XY)`.  This bilinear trace pairing is not the positive
Hilbert--Schmidt or closed Tomita modular form. -/
theorem lorentzInnerEquiv_tracePairing (ζ : ℝ)
    (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (lorentzInnerEquiv ζ X * lorentzInnerEquiv ζ Y) =
      Matrix.trace (X * Y) := by
  rw [lorentzInnerEquiv_apply, lorentzInnerEquiv_apply]
  have hinv : lorentzBoost (-ζ) * lorentzBoost ζ = 1 := by
    rw [← lorentzBoost_add, neg_add_cancel, lorentzBoost_zero]
  calc
    Matrix.trace
        (lorentzBoost ζ * X * lorentzBoost (-ζ) *
          (lorentzBoost ζ * Y * lorentzBoost (-ζ))) =
      Matrix.trace (lorentzBoost ζ * X * (lorentzBoost (-ζ) * lorentzBoost ζ) *
        Y * lorentzBoost (-ζ)) := by simp only [mul_assoc]
    _ = Matrix.trace (lorentzBoost ζ * X * 1 * Y * lorentzBoost (-ζ)) := by
        rw [hinv]
    _ = Matrix.trace (lorentzBoost ζ * (X * Y) * lorentzBoost (-ζ)) := by
        simp only [mul_one, mul_assoc]
    _ = Matrix.trace (((X * Y) * lorentzBoost (-ζ)) * lorentzBoost ζ) := by
        simpa only [mul_assoc] using
          (Matrix.trace_mul_comm (lorentzBoost ζ) ((X * Y) * lorentzBoost (-ζ)))
    _ = Matrix.trace ((X * Y) * (lorentzBoost (-ζ) * lorentzBoost ζ)) := by
        simp only [mul_assoc]
    _ = Matrix.trace (X * Y) := by rw [hinv, mul_one]

end InfoGeometry.Canonical.RelativisticLorentzMobiusBridge
