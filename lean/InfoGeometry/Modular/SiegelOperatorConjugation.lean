/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
set_option autoImplicit false

/-!
# Conjugation transport for finite-dimensional Siegel operator fields

`SiegelOperatorAutomorphyBridge` constructs the finite-dimensional Siegel
domain action and its matrix automorphy factor `J(γ, τ) = Cτ + D`. This file
uses that factor to define its actual inner action on the noncommutative
operator algebra `Matrix (Fin g) (Fin g) ℂ`.

The result is a finite-dimensional algebraic transport law. It does not assert
holomorphy, an operator-valued modular form on an infinite-dimensional domain,
or a Tomita--Takesaki theorem.
-/

noncomputable section

namespace InfoGeometry.Modular.SiegelOperatorConjugation

open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
open InfoGeometry.GrandUnification
open InfoGeometry.Geometry.Cartan

/-- Inner transport of an operator by the Siegel automorphy factor. -/
def transport {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g)
    (X : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  siegelJ γ τ * X * (siegelJ γ τ)⁻¹

/-- The operator transport is unital. -/
@[simp]
theorem transport_one {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    transport γ τ (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  have hunit := siegelJ_isUnit γ τ
  have hdet : IsUnit (siegelJ γ τ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hleft : (siegelJ γ τ) * (siegelJ γ τ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  simp [transport, hleft]

/-- Conjugation by the automorphy factor preserves the noncommutative product. -/
theorem transport_mul {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g)
    (X Y : Matrix (Fin g) (Fin g) ℂ) :
    transport γ τ (X * Y) = transport γ τ X * transport γ τ Y := by
  have hunit : IsUnit (siegelJ γ τ) := siegelJ_isUnit γ τ
  have hdet : IsUnit (siegelJ γ τ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hinv : (siegelJ γ τ)⁻¹ * siegelJ γ τ = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  change siegelJ γ τ * (X * Y) * (siegelJ γ τ)⁻¹ =
    (siegelJ γ τ * X * (siegelJ γ τ)⁻¹) *
      (siegelJ γ τ * Y * (siegelJ γ τ)⁻¹)
  calc
    siegelJ γ τ * (X * Y) * (siegelJ γ τ)⁻¹ =
        siegelJ γ τ * X * (Y * (siegelJ γ τ)⁻¹) := by simp [Matrix.mul_assoc]
    _ = siegelJ γ τ * X *
        ((siegelJ γ τ)⁻¹ * siegelJ γ τ * (Y * (siegelJ γ τ)⁻¹)) := by
          rw [hinv, Matrix.one_mul]
    _ = (siegelJ γ τ * X * (siegelJ γ τ)⁻¹) *
        (siegelJ γ τ * Y * (siegelJ γ τ)⁻¹) := by simp [Matrix.mul_assoc]

/-- Automorphy-factor conjugation composes in the order dictated by the
Siegel matrix cocycle. This identity retains the order of every operator
factor; no commutativity of `X` or `Y` is assumed. -/
theorem transport_mul_action {g : ℕ} (γ₁ γ₂ : Sp2nR g)
    (τ : SiegelUpperHalfSpace g) (X : Matrix (Fin g) (Fin g) ℂ) :
    transport (γ₁ * γ₂) τ X =
      transport γ₁ (γ₂ • τ) (transport γ₂ τ X) := by
  change transport (γ₁ * γ₂) τ X =
    transport γ₁ (siegelSmul γ₂ τ) (transport γ₂ τ X)
  let J₁ := siegelJ γ₁ (siegelSmul γ₂ τ)
  let J₂ := siegelJ γ₂ τ
  have hJ : siegelJ (γ₁ * γ₂) τ = J₁ * J₂ := siegelJ_mul γ₁ γ₂ τ
  rw [transport, hJ, Matrix.mul_inv_rev]
  change J₁ * J₂ * X * (J₂⁻¹ * J₁⁻¹) =
    J₁ * (J₂ * X * J₂⁻¹) * J₁⁻¹
  simp [Matrix.mul_assoc]

end InfoGeometry.Modular.SiegelOperatorConjugation

end noncomputable section
