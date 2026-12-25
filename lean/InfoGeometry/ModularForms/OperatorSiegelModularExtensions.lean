/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Conformal.BipolarVirasoroProjectiveConnection
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
import InfoGeometry.OperatorAlgebra.RestrictedGlVirasoroBridge
import VirasoroProject.VirasoroCocycle
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Noncommutative Operator Siegel Modular Extensions

Companion extension to `InfoGeometry.ModularForms.OperatorSiegelModularForms` over an arbitrary
noncommutative unital `*`-ring `B` (`[Ring B] [StarRing B]`, with zero commutativity or
diagonal/scalar assumptions):

1. Verification of `Group (SymplecticBlock2 B)` (`symplecticGroupInv_eq`, `inv_inv`,
   `mul_inv_rev`, `reactanceShift_add`, `gyratorInv_sq_eq_neg_one`), explicit Möbius action
   `siegelAction`, group action laws (`siegelAction_one`, `siegelAction_mul`), and
   `siegelAction_star_sub`.
2. Automatic two-sided invertibility `autJTilde_isUnit_of_autJ_isUnit` with explicit inverse
   `M.A - siegelAction M W * M.C = (M⁻¹).autJTilde (siegelAction M W)`.
3. Alternating-slot Hua noncommutative operator cross-ratio `huaCrossRatio` and similarity
   covariance `huaCrossRatio_siegelAction`, together with a non-commutativity witness on
   `Matrix (Fin 2) (Fin 2) ℂ`.
4. Noncommutative 3-jet ring `NoncommDiffJet3 B`, integer-cleared `schwarzian2` and rational
   `schwarzianNC`, full `SymplecticBlock2 B` similarity law (`schwarzian2_siegelAction` and
   `schwarzianNC_siegelAction`), cocycle/reparametrization chain rule (`schwarzianNC_comp`),
   affine vanishing, and specialization to `gyratorInv`.
5. Determinant-free noncommutative operator Petersson pairing `operatorIm` and
   `peterssonPairing`, with `peterssonPairing_invariant`, `peterssonPairing_sesquilinear`,
   `peterssonPairing_conj_symm`, and `peterssonPairing_self_nonneg`.
-/

namespace InfoGeometry.ModularForms.OperatorSiegelExtensions

open InfoGeometry.ModularForms.OperatorSiegel

section GroupAndAction

variable {B : Type*} [Ring B] [StarRing B]

/-- Verification that the `Group (SymplecticBlock2 B)` inverse matches
`SymplecticBlock2.inv`. -/
theorem symplecticGroupInv_eq (M : SymplecticBlock2 B) : M⁻¹ = SymplecticBlock2.inv M := rfl

/-- Verification that `Group (SymplecticBlock2 B)` multiplication matches
`SymplecticBlock2.comp`. -/
theorem symplecticGroupMul_eq (M₁ M₂ : SymplecticBlock2 B) :
    M₁ * M₂ = SymplecticBlock2.comp M₁ M₂ := rfl

/-- Verification that the `Group (SymplecticBlock2 B)` identity matches `SymplecticBlock2.one`. -/
theorem symplecticGroupOne_eq : (1 : SymplecticBlock2 B) = SymplecticBlock2.one := rfl

/-- Group involution law `(M⁻¹)⁻¹ = M` in `SymplecticBlock2 B`. -/
theorem symplecticGroup_inv_inv (M : SymplecticBlock2 B) : (M⁻¹)⁻¹ = M := inv_inv M

/-- Group anti-homomorphism law `(M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹` in `SymplecticBlock2 B`. -/
theorem symplecticGroup_mul_inv_rev (M₁ M₂ : SymplecticBlock2 B) :
    (M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹ := mul_inv_rev M₁ M₂

/-- Reactance shift composition adds shifts: `T(B₁) * T(B₂) = T(B₁ + B₂)`. -/
theorem reactanceShift_add (B₁ B₂ : B) (h₁ : star B₁ = B₁) (h₂ : star B₂ = B₂) :
    SymplecticBlock2.reactanceShift B₁ h₁ * SymplecticBlock2.reactanceShift B₂ h₂ =
      SymplecticBlock2.reactanceShift (B₁ + B₂) (by simp only [star_add, h₁, h₂]) := by
  ext <;> simp [symplecticGroupMul_eq, SymplecticBlock2.comp, SymplecticBlock2.reactanceShift]
  abel

/-- Zero reactance shift equals the identity block `1`. -/
theorem reactanceShift_zero :
    SymplecticBlock2.reactanceShift (0 : B) (star_zero (R := B)) = 1 := by
  ext <;> simp [symplecticGroupOne_eq, SymplecticBlock2.one, SymplecticBlock2.reactanceShift]

/-- Negated identity block `-I₂` in `SymplecticBlock2 B`. -/
def negOneBlock : SymplecticBlock2 B where
  A := -1; B₀ := 0; C := 0; D := -1
  hAC := by simp
  hBD := by simp
  hAD := by simp
  hAB := by simp
  hCD := by simp
  hDA := by simp

/-- Gyrator inversion squares to `-I₂` in `SymplecticBlock2 B`. -/
theorem gyratorInv_sq_eq_neg_one :
    (SymplecticBlock2.gyratorInv (B := B)) * SymplecticBlock2.gyratorInv = negOneBlock := by
  ext <;> simp [symplecticGroupMul_eq, SymplecticBlock2.comp,
    SymplecticBlock2.gyratorInv, negOneBlock]

/-- Explicit noncommutative Siegel Möbius action `M • W = (A W + B₀) (C W + D)⁻¹`. -/
noncomputable def siegelAction (M : SymplecticBlock2 B) (W : B) : B :=
  (M.A * W + M.B₀) * Ring.inverse (M.autJ W)

/-- Right Möbius equation `(M • W) * J(M, W) = A W + B₀` when `J(M, W)` is a unit. -/
theorem siegelAction_mul_autJ (M : SymplecticBlock2 B) {W : B} (hJ : IsUnit (M.autJ W)) :
    siegelAction M W * M.autJ W = M.A * W + M.B₀ := by
  unfold siegelAction
  rw [mul_assoc, Ring.inverse_mul_cancel _ hJ, mul_one]

/-- Left Möbius equation `J̃(M, W) * (M • W) = W A⋆ + B₀⋆` when `J(M, W)` is a unit. -/
theorem autJTilde_mul_siegelAction (M : SymplecticBlock2 B) {W : B} (hJ : IsUnit (M.autJ W)) :
    M.autJTilde W * siegelAction M W = W * star M.A + star M.B₀ :=
  M.moebius_left_of_right (siegelAction_mul_autJ M hJ) (Ring.mul_inverse_cancel _ hJ)

/-- Identification `M.A - (M • W) * M.C = J̃(M⁻¹, M • W)`. -/
theorem sub_mul_C_eq_inv_autJTilde (M : SymplecticBlock2 B) (W' : B) :
    M.A - W' * M.C = (M⁻¹).autJTilde W' := by
  simp only [symplecticGroupInv_eq, SymplecticBlock2.inv, SymplecticBlock2.autJTilde,
    star_neg, star_star, mul_neg]
  abel

/-- Automatic two-sided invertibility of `J̃(M, W)` from `IsUnit (J(M, W))`,
with explicit inverse `M.A - siegelAction M W * M.C`. -/
theorem autJTilde_isUnit_of_autJ_isUnit (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) : IsUnit (M.autJTilde W) := by
  have hR := siegelAction_mul_autJ M hJ
  have hL := M.autJTilde_mul_sub_eq_one hR (Ring.mul_inverse_cancel _ hJ)
  have hR' := M.sub_mul_autJTilde_eq_one hR
  exact ⟨⟨M.autJTilde W, M.A - siegelAction M W * M.C, hL, hR'⟩, rfl⟩

/-- Explicit inverse formula `(J̃(M, W))⁻¹ = M.A - siegelAction M W * M.C`. -/
theorem ringInverse_autJTilde_eq (M : SymplecticBlock2 B) {W : B} (hJ : IsUnit (M.autJ W)) :
    Ring.inverse (M.autJTilde W) = M.A - siegelAction M W * M.C := by
  have hR := siegelAction_mul_autJ M hJ
  have hL := M.autJTilde_mul_sub_eq_one hR (Ring.mul_inverse_cancel _ hJ)
  have hR' := M.sub_mul_autJTilde_eq_one hR
  let u : Bˣ := ⟨M.autJTilde W, M.A - siegelAction M W * M.C, hL, hR'⟩
  change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
  rw [Ring.inverse_unit]

/-- Explicit inverse formula `(J̃(M, W))⁻¹ = J̃(M⁻¹, M • W)`. -/
theorem ringInverse_autJTilde_eq_inv_autJTilde (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) :
    Ring.inverse (M.autJTilde W) = (M⁻¹).autJTilde (siegelAction M W) := by
  rw [ringInverse_autJTilde_eq M hJ, sub_mul_C_eq_inv_autJTilde]

/-- Identity action law `1 • W = W`. -/
theorem siegelAction_one (W : B) : siegelAction (1 : SymplecticBlock2 B) W = W := by
  unfold siegelAction
  have hJ : (1 : SymplecticBlock2 B).autJ W = 1 := by
    simp [symplecticGroupOne_eq, SymplecticBlock2.one, SymplecticBlock2.autJ]
  have hA : (1 : SymplecticBlock2 B).A * W + (1 : SymplecticBlock2 B).B₀ = W := by
    simp [symplecticGroupOne_eq, SymplecticBlock2.one]
  rw [hJ, hA, Ring.inverse_one, mul_one]

/-- Cocycle unit propagation: `J(M₁ * M₂, W)` is a unit whenever `J(M₂, W)` and
`J(M₁, M₂ • W)` are units. -/
theorem autJ_mul_isUnit (M₁ M₂ : SymplecticBlock2 B) {W : B}
    (hJ₂ : IsUnit (M₂.autJ W)) (hJ₁ : IsUnit (M₁.autJ (siegelAction M₂ W))) :
    IsUnit ((M₁ * M₂).autJ W) := by
  rw [symplecticGroupMul_eq, SymplecticBlock2.autJ_comp M₁ M₂ (siegelAction_mul_autJ M₂ hJ₂)]
  exact hJ₁.mul hJ₂

/-- Left group action law `M₁ • (M₂ • W) = (M₁ * M₂) • W`. -/
theorem siegelAction_mul (M₁ M₂ : SymplecticBlock2 B) {W : B}
    (hJ₂ : IsUnit (M₂.autJ W)) (hJ₁ : IsUnit (M₁.autJ (siegelAction M₂ W))) :
    siegelAction M₁ (siegelAction M₂ W) = siegelAction (M₁ * M₂) W := by
  have hJ12 : IsUnit ((M₁ * M₂).autJ W) := autJ_mul_isUnit M₁ M₂ hJ₂ hJ₁
  have hR1 : siegelAction M₁ (siegelAction M₂ W) * M₁.autJ (siegelAction M₂ W) =
      M₁.A * siegelAction M₂ W + M₁.B₀ :=
    siegelAction_mul_autJ M₁ hJ₁
  have hR2 : siegelAction M₂ W * M₂.autJ W = M₂.A * W + M₂.B₀ :=
    siegelAction_mul_autJ M₂ hJ₂
  have hmul : siegelAction M₁ (siegelAction M₂ W) * (M₁ * M₂).autJ W =
      (M₁ * M₂).A * W + (M₁ * M₂).B₀ := by
    rw [symplecticGroupMul_eq, SymplecticBlock2.autJ_comp M₁ M₂ hR2]
    calc siegelAction M₁ (siegelAction M₂ W) * (M₁.autJ (siegelAction M₂ W) * M₂.autJ W)
        = (siegelAction M₁ (siegelAction M₂ W) * M₁.autJ (siegelAction M₂ W)) * M₂.autJ W := by
            noncomm_ring
      _ = (M₁.A * siegelAction M₂ W + M₁.B₀) * M₂.autJ W := by rw [hR1]
      _ = M₁.A * (siegelAction M₂ W * M₂.autJ W) + M₁.B₀ * M₂.autJ W := by noncomm_ring
      _ = M₁.A * (M₂.A * W + M₂.B₀) + M₁.B₀ * (M₂.C * W + M₂.D) := by
            rw [hR2]; rfl
      _ = (M₁.A * M₂.A + M₁.B₀ * M₂.C) * W + (M₁.A * M₂.B₀ + M₁.B₀ * M₂.D) := by
            noncomm_ring
  calc siegelAction M₁ (siegelAction M₂ W)
      = (siegelAction M₁ (siegelAction M₂ W) * (M₁ * M₂).autJ W) *
          Ring.inverse ((M₁ * M₂).autJ W) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hJ12, mul_one]
    _ = ((M₁ * M₂).A * W + (M₁ * M₂).B₀) * Ring.inverse ((M₁ * M₂).autJ W) := by rw [hmul]
    _ = siegelAction (M₁ * M₂) W := rfl

/-- Imaginary skew-part congruence `J(M, W)⋆ (M • W - (M • W)⋆) J(M, W) = W - W⋆`. -/
theorem siegelAction_star_sub (M : SymplecticBlock2 B) {W : B} (hJ : IsUnit (M.autJ W)) :
    star (M.autJ W) * (siegelAction M W - star (siegelAction M W)) * M.autJ W =
      W - star W :=
  M.moebius_im_congruence (siegelAction_mul_autJ M hJ)

/-- Reactance shift action `T(B₀) • W = W + B₀`. -/
theorem siegelAction_reactanceShift (B₀ : B) (hB₀ : star B₀ = B₀) (W : B) :
    siegelAction (SymplecticBlock2.reactanceShift B₀ hB₀) W = W + B₀ := by
  unfold siegelAction
  have hJ : (SymplecticBlock2.reactanceShift B₀ hB₀).autJ W = 1 := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.reactanceShift]
  rw [hJ, Ring.inverse_one, mul_one]
  simp [SymplecticBlock2.reactanceShift]

/-- Gyrator inversion action `gyratorInv • W = -W⁻¹`. -/
theorem siegelAction_gyratorInv (W : B) :
    siegelAction (SymplecticBlock2.gyratorInv (B := B)) W = -Ring.inverse W := by
  unfold siegelAction
  have hJ : (SymplecticBlock2.gyratorInv (B := B)).autJ W = W := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv]
  rw [hJ]
  simp [SymplecticBlock2.gyratorInv]

/-- Inverse action law `M⁻¹ • (M • W) = W` when `J(M, W)` is a unit. -/
theorem siegelAction_inv (M : SymplecticBlock2 B) {W : B} (hJ : IsUnit (M.autJ W)) :
    siegelAction M⁻¹ (siegelAction M W) = W := by
  have hJinv : IsUnit ((M⁻¹).autJ (siegelAction M W)) := by
    have hL : (M⁻¹).autJ (siegelAction M W) * M.autJ W = 1 := by
      simp only [symplecticGroupInv_eq, SymplecticBlock2.inv, SymplecticBlock2.autJ]
      calc (-star M.C * siegelAction M W + star M.A) * M.autJ W
          = -star M.C * (siegelAction M W * M.autJ W) + star M.A * M.autJ W := by noncomm_ring
        _ = -star M.C * (M.A * W + M.B₀) + star M.A * (M.C * W + M.D) := by
              rw [siegelAction_mul_autJ M hJ]; rfl
        _ = (star M.A * M.C - star M.C * M.A) * W + (star M.A * M.D - star M.C * M.B₀) := by
              noncomm_ring
        _ = 0 * W + 1 := by rw [M.hAC, sub_self, M.hAD]
        _ = 1 := by noncomm_ring
    have hR : M.autJ W * (M⁻¹).autJ (siegelAction M W) = 1 := by
      have h1 : (M⁻¹).autJ (siegelAction M W) =
          Ring.inverse (M.autJ W) := by
        calc (M⁻¹).autJ (siegelAction M W)
            = (M⁻¹).autJ (siegelAction M W) * (M.autJ W * Ring.inverse (M.autJ W)) := by
                rw [Ring.mul_inverse_cancel _ hJ, mul_one]
          _ = ((M⁻¹).autJ (siegelAction M W) * M.autJ W) * Ring.inverse (M.autJ W) := by
                rw [← mul_assoc]
          _ = Ring.inverse (M.autJ W) := by rw [hL, one_mul]
      rw [h1, Ring.mul_inverse_cancel _ hJ]
    exact ⟨⟨(M⁻¹).autJ (siegelAction M W), M.autJ W, hL, hR⟩, rfl⟩
  rw [siegelAction_mul M⁻¹ M hJ hJinv, inv_mul_cancel, siegelAction_one]

end GroupAndAction

section HuaCrossRatio

variable {B : Type*} [Ring B] [StarRing B]

/-- Alternating-slot noncommutative Hua cross-ratio:
`CR(W₁, W₂, W₃, W₄) = (W₁ - W₂) (W₃ - W₂)⁻¹ (W₃ - W₄) (W₁ - W₄)⁻¹`. -/
noncomputable def huaCrossRatio (W₁ W₂ W₃ W₄ : B) : B :=
  (W₁ - W₂) * Ring.inverse (W₃ - W₂) * (W₃ - W₄) * Ring.inverse (W₁ - W₄)

/-- Automatic invertibility and explicit inverse of differences `M • X - M • Y`. -/
theorem siegelAction_sub_isUnit (M : SymplecticBlock2 B) {X Y : B}
    (hJX : IsUnit (M.autJ X)) (hJY : IsUnit (M.autJ Y)) (hXY : IsUnit (X - Y)) :
    IsUnit (siegelAction M X - siegelAction M Y) ∧
      Ring.inverse (siegelAction M X - siegelAction M Y) =
        M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X := by
  have hJTX := autJTilde_isUnit_of_autJ_isUnit M hJX
  have hdiff : M.autJTilde X * (siegelAction M X - siegelAction M Y) * M.autJ Y = X - Y :=
    M.moebius_sub_eq (autJTilde_mul_siegelAction M hJX) (siegelAction_mul_autJ M hJY)
  let cand : B := M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X
  have hL : cand * (siegelAction M X - siegelAction M Y) = 1 := by
    calc cand * (siegelAction M X - siegelAction M Y)
        = M.autJ Y * Ring.inverse (X - Y) *
            (M.autJTilde X * (siegelAction M X - siegelAction M Y) * M.autJ Y) *
            Ring.inverse (M.autJ Y) := by
            dsimp [cand]
            calc M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X *
                  (siegelAction M X - siegelAction M Y)
                = M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X *
                    (siegelAction M X - siegelAction M Y) *
                    (M.autJ Y * Ring.inverse (M.autJ Y)) := by
                    rw [Ring.mul_inverse_cancel _ hJY, mul_one]
              _ = M.autJ Y * Ring.inverse (X - Y) *
                    (M.autJTilde X * (siegelAction M X - siegelAction M Y) * M.autJ Y) *
                    Ring.inverse (M.autJ Y) := by noncomm_ring
      _ = M.autJ Y * (Ring.inverse (X - Y) * (X - Y)) * Ring.inverse (M.autJ Y) := by
            rw [hdiff]; noncomm_ring
      _ = M.autJ Y * Ring.inverse (M.autJ Y) := by
            rw [Ring.inverse_mul_cancel _ hXY, mul_one]
      _ = 1 := Ring.mul_inverse_cancel _ hJY
  have hR : (siegelAction M X - siegelAction M Y) * cand = 1 := by
    calc (siegelAction M X - siegelAction M Y) * cand
        = Ring.inverse (M.autJTilde X) *
            (M.autJTilde X * (siegelAction M X - siegelAction M Y) * M.autJ Y) *
            Ring.inverse (X - Y) * M.autJTilde X := by
            dsimp [cand]
            calc (siegelAction M X - siegelAction M Y) *
                  (M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X)
                = (Ring.inverse (M.autJTilde X) * M.autJTilde X) *
                    (siegelAction M X - siegelAction M Y) *
                    (M.autJ Y * Ring.inverse (X - Y) * M.autJTilde X) := by
                    rw [Ring.inverse_mul_cancel _ hJTX, one_mul]
              _ = Ring.inverse (M.autJTilde X) *
                    (M.autJTilde X * (siegelAction M X - siegelAction M Y) * M.autJ Y) *
                    Ring.inverse (X - Y) * M.autJTilde X := by noncomm_ring
      _ = Ring.inverse (M.autJTilde X) * ((X - Y) * Ring.inverse (X - Y)) * M.autJTilde X := by
            rw [hdiff]; noncomm_ring
      _ = Ring.inverse (M.autJTilde X) * M.autJTilde X := by
            rw [Ring.mul_inverse_cancel _ hXY, mul_one]
      _ = 1 := Ring.inverse_mul_cancel _ hJTX
  let u : Bˣ := ⟨siegelAction M X - siegelAction M Y, cand, hR, hL⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
  rw [Ring.inverse_unit]

/-- **Alternating-slot Hua noncommutative cross-ratio similarity invariance:**
`CR(M • W₁, M • W₂, M • W₃, M • W₄) = J̃(M, W₁)⁻¹ * CR(W₁, W₂, W₃, W₄) * J̃(M, W₁)`. -/
theorem huaCrossRatio_siegelAction (M : SymplecticBlock2 B) {W₁ W₂ W₃ W₄ : B}
    (hJ₁ : IsUnit (M.autJ W₁)) (hJ₂ : IsUnit (M.autJ W₂))
    (hJ₃ : IsUnit (M.autJ W₃)) (hJ₄ : IsUnit (M.autJ W₄))
    (h32 : IsUnit (W₃ - W₂)) (h14 : IsUnit (W₁ - W₄)) :
    huaCrossRatio (siegelAction M W₁) (siegelAction M W₂)
        (siegelAction M W₃) (siegelAction M W₄) =
      Ring.inverse (M.autJTilde W₁) * huaCrossRatio W₁ W₂ W₃ W₄ * M.autJTilde W₁ := by
  have hJT₁ : IsUnit (M.autJTilde W₁) := autJTilde_isUnit_of_autJ_isUnit M hJ₁
  have h32' := (siegelAction_sub_isUnit M hJ₃ hJ₂ h32).2
  have h14' := (siegelAction_sub_isUnit M hJ₁ hJ₄ h14).2
  have h12 : M.autJTilde W₁ * (siegelAction M W₁ - siegelAction M W₂) * M.autJ W₂ =
      W₁ - W₂ :=
    M.moebius_sub_eq (autJTilde_mul_siegelAction M hJ₁) (siegelAction_mul_autJ M hJ₂)
  have h34 : M.autJTilde W₃ * (siegelAction M W₃ - siegelAction M W₄) * M.autJ W₄ =
      W₃ - W₄ :=
    M.moebius_sub_eq (autJTilde_mul_siegelAction M hJ₃) (siegelAction_mul_autJ M hJ₄)
  have hinter := SymplecticBlock2.crossRatio_intertwine
    (invD32 := Ring.inverse (W₃ - W₂)) (invD14 := Ring.inverse (W₁ - W₄)) h12 h34
  unfold huaCrossRatio
  rw [h32', h14']
  calc (siegelAction M W₁ - siegelAction M W₂) *
        (M.autJ W₂ * Ring.inverse (W₃ - W₂) * M.autJTilde W₃) *
        (siegelAction M W₃ - siegelAction M W₄) *
        (M.autJ W₄ * Ring.inverse (W₁ - W₄) * M.autJTilde W₁)
      = (Ring.inverse (M.autJTilde W₁) * M.autJTilde W₁) *
          ((siegelAction M W₁ - siegelAction M W₂) *
            (M.autJ W₂ * Ring.inverse (W₃ - W₂) * M.autJTilde W₃) *
            (siegelAction M W₃ - siegelAction M W₄) *
            (M.autJ W₄ * Ring.inverse (W₁ - W₄) * M.autJTilde W₁)) := by
          rw [Ring.inverse_mul_cancel _ hJT₁, one_mul]
    _ = Ring.inverse (M.autJTilde W₁) *
          (M.autJTilde W₁ *
            ((siegelAction M W₁ - siegelAction M W₂) *
              (M.autJ W₂ * Ring.inverse (W₃ - W₂) * M.autJTilde W₃) *
              (siegelAction M W₃ - siegelAction M W₄) *
              (M.autJ W₄ * Ring.inverse (W₁ - W₄) * M.autJTilde W₁))) := by
          rw [mul_assoc]
    _ = Ring.inverse (M.autJTilde W₁) *
          ((W₁ - W₂) * Ring.inverse (W₃ - W₂) * (W₃ - W₄) * Ring.inverse (W₁ - W₄) *
            M.autJTilde W₁) := by rw [hinter]
    _ = Ring.inverse (M.autJTilde W₁) *
          ((W₁ - W₂) * Ring.inverse (W₃ - W₂) * (W₃ - W₄) * Ring.inverse (W₁ - W₄)) *
          M.autJTilde W₁ := by noncomm_ring

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`:
under `gyratorInv`, `huaCrossRatio` undergoes strict similarity conjugation
`J̃₁⁻¹ * CR * J̃₁ ≠ CR`. -/
theorem huaCrossRatio_noncomm_witness :
    let M : SymplecticBlock2 (Matrix (Fin 2) (Fin 2) ℂ) := SymplecticBlock2.gyratorInv
    let W₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 2]
    let W₂ : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 5]
    let W₃ : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 6]
    let W₄ : Matrix (Fin 2) (Fin 2) ℂ := !![4, 0; 0, 4]
    IsUnit (M.autJ W₁) ∧ IsUnit (M.autJ W₂) ∧ IsUnit (M.autJ W₃) ∧ IsUnit (M.autJ W₄) ∧
      IsUnit (W₃ - W₂) ∧ IsUnit (W₁ - W₄) ∧
      huaCrossRatio (siegelAction M W₁) (siegelAction M W₂)
          (siegelAction M W₃) (siegelAction M W₄) ≠
        huaCrossRatio W₁ W₂ W₃ W₄ := by
  intro M W₁ W₂ W₃ W₄
  have unit2x2 (a b d ai bi di : ℂ) (ha : a * ai = 1) (ha' : ai * a = 1)
      (hd : d * di = 1) (hd' : di * d = 1) (hbi : a * bi + b * di = 0)
      (hbi' : ai * b + bi * d = 0) :
      IsUnit (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℂ) ∧
        Ring.inverse (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![ai, bi; 0, di] := by
    let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      { val := !![a, b; 0, d]
        inv := !![ai, bi; 0, di]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd, hbi]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha', hd', hbi'] }
    refine ⟨⟨u, rfl⟩, ?_⟩
    change Ring.inverse (u : Matrix (Fin 2) (Fin 2) ℂ) = (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    rw [Ring.inverse_unit]
  have hJ₁_info := unit2x2 1 1 2 1 (-1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ₂_info := unit2x2 2 0 5 (1 / 2) 0 (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ₃_info := unit2x2 3 0 6 (1 / 3) 0 (1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ₄_info := unit2x2 4 0 4 (1 / 4) 0 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hW32_eq : W₃ - W₂ = !![1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₃, W₂] <;> norm_num
  have hW14_eq : W₁ - W₄ = !![-3, 1; 0, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₁, W₄] <;> norm_num
  have h32_info := unit2x2 1 0 1 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14_info := unit2x2 (-3) 1 (-2) (-1 / 3) (-1 / 6) (-1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ₁ : IsUnit (M.autJ W₁) := by
    simpa [M, SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv] using hJ₁_info.1
  have hJ₂ : IsUnit (M.autJ W₂) := by
    simpa [M, SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv] using hJ₂_info.1
  have hJ₃ : IsUnit (M.autJ W₃) := by
    simpa [M, SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv] using hJ₃_info.1
  have hJ₄ : IsUnit (M.autJ W₄) := by
    simpa [M, SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv] using hJ₄_info.1
  have h32 : IsUnit (W₃ - W₂) := by simpa [hW32_eq] using h32_info.1
  have h14 : IsUnit (W₁ - W₄) := by simpa [hW14_eq] using h14_info.1
  refine ⟨hJ₁, hJ₂, hJ₃, hJ₄, h32, h14, ?_⟩
  rw [huaCrossRatio_siegelAction M hJ₁ hJ₂ hJ₃ hJ₄ h32 h14]
  have hJT₁_eq : M.autJTilde W₁ = W₁ := by
    simp [M, SymplecticBlock2.autJTilde, SymplecticBlock2.gyratorInv]
  have hJT₁_inv : Ring.inverse (M.autJTilde W₁) = !![1, -1 / 2; 0, 1 / 2] := by
    rw [hJT₁_eq]
    exact hJ₁_info.2
  have hCR : huaCrossRatio W₁ W₂ W₃ W₄ = !![(-1 / 3 : ℂ), (-7 / 6 : ℂ); 0, (3 : ℂ)] := by
    unfold huaCrossRatio
    rw [hW32_eq, h32_info.2, hW14_eq, h14_info.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₁, W₂, W₃, W₄] <;> norm_num
  rw [hJT₁_inv, hJT₁_eq, hCR]
  intro heq
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) heq
  simp [W₁] at h01
  have h0 : ((0 : ℕ) : ℂ) = ((27 : ℕ) : ℂ) := by
    calc ((0 : ℕ) : ℂ)
        = 6 * (-1 / 3 + (-7 / 6 + -1 / 2 * 3) * 2) + 34 := by simp; ring
      _ = 6 * (-7 / 6) + 34 := congrArg (fun z : ℂ => 6 * z + 34) h01
      _ = ((27 : ℕ) : ℂ) := by simp; ring
  exact absurd (Nat.cast_injective h0) (by decide)

end HuaCrossRatio

section NoncommSchwarzian

variable {B : Type*} [Ring B]

/-- Noncommutative 3-jet `(val, d1, d2, d3)` over a ring `B`, representing a 1-parameter
truncated jet `val + ε d1 + (ε²/2!) d2 + (ε³/3!) d3` modulo `ε⁴`. -/
@[ext]
structure NoncommDiffJet3 (B : Type*) where
  val : B
  d1  : B
  d2  : B
  d3  : B

namespace NoncommDiffJet3

/-- Constant 3-jet `c ↦ (c, 0, 0, 0)`. -/
def const (c : B) : NoncommDiffJet3 B := ⟨c, 0, 0, 0⟩

/-- Pointwise addition of 3-jets. -/
def add (f g : NoncommDiffJet3 B) : NoncommDiffJet3 B :=
  ⟨f.val + g.val, f.d1 + g.d1, f.d2 + g.d2, f.d3 + g.d3⟩

/-- Pointwise negation of 3-jets. -/
def neg (f : NoncommDiffJet3 B) : NoncommDiffJet3 B :=
  ⟨-f.val, -f.d1, -f.d2, -f.d3⟩

/-- Pointwise subtraction of 3-jets. -/
def sub (f g : NoncommDiffJet3 B) : NoncommDiffJet3 B :=
  ⟨f.val - g.val, f.d1 - g.d1, f.d2 - g.d2, f.d3 - g.d3⟩

/-- Leibniz product of noncommutative 3-jets:
`(f g)' = f' g + f g'`, `(f g)'' = f'' g + 2 f' g' + f g''`,
`(f g)''' = f''' g + 3 f'' g' + 3 f' g'' + f g'''`. -/
def mul (f g : NoncommDiffJet3 B) : NoncommDiffJet3 B where
  val := f.val * g.val
  d1  := f.d1 * g.val + f.val * g.d1
  d2  := f.d2 * g.val + 2 * (f.d1 * g.d1) + f.val * g.d2
  d3  := f.d3 * g.val + 3 * (f.d2 * g.d1) + 3 * (f.d1 * g.d2) + f.val * g.d3

instance : Zero (NoncommDiffJet3 B) := ⟨const 0⟩
instance : One (NoncommDiffJet3 B) := ⟨const 1⟩
instance : Add (NoncommDiffJet3 B) := ⟨add⟩
instance : Neg (NoncommDiffJet3 B) := ⟨neg⟩
instance : Sub (NoncommDiffJet3 B) := ⟨sub⟩
instance : Mul (NoncommDiffJet3 B) := ⟨mul⟩

@[simp] lemma zero_val : (0 : NoncommDiffJet3 B).val = 0 := rfl
@[simp] lemma zero_d1 : (0 : NoncommDiffJet3 B).d1 = 0 := rfl
@[simp] lemma zero_d2 : (0 : NoncommDiffJet3 B).d2 = 0 := rfl
@[simp] lemma zero_d3 : (0 : NoncommDiffJet3 B).d3 = 0 := rfl

@[simp] lemma one_val : (1 : NoncommDiffJet3 B).val = 1 := rfl
@[simp] lemma one_d1 : (1 : NoncommDiffJet3 B).d1 = 0 := rfl
@[simp] lemma one_d2 : (1 : NoncommDiffJet3 B).d2 = 0 := rfl
@[simp] lemma one_d3 : (1 : NoncommDiffJet3 B).d3 = 0 := rfl

@[simp] lemma const_val (c : B) : (const c).val = c := rfl
@[simp] lemma const_d1 (c : B) : (const c).d1 = 0 := rfl
@[simp] lemma const_d2 (c : B) : (const c).d2 = 0 := rfl
@[simp] lemma const_d3 (c : B) : (const c).d3 = 0 := rfl

@[simp] lemma add_val (f g : NoncommDiffJet3 B) : (f + g).val = f.val + g.val := rfl
@[simp] lemma add_d1 (f g : NoncommDiffJet3 B) : (f + g).d1 = f.d1 + g.d1 := rfl
@[simp] lemma add_d2 (f g : NoncommDiffJet3 B) : (f + g).d2 = f.d2 + g.d2 := rfl
@[simp] lemma add_d3 (f g : NoncommDiffJet3 B) : (f + g).d3 = f.d3 + g.d3 := rfl

@[simp] lemma sub_val (f g : NoncommDiffJet3 B) : (f - g).val = f.val - g.val := rfl
@[simp] lemma sub_d1 (f g : NoncommDiffJet3 B) : (f - g).d1 = f.d1 - g.d1 := rfl
@[simp] lemma sub_d2 (f g : NoncommDiffJet3 B) : (f - g).d2 = f.d2 - g.d2 := rfl
@[simp] lemma sub_d3 (f g : NoncommDiffJet3 B) : (f - g).d3 = f.d3 - g.d3 := rfl

@[simp] lemma neg_val (f : NoncommDiffJet3 B) : (-f).val = -f.val := rfl
@[simp] lemma neg_d1 (f : NoncommDiffJet3 B) : (-f).d1 = -f.d1 := rfl
@[simp] lemma neg_d2 (f : NoncommDiffJet3 B) : (-f).d2 = -f.d2 := rfl
@[simp] lemma neg_d3 (f : NoncommDiffJet3 B) : (-f).d3 = -f.d3 := rfl

@[simp] lemma mul_val (f g : NoncommDiffJet3 B) : (f * g).val = f.val * g.val := rfl
@[simp] lemma mul_d1 (f g : NoncommDiffJet3 B) :
    (f * g).d1 = f.d1 * g.val + f.val * g.d1 := rfl
@[simp] lemma mul_d2 (f g : NoncommDiffJet3 B) :
    (f * g).d2 = f.d2 * g.val + 2 * (f.d1 * g.d1) + f.val * g.d2 := rfl
@[simp] lemma mul_d3 (f g : NoncommDiffJet3 B) :
    (f * g).d3 = f.d3 * g.val + 3 * (f.d2 * g.d1) + 3 * (f.d1 * g.d2) + f.val * g.d3 := rfl

@[simp] lemma const_add (a b : B) : const a + const b = const (a + b) := by
  ext <;> simp

@[simp] lemma const_mul (a b : B) : const a * const b = const (a * b) := by
  ext <;> simp

instance : Ring (NoncommDiffJet3 B) where
  nsmul n f := ⟨n • f.val, n • f.d1, n • f.d2, n • f.d3⟩
  zsmul z f := ⟨z • f.val, z • f.d1, z • f.d2, z • f.d3⟩
  add_assoc f g h := by ext <;> simp [add_assoc]
  zero_add f := by ext <;> simp
  add_zero f := by ext <;> simp
  neg_add_cancel f := by ext <;> simp
  add_comm f g := by ext <;> simp [add_comm]
  sub_eq_add_neg f g := by ext <;> simp [sub_eq_add_neg]
  nsmul_zero f := by ext <;> change 0 • _ = 0 <;> simp
  nsmul_succ n f := by ext <;> change (n + 1) • _ = n • _ + _ <;> (simp; noncomm_ring)
  zsmul_zero' f := by ext <;> change (0 : ℤ) • _ = 0 <;> simp
  zsmul_succ' n f := by
    ext <;> change ((n : ℤ) + 1) • _ = (n : ℤ) • _ + _ <;> simp [add_mul]
  zsmul_neg' n f := by
    ext <;> change (Int.negSucc n) • _ = -(((n : ℤ) + 1) • _) <;>
      (simp [Int.negSucc_eq]; noncomm_ring)
  mul_assoc f g h := by ext <;> simp <;> noncomm_ring
  one_mul f := by ext <;> simp
  mul_one f := by ext <;> simp
  zero_mul f := by ext <;> simp
  mul_zero f := by ext <;> simp
  left_distrib f g h := by ext <;> simp <;> noncomm_ring
  right_distrib f g h := by ext <;> simp <;> noncomm_ring

/-- Explicit 3-jet inverse `inv f` satisfying `f * inv f = 1` and `inv f * f = 1` whenever
`IsUnit f.val`. -/
noncomputable def inv (f : NoncommDiffJet3 B) : NoncommDiffJet3 B :=
  let u := Ring.inverse f.val
  let g1 := -u * f.d1 * u
  let g2 := -u * (f.d2 * u + 2 * (f.d1 * g1))
  let g3 := -u * (f.d3 * u + 3 * (f.d2 * g1) + 3 * (f.d1 * g2))
  ⟨u, g1, g2, g3⟩

theorem mul_inv_of_isUnit {f : NoncommDiffJet3 B} (hf : IsUnit f.val) :
    f * inv f = 1 := by
  have hR : f.val * Ring.inverse f.val = 1 := Ring.mul_inverse_cancel _ hf
  ext <;> dsimp [inv]
  · exact hR
  · calc f.d1 * Ring.inverse f.val + f.val * (-Ring.inverse f.val * f.d1 * Ring.inverse f.val)
        = f.d1 * Ring.inverse f.val -
            (f.val * Ring.inverse f.val) * f.d1 * Ring.inverse f.val := by noncomm_ring
      _ = 0 := by rw [hR]; noncomm_ring
  · set u := Ring.inverse f.val
    set g1 := -u * f.d1 * u
    calc f.d2 * u + 2 * (f.d1 * g1) + f.val * (-u * (f.d2 * u + 2 * (f.d1 * g1)))
        = f.d2 * u + 2 * (f.d1 * g1) - (f.val * u) * (f.d2 * u + 2 * (f.d1 * g1)) := by
            noncomm_ring
      _ = 0 := by rw [hR]; noncomm_ring
  · set u := Ring.inverse f.val
    set g1 := -u * f.d1 * u
    set g2 := -u * (f.d2 * u + 2 * (f.d1 * g1))
    calc f.d3 * u + 3 * (f.d2 * g1) + 3 * (f.d1 * g2) +
          f.val * (-u * (f.d3 * u + 3 * (f.d2 * g1) + 3 * (f.d1 * g2)))
        = f.d3 * u + 3 * (f.d2 * g1) + 3 * (f.d1 * g2) -
            (f.val * u) * (f.d3 * u + 3 * (f.d2 * g1) + 3 * (f.d1 * g2)) := by noncomm_ring
      _ = 0 := by rw [hR]; noncomm_ring

theorem inv_mul_of_isUnit {f : NoncommDiffJet3 B} (hf : IsUnit f.val) :
    inv f * f = 1 := by
  have hmul : f * inv f = 1 := mul_inv_of_isUnit hf
  have hL : Ring.inverse f.val * f.val = 1 := Ring.inverse_mul_cancel _ hf
  have hR : f.val * Ring.inverse f.val = 1 := Ring.mul_inverse_cancel _ hf
  have h_inv_val : IsUnit (inv f).val := by
    refine ⟨⟨(inv f).val, f.val, hL, hR⟩, rfl⟩
  have h2 : inv f * inv (inv f) = 1 := mul_inv_of_isUnit h_inv_val
  calc inv f * f = inv f * f * (inv f * inv (inv f)) := by rw [h2, mul_one]
    _ = inv f * (f * inv f) * inv (inv f) := by noncomm_ring
    _ = inv f * inv (inv f) := by rw [hmul, mul_one]
    _ = 1 := h2

/-- Noncommutative pre-Schwarzian `Γ(W) = W'' (W')⁻¹`. -/
noncomputable def preSchwarzian (j : NoncommDiffJet3 B) : B :=
  j.d2 * Ring.inverse j.d1

/-- Integer-cleared noncommutative operator Schwarzian derivative
`S₂(W) = 2 • (W''' W'⁻¹) - 3 • (W'' W'⁻¹)²`, valid over any `[Ring B]`. -/
noncomputable def schwarzian2 (j : NoncommDiffJet3 B) : B :=
  (2 : ℤ) • (j.d3 * Ring.inverse j.d1) - (3 : ℤ) • ((j.d2 * Ring.inverse j.d1) ^ 2)

/-- Rational noncommutative operator Schwarzian derivative
`S_nc(W) = W''' W'⁻¹ - (3/2) • (W'' W'⁻¹)²` over `[Algebra ℚ B]`. -/
noncomputable def schwarzianNC [Algebra ℚ B] (j : NoncommDiffJet3 B) : B :=
  j.d3 * Ring.inverse j.d1 - (3 / 2 : ℚ) • ((j.d2 * Ring.inverse j.d1) ^ 2)

/-- Relation `2 • S_nc(W) = S₂(W)` over `[Algebra ℚ B]`. -/
theorem two_nsmul_schwarzianNC [Algebra ℚ B] (j : NoncommDiffJet3 B) :
    (2 : ℕ) • schwarzianNC j = schwarzian2 j := by
  unfold schwarzianNC schwarzian2
  have h2x : ∀ x : B, (2 : ℕ) • x = (2 : ℤ) • x := fun x => by
    rw [two_nsmul, two_zsmul]
  have h32 : (2 : ℕ) • ((3 / 2 : ℚ) • ((j.d2 * Ring.inverse j.d1) ^ 2)) =
      (3 : ℤ) • ((j.d2 * Ring.inverse j.d1) ^ 2) := by
    set y := (j.d2 * Ring.inverse j.d1) ^ 2
    calc (2 : ℕ) • ((3 / 2 : ℚ) • y)
        = (3 / 2 : ℚ) • y + (3 / 2 : ℚ) • y := two_nsmul _
      _ = ((3 / 2 + 3 / 2 : ℚ)) • y := (add_smul _ _ _).symm
      _ = (1 + 1 + 1 : ℚ) • y := by congr 1; norm_num
      _ = y + y + y := by simp [add_smul]
      _ = (2 + 1 : ℤ) • y := by rw [add_zsmul, two_zsmul, one_zsmul]
      _ = (3 : ℤ) • y := by norm_num
  rw [smul_sub, h2x, h32]

/-- Vanishing of `schwarzian2` when `j.d2 = 0` and `j.d3 = 0`. -/
theorem schwarzian2_of_d2_d3_zero {j : NoncommDiffJet3 B}
    (h2 : j.d2 = 0) (h3 : j.d3 = 0) : schwarzian2 j = 0 := by
  simp [schwarzian2, h2, h3]

/-- Vanishing of `schwarzianNC` when `j.d2 = 0` and `j.d3 = 0`. -/
theorem schwarzianNC_of_d2_d3_zero [Algebra ℚ B] {j : NoncommDiffJet3 B}
    (h2 : j.d2 = 0) (h3 : j.d3 = 0) : schwarzianNC j = 0 := by
  simp [schwarzianNC, h2, h3]

/-- Affine 3-jet map `W ↦ A * W + B₀`. -/
def affineJet (A B₀ : B) (W : NoncommDiffJet3 B) : NoncommDiffJet3 B :=
  const A * W + const B₀

/-- Affine maps vanish under `schwarzian2` when `W.d2 = 0` and `W.d3 = 0`. -/
theorem schwarzian2_affine_eq_zero (A B₀ : B) {W : NoncommDiffJet3 B}
    (h2 : W.d2 = 0) (h3 : W.d3 = 0) :
    schwarzian2 (affineJet A B₀ W) = 0 := by
  apply schwarzian2_of_d2_d3_zero
  · simp [affineJet, h2]
  · simp [affineJet, h3]

/-- Affine maps vanish under `schwarzianNC` when `W.d2 = 0` and `W.d3 = 0`. -/
theorem schwarzianNC_affine_eq_zero [Algebra ℚ B] (A B₀ : B) {W : NoncommDiffJet3 B}
    (h2 : W.d2 = 0) (h3 : W.d3 = 0) :
    schwarzianNC (affineJet A B₀ W) = 0 := by
  apply schwarzianNC_of_d2_d3_zero
  · simp [affineJet, h2]
  · simp [affineJet, h3]

/-- Scalar/central reparametrization of a 3-jet `W` by a `ℚ`-jet `φ`:
`(W ∘ φ)' = φ' • W'`, `(W ∘ φ)'' = (φ')² • W'' + φ'' • W'`,
`(W ∘ φ)''' = (φ')³ • W''' + (3 φ' φ'') • W'' + φ''' • W'`. -/
def reparamJet [Algebra ℚ B] (W : NoncommDiffJet3 B) (φ : NoncommDiffJet3 ℚ) :
    NoncommDiffJet3 B where
  val := W.val
  d1  := φ.d1 • W.d1
  d2  := (φ.d1 ^ 2) • W.d2 + φ.d2 • W.d1
  d3  := (φ.d1 ^ 3) • W.d3 + (3 * φ.d1 * φ.d2) • W.d2 + φ.d3 • W.d1

/-- **Noncommutative Schwarzian Reparametrization Chain Rule:**
`S_nc(W ∘ φ) = (φ')² • S_nc(W) + S_nc(φ) • 1` when `φ' ≠ 0` and `IsUnit W.d1`. -/
theorem schwarzianNC_comp [Algebra ℚ B] (W : NoncommDiffJet3 B) (φ : NoncommDiffJet3 ℚ)
    (hW1 : IsUnit W.d1) (hφ1 : φ.d1 ≠ 0) :
    schwarzianNC (reparamJet W φ) =
      (φ.d1 ^ 2) • schwarzianNC W + (schwarzianNC φ) • (1 : B) := by
  have hφ1_unit : IsUnit φ.d1 := isUnit_iff_ne_zero.mpr hφ1
  have hinv_comp : Ring.inverse ((reparamJet W φ).d1) = (φ.d1⁻¹) • Ring.inverse W.d1 := by
    let u : Bˣ :=
      { val := φ.d1 • W.d1
        inv := (φ.d1⁻¹) • Ring.inverse W.d1
        val_inv := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hφ1, Ring.mul_inverse_cancel _ hW1, one_smul]
        inv_val := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hφ1, Ring.inverse_mul_cancel _ hW1, one_smul] }
    change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
    rw [Ring.inverse_unit]
  have hG : (reparamJet W φ).d2 * Ring.inverse ((reparamJet W φ).d1) =
      φ.d1 • (W.d2 * Ring.inverse W.d1) + (φ.d2 * φ.d1⁻¹) • (1 : B) := by
    rw [hinv_comp]
    dsimp [reparamJet]
    rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, Ring.mul_inverse_cancel _ hW1,
      sq, mul_assoc, mul_inv_cancel₀ hφ1, mul_one]
  have hD3 : (reparamJet W φ).d3 * Ring.inverse ((reparamJet W φ).d1) =
      (φ.d1 ^ 2) • (W.d3 * Ring.inverse W.d1) +
        (3 * φ.d2) • (W.d2 * Ring.inverse W.d1) + (φ.d3 * φ.d1⁻¹) • (1 : B) := by
    rw [hinv_comp]
    dsimp [reparamJet]
    rw [add_mul, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      Ring.mul_inverse_cancel _ hW1]
    have hc1 : φ.d1 ^ 3 * φ.d1⁻¹ = φ.d1 ^ 2 := by field_simp [hφ1]
    have hc2 : 3 * φ.d1 * φ.d2 * φ.d1⁻¹ = 3 * φ.d2 := by field_simp [hφ1]
    rw [hc1, hc2]
  have hG2 : ((reparamJet W φ).d2 * Ring.inverse ((reparamJet W φ).d1)) ^ 2 =
      (φ.d1 ^ 2) • ((W.d2 * Ring.inverse W.d1) ^ 2) +
        (2 * φ.d2) • (W.d2 * Ring.inverse W.d1) +
        ((φ.d2 * φ.d1⁻¹) ^ 2) • (1 : B) := by
    rw [hG, sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one]
    have hcross : (φ.d1 * (φ.d2 * φ.d1⁻¹)) • (W.d2 * Ring.inverse W.d1) +
        (φ.d2 * φ.d1⁻¹ * φ.d1) • (W.d2 * Ring.inverse W.d1) =
        (2 * φ.d2) • (W.d2 * Ring.inverse W.d1) := by
      have hk1 : φ.d1 * (φ.d2 * φ.d1⁻¹) = φ.d2 := by field_simp [hφ1]
      have hk2 : φ.d2 * φ.d1⁻¹ * φ.d1 = φ.d2 := by field_simp [hφ1]
      rw [hk1, hk2, ← add_smul]
      congr 1; ring
    have hsq0 : φ.d1 * φ.d1 = φ.d1 ^ 2 := (sq _).symm
    have hsq1 : (W.d2 * Ring.inverse W.d1) * (W.d2 * Ring.inverse W.d1) =
        (W.d2 * Ring.inverse W.d1) ^ 2 := (sq _).symm
    have hsq2 : (φ.d2 * φ.d1⁻¹) * (φ.d2 * φ.d1⁻¹) = (φ.d2 * φ.d1⁻¹) ^ 2 := (sq _).symm
    have h11 : (1 : B) * 1 = 1 := one_mul 1
    rw [hsq0, hsq1, hsq2, h11, add_assoc,
      ← add_assoc ((φ.d1 * (φ.d2 * φ.d1⁻¹)) • (W.d2 * Ring.inverse W.d1)),
      hcross, ← add_assoc]
  have hqinv : Ring.inverse φ.d1 = φ.d1⁻¹ := by
    calc Ring.inverse φ.d1 = Ring.inverse φ.d1 * (φ.d1 * φ.d1⁻¹) := by
          rw [mul_inv_cancel₀ hφ1, mul_one]
      _ = (Ring.inverse φ.d1 * φ.d1) * φ.d1⁻¹ := by rw [← mul_assoc]
      _ = φ.d1⁻¹ := by rw [Ring.inverse_mul_cancel _ hφ1_unit, one_mul]
  unfold schwarzianNC
  rw [hD3, hG2, hqinv]
  have h32_cancel : (3 / 2 : ℚ) • ((2 * φ.d2) • (W.d2 * Ring.inverse W.d1)) =
      (3 * φ.d2) • (W.d2 * Ring.inverse W.d1) := by
    rw [smul_smul]; congr 1; ring
  rw [smul_add, smul_add, h32_cancel, smul_smul ((3 / 2 : ℚ)) (φ.d1 ^ 2),
    mul_comm (3 / 2 : ℚ) (φ.d1 ^ 2), ← smul_smul (φ.d1 ^ 2) (3 / 2 : ℚ),
    smul_smul (3 / 2 : ℚ) ((φ.d2 * φ.d1⁻¹) ^ 2)]
  rw [smul_sub, sub_smul]
  abel

/-- Recovery of `SymplecticBlock2.schwarzian2_gyrator_conj` from the 3-jet formulation:
when `j.d3 * j.d1⁻¹ = dΓ + Γ * Γ`, `schwarzian2 j = 2 • dΓ - Γ * Γ`. -/
theorem schwarzian2_eq_preSchwarzian_formula {j : NoncommDiffJet3 B} {dΓ : B}
    (hdΓ : j.d3 * Ring.inverse j.d1 = dΓ + preSchwarzian j ^ 2) :
    schwarzian2 j = (2 : ℤ) • dΓ - preSchwarzian j * preSchwarzian j := by
  unfold schwarzian2 preSchwarzian at *
  rw [hdΓ]
  have h2_zsmul : ∀ y : B, (2 : ℤ) • y = y + y := two_zsmul
  have h3 : (3 : ℤ) • (j.d2 * Ring.inverse j.d1) ^ 2 =
      (j.d2 * Ring.inverse j.d1) ^ 2 + (j.d2 * Ring.inverse j.d1) ^ 2 +
        (j.d2 * Ring.inverse j.d1) ^ 2 := by
    calc (3 : ℤ) • (j.d2 * Ring.inverse j.d1) ^ 2
        = (2 + 1 : ℤ) • (j.d2 * Ring.inverse j.d1) ^ 2 := by norm_num
      _ = (2 : ℤ) • (j.d2 * Ring.inverse j.d1) ^ 2 +
            (1 : ℤ) • (j.d2 * Ring.inverse j.d1) ^ 2 := add_zsmul _ 2 1
      _ = _ := by rw [h2_zsmul, one_zsmul]
  rw [h3, h2_zsmul, h2_zsmul, sq]
  noncomm_ring

/-- Left-logarithmic noncommutative pre-Schwarzian `P(W) = (W')⁻¹ W''`. -/
noncomputable def leftPreSchwarzian (j : NoncommDiffJet3 B) : B :=
  Ring.inverse j.d1 * j.d2

/-- Integer-cleared left-logarithmic noncommutative operator Schwarzian derivative
`S₂^L(W) = 2 • (W'⁻¹ W''') - 3 • (W'⁻¹ W'')²`, valid over any `[Ring B]`. -/
noncomputable def leftSchwarzian2 (j : NoncommDiffJet3 B) : B :=
  (2 : ℤ) • (Ring.inverse j.d1 * j.d3) - (3 : ℤ) • ((Ring.inverse j.d1 * j.d2) ^ 2)

/-- Rational left-logarithmic noncommutative operator Schwarzian derivative
`S_nc^L(W) = W'⁻¹ W''' - (3/2) • (W'⁻¹ W'')²` over `[Algebra ℚ B]`. -/
noncomputable def leftSchwarzianNC [Algebra ℚ B] (j : NoncommDiffJet3 B) : B :=
  Ring.inverse j.d1 * j.d3 - (3 / 2 : ℚ) • ((Ring.inverse j.d1 * j.d2) ^ 2)

/-- Relation `2 • S_nc^L(W) = S₂^L(W)` over `[Algebra ℚ B]`. -/
theorem two_nsmul_leftSchwarzianNC [Algebra ℚ B] (j : NoncommDiffJet3 B) :
    (2 : ℕ) • leftSchwarzianNC j = leftSchwarzian2 j := by
  unfold leftSchwarzianNC leftSchwarzian2
  have h2x : ∀ x : B, (2 : ℕ) • x = (2 : ℤ) • x := fun x => by
    rw [two_nsmul, two_zsmul]
  have h32 : (2 : ℕ) • ((3 / 2 : ℚ) • ((Ring.inverse j.d1 * j.d2) ^ 2)) =
      (3 : ℤ) • ((Ring.inverse j.d1 * j.d2) ^ 2) := by
    set y := (Ring.inverse j.d1 * j.d2) ^ 2
    calc (2 : ℕ) • ((3 / 2 : ℚ) • y)
        = (3 / 2 : ℚ) • y + (3 / 2 : ℚ) • y := two_nsmul _
      _ = ((3 / 2 + 3 / 2 : ℚ)) • y := (add_smul _ _ _).symm
      _ = (1 + 1 + 1 : ℚ) • y := by congr 1; norm_num
      _ = y + y + y := by simp [add_smul]
      _ = (2 + 1 : ℤ) • y := by rw [add_zsmul, two_zsmul, one_zsmul]
      _ = (3 : ℤ) • y := by norm_num
  rw [smul_sub, h2x, h32]

/-- Vanishing of `leftSchwarzian2` when `j.d2 = 0` and `j.d3 = 0`. -/
theorem leftSchwarzian2_of_d2_d3_zero {j : NoncommDiffJet3 B}
    (h2 : j.d2 = 0) (h3 : j.d3 = 0) : leftSchwarzian2 j = 0 := by
  simp [leftSchwarzian2, h2, h3]

/-- Vanishing of `leftSchwarzianNC` when `j.d2 = 0` and `j.d3 = 0`. -/
theorem leftSchwarzianNC_of_d2_d3_zero [Algebra ℚ B] {j : NoncommDiffJet3 B}
    (h2 : j.d2 = 0) (h3 : j.d3 = 0) : leftSchwarzianNC j = 0 := by
  simp [leftSchwarzianNC, h2, h3]

/-- Affine maps vanish under `leftSchwarzian2` when `W.d2 = 0` and `W.d3 = 0`. -/
theorem leftSchwarzian2_affine_eq_zero (A B₀ : B) {W : NoncommDiffJet3 B}
    (h2 : W.d2 = 0) (h3 : W.d3 = 0) :
    leftSchwarzian2 (affineJet A B₀ W) = 0 := by
  apply leftSchwarzian2_of_d2_d3_zero <;> simp [affineJet, h2, h3]

/-- Affine maps vanish under `leftSchwarzianNC` when `W.d2 = 0` and `W.d3 = 0`. -/
theorem leftSchwarzianNC_affine_eq_zero [Algebra ℚ B] (A B₀ : B) {W : NoncommDiffJet3 B}
    (h2 : W.d2 = 0) (h3 : W.d3 = 0) :
    leftSchwarzianNC (affineJet A B₀ W) = 0 := by
  apply leftSchwarzianNC_of_d2_d3_zero <;> simp [affineJet, h2, h3]

/-- **Left-Logarithmic Noncommutative Schwarzian Reparametrization Chain Rule:**
`S_nc^L(W ∘ φ) = (φ')² • S_nc^L(W) + S_nc(φ) • 1` when `φ' ≠ 0` and `IsUnit W.d1`. -/
theorem leftSchwarzianNC_comp [Algebra ℚ B] (W : NoncommDiffJet3 B) (φ : NoncommDiffJet3 ℚ)
    (hW1 : IsUnit W.d1) (hφ1 : φ.d1 ≠ 0) :
    leftSchwarzianNC (reparamJet W φ) =
      (φ.d1 ^ 2) • leftSchwarzianNC W + (schwarzianNC φ) • (1 : B) := by
  have hφ1_unit : IsUnit φ.d1 := isUnit_iff_ne_zero.mpr hφ1
  have hinv_comp : Ring.inverse ((reparamJet W φ).d1) = (φ.d1⁻¹) • Ring.inverse W.d1 := by
    let u : Bˣ :=
      { val := φ.d1 • W.d1
        inv := (φ.d1⁻¹) • Ring.inverse W.d1
        val_inv := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hφ1, Ring.mul_inverse_cancel _ hW1, one_smul]
        inv_val := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hφ1, Ring.inverse_mul_cancel _ hW1, one_smul] }
    change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
    rw [Ring.inverse_unit]
  have hP : Ring.inverse ((reparamJet W φ).d1) * (reparamJet W φ).d2 =
      φ.d1 • (Ring.inverse W.d1 * W.d2) + (φ.d2 * φ.d1⁻¹) • (1 : B) := by
    rw [hinv_comp]
    dsimp [reparamJet]
    rw [mul_add, smul_mul_smul_comm, smul_mul_smul_comm, Ring.inverse_mul_cancel _ hW1,
      sq, ← mul_assoc, inv_mul_cancel₀ hφ1, one_mul, mul_comm φ.d1⁻¹ φ.d2]
  have hD3 : Ring.inverse ((reparamJet W φ).d1) * (reparamJet W φ).d3 =
      (φ.d1 ^ 2) • (Ring.inverse W.d1 * W.d3) +
        (3 * φ.d2) • (Ring.inverse W.d1 * W.d2) + (φ.d3 * φ.d1⁻¹) • (1 : B) := by
    rw [hinv_comp]
    dsimp [reparamJet]
    rw [mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      Ring.inverse_mul_cancel _ hW1]
    have hc1 : φ.d1⁻¹ * φ.d1 ^ 3 = φ.d1 ^ 2 := by field_simp [hφ1]
    have hc2 : φ.d1⁻¹ * (3 * φ.d1 * φ.d2) = 3 * φ.d2 := by field_simp [hφ1]
    have hc3 : φ.d1⁻¹ * φ.d3 = φ.d3 * φ.d1⁻¹ := mul_comm _ _
    rw [hc1, hc2, hc3]
  have hP2 : (Ring.inverse ((reparamJet W φ).d1) * (reparamJet W φ).d2) ^ 2 =
      (φ.d1 ^ 2) • ((Ring.inverse W.d1 * W.d2) ^ 2) +
        (2 * φ.d2) • (Ring.inverse W.d1 * W.d2) +
        ((φ.d2 * φ.d1⁻¹) ^ 2) • (1 : B) := by
    rw [hP, sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one]
    have hcross : (φ.d1 * (φ.d2 * φ.d1⁻¹)) • (Ring.inverse W.d1 * W.d2) +
        (φ.d2 * φ.d1⁻¹ * φ.d1) • (Ring.inverse W.d1 * W.d2) =
        (2 * φ.d2) • (Ring.inverse W.d1 * W.d2) := by
      have hk1 : φ.d1 * (φ.d2 * φ.d1⁻¹) = φ.d2 := by field_simp [hφ1]
      have hk2 : φ.d2 * φ.d1⁻¹ * φ.d1 = φ.d2 := by field_simp [hφ1]
      rw [hk1, hk2, ← add_smul]
      congr 1; ring
    have hsq0 : φ.d1 * φ.d1 = φ.d1 ^ 2 := (sq _).symm
    have hsq1 : (Ring.inverse W.d1 * W.d2) * (Ring.inverse W.d1 * W.d2) =
        (Ring.inverse W.d1 * W.d2) ^ 2 := (sq _).symm
    have hsq2 : (φ.d2 * φ.d1⁻¹) * (φ.d2 * φ.d1⁻¹) = (φ.d2 * φ.d1⁻¹) ^ 2 := (sq _).symm
    have h11 : (1 : B) * 1 = 1 := one_mul 1
    rw [hsq0, hsq1, hsq2, h11, add_assoc,
      ← add_assoc ((φ.d1 * (φ.d2 * φ.d1⁻¹)) • (Ring.inverse W.d1 * W.d2)),
      hcross, ← add_assoc]
  have hqinv : Ring.inverse φ.d1 = φ.d1⁻¹ := by
    calc Ring.inverse φ.d1 = Ring.inverse φ.d1 * (φ.d1 * φ.d1⁻¹) := by
          rw [mul_inv_cancel₀ hφ1, mul_one]
      _ = (Ring.inverse φ.d1 * φ.d1) * φ.d1⁻¹ := by rw [← mul_assoc]
      _ = φ.d1⁻¹ := by rw [Ring.inverse_mul_cancel _ hφ1_unit, one_mul]
  unfold leftSchwarzianNC schwarzianNC
  rw [hD3, hP2, hqinv]
  have h32_cancel : (3 / 2 : ℚ) • ((2 * φ.d2) • (Ring.inverse W.d1 * W.d2)) =
      (3 * φ.d2) • (Ring.inverse W.d1 * W.d2) := by
    rw [smul_smul]; congr 1; ring
  rw [smul_add, smul_add, h32_cancel, smul_smul ((3 / 2 : ℚ)) (φ.d1 ^ 2),
    mul_comm (3 / 2 : ℚ) (φ.d1 ^ 2), ← smul_smul (φ.d1 ^ 2) (3 / 2 : ℚ),
    smul_smul (3 / 2 : ℚ) ((φ.d2 * φ.d1⁻¹) ^ 2)]
  rw [smul_sub, sub_smul]
  abel

/-- Left-logarithmic pre-Schwarzian formula `S₂^L = 2 • dP - P * P` when
`j.d1⁻¹ * j.d3 = dP + P ^ 2`. -/
theorem leftSchwarzian2_eq_preSchwarzian_formula {j : NoncommDiffJet3 B} {dP : B}
    (hdP : Ring.inverse j.d1 * j.d3 = dP + leftPreSchwarzian j ^ 2) :
    leftSchwarzian2 j = (2 : ℤ) • dP - leftPreSchwarzian j * leftPreSchwarzian j := by
  unfold leftSchwarzian2 leftPreSchwarzian at *
  rw [hdP]
  have h2_zsmul : ∀ y : B, (2 : ℤ) • y = y + y := two_zsmul
  have h3 : (3 : ℤ) • (Ring.inverse j.d1 * j.d2) ^ 2 =
      (Ring.inverse j.d1 * j.d2) ^ 2 + (Ring.inverse j.d1 * j.d2) ^ 2 +
        (Ring.inverse j.d1 * j.d2) ^ 2 := by
    calc (3 : ℤ) • (Ring.inverse j.d1 * j.d2) ^ 2
        = (2 + 1 : ℤ) • (Ring.inverse j.d1 * j.d2) ^ 2 := by norm_num
      _ = (2 : ℤ) • (Ring.inverse j.d1 * j.d2) ^ 2 +
            (1 : ℤ) • (Ring.inverse j.d1 * j.d2) ^ 2 := add_zsmul _ 2 1
      _ = _ := by rw [h2_zsmul, one_zsmul]
  rw [h3, h2_zsmul, h2_zsmul, sq]
  noncomm_ring

end NoncommDiffJet3

section SymplecticSchwarzian

variable [StarRing B]

/-- Core identity `J(M, W) * C⋆ = C * J̃(M, W)` from `M.hCD`. -/
theorem autJ_mul_starC_eq_C_mul_autJTilde (M : SymplecticBlock2 B) (W : B) :
    M.autJ W * star M.C = M.C * M.autJTilde W := by
  unfold SymplecticBlock2.autJ SymplecticBlock2.autJTilde
  calc (M.C * W + M.D) * star M.C
      = M.C * W * star M.C + M.D * star M.C := by noncomm_ring
    _ = M.C * W * star M.C + M.C * star M.D := by rw [M.hCD]
    _ = M.C * (W * star M.C + star M.D) := by noncomm_ring

/-- Möbius-transformed 3-jet `M • W = (A W + B₀) (C W + D)⁻¹`. -/
noncomputable def siegelActionJet (M : SymplecticBlock2 B) (W : NoncommDiffJet3 B) :
    NoncommDiffJet3 B :=
  (NoncommDiffJet3.const M.A * W + NoncommDiffJet3.const M.B₀) *
    NoncommDiffJet3.inv (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D)

@[simp]
theorem siegelActionJet_val (M : SymplecticBlock2 B) (W : NoncommDiffJet3 B) :
    (siegelActionJet M W).val = siegelAction M W.val := rfl

/-- Right Möbius 3-jet equation `(M • W) * J(W) = A * W + B₀` in `NoncommDiffJet3 B`. -/
theorem siegelActionJet_mul_autJJet (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) :
    siegelActionJet M W * (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D) =
      NoncommDiffJet3.const M.A * W + NoncommDiffJet3.const M.B₀ := by
  have hval : (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).val = M.autJ W.val := rfl
  rw [siegelActionJet, mul_assoc, NoncommDiffJet3.inv_mul_of_isUnit (hval ▸ hJ), mul_one]

/-- Group action law for Möbius 3-jets: `M₁ • (M₂ • W) = (M₁ * M₂) • W`. -/
theorem siegelActionJet_mul (M₁ M₂ : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ₂ : IsUnit (M₂.autJ W.val))
    (hJ₁ : IsUnit (M₁.autJ (siegelAction M₂ W.val))) :
    siegelActionJet M₁ (siegelActionJet M₂ W) = siegelActionJet (M₁ * M₂) W := by
  let J₁ : NoncommDiffJet3 B :=
    NoncommDiffJet3.const M₁.C * siegelActionJet M₂ W + NoncommDiffJet3.const M₁.D
  let J₂ : NoncommDiffJet3 B :=
    NoncommDiffJet3.const M₂.C * W + NoncommDiffJet3.const M₂.D
  let J₁₂ : NoncommDiffJet3 B :=
    NoncommDiffJet3.const (M₁ * M₂).C * W + NoncommDiffJet3.const (M₁ * M₂).D
  have hJ₁₂_val : IsUnit J₁₂.val := autJ_mul_isUnit M₁ M₂ hJ₂ hJ₁
  have hR2 : siegelActionJet M₂ W * J₂ =
      NoncommDiffJet3.const M₂.A * W + NoncommDiffJet3.const M₂.B₀ :=
    siegelActionJet_mul_autJJet M₂ hJ₂
  have hR1 : siegelActionJet M₁ (siegelActionJet M₂ W) * J₁ =
      NoncommDiffJet3.const M₁.A * siegelActionJet M₂ W + NoncommDiffJet3.const M₁.B₀ :=
    siegelActionJet_mul_autJJet M₁ hJ₁
  have hJcomp : J₁₂ = J₁ * J₂ := by
    dsimp [J₁₂, J₁, J₂]
    calc NoncommDiffJet3.const (M₁ * M₂).C * W + NoncommDiffJet3.const (M₁ * M₂).D
        = (NoncommDiffJet3.const M₁.C * NoncommDiffJet3.const M₂.A +
              NoncommDiffJet3.const M₁.D * NoncommDiffJet3.const M₂.C) * W +
            (NoncommDiffJet3.const M₁.C * NoncommDiffJet3.const M₂.B₀ +
              NoncommDiffJet3.const M₁.D * NoncommDiffJet3.const M₂.D) := by
            simp [symplecticGroupMul_eq, SymplecticBlock2.comp]
      _ = NoncommDiffJet3.const M₁.C * (NoncommDiffJet3.const M₂.A * W +
              NoncommDiffJet3.const M₂.B₀) + NoncommDiffJet3.const M₁.D * J₂ := by
            dsimp [J₂]; noncomm_ring
      _ = NoncommDiffJet3.const M₁.C * (siegelActionJet M₂ W * J₂) +
            NoncommDiffJet3.const M₁.D * J₂ := by rw [hR2]
      _ = (NoncommDiffJet3.const M₁.C * siegelActionJet M₂ W + NoncommDiffJet3.const M₁.D) *
            J₂ := by noncomm_ring
  have hmul : siegelActionJet M₁ (siegelActionJet M₂ W) * J₁₂ =
      NoncommDiffJet3.const (M₁ * M₂).A * W + NoncommDiffJet3.const (M₁ * M₂).B₀ := by
    rw [hJcomp]
    calc siegelActionJet M₁ (siegelActionJet M₂ W) * (J₁ * J₂)
        = (siegelActionJet M₁ (siegelActionJet M₂ W) * J₁) * J₂ := by noncomm_ring
      _ = (NoncommDiffJet3.const M₁.A * siegelActionJet M₂ W +
            NoncommDiffJet3.const M₁.B₀) * J₂ := by rw [hR1]
      _ = NoncommDiffJet3.const M₁.A * (siegelActionJet M₂ W * J₂) +
            NoncommDiffJet3.const M₁.B₀ * J₂ := by noncomm_ring
      _ = NoncommDiffJet3.const M₁.A * (NoncommDiffJet3.const M₂.A * W +
            NoncommDiffJet3.const M₂.B₀) + NoncommDiffJet3.const M₁.B₀ * J₂ := by rw [hR2]
      _ = (NoncommDiffJet3.const M₁.A * NoncommDiffJet3.const M₂.A +
              NoncommDiffJet3.const M₁.B₀ * NoncommDiffJet3.const M₂.C) * W +
            (NoncommDiffJet3.const M₁.A * NoncommDiffJet3.const M₂.B₀ +
              NoncommDiffJet3.const M₁.B₀ * NoncommDiffJet3.const M₂.D) := by
            dsimp [J₂]; noncomm_ring
      _ = NoncommDiffJet3.const (M₁ * M₂).A * W + NoncommDiffJet3.const (M₁ * M₂).B₀ := by
            simp [symplecticGroupMul_eq, SymplecticBlock2.comp]
  calc siegelActionJet M₁ (siegelActionJet M₂ W)
      = (siegelActionJet M₁ (siegelActionJet M₂ W) * J₁₂) * NoncommDiffJet3.inv J₁₂ := by
          rw [mul_assoc, NoncommDiffJet3.mul_inv_of_isUnit hJ₁₂_val, mul_one]
    _ = (NoncommDiffJet3.const (M₁ * M₂).A * W + NoncommDiffJet3.const (M₁ * M₂).B₀) *
          NoncommDiffJet3.inv J₁₂ := by rw [hmul]
    _ = siegelActionJet (M₁ * M₂) W := rfl

private lemma siegelActionJet_d1_eq (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) :
    (siegelActionJet M W).d1 =
      Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val) := by
  have h1 := congrArg NoncommDiffJet3.d1 (siegelActionJet_mul_autJJet M hJ)
  simp only [NoncommDiffJet3.mul_d1, NoncommDiffJet3.add_d1, NoncommDiffJet3.const_d1,
    NoncommDiffJet3.const_val, zero_mul, zero_add, add_zero, siegelActionJet_val] at h1
  change (siegelActionJet M W).d1 * M.autJ W.val +
      siegelAction M W.val * (M.C * W.d1) = M.A * W.d1 at h1
  have hmul : (siegelActionJet M W).d1 * M.autJ W.val =
      Ring.inverse (M.autJTilde W.val) * W.d1 := by
    rw [ringInverse_autJTilde_eq M hJ]
    calc (siegelActionJet M W).d1 * M.autJ W.val
        = ((siegelActionJet M W).d1 * M.autJ W.val +
            siegelAction M W.val * (M.C * W.d1)) -
            siegelAction M W.val * (M.C * W.d1) := by abel
      _ = M.A * W.d1 - siegelAction M W.val * (M.C * W.d1) := by rw [h1]
      _ = (M.A - siegelAction M W.val * M.C) * W.d1 := by noncomm_ring
  calc (siegelActionJet M W).d1
      = ((siegelActionJet M W).d1 * M.autJ W.val) * Ring.inverse (M.autJ W.val) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hJ, mul_one]
    _ = Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val) := by rw [hmul]

private lemma siegelActionJet_d1_isUnit (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    IsUnit (siegelActionJet M W).d1 ∧
      Ring.inverse (siegelActionJet M W).d1 =
        M.autJ W.val * Ring.inverse W.d1 * M.autJTilde W.val := by
  have hJT : IsUnit (M.autJTilde W.val) := autJTilde_isUnit_of_autJ_isUnit M hJ
  have hd1 := siegelActionJet_d1_eq M hJ
  let cand : B := M.autJ W.val * Ring.inverse W.d1 * M.autJTilde W.val
  have hR : (siegelActionJet M W).d1 * cand = 1 := by
    rw [hd1]
    calc (Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val)) *
          (M.autJ W.val * Ring.inverse W.d1 * M.autJTilde W.val)
        = Ring.inverse (M.autJTilde W.val) * W.d1 *
            (Ring.inverse (M.autJ W.val) * M.autJ W.val) *
            Ring.inverse W.d1 * M.autJTilde W.val := by noncomm_ring
      _ = Ring.inverse (M.autJTilde W.val) * (W.d1 * Ring.inverse W.d1) * M.autJTilde W.val := by
            rw [Ring.inverse_mul_cancel _ hJ]; noncomm_ring
      _ = Ring.inverse (M.autJTilde W.val) * M.autJTilde W.val := by
            rw [Ring.mul_inverse_cancel _ hW1]; noncomm_ring
      _ = 1 := Ring.inverse_mul_cancel _ hJT
  have hL : cand * (siegelActionJet M W).d1 = 1 := by
    rw [hd1]
    calc (M.autJ W.val * Ring.inverse W.d1 * M.autJTilde W.val) *
          (Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val))
        = M.autJ W.val * Ring.inverse W.d1 *
            (M.autJTilde W.val * Ring.inverse (M.autJTilde W.val)) *
            W.d1 * Ring.inverse (M.autJ W.val) := by noncomm_ring
      _ = M.autJ W.val * (Ring.inverse W.d1 * W.d1) * Ring.inverse (M.autJ W.val) := by
            rw [Ring.mul_inverse_cancel _ hJT]; noncomm_ring
      _ = M.autJ W.val * Ring.inverse (M.autJ W.val) := by
            rw [Ring.inverse_mul_cancel _ hW1]; noncomm_ring
      _ = 1 := Ring.mul_inverse_cancel _ hJ
  let u : Bˣ := ⟨(siegelActionJet M W).d1, cand, hR, hL⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
  rw [Ring.inverse_unit]

private lemma ringInverse_autJ_mul_C_mul_autJTilde (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) :
    Ring.inverse (M.autJ W) * M.C * M.autJTilde W = star M.C := by
  calc Ring.inverse (M.autJ W) * M.C * M.autJTilde W
      = Ring.inverse (M.autJ W) * (M.C * M.autJTilde W) := by noncomm_ring
    _ = Ring.inverse (M.autJ W) * (M.autJ W * star M.C) := by
          rw [autJ_mul_starC_eq_C_mul_autJTilde]
    _ = (Ring.inverse (M.autJ W) * M.autJ W) * star M.C := by noncomm_ring
    _ = star M.C := by rw [Ring.inverse_mul_cancel _ hJ, one_mul]

private lemma ringInverse_autJ_mul_C (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) :
    Ring.inverse (M.autJ W) * M.C = star M.C * Ring.inverse (M.autJTilde W) := by
  have hJT := autJTilde_isUnit_of_autJ_isUnit M hJ
  calc Ring.inverse (M.autJ W) * M.C
      = Ring.inverse (M.autJ W) * M.C * (M.autJTilde W * Ring.inverse (M.autJTilde W)) := by
          rw [Ring.mul_inverse_cancel _ hJT, mul_one]
    _ = (Ring.inverse (M.autJ W) * M.C * M.autJTilde W) * Ring.inverse (M.autJTilde W) := by
          noncomm_ring
    _ = star M.C * Ring.inverse (M.autJTilde W) := by
          rw [ringInverse_autJ_mul_C_mul_autJTilde M hJ]

/-- **Noncommutative Pre-Schwarzian Transformation Law:**
`Γ(M • W) = J̃⁻¹ * (Γ(W) - (2 : ℤ) • (W.d1 * C⋆ * J̃⁻¹)) * J̃`. -/
theorem preSchwarzian_siegelAction (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.preSchwarzian (siegelActionJet M W) =
      Ring.inverse (M.autJTilde W.val) *
        (NoncommDiffJet3.preSchwarzian W -
          (2 : ℤ) • (W.d1 * star M.C * Ring.inverse (M.autJTilde W.val))) *
        M.autJTilde W.val := by
  have hd1 := siegelActionJet_d1_eq M hJ
  have hd1_inv := (siegelActionJet_d1_isUnit M hJ hW1).2
  have h2 := congrArg NoncommDiffJet3.d2 (siegelActionJet_mul_autJJet M hJ)
  simp only [NoncommDiffJet3.mul_d2, NoncommDiffJet3.add_d2, NoncommDiffJet3.const_d2,
    NoncommDiffJet3.const_d1, NoncommDiffJet3.const_val, zero_mul, mul_zero,
    zero_add, add_zero, siegelActionJet_val] at h2
  have hJ_val :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).val = M.autJ W.val := rfl
  have hJ_d1 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d1 = M.C * W.d1 := by simp
  rw [hJ_val, hJ_d1] at h2
  have hd2_mul_J : (siegelActionJet M W).d2 * M.autJ W.val =
      Ring.inverse (M.autJTilde W.val) * W.d2 -
        2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val) *
          (M.C * W.d1)) := by
    calc (siegelActionJet M W).d2 * M.autJ W.val
        = ((siegelActionJet M W).d2 * M.autJ W.val +
            2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) +
            siegelAction M W.val * (M.C * W.d2)) -
            2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) -
            siegelAction M W.val * (M.C * W.d2) := by abel
      _ = M.A * W.d2 - 2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) -
            siegelAction M W.val * (M.C * W.d2) := by rw [h2]
      _ = (M.A - siegelAction M W.val * M.C) * W.d2 -
            2 * ((Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val)) *
              (M.C * W.d1)) := by rw [hd1]; noncomm_ring
      _ = Ring.inverse (M.autJTilde W.val) * W.d2 -
            2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val) *
              (M.C * W.d1)) := by
            rw [← ringInverse_autJTilde_eq M hJ]
  unfold NoncommDiffJet3.preSchwarzian
  rw [hd1_inv]
  calc (siegelActionJet M W).d2 * (M.autJ W.val * Ring.inverse W.d1 * M.autJTilde W.val)
      = ((siegelActionJet M W).d2 * M.autJ W.val) * Ring.inverse W.d1 * M.autJTilde W.val := by
          noncomm_ring
    _ = (Ring.inverse (M.autJTilde W.val) * W.d2 -
          2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val) *
            (M.C * W.d1))) * Ring.inverse W.d1 * M.autJTilde W.val := by rw [hd2_mul_J]
    _ = Ring.inverse (M.autJTilde W.val) * (W.d2 * Ring.inverse W.d1) * M.autJTilde W.val -
          2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * (Ring.inverse (M.autJ W.val) * M.C) *
            (W.d1 * Ring.inverse W.d1) * M.autJTilde W.val) := by noncomm_ring
    _ = Ring.inverse (M.autJTilde W.val) * (W.d2 * Ring.inverse W.d1) * M.autJTilde W.val -
          2 * (Ring.inverse (M.autJTilde W.val) * W.d1 *
            (star M.C * Ring.inverse (M.autJTilde W.val)) * 1 * M.autJTilde W.val) := by
          rw [ringInverse_autJ_mul_C M hJ, Ring.mul_inverse_cancel _ hW1]
    _ = Ring.inverse (M.autJTilde W.val) *
          (W.d2 * Ring.inverse W.d1 -
            (2 : ℤ) • (W.d1 * star M.C * Ring.inverse (M.autJTilde W.val))) *
          M.autJTilde W.val := by
          simp only [two_zsmul]; noncomm_ring

private lemma siegelActionJet_d2_eq (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) :
    (siegelActionJet M W).d2 =
      Ring.inverse (M.autJTilde W.val) * W.d2 * Ring.inverse (M.autJ W.val) -
        2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * star M.C *
          Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val)) := by
  have hd1 := siegelActionJet_d1_eq M hJ
  have h2 := congrArg NoncommDiffJet3.d2 (siegelActionJet_mul_autJJet M hJ)
  simp only [NoncommDiffJet3.mul_d2, NoncommDiffJet3.add_d2, NoncommDiffJet3.const_d2,
    NoncommDiffJet3.const_d1, NoncommDiffJet3.const_val, zero_mul, mul_zero,
    zero_add, add_zero, siegelActionJet_val] at h2
  have hJ_val :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).val = M.autJ W.val := rfl
  have hJ_d1 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d1 = M.C * W.d1 := by simp
  rw [hJ_val, hJ_d1] at h2
  have hd2_mul_J : (siegelActionJet M W).d2 * M.autJ W.val =
      Ring.inverse (M.autJTilde W.val) * W.d2 -
        2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * (Ring.inverse (M.autJ W.val) * M.C) *
          W.d1) := by
    calc (siegelActionJet M W).d2 * M.autJ W.val
        = ((siegelActionJet M W).d2 * M.autJ W.val +
            2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) +
            siegelAction M W.val * (M.C * W.d2)) -
            2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) -
            siegelAction M W.val * (M.C * W.d2) := by abel
      _ = M.A * W.d2 - 2 * ((siegelActionJet M W).d1 * (M.C * W.d1)) -
            siegelAction M W.val * (M.C * W.d2) := by rw [h2]
      _ = (M.A - siegelAction M W.val * M.C) * W.d2 -
            2 * ((Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val)) *
              (M.C * W.d1)) := by rw [hd1]; noncomm_ring
      _ = Ring.inverse (M.autJTilde W.val) * W.d2 -
            2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * (Ring.inverse (M.autJ W.val) * M.C) *
              W.d1) := by
            rw [← ringInverse_autJTilde_eq M hJ]; noncomm_ring
  rw [ringInverse_autJ_mul_C M hJ] at hd2_mul_J
  calc (siegelActionJet M W).d2
      = ((siegelActionJet M W).d2 * M.autJ W.val) * Ring.inverse (M.autJ W.val) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hJ, mul_one]
    _ = (Ring.inverse (M.autJTilde W.val) * W.d2 -
          2 * (Ring.inverse (M.autJTilde W.val) * W.d1 *
            (star M.C * Ring.inverse (M.autJTilde W.val)) * W.d1)) *
          Ring.inverse (M.autJ W.val) := by rw [hd2_mul_J]
    _ = Ring.inverse (M.autJTilde W.val) * W.d2 * Ring.inverse (M.autJ W.val) -
          2 * (Ring.inverse (M.autJTilde W.val) * W.d1 * star M.C *
            Ring.inverse (M.autJTilde W.val) * W.d1 * Ring.inverse (M.autJ W.val)) := by
          noncomm_ring

/-- **Full Noncommutative Operator Schwarzian Similarity Law (`schwarzian2`):**
`S₂(M • W) = J̃(M, W)⁻¹ * S₂(W) * J̃(M, W)` for arbitrary `M : SymplecticBlock2 B`. -/
theorem schwarzian2_siegelAction (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.schwarzian2 (siegelActionJet M W) =
      Ring.inverse (M.autJTilde W.val) * NoncommDiffJet3.schwarzian2 W * M.autJTilde W.val := by
  have hJT := autJTilde_isUnit_of_autJ_isUnit M hJ
  have hd1 := siegelActionJet_d1_eq M hJ
  have hd2 := siegelActionJet_d2_eq M hJ
  have hd1_inv := (siegelActionJet_d1_isUnit M hJ hW1).2
  have h3 := congrArg NoncommDiffJet3.d3 (siegelActionJet_mul_autJJet M hJ)
  simp only [NoncommDiffJet3.mul_d3, NoncommDiffJet3.add_d3, NoncommDiffJet3.const_d3,
    NoncommDiffJet3.const_d2, NoncommDiffJet3.const_d1, NoncommDiffJet3.const_val,
    zero_mul, mul_zero, zero_add, add_zero, siegelActionJet_val] at h3
  have hJ_val :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).val = M.autJ W.val := rfl
  have hJ_d1 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d1 = M.C * W.d1 := by simp
  have hJ_d2 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d2 = M.C * W.d2 := by simp
  rw [hJ_val, hJ_d1, hJ_d2] at h3
  have hd3_mul_J : (siegelActionJet M W).d3 * M.autJ W.val =
      Ring.inverse (M.autJTilde W.val) * W.d3 -
        3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
        3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by
    calc (siegelActionJet M W).d3 * M.autJ W.val
        = ((siegelActionJet M W).d3 * M.autJ W.val +
            3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) +
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) +
            siegelAction M W.val * (M.C * W.d3)) -
            3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) -
            siegelAction M W.val * (M.C * W.d3) := by abel
      _ = M.A * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) -
            siegelAction M W.val * (M.C * W.d3) := by rw [h3]
      _ = (M.A - siegelAction M W.val * M.C) * W.d3 -
            3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by noncomm_ring
      _ = Ring.inverse (M.autJTilde W.val) * W.d3 -
            3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by
            rw [← ringInverse_autJTilde_eq M hJ]
  set JTinv := Ring.inverse (M.autJTilde W.val)
  set JT := M.autJTilde W.val
  set Jinv := Ring.inverse (M.autJ W.val)
  set W1inv := Ring.inverse W.d1
  set G := W.d2 * W1inv
  set X := W.d1 * star M.C * JTinv
  have hJT_cancel : JT * JTinv = 1 := Ring.mul_inverse_cancel _ hJT
  have hW1_cancel : W.d1 * W1inv = 1 := Ring.mul_inverse_cancel _ hW1
  have hJinvC : Jinv * M.C = star M.C * JTinv := ringInverse_autJ_mul_C M hJ
  have hJinvCJT : Jinv * M.C * JT = star M.C := ringInverse_autJ_mul_C_mul_autJTilde M hJ
  have hD3_ratio : (siegelActionJet M W).d3 * Ring.inverse (siegelActionJet M W).d1 =
      JTinv * (W.d3 * W1inv - 3 * G * X + 6 * (X * X) - 3 * X * G) * JT := by
    rw [hd1_inv]
    calc (siegelActionJet M W).d3 * (M.autJ W.val * W1inv * JT)
        = ((siegelActionJet M W).d3 * M.autJ W.val) * W1inv * JT := by noncomm_ring
      _ = (JTinv * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2))) * W1inv * JT := by rw [hd3_mul_J]
      _ = JTinv * (W.d3 * W1inv) * JT -
            3 * ((siegelActionJet M W).d2 * M.C * (W.d1 * W1inv) * JT) -
            3 * ((siegelActionJet M W).d1 * M.C * W.d2 * W1inv * JT) := by noncomm_ring
      _ = JTinv * (W.d3 * W1inv) * JT -
            3 * ((JTinv * W.d2 * Jinv -
              2 * (JTinv * W.d1 * star M.C * JTinv * W.d1 * Jinv)) * M.C * 1 * JT) -
            3 * ((JTinv * W.d1 * Jinv) * M.C * W.d2 * W1inv * JT) := by
            rw [hW1_cancel, hd2, hd1]
      _ = JTinv * (W.d3 * W1inv) * JT -
            3 * (JTinv * W.d2 * (Jinv * M.C * JT) -
              2 * (JTinv * W.d1 * star M.C * JTinv * W.d1 * (Jinv * M.C * JT))) -
            3 * (JTinv * W.d1 * (Jinv * M.C) * (W.d2 * W1inv) * JT) := by noncomm_ring
      _ = JTinv * (W.d3 * W1inv) * JT -
            3 * (JTinv * (W.d2 * 1 * star M.C) -
              2 * (JTinv * W.d1 * star M.C * JTinv * W.d1 * star M.C)) -
            3 * (JTinv * (W.d1 * star M.C * JTinv) * (W.d2 * W1inv) * JT) := by
            rw [hJinvCJT, hJinvC, mul_one]; noncomm_ring
      _ = JTinv * (W.d3 * W1inv) * JT -
            3 * (JTinv * (W.d2 * (W1inv * W.d1) * star M.C * (JTinv * JT)) -
              2 * (JTinv * W.d1 * star M.C * JTinv * W.d1 * star M.C * (JTinv * JT))) -
            3 * (JTinv * X * G * JT) := by
            rw [Ring.inverse_mul_cancel _ hW1, Ring.inverse_mul_cancel _ hJT]
            dsimp only [G, X]
            noncomm_ring
      _ = JTinv * (W.d3 * W1inv - 3 * G * X + 6 * (X * X) - 3 * X * G) * JT := by
            dsimp [G, X]; noncomm_ring
  have hG_ratio : (siegelActionJet M W).d2 * Ring.inverse (siegelActionJet M W).d1 =
      JTinv * (G - 2 * X) * JT := by
    have hp := preSchwarzian_siegelAction M hJ hW1
    unfold NoncommDiffJet3.preSchwarzian at hp
    simpa [JTinv, JT, W1inv, G, X, two_zsmul] using hp
  have hG_sq : ((siegelActionJet M W).d2 * Ring.inverse (siegelActionJet M W).d1) ^ 2 =
      JTinv * (G * G - 2 * (G * X) - 2 * (X * G) + 4 * (X * X)) * JT := by
    rw [hG_ratio, sq]
    calc (JTinv * (G - 2 * X) * JT) * (JTinv * (G - 2 * X) * JT)
        = JTinv * (G - 2 * X) * (JT * JTinv) * (G - 2 * X) * JT := by noncomm_ring
      _ = JTinv * (G - 2 * X) * 1 * (G - 2 * X) * JT := by rw [hJT_cancel]
      _ = JTinv * (G * G - 2 * (G * X) - 2 * (X * G) + 4 * (X * X)) * JT := by noncomm_ring
  unfold NoncommDiffJet3.schwarzian2
  rw [hD3_ratio, hG_sq]
  have h2_zsmul : ∀ y : B, (2 : ℤ) • y = y + y := two_zsmul
  have h3_zsmul : ∀ y : B, (3 : ℤ) • y = y + y + y := fun y => by
    calc (3 : ℤ) • y = (2 + 1 : ℤ) • y := by norm_num
      _ = (2 : ℤ) • y + (1 : ℤ) • y := add_zsmul y 2 1
      _ = y + y + y := by rw [h2_zsmul, one_zsmul]
  rw [h2_zsmul, h2_zsmul, h3_zsmul, h3_zsmul, sq]
  dsimp only [JTinv, JT, W1inv, G]
  noncomm_ring

/-- **Full Noncommutative Operator Schwarzian Similarity Law (`schwarzianNC`):**
`S_nc(M • W) = J̃(M, W)⁻¹ * S_nc(W) * J̃(M, W)` over `[Algebra ℚ B]`. -/
theorem schwarzianNC_siegelAction [Algebra ℚ B] (M : SymplecticBlock2 B)
    {W : NoncommDiffJet3 B} (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.schwarzianNC (siegelActionJet M W) =
      Ring.inverse (M.autJTilde W.val) * NoncommDiffJet3.schwarzianNC W * M.autJTilde W.val := by
  have h2 := schwarzian2_siegelAction M hJ hW1
  rw [← NoncommDiffJet3.two_nsmul_schwarzianNC, ← NoncommDiffJet3.two_nsmul_schwarzianNC] at h2
  have hmul : (2 : ℚ) • NoncommDiffJet3.schwarzianNC (siegelActionJet M W) =
      (2 : ℚ) • (Ring.inverse (M.autJTilde W.val) *
        NoncommDiffJet3.schwarzianNC W * M.autJTilde W.val) := by
    calc (2 : ℚ) • NoncommDiffJet3.schwarzianNC (siegelActionJet M W)
        = (1 + 1 : ℚ) • NoncommDiffJet3.schwarzianNC (siegelActionJet M W) := by
            congr 1; norm_num
      _ = (2 : ℕ) • NoncommDiffJet3.schwarzianNC (siegelActionJet M W) := by
            rw [add_smul, one_smul, two_nsmul]
      _ = Ring.inverse (M.autJTilde W.val) *
            ((2 : ℕ) • NoncommDiffJet3.schwarzianNC W) * M.autJTilde W.val := h2
      _ = (2 : ℕ) • (Ring.inverse (M.autJTilde W.val) *
            NoncommDiffJet3.schwarzianNC W * M.autJTilde W.val) := by
            simp only [two_nsmul]; noncomm_ring
      _ = (1 + 1 : ℚ) • (Ring.inverse (M.autJTilde W.val) *
            NoncommDiffJet3.schwarzianNC W * M.autJTilde W.val) := by
            rw [add_smul, one_smul, two_nsmul]
      _ = (2 : ℚ) • (Ring.inverse (M.autJTilde W.val) *
            NoncommDiffJet3.schwarzianNC W * M.autJTilde W.val) := by
            congr 1; norm_num
  have hinv := congrArg (fun x : B => (2⁻¹ : ℚ) • x) hmul
  simpa [smul_smul] using hinv

/-- Symplectic cocycle composition law for `schwarzian2`. -/
theorem schwarzian2_siegelAction_comp (M₁ M₂ : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ₂ : IsUnit (M₂.autJ W.val)) (hJ₁ : IsUnit (M₁.autJ (siegelAction M₂ W.val)))
    (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.schwarzian2 (siegelActionJet M₁ (siegelActionJet M₂ W)) =
      Ring.inverse ((M₁ * M₂).autJTilde W.val) *
        NoncommDiffJet3.schwarzian2 W * (M₁ * M₂).autJTilde W.val := by
  rw [siegelActionJet_mul M₁ M₂ hJ₂ hJ₁]
  exact schwarzian2_siegelAction (M₁ * M₂) (autJ_mul_isUnit M₁ M₂ hJ₂ hJ₁) hW1

/-- Reactance shift preserves `schwarzian2` (`S₂(W + B₀) = S₂(W)`). -/
theorem schwarzian2_reactanceShift (B₀ : B) (hB₀ : star B₀ = B₀) {W : NoncommDiffJet3 B}
    (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.schwarzian2 (siegelActionJet (SymplecticBlock2.reactanceShift B₀ hB₀) W) =
      NoncommDiffJet3.schwarzian2 W := by
  have hJ : IsUnit ((SymplecticBlock2.reactanceShift B₀ hB₀).autJ W.val) := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.reactanceShift]
  have hJT : (SymplecticBlock2.reactanceShift B₀ hB₀).autJTilde W.val = 1 := by
    simp [SymplecticBlock2.autJTilde, SymplecticBlock2.reactanceShift]
  rw [schwarzian2_siegelAction _ hJ hW1, hJT, Ring.inverse_one, one_mul, mul_one]

/-- Reactance shift kills `schwarzian2` when `W.d2 = 0` and `W.d3 = 0`. -/
theorem schwarzian2_reactanceShift_eq_zero (B₀ : B) (hB₀ : star B₀ = B₀)
    {W : NoncommDiffJet3 B} (hW1 : IsUnit W.d1) (h2 : W.d2 = 0) (h3 : W.d3 = 0) :
    NoncommDiffJet3.schwarzian2
      (siegelActionJet (SymplecticBlock2.reactanceShift B₀ hB₀) W) = 0 := by
  rw [schwarzian2_reactanceShift B₀ hB₀ hW1, NoncommDiffJet3.schwarzian2_of_d2_d3_zero h2 h3]

/-- Specialization to `gyratorInv`: `S₂(-W⁻¹) = W⁻¹ S₂(W) W`. -/
theorem schwarzian2_gyratorInv {W : NoncommDiffJet3 B}
    (hW : IsUnit W.val) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.schwarzian2 (siegelActionJet SymplecticBlock2.gyratorInv W) =
      Ring.inverse W.val * NoncommDiffJet3.schwarzian2 W * W.val := by
  have hJ : IsUnit ((SymplecticBlock2.gyratorInv (B := B)).autJ W.val) := by
    simpa [SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv] using hW
  have hJT : (SymplecticBlock2.gyratorInv (B := B)).autJTilde W.val = W.val := by
    simp [SymplecticBlock2.autJTilde, SymplecticBlock2.gyratorInv]
  rw [schwarzian2_siegelAction _ hJ hW1, hJT]

/-- **Left-Logarithmic Noncommutative Pre-Schwarzian Transformation Law:**
`P(M • W) = J * P(W) * J⁻¹ - 2 • (J' * J⁻¹)` where `J = M.autJ W.val` and `J' = M.C * W.d1`. -/
theorem leftPreSchwarzian_siegelAction (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftPreSchwarzian (siegelActionJet M W) =
      M.autJ W.val * NoncommDiffJet3.leftPreSchwarzian W * Ring.inverse (M.autJ W.val) -
        (2 : ℤ) • (M.C * W.d1 * Ring.inverse (M.autJ W.val)) := by
  have hJT := autJTilde_isUnit_of_autJ_isUnit M hJ
  have hd2 := siegelActionJet_d2_eq M hJ
  have hd1_inv := (siegelActionJet_d1_isUnit M hJ hW1).2
  have hJinvC : Ring.inverse (M.autJ W.val) * M.C =
      star M.C * Ring.inverse (M.autJTilde W.val) := ringInverse_autJ_mul_C M hJ
  unfold NoncommDiffJet3.leftPreSchwarzian
  rw [hd1_inv, hd2]
  set J := M.autJ W.val
  set Jinv := Ring.inverse J
  set JT := M.autJTilde W.val
  set JTinv := Ring.inverse JT
  set W1inv := Ring.inverse W.d1
  have hJT_cancel : JT * JTinv = 1 := Ring.mul_inverse_cancel _ hJT
  have hW1_cancel : W1inv * W.d1 = 1 := Ring.inverse_mul_cancel _ hW1
  have hJ_cancel : J * Jinv = 1 := Ring.mul_inverse_cancel _ hJ
  calc (J * W1inv * JT) * (JTinv * W.d2 * Jinv -
          2 * (JTinv * W.d1 * star M.C * JTinv * W.d1 * Jinv))
      = J * W1inv * (JT * JTinv) * W.d2 * Jinv -
          2 * (J * (W1inv * ((JT * JTinv) * W.d1)) * (star M.C * JTinv) * W.d1 * Jinv) := by
          noncomm_ring
    _ = J * W1inv * 1 * W.d2 * Jinv -
          2 * (J * (W1inv * (1 * W.d1)) * (Jinv * M.C) * W.d1 * Jinv) := by
          rw [hJT_cancel, hJinvC]
    _ = J * (W1inv * W.d2) * Jinv - 2 * ((J * Jinv) * M.C * W.d1 * Jinv) := by
          rw [mul_one, one_mul, hW1_cancel]; noncomm_ring
    _ = J * (W1inv * W.d2) * Jinv - (2 : ℤ) • (M.C * W.d1 * Jinv) := by
          rw [hJ_cancel, two_zsmul]; noncomm_ring

/-- Factored left-logarithmic pre-Schwarzian transformation:
`P(M • W) = J * (P(W) - 2 • (J⁻¹ * C * W')) * J⁻¹`. -/
theorem leftPreSchwarzian_siegelAction_conj (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftPreSchwarzian (siegelActionJet M W) =
      M.autJ W.val *
        (NoncommDiffJet3.leftPreSchwarzian W -
          (2 : ℤ) • (Ring.inverse (M.autJ W.val) * M.C * W.d1)) *
        Ring.inverse (M.autJ W.val) := by
  rw [leftPreSchwarzian_siegelAction M hJ hW1]
  simp only [two_zsmul]
  have hJJ : M.autJ W.val * Ring.inverse (M.autJ W.val) = 1 := Ring.mul_inverse_cancel _ hJ
  calc M.autJ W.val * NoncommDiffJet3.leftPreSchwarzian W * Ring.inverse (M.autJ W.val) -
        (M.C * W.d1 * Ring.inverse (M.autJ W.val) +
          M.C * W.d1 * Ring.inverse (M.autJ W.val))
      = M.autJ W.val * NoncommDiffJet3.leftPreSchwarzian W * Ring.inverse (M.autJ W.val) -
          ((M.autJ W.val * Ring.inverse (M.autJ W.val)) * M.C * W.d1 *
            Ring.inverse (M.autJ W.val) +
            (M.autJ W.val * Ring.inverse (M.autJ W.val)) * M.C * W.d1 *
              Ring.inverse (M.autJ W.val)) := by rw [hJJ]; noncomm_ring
    _ = M.autJ W.val * (NoncommDiffJet3.leftPreSchwarzian W -
          (Ring.inverse (M.autJ W.val) * M.C * W.d1 +
            Ring.inverse (M.autJ W.val) * M.C * W.d1)) *
          Ring.inverse (M.autJ W.val) := by noncomm_ring

/-- **Full Left-Logarithmic Noncommutative Operator Schwarzian Similarity Law (`leftSchwarzian2`):**
`S₂^L(M • W) = J(M, W) * S₂^L(W) * J(M, W)⁻¹` for arbitrary `M : SymplecticBlock2 B`. -/
theorem leftSchwarzian2_siegelAction (M : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftSchwarzian2 (siegelActionJet M W) =
      M.autJ W.val * NoncommDiffJet3.leftSchwarzian2 W * Ring.inverse (M.autJ W.val) := by
  have hJT := autJTilde_isUnit_of_autJ_isUnit M hJ
  have hd1 := siegelActionJet_d1_eq M hJ
  have hd2 := siegelActionJet_d2_eq M hJ
  have hd1_inv := (siegelActionJet_d1_isUnit M hJ hW1).2
  have h3 := congrArg NoncommDiffJet3.d3 (siegelActionJet_mul_autJJet M hJ)
  simp only [NoncommDiffJet3.mul_d3, NoncommDiffJet3.add_d3, NoncommDiffJet3.const_d3,
    NoncommDiffJet3.const_d2, NoncommDiffJet3.const_d1, NoncommDiffJet3.const_val,
    zero_mul, mul_zero, zero_add, add_zero, siegelActionJet_val] at h3
  have hJ_val :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).val = M.autJ W.val := rfl
  have hJ_d1 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d1 = M.C * W.d1 := by simp
  have hJ_d2 :
      (NoncommDiffJet3.const M.C * W + NoncommDiffJet3.const M.D).d2 = M.C * W.d2 := by simp
  rw [hJ_val, hJ_d1, hJ_d2] at h3
  set J := M.autJ W.val
  set Jinv := Ring.inverse J
  set JT := M.autJTilde W.val
  set JTinv := Ring.inverse JT
  set W1inv := Ring.inverse W.d1
  set P := W1inv * W.d2
  set Y := Jinv * M.C * W.d1
  have hJ_cancel : J * Jinv = 1 := Ring.mul_inverse_cancel _ hJ
  have hJ_cancelL : Jinv * J = 1 := Ring.inverse_mul_cancel _ hJ
  have hJT_cancel : JT * JTinv = 1 := Ring.mul_inverse_cancel _ hJT
  have hW1_cancelL : W1inv * W.d1 = 1 := Ring.inverse_mul_cancel _ hW1
  have hW1_cancelR : W.d1 * W1inv = 1 := Ring.mul_inverse_cancel _ hW1
  have hJinvC : Jinv * M.C = star M.C * JTinv := ringInverse_autJ_mul_C M hJ
  have hd3_eq : (siegelActionJet M W).d3 =
      JTinv * W.d3 * Jinv -
        3 * ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv) -
        3 * ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv) := by
    have hd3_mul_J : (siegelActionJet M W).d3 * J =
        JTinv * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
          3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by
      calc (siegelActionJet M W).d3 * J
          = ((siegelActionJet M W).d3 * J +
              3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) +
              3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) +
              siegelAction M W.val * (M.C * W.d3)) -
              3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
              3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) -
              siegelAction M W.val * (M.C * W.d3) := by abel
        _ = M.A * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
              3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) -
              siegelAction M W.val * (M.C * W.d3) := by rw [h3]
        _ = (M.A - siegelAction M W.val * M.C) * W.d3 -
              3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
              3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by noncomm_ring
        _ = JTinv * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
              3 * ((siegelActionJet M W).d1 * (M.C * W.d2)) := by
              rw [← ringInverse_autJTilde_eq M hJ]
    calc (siegelActionJet M W).d3
        = ((siegelActionJet M W).d3 * J) * Jinv := by rw [mul_assoc, hJ_cancel, mul_one]
      _ = (JTinv * W.d3 - 3 * ((siegelActionJet M W).d2 * (M.C * W.d1)) -
            3 * ((siegelActionJet M W).d1 * (M.C * W.d2))) * Jinv := by rw [hd3_mul_J]
      _ = JTinv * W.d3 * Jinv -
            3 * ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv) -
            3 * ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv) := by noncomm_ring
  have hD3_ratio : Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d3 =
      J * (W1inv * W.d3 - 3 * (P * Y) + 6 * (Y * Y) - 3 * (Y * P)) * Jinv := by
    have hV1_unit : IsUnit (siegelActionJet M W).d1 := (siegelActionJet_d1_isUnit M hJ hW1).1
    have hV1_cancel : Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d1 = 1 :=
      Ring.inverse_mul_cancel _ hV1_unit
    have hP_ratio0 : Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d2 =
        J * (P - 2 * Y) * Jinv := by
      have hp := leftPreSchwarzian_siegelAction_conj M hJ hW1
      unfold NoncommDiffJet3.leftPreSchwarzian at hp
      simpa [J, Jinv, W1inv, P, Y, two_zsmul] using hp
    have hterm1 : (J * W1inv * JT) * (JTinv * W.d3 * Jinv) = J * (W1inv * W.d3) * Jinv := by
      calc (J * W1inv * JT) * (JTinv * W.d3 * Jinv)
          = J * W1inv * (JT * JTinv) * W.d3 * Jinv := by noncomm_ring
        _ = J * (W1inv * W.d3) * Jinv := by rw [hJT_cancel]; noncomm_ring
    have hterm0 : Ring.inverse (siegelActionJet M W).d1 * (JTinv * W.d3 * Jinv) =
        J * (W1inv * W.d3) * Jinv := by
      rw [hd1_inv, hterm1]
    have hterm2 : Ring.inverse (siegelActionJet M W).d1 *
          ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv) =
        J * (P * Y - 2 * (Y * Y)) * Jinv := by
      calc Ring.inverse (siegelActionJet M W).d1 *
            ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv)
          = (Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d2) *
              (M.C * W.d1 * Jinv) := by noncomm_ring
        _ = (J * (P - 2 * Y) * Jinv) * (M.C * W.d1 * Jinv) := by rw [hP_ratio0]
        _ = J * (P - 2 * Y) * (Jinv * M.C * W.d1) * Jinv := by noncomm_ring
        _ = J * (P * Y - 2 * (Y * Y)) * Jinv := by dsimp [Y]; noncomm_ring
    have hterm3 : Ring.inverse (siegelActionJet M W).d1 *
          ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv) =
        J * (Y * P) * Jinv := by
      calc Ring.inverse (siegelActionJet M W).d1 *
            ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv)
          = (Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d1) *
              M.C * W.d2 * Jinv := by noncomm_ring
        _ = (J * Jinv) * M.C * (W.d1 * W1inv) * W.d2 * Jinv := by
              rw [hV1_cancel, hJ_cancel, hW1_cancelR]; noncomm_ring
        _ = J * (Y * P) * Jinv := by dsimp [Y, P]; noncomm_ring
    calc Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d3
        = Ring.inverse (siegelActionJet M W).d1 *
            (JTinv * W.d3 * Jinv -
              3 * ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv) -
              3 * ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv)) := by rw [hd3_eq]
      _ = Ring.inverse (siegelActionJet M W).d1 * (JTinv * W.d3 * Jinv) -
            3 * (Ring.inverse (siegelActionJet M W).d1 *
              ((siegelActionJet M W).d2 * M.C * W.d1 * Jinv)) -
            3 * (Ring.inverse (siegelActionJet M W).d1 *
              ((siegelActionJet M W).d1 * M.C * W.d2 * Jinv)) := by noncomm_ring
      _ = J * (W1inv * W.d3) * Jinv - 3 * (J * (P * Y - 2 * (Y * Y)) * Jinv) -
            3 * (J * (Y * P) * Jinv) := by rw [hterm0, hterm2, hterm3]
      _ = J * (W1inv * W.d3 - 3 * (P * Y) + 6 * (Y * Y) - 3 * (Y * P)) * Jinv := by
            noncomm_ring
  have hP_ratio : Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d2 =
      J * (P - 2 * Y) * Jinv := by
    have hp := leftPreSchwarzian_siegelAction_conj M hJ hW1
    unfold NoncommDiffJet3.leftPreSchwarzian at hp
    simpa [J, Jinv, W1inv, P, Y, two_zsmul] using hp
  have hP_sq : (Ring.inverse (siegelActionJet M W).d1 * (siegelActionJet M W).d2) ^ 2 =
      J * (P * P - 2 * (P * Y) - 2 * (Y * P) + 4 * (Y * Y)) * Jinv := by
    rw [hP_ratio, sq]
    calc (J * (P - 2 * Y) * Jinv) * (J * (P - 2 * Y) * Jinv)
        = J * (P - 2 * Y) * (Jinv * J) * (P - 2 * Y) * Jinv := by noncomm_ring
      _ = J * (P - 2 * Y) * 1 * (P - 2 * Y) * Jinv := by rw [hJ_cancelL]
      _ = J * (P * P - 2 * (P * Y) - 2 * (Y * P) + 4 * (Y * Y)) * Jinv := by noncomm_ring
  unfold NoncommDiffJet3.leftSchwarzian2
  rw [hD3_ratio, hP_sq]
  have h2_zsmul : ∀ y : B, (2 : ℤ) • y = y + y := two_zsmul
  have h3_zsmul : ∀ y : B, (3 : ℤ) • y = y + y + y := fun y => by
    calc (3 : ℤ) • y = (2 + 1 : ℤ) • y := by norm_num
      _ = (2 : ℤ) • y + (1 : ℤ) • y := add_zsmul y 2 1
      _ = y + y + y := by rw [h2_zsmul, one_zsmul]
  rw [h2_zsmul, h2_zsmul, h3_zsmul, h3_zsmul, sq]
  dsimp only [J, Jinv, W1inv, P]
  noncomm_ring

/-- **Full Left-Logarithmic Noncommutative Operator Schwarzian Similarity Law (`leftSchwarzianNC`):**
`S_nc^L(M • W) = J(M, W) * S_nc^L(W) * J(M, W)⁻¹` over `[Algebra ℚ B]`. -/
theorem leftSchwarzianNC_siegelAction [Algebra ℚ B] (M : SymplecticBlock2 B)
    {W : NoncommDiffJet3 B} (hJ : IsUnit (M.autJ W.val)) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M W) =
      M.autJ W.val * NoncommDiffJet3.leftSchwarzianNC W * Ring.inverse (M.autJ W.val) := by
  have h2 := leftSchwarzian2_siegelAction M hJ hW1
  rw [← NoncommDiffJet3.two_nsmul_leftSchwarzianNC,
    ← NoncommDiffJet3.two_nsmul_leftSchwarzianNC] at h2
  have hmul : (2 : ℚ) • NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M W) =
      (2 : ℚ) • (M.autJ W.val *
        NoncommDiffJet3.leftSchwarzianNC W * Ring.inverse (M.autJ W.val)) := by
    calc (2 : ℚ) • NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M W)
        = (1 + 1 : ℚ) • NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M W) := by
            congr 1; norm_num
      _ = (2 : ℕ) • NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M W) := by
            rw [add_smul, one_smul, two_nsmul]
      _ = M.autJ W.val *
            ((2 : ℕ) • NoncommDiffJet3.leftSchwarzianNC W) * Ring.inverse (M.autJ W.val) := h2
      _ = (2 : ℕ) • (M.autJ W.val *
            NoncommDiffJet3.leftSchwarzianNC W * Ring.inverse (M.autJ W.val)) := by
            simp only [two_nsmul]; noncomm_ring
      _ = (1 + 1 : ℚ) • (M.autJ W.val *
            NoncommDiffJet3.leftSchwarzianNC W * Ring.inverse (M.autJ W.val)) := by
            rw [add_smul, one_smul, two_nsmul]
      _ = (2 : ℚ) • (M.autJ W.val *
            NoncommDiffJet3.leftSchwarzianNC W * Ring.inverse (M.autJ W.val)) := by
            congr 1; norm_num
  have hinv := congrArg (fun x : B => (2⁻¹ : ℚ) • x) hmul
  simpa [smul_smul] using hinv

/-- Symplectic cocycle composition law for `leftSchwarzian2`. -/
theorem leftSchwarzian2_siegelAction_comp (M₁ M₂ : SymplecticBlock2 B) {W : NoncommDiffJet3 B}
    (hJ₂ : IsUnit (M₂.autJ W.val)) (hJ₁ : IsUnit (M₁.autJ (siegelAction M₂ W.val)))
    (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftSchwarzian2 (siegelActionJet M₁ (siegelActionJet M₂ W)) =
      (M₁ * M₂).autJ W.val *
        NoncommDiffJet3.leftSchwarzian2 W * Ring.inverse ((M₁ * M₂).autJ W.val) := by
  rw [siegelActionJet_mul M₁ M₂ hJ₂ hJ₁]
  exact leftSchwarzian2_siegelAction (M₁ * M₂) (autJ_mul_isUnit M₁ M₂ hJ₂ hJ₁) hW1

/-- Reactance shift preserves `leftSchwarzian2` (`S₂^L(W + B₀) = S₂^L(W)`). -/
theorem leftSchwarzian2_reactanceShift (B₀ : B) (hB₀ : star B₀ = B₀) {W : NoncommDiffJet3 B}
    (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftSchwarzian2
        (siegelActionJet (SymplecticBlock2.reactanceShift B₀ hB₀) W) =
      NoncommDiffJet3.leftSchwarzian2 W := by
  have hJ : (SymplecticBlock2.reactanceShift B₀ hB₀).autJ W.val = 1 := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.reactanceShift]
  have hJu : IsUnit ((SymplecticBlock2.reactanceShift B₀ hB₀).autJ W.val) := by
    rw [hJ]; exact isUnit_one
  rw [leftSchwarzian2_siegelAction _ hJu hW1, hJ, Ring.inverse_one, one_mul, mul_one]

/-- Specialization to `gyratorInv`: `S₂^L(-W⁻¹) = W * S₂^L(W) * W⁻¹`. -/
theorem leftSchwarzian2_gyratorInv {W : NoncommDiffJet3 B}
    (hW : IsUnit W.val) (hW1 : IsUnit W.d1) :
    NoncommDiffJet3.leftSchwarzian2 (siegelActionJet SymplecticBlock2.gyratorInv W) =
      W.val * NoncommDiffJet3.leftSchwarzian2 W * Ring.inverse W.val := by
  have hJ_eq : (SymplecticBlock2.gyratorInv (B := B)).autJ W.val = W.val := by
    simp [SymplecticBlock2.autJ, SymplecticBlock2.gyratorInv]
  have hJ : IsUnit ((SymplecticBlock2.gyratorInv (B := B)).autJ W.val) := by
    rw [hJ_eq]; exact hW
  rw [leftSchwarzian2_siegelAction _ hJ hW1, hJ_eq]

end SymplecticSchwarzian

end NoncommSchwarzian

section PeterssonPairing

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- Operator imaginary part `Im(W) = (-I/2) • (W - W⋆)`. -/
noncomputable def operatorIm (W : B) : B := (-(Complex.I / 2 : ℂ)) • (W - star W)

/-- Relation `2 • Im(W) = im2 (I • 1) W`. -/
theorem two_nsmul_operatorIm_eq_im2 (W : B) :
    (2 : ℕ) • operatorIm W = SymplecticBlock2.im2 (Complex.I • (1 : B)) W := by
  unfold operatorIm SymplecticBlock2.im2
  rw [two_nsmul, ← add_smul]
  have hc : -(Complex.I / 2 : ℂ) + -(Complex.I / 2 : ℂ) = -Complex.I := by ring
  rw [hc]
  calc -Complex.I • (W - star W)
      = (-Complex.I • (1 : B)) * (W - star W) := by rw [smul_mul_assoc, one_mul]
    _ = -(Complex.I • (1 : B)) * (W - star W) := by rw [neg_smul]

/-- Self-adjointness of `operatorIm W`: `(Im W)⋆ = Im W`. -/
theorem operatorIm_isSelfAdjoint [StarModule ℂ B] (W : B) :
    star (operatorIm W) = operatorIm W := by
  unfold operatorIm
  rw [star_smul, star_sub, star_star]
  have hstar : star (-(Complex.I / 2 : ℂ)) = Complex.I / 2 := by
    simp
    ring
  rw [hstar]
  calc (Complex.I / 2 : ℂ) • (star W - W)
      = (-(Complex.I / 2 : ℂ)) • (-(star W - W)) := by rw [neg_smul, smul_neg, neg_neg]
    _ = (-(Complex.I / 2 : ℂ)) • (W - star W) := by congr 1; abel

private theorem autJ_star_operatorIm_autJ (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) :
    star (M.autJ W) * operatorIm (siegelAction M W) * M.autJ W = operatorIm W := by
  unfold operatorIm
  rw [mul_smul_comm, smul_mul_assoc, M.moebius_im_congruence (siegelAction_mul_autJ M hJ)]

private theorem autJTilde_operatorIm_autJTilde_star (M : SymplecticBlock2 B) {W : B}
    (hJ : IsUnit (M.autJ W)) :
    M.autJTilde W * operatorIm (siegelAction M W) * star (M.autJTilde W) = operatorIm W := by
  unfold operatorIm
  rw [mul_smul_comm, smul_mul_assoc,
    moebius_im_congruence_tilde M (autJTilde_mul_siegelAction M hJ)]

/-- Determinant-free noncommutative operator Petersson pairing:
`P(τ, W, F₁, F₂) = τ (Im(W) F₁ Im(W) F₂⋆)`. -/
noncomputable def peterssonPairing {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (W F₁ F₂ : B) : R :=
  τ (operatorIm W * F₁ * operatorIm W * star F₂)

/-- **Determinant-Free `SymplecticBlock2 B` Invariance of `peterssonPairing`:**
`P(τ, M • W, M|_2 F₁, M|_2 F₂) = P(τ, W, F₁, F₂)` for any cyclic additive trace `τ`. -/
theorem peterssonPairing_invariant {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x)) (M : SymplecticBlock2 B) {W : B}
    (F₁ F₂ : B) (hJ : IsUnit (M.autJ W)) :
    peterssonPairing τ (siegelAction M W) (M.slashWeight2 W F₁) (M.slashWeight2 W F₂) =
      peterssonPairing τ W F₁ F₂ := by
  unfold peterssonPairing SymplecticBlock2.slashWeight2
  have h1 : operatorIm (siegelAction M W) * (M.autJ W * F₁ * M.autJTilde W) *
        operatorIm (siegelAction M W) * star (M.autJ W * F₂ * M.autJTilde W) =
      (operatorIm (siegelAction M W) * (M.autJ W * F₁ * M.autJTilde W) *
        operatorIm (siegelAction M W) * (star (M.autJTilde W) * star F₂)) *
        star (M.autJ W) := by
    simp only [star_mul]; noncomm_ring
  rw [h1, hcyc]
  have h2 : star (M.autJ W) * (operatorIm (siegelAction M W) * (M.autJ W * F₁ * M.autJTilde W) *
        operatorIm (siegelAction M W) * (star (M.autJTilde W) * star F₂)) =
      (star (M.autJ W) * operatorIm (siegelAction M W) * M.autJ W) * F₁ *
        (M.autJTilde W * operatorIm (siegelAction M W) * star (M.autJTilde W)) * star F₂ := by
    noncomm_ring
  rw [h2, autJ_star_operatorIm_autJ M hJ, autJTilde_operatorIm_autJTilde_star M hJ]

/-- Additivity of `peterssonPairing` in the first argument. -/
theorem peterssonPairing_add_left {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (W F₁ F₁' F₂ : B) :
    peterssonPairing τ W (F₁ + F₁') F₂ =
      peterssonPairing τ W F₁ F₂ + peterssonPairing τ W F₁' F₂ := by
  unfold peterssonPairing
  have h : operatorIm W * (F₁ + F₁') * operatorIm W * star F₂ =
      operatorIm W * F₁ * operatorIm W * star F₂ +
        operatorIm W * F₁' * operatorIm W * star F₂ := by noncomm_ring
  rw [h, map_add]

/-- Additivity of `peterssonPairing` in the second argument. -/
theorem peterssonPairing_add_right {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (W F₁ F₂ F₂' : B) :
    peterssonPairing τ W F₁ (F₂ + F₂') =
      peterssonPairing τ W F₁ F₂ + peterssonPairing τ W F₁ F₂' := by
  unfold peterssonPairing
  have h : operatorIm W * F₁ * operatorIm W * star (F₂ + F₂') =
      operatorIm W * F₁ * operatorIm W * star F₂ +
        operatorIm W * F₁ * operatorIm W * star F₂' := by
    simp only [star_add]; noncomm_ring
  rw [h, map_add]

/-- `ℂ`-linearity in the first argument when `τ` is `ℂ`-linear. -/
theorem peterssonPairing_smul_left {R : Type*} [AddCommGroup R] [Module ℂ R] (τ : B →ₗ[ℂ] R)
    (W : B) (c : ℂ) (F₁ F₂ : B) :
    peterssonPairing τ.toAddMonoidHom W (c • F₁) F₂ =
      c • peterssonPairing τ.toAddMonoidHom W F₁ F₂ := by
  unfold peterssonPairing
  have h : operatorIm W * (c • F₁) * operatorIm W * star F₂ =
      c • (operatorIm W * F₁ * operatorIm W * star F₂) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  rw [h]
  exact τ.map_smul c _

/-- Conjugate-`ℂ`-linearity in the second argument when `τ` is `ℂ`-linear. -/
theorem peterssonPairing_smul_right [StarModule ℂ B] {R : Type*} [AddCommGroup R] [Module ℂ R]
    (τ : B →ₗ[ℂ] R) (W : B) (c : ℂ) (F₁ F₂ : B) :
    peterssonPairing τ.toAddMonoidHom W F₁ (c • F₂) =
      (star c) • peterssonPairing τ.toAddMonoidHom W F₁ F₂ := by
  unfold peterssonPairing
  have h : operatorIm W * F₁ * operatorIm W * star (c • F₂) =
      (star c) • (operatorIm W * F₁ * operatorIm W * star F₂) := by
    rw [star_smul, mul_smul_comm]
  rw [h]
  exact τ.map_smul (star c) _

/-- Combined sesquilinearity bundle for `peterssonPairing`. -/
theorem peterssonPairing_sesquilinear [StarModule ℂ B] {R : Type*} [AddCommGroup R] [Module ℂ R]
    (τ : B →ₗ[ℂ] R) (W : B) :
    (∀ F₁ F₁' F₂ : B, peterssonPairing τ.toAddMonoidHom W (F₁ + F₁') F₂ =
        peterssonPairing τ.toAddMonoidHom W F₁ F₂ +
          peterssonPairing τ.toAddMonoidHom W F₁' F₂) ∧
      (∀ (c : ℂ) (F₁ F₂ : B), peterssonPairing τ.toAddMonoidHom W (c • F₁) F₂ =
        c • peterssonPairing τ.toAddMonoidHom W F₁ F₂) ∧
      (∀ F₁ F₂ F₂' : B, peterssonPairing τ.toAddMonoidHom W F₁ (F₂ + F₂') =
        peterssonPairing τ.toAddMonoidHom W F₁ F₂ +
          peterssonPairing τ.toAddMonoidHom W F₁ F₂') ∧
      (∀ (c : ℂ) (F₁ F₂ : B), peterssonPairing τ.toAddMonoidHom W F₁ (c • F₂) =
        (star c) • peterssonPairing τ.toAddMonoidHom W F₁ F₂) :=
  ⟨peterssonPairing_add_left τ.toAddMonoidHom W,
   peterssonPairing_smul_left τ W,
   peterssonPairing_add_right τ.toAddMonoidHom W,
   peterssonPairing_smul_right τ W⟩

/-- Conjugate symmetry `P(τ, W, F₂, F₁) = star (P(τ, W, F₁, F₂))` under a `*`-preserving
cyclic trace `τ`. -/
theorem peterssonPairing_conj_symm [StarModule ℂ B] {R : Type*} [AddCommGroup R] [Star R]
    (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (hstar : ∀ x : B, τ (star x) = star (τ x)) (W F₁ F₂ : B) :
    peterssonPairing τ W F₂ F₁ = star (peterssonPairing τ W F₁ F₂) := by
  unfold peterssonPairing
  rw [← hstar]
  have h1 : star (operatorIm W * F₁ * operatorIm W * star F₂) =
      F₂ * (operatorIm W * star F₁ * operatorIm W) := by
    simp only [star_mul, star_star, operatorIm_isSelfAdjoint]
    noncomm_ring
  rw [h1, hcyc F₂ (operatorIm W * star F₁ * operatorIm W)]
  have h2 : operatorIm W * star F₁ * operatorIm W * F₂ =
      (operatorIm W * star F₁) * (operatorIm W * F₂) := by noncomm_ring
  rw [h2, hcyc (operatorIm W * star F₁) (operatorIm W * F₂)]
  congr 1
  noncomm_ring

/-- Nonnegativity of `peterssonPairing τ W F F` from a factorization `operatorIm W = star S * S`
and positivity `∀ x, 0 ≤ τ (x * star x)`. -/
theorem peterssonPairing_self_nonneg_of_sq {R : Type*} [AddCommGroup R] [PartialOrder R]
    (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (hpos : ∀ x : B, 0 ≤ τ (x * star x)) {W S : B}
    (hIm : operatorIm W = star S * S) (F : B) :
    0 ≤ peterssonPairing τ W F F := by
  unfold peterssonPairing
  rw [hIm]
  have h1 : (star S * S) * F * (star S * S) * star F =
      star S * ((S * F * star S) * (S * star F)) := by noncomm_ring
  rw [h1, hcyc]
  have h2 : (S * F * star S) * (S * star F) * star S =
      (S * F * star S) * star (S * F * star S) := by
    simp only [star_mul, star_star]; noncomm_ring
  rw [h2]
  exact hpos (S * F * star S)

/-- Determinant-free nonnegativity of `peterssonPairing τ W F F` in any `StarOrderedRing B`
for `0 ≤ operatorIm W` and any positive cyclic trace `τ`. -/
theorem peterssonPairing_self_nonneg {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [PartialOrder B] [StarOrderedRing B]
    (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (hpos : ∀ x : B, 0 ≤ τ (x * star x)) {W : B}
    (hIm : 0 ≤ operatorIm W) (F : B) :
    0 ≤ peterssonPairing τ W F F := by
  have hmem : operatorIm W ∈ AddSubmonoid.closure (Set.range fun s : B => star s * s) :=
    StarOrderedRing.nonneg_iff.mp hIm
  have h_bi : ∀ P ∈ AddSubmonoid.closure (Set.range fun s : B => star s * s),
      ∀ Q ∈ AddSubmonoid.closure (Set.range fun s : B => star s * s),
      0 ≤ τ (P * F * Q * star F) := by
    intro P hP
    induction hP using AddSubmonoid.closure_induction with
    | zero =>
      intro Q _
      simp
    | add P₁ P₂ _ _ ih₁ ih₂ =>
      intro Q hQ
      have hsplit : (P₁ + P₂) * F * Q * star F =
          P₁ * F * Q * star F + P₂ * F * Q * star F := by noncomm_ring
      rw [hsplit, map_add]
      exact add_nonneg (ih₁ Q hQ) (ih₂ Q hQ)
    | mem P hP =>
      obtain ⟨s, rfl⟩ := hP
      intro Q hQ
      induction hQ using AddSubmonoid.closure_induction with
      | zero =>
        simp
      | add Q₁ Q₂ _ _ ih₁ ih₂ =>
        have hsplit : (star s * s) * F * (Q₁ + Q₂) * star F =
            (star s * s) * F * Q₁ * star F + (star s * s) * F * Q₂ * star F := by noncomm_ring
        rw [hsplit, map_add]
        exact add_nonneg ih₁ ih₂
      | mem Q hQ =>
        obtain ⟨t, rfl⟩ := hQ
        have h1 : (star s * s) * F * (star t * t) * star F =
            star s * ((s * F * star t) * (t * star F)) := by noncomm_ring
        rw [h1, hcyc]
        have h2 : (s * F * star t) * (t * star F) * star s =
            (s * F * star t) * star (s * F * star t) := by
          simp only [star_mul, star_star]; noncomm_ring
        rw [h2]
        exact hpos (s * F * star t)
  exact h_bi (operatorIm W) hmem (operatorIm W) hmem

end PeterssonPairing

section SourceReparameterizationKernel

/-- Characteristic-free connection-form Schwarzian `S₂(Γ, dΓ) = 2 • dΓ - Γ²` over any `[Ring B]`. -/
def schwarzian2 {B : Type*} [Ring B] (Γ dΓ : B) : B := (2 : ℤ) • dΓ - Γ * Γ

/-- Characteristic-free scalar connection-form Schwarzian `S₂(γ, dγ) = 2 dγ - γ²`. -/
def scalarSchwarzian2 {R : Type*} [Ring R] (γ dγ : R) : R := 2 * dγ - γ * γ

/-- **Target-Möbius vs. Source-Diff⁺(S¹) Schwarzian Cocycle Law:**
Under scalar source reparameterization `t ↦ σ(t)`, the affine Virasoro projective-connection
cocycle `algebraMap R B (scalarSchwarzian2 γ_σ dγ_σ)` splits cleanly on `algebraMap R B 1`. -/
theorem schwarzian2_source_virasoro {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (σ' γ_σ dγ_σ : R) (Γ dΓ : B) :
    let σ'' := γ_σ * σ'
    let Γ_tilde : B := algebraMap R B γ_σ + σ' • Γ
    let dΓ_tilde : B := algebraMap R B dγ_σ + σ'' • Γ + (σ' * σ') • dΓ
    schwarzian2 Γ_tilde dΓ_tilde =
      (σ' * σ') • schwarzian2 Γ dΓ + algebraMap R B (scalarSchwarzian2 γ_σ dγ_σ) := by
  intro σ'' Γ_tilde dΓ_tilde
  dsimp only [schwarzian2, scalarSchwarzian2, Γ_tilde, dΓ_tilde, σ'']
  rw [two_zsmul, two_zsmul]
  simp only [Algebra.smul_def, map_sub]
  rw [map_mul (algebraMap R B) 2 dγ_σ, map_mul (algebraMap R B) γ_σ γ_σ, map_ofNat]
  have hcomm_γ_σ : algebraMap R B γ_σ * algebraMap R B σ' =
      algebraMap R B σ' * algebraMap R B γ_σ := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hcomm1 : Γ * algebraMap R B γ_σ = algebraMap R B γ_σ * Γ := (Algebra.commutes γ_σ Γ).symm
  have hcomm2 : Γ * algebraMap R B σ' = algebraMap R B σ' * Γ := (Algebra.commutes σ' Γ).symm
  calc (algebraMap R B dγ_σ + algebraMap R B (γ_σ * σ') * Γ +
          algebraMap R B (σ' * σ') * dΓ) +
        (algebraMap R B dγ_σ + algebraMap R B (γ_σ * σ') * Γ +
          algebraMap R B (σ' * σ') * dΓ) -
        (algebraMap R B γ_σ + algebraMap R B σ' * Γ) *
          (algebraMap R B γ_σ + algebraMap R B σ' * Γ)
      = (algebraMap R B dγ_σ + algebraMap R B γ_σ * algebraMap R B σ' * Γ +
          algebraMap R B σ' * algebraMap R B σ' * dΓ) +
        (algebraMap R B dγ_σ + algebraMap R B γ_σ * algebraMap R B σ' * Γ +
          algebraMap R B σ' * algebraMap R B σ' * dΓ) -
        (algebraMap R B γ_σ * algebraMap R B γ_σ +
          algebraMap R B γ_σ * (algebraMap R B σ' * Γ) +
          algebraMap R B σ' * (Γ * algebraMap R B γ_σ) +
          algebraMap R B σ' * (Γ * algebraMap R B σ') * Γ) := by
            simp only [map_mul]; noncomm_ring
    _ = algebraMap R B σ' * algebraMap R B σ' * (dΓ + dΓ - Γ * Γ) +
          ((2 : B) * algebraMap R B dγ_σ - algebraMap R B γ_σ * algebraMap R B γ_σ) := by
            rw [hcomm1, hcomm2, ← mul_assoc (algebraMap R B σ') (algebraMap R B γ_σ) Γ,
              ← hcomm_γ_σ]
            noncomm_ring
    _ = algebraMap R B (σ' * σ') * (dΓ + dΓ - Γ * Γ) +
          ((2 : B) * algebraMap R B dγ_σ - algebraMap R B γ_σ * algebraMap R B γ_σ) := by
            rw [map_mul]

/-- **Relative Source Covariance (Infinite-Dimensional Trace-Class Cancellation):**
Subtracting two trajectories cancels the central `algebraMap R B (scalarSchwarzian2 γ_σ dγ_σ)`
shift identically, requiring no `1_B ∈ S₁` assumption. -/
theorem schwarzian2_relative_source_covariant {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (σ' γ_σ dγ_σ : R) (Γ₁ dΓ₁ Γ₂ dΓ₂ : B) :
    let σ'' := γ_σ * σ'
    let Γ₁_tilde : B := algebraMap R B γ_σ + σ' • Γ₁
    let dΓ₁_tilde : B := algebraMap R B dγ_σ + σ'' • Γ₁ + (σ' * σ') • dΓ₁
    let Γ₂_tilde : B := algebraMap R B γ_σ + σ' • Γ₂
    let dΓ₂_tilde : B := algebraMap R B dγ_σ + σ'' • Γ₂ + (σ' * σ') • dΓ₂
    schwarzian2 Γ₁_tilde dΓ₁_tilde - schwarzian2 Γ₂_tilde dΓ₂_tilde =
      (σ' * σ') • (schwarzian2 Γ₁ dΓ₁ - schwarzian2 Γ₂ dΓ₂) := by
  intro σ'' Γ₁_tilde dΓ₁_tilde Γ₂_tilde dΓ₂_tilde
  rw [schwarzian2_source_virasoro σ' γ_σ dγ_σ Γ₁ dΓ₁,
    schwarzian2_source_virasoro σ' γ_σ dγ_σ Γ₂ dΓ₂, smul_sub]
  abel

end SourceReparameterizationKernel

section BanachCurveSchwarzian

open Filter Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- 3-jet extracted from a curve `W : ℝ → B` at `t : ℝ`. -/
noncomputable def curveJet3 (W : ℝ → B) (t : ℝ) : NoncommDiffJet3 B :=
  ⟨W t, deriv W t, deriv^[2] W t, deriv^[3] W t⟩

/-- Right-logarithmic pre-Schwarzian of a curve `W : ℝ → B`: `W'' (W')⁻¹`. -/
noncomputable def curvePreSchwarzian (W : ℝ → B) (t : ℝ) : B :=
  deriv (deriv W) t * Ring.inverse (deriv W t)

/-- Left-logarithmic pre-Schwarzian of a curve `W : ℝ → B`: `(W')⁻¹ W''`. -/
noncomputable def curveLeftPreSchwarzian (W : ℝ → B) (t : ℝ) : B :=
  Ring.inverse (deriv W t) * deriv (deriv W) t

/-- Analytic right-logarithmic noncommutative Schwarzian derivative of a curve `W : ℝ → B`:
`S_nc(W)(t) = d/dt (W'' (W')⁻¹) - (1/2) (W'' (W')⁻¹)²`. -/
noncomputable def curveSchwarzianNC (W : ℝ → B) (t : ℝ) : B :=
  deriv (fun s => curvePreSchwarzian W s) t -
    (1 / 2 : ℝ) • (curvePreSchwarzian W t * curvePreSchwarzian W t)

/-- Analytic left-logarithmic noncommutative Schwarzian derivative of a curve `W : ℝ → B`:
`S_nc^L(W)(t) = d/dt ((W')⁻¹ W'') - (1/2) ((W')⁻¹ W'')²`. -/
noncomputable def curveLeftSchwarzianNC (W : ℝ → B) (t : ℝ) : B :=
  deriv (fun s => curveLeftPreSchwarzian W s) t -
    (1 / 2 : ℝ) • (curveLeftPreSchwarzian W t * curveLeftPreSchwarzian W t)

/-- Classical scalar Schwarzian derivative `S(φ)(t) = φ'''/φ' - (3/2)(φ''/φ')²`. -/
noncomputable def schwarzianScalar (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv^[3] φ t / deriv φ t - (3 / 2 : ℝ) * (deriv^[2] φ t / deriv φ t) ^ 2

private lemma eventually_differentiableAt_of_contDiffAt3 {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv f) s) ∧
      DifferentiableAt ℝ (deriv^[2] f) t := by
  obtain ⟨u, hu_nhds, hu⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨s, hsu, hs_open, hts⟩ := mem_nhds_iff.mp hu_nhds
  have hs_cd : ContDiffOn ℝ 3 f s := hu.mono hsu
  have h_at : ∀ y ∈ s, ContDiffAt ℝ 3 f y := fun _ hy =>
    (hs_open.contDiffOn_iff.mp hs_cd) hy
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hs_open.mem_nhds hts] with y hy
    exact (h_at y hy).differentiableAt (by norm_num)
  · filter_upwards [hs_open.mem_nhds hts] with y hy
    exact ((h_at y hy).derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
  · exact (((h_at t hts).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-- In a complete normed algebra, `Ring.inverse ∘ f` is `C^n` wherever `f` is `C^n` and
`f t` is a unit. -/
theorem contDiffAt_ringInverse_comp {f : ℝ → B} {t : ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f t) (hfu : IsUnit (f t)) :
    ContDiffAt ℝ n (fun s => Ring.inverse (f s)) t := by
  obtain ⟨u, hu⟩ := hfu
  have hinv : ContDiffAt ℝ n Ring.inverse (u : B) := contDiffAt_ringInverse ℝ u
  rw [hu] at hinv
  exact hinv.comp t hf

omit [CompleteSpace B] in
private lemma curveJet3_congr_eventuallyEq {F G : ℝ → B} {t : ℝ} (h : F =ᶠ[𝓝 t] G) :
    curveJet3 F t = curveJet3 G t := by
  have h0 : F t = G t := h.self_of_nhds
  have h1 : deriv F =ᶠ[𝓝 t] deriv G :=
    (eventually_eventually_nhds.2 h).mono fun _ hs => Filter.EventuallyEq.deriv_eq hs
  have h2 : deriv^[2] F =ᶠ[𝓝 t] deriv^[2] G :=
    (eventually_eventually_nhds.2 h1).mono fun _ hs => Filter.EventuallyEq.deriv_eq hs
  have h3 : deriv^[3] F t = deriv^[3] G t := Filter.EventuallyEq.deriv_eq h2
  exact NoncommDiffJet3.ext h0 h1.self_of_nhds h2.self_of_nhds h3

omit [CompleteSpace B] in
private lemma curveJet3_const (c : B) (t : ℝ) :
    curveJet3 (fun _ : ℝ => c) t = NoncommDiffJet3.const c := by
  have h1 : deriv (fun _ : ℝ => c) = (fun _ : ℝ => (0 : B)) := by
    funext s; exact deriv_const s c
  have h2 : deriv^[2] (fun _ : ℝ => c) = (fun _ : ℝ => (0 : B)) := by
    funext s; change deriv (deriv (fun _ : ℝ => c)) s = 0; rw [h1, deriv_const]
  have h3 : deriv^[3] (fun _ : ℝ => c) t = 0 := by
    change deriv (deriv^[2] (fun _ : ℝ => c)) t = 0; rw [h2, deriv_const]
  refine NoncommDiffJet3.ext rfl ?_ ?_ h3
  · change deriv (fun _ : ℝ => c) t = 0; rw [h1]
  · change deriv^[2] (fun _ : ℝ => c) t = 0; rw [h2]

omit [CompleteSpace B] in
private lemma curveJet3_add {F G : ℝ → B} {t : ℝ}
    (hF : ContDiffAt ℝ 3 F t) (hG : ContDiffAt ℝ 3 G t) :
    curveJet3 (fun s => F s + G s) t = curveJet3 F t + curveJet3 G t := by
  obtain ⟨hF1, hF2, hF3⟩ := eventually_differentiableAt_of_contDiffAt3 hF
  obtain ⟨hG1, hG2, hG3⟩ := eventually_differentiableAt_of_contDiffAt3 hG
  have h1 : deriv (fun s => F s + G s) =ᶠ[𝓝 t] fun s => deriv F s + deriv G s := by
    filter_upwards [hF1, hG1] with s hFs hGs
    exact (hFs.hasDerivAt.add hGs.hasDerivAt).deriv
  have h2 : deriv^[2] (fun s => F s + G s) =ᶠ[𝓝 t]
      fun s => deriv^[2] F s + deriv^[2] G s := by
    filter_upwards [eventually_eventually_nhds.2 h1, hF2, hG2] with s h1s hFs hGs
    change deriv (deriv (fun r => F r + G r)) s = deriv (deriv F) s + deriv (deriv G) s
    rw [Filter.EventuallyEq.deriv_eq h1s]
    exact (hFs.hasDerivAt.add hGs.hasDerivAt).deriv
  have h3 : deriv^[3] (fun s => F s + G s) t = deriv^[3] F t + deriv^[3] G t := by
    change deriv (deriv^[2] (fun s => F s + G s)) t =
      deriv (deriv^[2] F) t + deriv (deriv^[2] G) t
    rw [Filter.EventuallyEq.deriv_eq h2]
    exact (hF3.hasDerivAt.add hG3.hasDerivAt).deriv
  exact NoncommDiffJet3.ext rfl h1.self_of_nhds h2.self_of_nhds h3

omit [CompleteSpace B] in
private lemma curveJet3_mul {F G : ℝ → B} {t : ℝ}
    (hF : ContDiffAt ℝ 3 F t) (hG : ContDiffAt ℝ 3 G t) :
    curveJet3 (fun s => F s * G s) t = curveJet3 F t * curveJet3 G t := by
  obtain ⟨hF1, hF2, hF3⟩ := eventually_differentiableAt_of_contDiffAt3 hF
  obtain ⟨hG1, hG2, hG3⟩ := eventually_differentiableAt_of_contDiffAt3 hG
  have h1 : deriv (fun s => F s * G s) =ᶠ[𝓝 t]
      fun s => deriv F s * G s + F s * deriv G s := by
    filter_upwards [hF1, hG1] with s hFs hGs
    exact (hFs.hasDerivAt.mul hGs.hasDerivAt).deriv
  have h2 : deriv^[2] (fun s => F s * G s) =ᶠ[𝓝 t]
      fun s => deriv^[2] F s * G s + 2 * (deriv F s * deriv G s) + F s * deriv^[2] G s := by
    filter_upwards [eventually_eventually_nhds.2 h1, hF1, hF2, hG1, hG2]
      with s h1s hF1s hF2s hG1s hG2s
    change deriv (deriv (fun r => F r * G r)) s = _
    rw [Filter.EventuallyEq.deriv_eq h1s]
    have hd := (hF2s.hasDerivAt.mul hG1s.hasDerivAt).add (hF1s.hasDerivAt.mul hG2s.hasDerivAt)
    change HasDerivAt (fun x => deriv F x * G x + F x * deriv G x) _ s at hd
    rw [hd.deriv]
    change deriv^[2] F s * G s + deriv F s * deriv G s +
        (deriv F s * deriv G s + F s * deriv^[2] G s) =
      deriv^[2] F s * G s + 2 * (deriv F s * deriv G s) + F s * deriv^[2] G s
    rw [two_mul]
    abel
  have h3 : deriv^[3] (fun s => F s * G s) t =
      deriv^[3] F t * G t + 3 * (deriv^[2] F t * deriv G t) +
        3 * (deriv F t * deriv^[2] G t) + F t * deriv^[3] G t := by
    change deriv (deriv^[2] (fun s => F s * G s)) t = _
    rw [Filter.EventuallyEq.deriv_eq h2]
    have hF1t := hF1.self_of_nhds
    have hF2t := hF2.self_of_nhds
    have hG1t := hG1.self_of_nhds
    have hG2t := hG2.self_of_nhds
    have ha := hF3.hasDerivAt.mul hG1t.hasDerivAt
    have hb := (hasDerivAt_const t (2 : B)).mul (hF2t.hasDerivAt.mul hG2t.hasDerivAt)
    have hc := hF1t.hasDerivAt.mul hG3.hasDerivAt
    have hab := ha.add hb
    have habc := hab.add hc
    change HasDerivAt (fun s => deriv^[2] F s * G s +
        2 * (deriv F s * deriv G s) + F s * deriv^[2] G s) _ t at habc
    rw [habc.deriv]
    simp only [zero_mul, zero_add]
    change deriv^[3] F t * G t + deriv^[2] F t * deriv G t +
        2 * (deriv^[2] F t * deriv G t + deriv F t * deriv^[2] G t) +
        (deriv F t * deriv^[2] G t + F t * deriv^[3] G t) =
      deriv^[3] F t * G t + 3 * (deriv^[2] F t * deriv G t) +
        3 * (deriv F t * deriv^[2] G t) + F t * deriv^[3] G t
    noncomm_ring
  exact NoncommDiffJet3.ext rfl h1.self_of_nhds h2.self_of_nhds h3

/-- Derivative of the right-logarithmic pre-Schwarzian `Q = W'' (W')⁻¹` from local derivatives. -/
theorem hasDerivAt_curvePreSchwarzian_of_deriv {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    HasDerivAt (curvePreSchwarzian W)
      (deriv^[3] W t * Ring.inverse (deriv W t) -
        curvePreSchwarzian W t * curvePreSchwarzian W t) t := by
  have hinv := InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve
    hW2.hasDerivAt hWu
  have hprod := hW3.hasDerivAt.mul hinv
  exact hprod.congr_deriv (by
    simp only [curvePreSchwarzian]
    change deriv^[3] W t * Ring.inverse (deriv W t) +
        deriv (deriv W) t * -(Ring.inverse (deriv W t) * deriv (deriv W) t *
          Ring.inverse (deriv W t)) =
      deriv^[3] W t * Ring.inverse (deriv W t) -
        (deriv (deriv W) t * Ring.inverse (deriv W t)) *
          (deriv (deriv W) t * Ring.inverse (deriv W t))
    noncomm_ring)

/-- Derivative of the left-logarithmic pre-Schwarzian `P = (W')⁻¹ W''` from local derivatives. -/
theorem hasDerivAt_curveLeftPreSchwarzian_of_deriv {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    HasDerivAt (curveLeftPreSchwarzian W)
      (Ring.inverse (deriv W t) * deriv^[3] W t -
        curveLeftPreSchwarzian W t * curveLeftPreSchwarzian W t) t := by
  have hinv := InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve
    hW2.hasDerivAt hWu
  have hprod := hinv.mul hW3.hasDerivAt
  exact hprod.congr_deriv (by
    simp only [curveLeftPreSchwarzian]
    change -(Ring.inverse (deriv W t) * deriv (deriv W) t * Ring.inverse (deriv W t)) *
          deriv (deriv W) t +
        Ring.inverse (deriv W t) * deriv^[3] W t =
      Ring.inverse (deriv W t) * deriv^[3] W t -
        (Ring.inverse (deriv W t) * deriv (deriv W) t) *
          (Ring.inverse (deriv W t) * deriv (deriv W) t)
    noncomm_ring)

/-- Derivative of `curvePreSchwarzian W` for a `C^3` curve with invertible velocity. -/
theorem hasDerivAt_curvePreSchwarzian {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    HasDerivAt (curvePreSchwarzian W)
      (deriv^[3] W t * Ring.inverse (deriv W t) -
        curvePreSchwarzian W t * curvePreSchwarzian W t) t := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact hasDerivAt_curvePreSchwarzian_of_deriv hW2.self_of_nhds hW3 hWu

/-- Derivative of `curveLeftPreSchwarzian W` for a `C^3` curve with invertible velocity. -/
theorem hasDerivAt_curveLeftPreSchwarzian {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    HasDerivAt (curveLeftPreSchwarzian W)
      (Ring.inverse (deriv W t) * deriv^[3] W t -
        curveLeftPreSchwarzian W t * curveLeftPreSchwarzian W t) t := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact hasDerivAt_curveLeftPreSchwarzian_of_deriv hW2.self_of_nhds hW3 hWu

omit [CompleteSpace B] in
private lemma algebraMap_rat_eq_real_three_halves [Algebra ℚ B] :
    algebraMap ℚ B (3 / 2 : ℚ) = algebraMap ℝ B (3 / 2 : ℝ) := by
  have h2q : (2 : B) * algebraMap ℚ B (3 / 2 : ℚ) = (3 : B) := by
    calc (2 : B) * algebraMap ℚ B (3 / 2 : ℚ)
        = algebraMap ℚ B (2 : ℚ) * algebraMap ℚ B (3 / 2 : ℚ) := by simp [map_ofNat]
      _ = algebraMap ℚ B (2 * (3 / 2 : ℚ)) := (map_mul _ _ _).symm
      _ = algebraMap ℚ B (3 : ℚ) := by norm_num
      _ = (3 : B) := by simp [map_ofNat]
  have h2r : (2 : B) * algebraMap ℝ B (3 / 2 : ℝ) = (3 : B) := by
    calc (2 : B) * algebraMap ℝ B (3 / 2 : ℝ)
        = algebraMap ℝ B (2 : ℝ) * algebraMap ℝ B (3 / 2 : ℝ) := by simp [map_ofNat]
      _ = algebraMap ℝ B (2 * (3 / 2 : ℝ)) := (map_mul _ _ _).symm
      _ = algebraMap ℝ B (3 : ℝ) := by norm_num
      _ = (3 : B) := by simp [map_ofNat]
  have hhalf : algebraMap ℝ B (1 / 2 : ℝ) * (2 : B) = 1 := by
    calc algebraMap ℝ B (1 / 2 : ℝ) * (2 : B)
        = algebraMap ℝ B (1 / 2 : ℝ) * algebraMap ℝ B (2 : ℝ) := by simp [map_ofNat]
      _ = algebraMap ℝ B ((1 / 2 : ℝ) * 2) := (map_mul _ _ _).symm
      _ = algebraMap ℝ B 1 := by norm_num
      _ = 1 := map_one _
  calc algebraMap ℚ B (3 / 2 : ℚ)
      = (algebraMap ℝ B (1 / 2 : ℝ) * (2 : B)) * algebraMap ℚ B (3 / 2 : ℚ) := by
          rw [hhalf, one_mul]
    _ = algebraMap ℝ B (1 / 2 : ℝ) * ((2 : B) * algebraMap ℚ B (3 / 2 : ℚ)) := by
          rw [mul_assoc]
    _ = algebraMap ℝ B (1 / 2 : ℝ) * ((2 : B) * algebraMap ℝ B (3 / 2 : ℝ)) := by
          rw [h2q, h2r]
    _ = (algebraMap ℝ B (1 / 2 : ℝ) * (2 : B)) * algebraMap ℝ B (3 / 2 : ℝ) := by
          rw [← mul_assoc]
    _ = algebraMap ℝ B (3 / 2 : ℝ) := by rw [hhalf, one_mul]

/-- **Jet–Derivative Equivalence (Right-Log, Derivative Form):**
`curveSchwarzianNC W t = NoncommDiffJet3.schwarzianNC (curveJet3 W t)`. -/
theorem curveSchwarzianNC_eq_jet_of_deriv [Algebra ℚ B] {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    curveSchwarzianNC W t = NoncommDiffJet3.schwarzianNC (curveJet3 W t) := by
  have hd := (hasDerivAt_curvePreSchwarzian_of_deriv hW2 hW3 hWu).deriv
  unfold curveSchwarzianNC NoncommDiffJet3.schwarzianNC curveJet3
  rw [hd]
  dsimp only [curvePreSchwarzian]
  change deriv^[3] W t * Ring.inverse (deriv W t) -
      (deriv^[2] W t * Ring.inverse (deriv W t)) *
        (deriv^[2] W t * Ring.inverse (deriv W t)) -
      (1 / 2 : ℝ) • ((deriv^[2] W t * Ring.inverse (deriv W t)) *
        (deriv^[2] W t * Ring.inverse (deriv W t))) =
    deriv^[3] W t * Ring.inverse (deriv W t) -
      (3 / 2 : ℚ) • ((deriv^[2] W t * Ring.inverse (deriv W t)) ^ 2)
  set q := deriv^[2] W t * Ring.inverse (deriv W t)
  have hrat : (3 / 2 : ℚ) • (q ^ 2) = (3 / 2 : ℝ) • (q ^ 2) := by
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_rat_eq_real_three_halves]
  rw [hrat, sq]
  have h32 : (3 / 2 : ℝ) • (q * q) = q * q + (1 / 2 : ℝ) • (q * q) := by
    calc (3 / 2 : ℝ) • (q * q)
        = ((1 : ℝ) + 1 / 2) • (q * q) := by congr 1; norm_num
      _ = (1 : ℝ) • (q * q) + (1 / 2 : ℝ) • (q * q) := add_smul _ _ _
      _ = q * q + (1 / 2 : ℝ) • (q * q) := by rw [one_smul]
  rw [h32]
  abel

/-- **Jet–Derivative Equivalence (`S₂` Half-Form, Derivative Form):**
`curveSchwarzianNC W t = (1 / 2 : ℝ) • NoncommDiffJet3.schwarzian2 (curveJet3 W t)`. -/
theorem curveSchwarzianNC_eq_half_schwarzian2_of_deriv {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    curveSchwarzianNC W t = (1 / 2 : ℝ) • NoncommDiffJet3.schwarzian2 (curveJet3 W t) := by
  have hd := (hasDerivAt_curvePreSchwarzian_of_deriv hW2 hW3 hWu).deriv
  unfold curveSchwarzianNC NoncommDiffJet3.schwarzian2 curveJet3
  rw [hd]
  dsimp only [curvePreSchwarzian]
  change deriv^[3] W t * Ring.inverse (deriv W t) -
      (deriv^[2] W t * Ring.inverse (deriv W t)) *
        (deriv^[2] W t * Ring.inverse (deriv W t)) -
      (1 / 2 : ℝ) • ((deriv^[2] W t * Ring.inverse (deriv W t)) *
        (deriv^[2] W t * Ring.inverse (deriv W t))) =
    (1 / 2 : ℝ) • ((2 : ℤ) • (deriv^[3] W t * Ring.inverse (deriv W t)) -
      (3 : ℤ) • ((deriv^[2] W t * Ring.inverse (deriv W t)) ^ 2))
  set q := deriv^[2] W t * Ring.inverse (deriv W t)
  have h2z : ∀ x : B, (1 / 2 : ℝ) • ((2 : ℤ) • x) = x := fun x => by
    rw [two_zsmul, ← two_smul ℝ x, smul_smul]; norm_num
  have h3z : (1 / 2 : ℝ) • ((3 : ℤ) • (q ^ 2)) = q * q + (1 / 2 : ℝ) • (q * q) := by
    have h3s : (3 : ℤ) • (q ^ 2) = (3 : ℝ) • (q * q) := by
      calc (3 : ℤ) • (q ^ 2) = (2 + 1 : ℤ) • (q * q) := by rw [sq]; norm_num
        _ = (2 : ℤ) • (q * q) + (1 : ℤ) • (q * q) := add_zsmul _ 2 1
        _ = q * q + q * q + q * q := by rw [two_zsmul, one_zsmul]
        _ = ((1 + 1 + 1 : ℝ)) • (q * q) := by simp only [add_smul, one_smul]
        _ = (3 : ℝ) • (q * q) := by congr 1; norm_num
    rw [h3s, smul_smul]
    calc ((1 / 2 : ℝ) * 3) • (q * q)
        = (1 + 1 / 2 : ℝ) • (q * q) := by congr 1; norm_num
      _ = (1 : ℝ) • (q * q) + (1 / 2 : ℝ) • (q * q) := add_smul _ _ _
      _ = q * q + (1 / 2 : ℝ) • (q * q) := by rw [one_smul]
  rw [smul_sub, h2z, h3z]
  abel

/-- **Jet–Derivative Equivalence (Right-Log, `C^3` Form):**
`curveSchwarzianNC W t = NoncommDiffJet3.schwarzianNC (curveJet3 W t)`. -/
theorem curveSchwarzianNC_eq_jet [Algebra ℚ B] {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    curveSchwarzianNC W t = NoncommDiffJet3.schwarzianNC (curveJet3 W t) := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact curveSchwarzianNC_eq_jet_of_deriv hW2.self_of_nhds hW3 hWu

/-- **Jet–Derivative Equivalence (`S₂` Half-Form, `C^3` Form):**
`curveSchwarzianNC W t = (1 / 2 : ℝ) • NoncommDiffJet3.schwarzian2 (curveJet3 W t)`. -/
theorem curveSchwarzianNC_eq_half_schwarzian2 {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    curveSchwarzianNC W t = (1 / 2 : ℝ) • NoncommDiffJet3.schwarzian2 (curveJet3 W t) := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact curveSchwarzianNC_eq_half_schwarzian2_of_deriv hW2.self_of_nhds hW3 hWu

/-- **Jet–Derivative Equivalence (Left-Log, Derivative Form):**
`curveLeftSchwarzianNC W t = NoncommDiffJet3.leftSchwarzianNC (curveJet3 W t)`. -/
theorem curveLeftSchwarzianNC_eq_jet_of_deriv [Algebra ℚ B] {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    curveLeftSchwarzianNC W t = NoncommDiffJet3.leftSchwarzianNC (curveJet3 W t) := by
  have hd := (hasDerivAt_curveLeftPreSchwarzian_of_deriv hW2 hW3 hWu).deriv
  unfold curveLeftSchwarzianNC NoncommDiffJet3.leftSchwarzianNC curveJet3
  rw [hd]
  dsimp only [curveLeftPreSchwarzian]
  change Ring.inverse (deriv W t) * deriv^[3] W t -
      (Ring.inverse (deriv W t) * deriv^[2] W t) *
        (Ring.inverse (deriv W t) * deriv^[2] W t) -
      (1 / 2 : ℝ) • ((Ring.inverse (deriv W t) * deriv^[2] W t) *
        (Ring.inverse (deriv W t) * deriv^[2] W t)) =
    Ring.inverse (deriv W t) * deriv^[3] W t -
      (3 / 2 : ℚ) • ((Ring.inverse (deriv W t) * deriv^[2] W t) ^ 2)
  set p := Ring.inverse (deriv W t) * deriv^[2] W t
  have hrat : (3 / 2 : ℚ) • (p ^ 2) = (3 / 2 : ℝ) • (p ^ 2) := by
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_rat_eq_real_three_halves]
  rw [hrat, sq]
  have h32 : (3 / 2 : ℝ) • (p * p) = p * p + (1 / 2 : ℝ) • (p * p) := by
    calc (3 / 2 : ℝ) • (p * p)
        = ((1 : ℝ) + 1 / 2) • (p * p) := by congr 1; norm_num
      _ = (1 : ℝ) • (p * p) + (1 / 2 : ℝ) • (p * p) := add_smul _ _ _
      _ = p * p + (1 / 2 : ℝ) • (p * p) := by rw [one_smul]
  rw [h32]
  abel

/-- **Jet–Derivative Equivalence (Left-Log `S₂^L` Half-Form, Derivative Form):** -/
theorem curveLeftSchwarzianNC_eq_half_leftSchwarzian2_of_deriv {W : ℝ → B} {t : ℝ}
    (hW2 : DifferentiableAt ℝ (deriv W) t)
    (hW3 : DifferentiableAt ℝ (deriv^[2] W) t)
    (hWu : IsUnit (deriv W t)) :
    curveLeftSchwarzianNC W t =
      (1 / 2 : ℝ) • NoncommDiffJet3.leftSchwarzian2 (curveJet3 W t) := by
  have hd := (hasDerivAt_curveLeftPreSchwarzian_of_deriv hW2 hW3 hWu).deriv
  unfold curveLeftSchwarzianNC NoncommDiffJet3.leftSchwarzian2 curveJet3
  rw [hd]
  dsimp only [curveLeftPreSchwarzian]
  change Ring.inverse (deriv W t) * deriv^[3] W t -
      (Ring.inverse (deriv W t) * deriv^[2] W t) *
        (Ring.inverse (deriv W t) * deriv^[2] W t) -
      (1 / 2 : ℝ) • ((Ring.inverse (deriv W t) * deriv^[2] W t) *
        (Ring.inverse (deriv W t) * deriv^[2] W t)) =
    (1 / 2 : ℝ) • ((2 : ℤ) • (Ring.inverse (deriv W t) * deriv^[3] W t) -
      (3 : ℤ) • ((Ring.inverse (deriv W t) * deriv^[2] W t) ^ 2))
  set p := Ring.inverse (deriv W t) * deriv^[2] W t
  have h2z : ∀ x : B, (1 / 2 : ℝ) • ((2 : ℤ) • x) = x := fun x => by
    rw [two_zsmul, ← two_smul ℝ x, smul_smul]; norm_num
  have h3z : (1 / 2 : ℝ) • ((3 : ℤ) • (p ^ 2)) = p * p + (1 / 2 : ℝ) • (p * p) := by
    have h3s : (3 : ℤ) • (p ^ 2) = (3 : ℝ) • (p * p) := by
      calc (3 : ℤ) • (p ^ 2) = (2 + 1 : ℤ) • (p * p) := by rw [sq]; norm_num
        _ = (2 : ℤ) • (p * p) + (1 : ℤ) • (p * p) := add_zsmul _ 2 1
        _ = p * p + p * p + p * p := by rw [two_zsmul, one_zsmul]
        _ = ((1 + 1 + 1 : ℝ)) • (p * p) := by simp only [add_smul, one_smul]
        _ = (3 : ℝ) • (p * p) := by congr 1; norm_num
    rw [h3s, smul_smul]
    calc ((1 / 2 : ℝ) * 3) • (p * p)
        = (1 + 1 / 2 : ℝ) • (p * p) := by congr 1; norm_num
      _ = (1 : ℝ) • (p * p) + (1 / 2 : ℝ) • (p * p) := add_smul _ _ _
      _ = p * p + (1 / 2 : ℝ) • (p * p) := by rw [one_smul]
  rw [smul_sub, h2z, h3z]
  abel

/-- **Jet–Derivative Equivalence (Left-Log, `C^3` Form):** -/
theorem curveLeftSchwarzianNC_eq_jet [Algebra ℚ B] {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    curveLeftSchwarzianNC W t = NoncommDiffJet3.leftSchwarzianNC (curveJet3 W t) := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact curveLeftSchwarzianNC_eq_jet_of_deriv hW2.self_of_nhds hW3 hWu

/-- **Jet–Derivative Equivalence (Left-Log `S₂^L` Half-Form, `C^3` Form):** -/
theorem curveLeftSchwarzianNC_eq_half_leftSchwarzian2 {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hWu : IsUnit (deriv W t)) :
    curveLeftSchwarzianNC W t =
      (1 / 2 : ℝ) • NoncommDiffJet3.leftSchwarzian2 (curveJet3 W t) := by
  obtain ⟨_, hW2, hW3⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  exact curveLeftSchwarzianNC_eq_half_leftSchwarzian2_of_deriv hW2.self_of_nhds hW3 hWu

/-- Connection between `schwarzianScalar` and `curveSchwarzianNC` for `B = ℝ`. -/
theorem schwarzianScalar_eq_curveSchwarzianNC {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0) :
    schwarzianScalar φ t = curveSchwarzianNC φ t := by
  have hφu : IsUnit (deriv φ t) := isUnit_iff_ne_zero.mpr hφ1
  rw [curveSchwarzianNC_eq_jet hφ hφu]
  unfold schwarzianScalar NoncommDiffJet3.schwarzianNC curveJet3
  simp only [Ring.inverse_eq_inv', div_eq_mul_inv]
  rw [Rat.smul_def]
  push_cast
  rfl

omit [CompleteSpace B] in
private lemma schwarzian2_curvePreSchwarzian_eq {W : ℝ → B} {t : ℝ} :
    (1 / 2 : ℝ) • schwarzian2 (curvePreSchwarzian W t)
        (deriv (curvePreSchwarzian W) t) = curveSchwarzianNC W t := by
  unfold schwarzian2 curveSchwarzianNC
  have h2z : ∀ x : B, (1 / 2 : ℝ) • ((2 : ℤ) • x) = x := fun x => by
    rw [two_zsmul, ← two_smul ℝ x, smul_smul]; norm_num
  rw [smul_sub, h2z]

omit [CompleteSpace B] in
private lemma schwarzian2_curveLeftPreSchwarzian_eq {W : ℝ → B} {t : ℝ} :
    (1 / 2 : ℝ) • schwarzian2 (curveLeftPreSchwarzian W t)
        (deriv (curveLeftPreSchwarzian W) t) = curveLeftSchwarzianNC W t := by
  unfold schwarzian2 curveLeftSchwarzianNC
  have h2z : ∀ x : B, (1 / 2 : ℝ) • ((2 : ℤ) • x) = x := fun x => by
    rw [two_zsmul, ← two_smul ℝ x, smul_smul]; norm_num
  rw [smul_sub, h2z]

private lemma schwarzianScalar_eq_half_scalarSchwarzian2 {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0) :
    (1 / 2 : ℝ) * scalarSchwarzian2 (curvePreSchwarzian φ t)
        (deriv (curvePreSchwarzian φ) t) = schwarzianScalar φ t := by
  rw [schwarzianScalar_eq_curveSchwarzianNC hφ hφ1,
    ← schwarzian2_curvePreSchwarzian_eq (W := φ) (t := t)]
  unfold scalarSchwarzian2 schwarzian2
  rw [two_zsmul, ← two_mul]
  simp only [smul_eq_mul]

omit [CompleteSpace B] in
private lemma ringInverse_smul_unit {c : ℝ} {x : B} (hc : c ≠ 0) (hx : IsUnit x) :
    Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  let u : Bˣ :=
    { val := c • x
      inv := c⁻¹ • Ring.inverse x
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Ring.mul_inverse_cancel _ hx, one_smul]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Ring.inverse_mul_cancel _ hx, one_smul] }
  change Ring.inverse (u : B) = (u⁻¹ : Bˣ)
  rw [Ring.inverse_unit]

/-- **Chain-Rule Composition Law for `curveSchwarzianNC`:**
For any scalar reparametrization `φ : ℝ → ℝ` (`φ' ≠ 0`) and `C^3` operator curve `W : ℝ → B`
with invertible velocity, `S_nc(W ∘ φ) = (φ')² • (S_nc(W) ∘ φ) + S_scalar(φ) • 1`. -/
theorem curveSchwarzianNC_comp {W : ℝ → B} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0)
    (hW : ContDiffAt ℝ 3 W (φ t)) (hW1 : IsUnit (deriv W (φ t))) :
    curveSchwarzianNC (W ∘ φ) t =
      ((deriv φ t) ^ 2) • curveSchwarzianNC W (φ t) + (schwarzianScalar φ t) • (1 : B) := by
  obtain ⟨hφ_d1, hφ_d2, _⟩ := eventually_differentiableAt_of_contDiffAt3 hφ
  obtain ⟨hW_d1, hW_d2, _⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  have hφ_cont : ContinuousAt φ t := hφ.continuousAt
  have hφ1_ne : ∀ᶠ s in 𝓝 t, deriv φ s ≠ 0 :=
    (hφ_d2.self_of_nhds.continuousAt).eventually_ne hφ1
  have hW_d1_comp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ W (φ s) :=
    hφ_cont.eventually hW_d1
  have hW_d2_comp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv W) (φ s) :=
    hφ_cont.eventually hW_d2
  have hWu_comp : ∀ᶠ s in 𝓝 t, IsUnit (deriv W (φ s)) :=
    hφ_cont.eventually ((hW_d2.self_of_nhds.continuousAt).eventually (Units.isOpen.mem_nhds hW1))
  have hd1_eq : deriv (W ∘ φ) =ᶠ[𝓝 t] fun s => deriv φ s • deriv W (φ s) := by
    filter_upwards [hφ_d1, hW_d1_comp] with s hφs hWs
    exact (hWs.hasDerivAt.scomp s hφs.hasDerivAt).deriv
  have hd2_eq : deriv^[2] (W ∘ φ) =ᶠ[𝓝 t]
      fun s => deriv^[2] φ s • deriv W (φ s) + (deriv φ s * deriv φ s) • deriv^[2] W (φ s) := by
    filter_upwards [eventually_eventually_nhds.2 hd1_eq, hφ_d1, hφ_d2, hW_d2_comp]
      with s h1s hφ1s hφ2s hW2s
    change deriv (deriv (W ∘ φ)) s = _
    rw [Filter.EventuallyEq.deriv_eq h1s]
    have hcomp := hW2s.hasDerivAt.scomp s hφ1s.hasDerivAt
    have hsm := hφ2s.hasDerivAt.smul hcomp
    change HasDerivAt (fun x => deriv φ x • deriv W (φ x)) _ s at hsm
    rw [hsm.deriv, smul_smul, add_comm]
    rfl
  have hQ_eq : curvePreSchwarzian (W ∘ φ) =ᶠ[𝓝 t]
      fun s => algebraMap ℝ B (curvePreSchwarzian φ s) +
        deriv φ s • curvePreSchwarzian W (φ s) := by
    filter_upwards [hd1_eq, hd2_eq, hφ1_ne, hWu_comp] with s h1s h2s hφne hWus
    unfold curvePreSchwarzian
    change deriv^[2] (W ∘ φ) s * Ring.inverse (deriv (W ∘ φ) s) = _
    rw [h1s, h2s, ringInverse_smul_unit hφne hWus, add_mul, smul_mul_smul_comm,
      smul_mul_smul_comm, Ring.mul_inverse_cancel _ hWus]
    have hc1 : deriv^[2] φ s * (deriv φ s)⁻¹ = curvePreSchwarzian φ s := by
      simp [curvePreSchwarzian, Ring.inverse_eq_inv']
    have hc2 : (deriv φ s * deriv φ s) * (deriv φ s)⁻¹ = deriv φ s := by
      field_simp [hφne]
    rw [hc1, hc2, Algebra.smul_def, mul_one]
    rfl
  have hQ_t : curvePreSchwarzian (W ∘ φ) t =
      algebraMap ℝ B (curvePreSchwarzian φ t) + deriv φ t • curvePreSchwarzian W (φ t) :=
    hQ_eq.self_of_nhds
  have hφ_pre : HasDerivAt (curvePreSchwarzian φ) (deriv (curvePreSchwarzian φ) t) t :=
    (hasDerivAt_curvePreSchwarzian hφ (isUnit_iff_ne_zero.mpr hφ1)).differentiableAt.hasDerivAt
  have hW_pre : HasDerivAt (curvePreSchwarzian W) (deriv (curvePreSchwarzian W) (φ t)) (φ t) :=
    (hasDerivAt_curvePreSchwarzian hW hW1).differentiableAt.hasDerivAt
  have h_alg : HasDerivAt (fun s => algebraMap ℝ B (curvePreSchwarzian φ s))
      (algebraMap ℝ B (deriv (curvePreSchwarzian φ) t)) t := by
    have h := hφ_pre.smul_const (1 : B)
    change HasDerivAt (fun s => curvePreSchwarzian φ s • (1 : B))
      (deriv (curvePreSchwarzian φ) t • (1 : B)) t at h
    simpa only [Algebra.smul_def, mul_one] using h
  have h_prod : HasDerivAt (fun s => deriv φ s • curvePreSchwarzian W (φ s))
      (deriv^[2] φ t • curvePreSchwarzian W (φ t) +
        (deriv φ t * deriv φ t) • deriv (curvePreSchwarzian W) (φ t)) t := by
    have hc := hW_pre.scomp t hφ_d1.self_of_nhds.hasDerivAt
    have hs := hφ_d2.self_of_nhds.hasDerivAt.smul hc
    change HasDerivAt (fun s => deriv φ s • curvePreSchwarzian W (φ s))
      (deriv φ t • (deriv φ t • deriv (curvePreSchwarzian W) (φ t)) +
        deriv (deriv φ) t • curvePreSchwarzian W (φ t)) t at hs
    refine hs.congr_deriv ?_
    rw [smul_smul, add_comm]
    rfl
  have hdQ_t : deriv (curvePreSchwarzian (W ∘ φ)) t =
      algebraMap ℝ B (deriv (curvePreSchwarzian φ) t) +
        (curvePreSchwarzian φ t * deriv φ t) • curvePreSchwarzian W (φ t) +
        (deriv φ t * deriv φ t) • deriv (curvePreSchwarzian W) (φ t) := by
    rw [Filter.EventuallyEq.deriv_eq hQ_eq]
    have hsum := (h_alg.add h_prod)
    change HasDerivAt (fun s => algebraMap ℝ B (curvePreSchwarzian φ s) +
        deriv φ s • curvePreSchwarzian W (φ s)) _ t at hsum
    rw [hsum.deriv]
    have hsig : curvePreSchwarzian φ t * deriv φ t = deriv^[2] φ t := by
      simp only [curvePreSchwarzian, Ring.inverse_eq_inv']
      field_simp [hφ1]
      rfl
    rw [hsig, add_assoc]
  have hkern := schwarzian2_source_virasoro (deriv φ t) (curvePreSchwarzian φ t)
    (deriv (curvePreSchwarzian φ) t) (curvePreSchwarzian W (φ t)) (deriv (curvePreSchwarzian W) (φ t))
  dsimp only at hkern
  rw [← hQ_t, ← hdQ_t] at hkern
  have hhalf := congrArg (fun x : B => (1 / 2 : ℝ) • x) hkern
  rw [schwarzian2_curvePreSchwarzian_eq, smul_add, smul_comm (1 / 2 : ℝ) (deriv φ t * deriv φ t),
    schwarzian2_curvePreSchwarzian_eq] at hhalf
  have hscalar : (1 / 2 : ℝ) • algebraMap ℝ B (scalarSchwarzian2 (curvePreSchwarzian φ t)
        (deriv (curvePreSchwarzian φ) t)) = (schwarzianScalar φ t) • (1 : B) := by
    rw [Algebra.smul_def, ← map_mul, ← schwarzianScalar_eq_half_scalarSchwarzian2 hφ hφ1,
      Algebra.smul_def, mul_one]
  rw [hscalar, ← sq] at hhalf
  exact hhalf

/-- **Chain-Rule Composition Law for `curveLeftSchwarzianNC`:**
`S_nc^L(W ∘ φ) = (φ')² • (S_nc^L(W) ∘ φ) + S_scalar(φ) • 1`. -/
theorem curveLeftSchwarzianNC_comp {W : ℝ → B} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0)
    (hW : ContDiffAt ℝ 3 W (φ t)) (hW1 : IsUnit (deriv W (φ t))) :
    curveLeftSchwarzianNC (W ∘ φ) t =
      ((deriv φ t) ^ 2) • curveLeftSchwarzianNC W (φ t) + (schwarzianScalar φ t) • (1 : B) := by
  obtain ⟨hφ_d1, hφ_d2, _⟩ := eventually_differentiableAt_of_contDiffAt3 hφ
  obtain ⟨hW_d1, hW_d2, _⟩ := eventually_differentiableAt_of_contDiffAt3 hW
  have hφ_cont : ContinuousAt φ t := hφ.continuousAt
  have hφ1_ne : ∀ᶠ s in 𝓝 t, deriv φ s ≠ 0 :=
    (hφ_d2.self_of_nhds.continuousAt).eventually_ne hφ1
  have hW_d1_comp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ W (φ s) :=
    hφ_cont.eventually hW_d1
  have hW_d2_comp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv W) (φ s) :=
    hφ_cont.eventually hW_d2
  have hWu_comp : ∀ᶠ s in 𝓝 t, IsUnit (deriv W (φ s)) :=
    hφ_cont.eventually ((hW_d2.self_of_nhds.continuousAt).eventually (Units.isOpen.mem_nhds hW1))
  have hd1_eq : deriv (W ∘ φ) =ᶠ[𝓝 t] fun s => deriv φ s • deriv W (φ s) := by
    filter_upwards [hφ_d1, hW_d1_comp] with s hφs hWs
    exact (hWs.hasDerivAt.scomp s hφs.hasDerivAt).deriv
  have hd2_eq : deriv^[2] (W ∘ φ) =ᶠ[𝓝 t]
      fun s => deriv^[2] φ s • deriv W (φ s) + (deriv φ s * deriv φ s) • deriv^[2] W (φ s) := by
    filter_upwards [eventually_eventually_nhds.2 hd1_eq, hφ_d1, hφ_d2, hW_d2_comp]
      with s h1s hφ1s hφ2s hW2s
    change deriv (deriv (W ∘ φ)) s = _
    rw [Filter.EventuallyEq.deriv_eq h1s]
    have hcomp := hW2s.hasDerivAt.scomp s hφ1s.hasDerivAt
    have hsm := hφ2s.hasDerivAt.smul hcomp
    change HasDerivAt (fun x => deriv φ x • deriv W (φ x)) _ s at hsm
    rw [hsm.deriv, smul_smul, add_comm]
    rfl
  have hP_eq : curveLeftPreSchwarzian (W ∘ φ) =ᶠ[𝓝 t]
      fun s => algebraMap ℝ B (curvePreSchwarzian φ s) +
        deriv φ s • curveLeftPreSchwarzian W (φ s) := by
    filter_upwards [hd1_eq, hd2_eq, hφ1_ne, hWu_comp] with s h1s h2s hφne hWus
    unfold curveLeftPreSchwarzian
    change Ring.inverse (deriv (W ∘ φ) s) * deriv^[2] (W ∘ φ) s = _
    rw [h1s, h2s, ringInverse_smul_unit hφne hWus, mul_add, smul_mul_smul_comm,
      smul_mul_smul_comm, Ring.inverse_mul_cancel _ hWus]
    have hc1 : (deriv φ s)⁻¹ * deriv^[2] φ s = curvePreSchwarzian φ s := by
      simp [curvePreSchwarzian, Ring.inverse_eq_inv', mul_comm]
    have hc2 : (deriv φ s)⁻¹ * (deriv φ s * deriv φ s) = deriv φ s := by
      field_simp [hφne]
    rw [hc1, hc2, Algebra.smul_def, mul_one]
    rfl
  have hP_t : curveLeftPreSchwarzian (W ∘ φ) t =
      algebraMap ℝ B (curvePreSchwarzian φ t) + deriv φ t • curveLeftPreSchwarzian W (φ t) :=
    hP_eq.self_of_nhds
  have hφ_pre : HasDerivAt (curvePreSchwarzian φ) (deriv (curvePreSchwarzian φ) t) t :=
    (hasDerivAt_curvePreSchwarzian hφ (isUnit_iff_ne_zero.mpr hφ1)).differentiableAt.hasDerivAt
  have hW_pre : HasDerivAt (curveLeftPreSchwarzian W)
      (deriv (curveLeftPreSchwarzian W) (φ t)) (φ t) :=
    (hasDerivAt_curveLeftPreSchwarzian hW hW1).differentiableAt.hasDerivAt
  have h_alg : HasDerivAt (fun s => algebraMap ℝ B (curvePreSchwarzian φ s))
      (algebraMap ℝ B (deriv (curvePreSchwarzian φ) t)) t := by
    have h := hφ_pre.smul_const (1 : B)
    change HasDerivAt (fun s => curvePreSchwarzian φ s • (1 : B))
      (deriv (curvePreSchwarzian φ) t • (1 : B)) t at h
    simpa only [Algebra.smul_def, mul_one] using h
  have h_prod : HasDerivAt (fun s => deriv φ s • curveLeftPreSchwarzian W (φ s))
      (deriv^[2] φ t • curveLeftPreSchwarzian W (φ t) +
        (deriv φ t * deriv φ t) • deriv (curveLeftPreSchwarzian W) (φ t)) t := by
    have hc := hW_pre.scomp t hφ_d1.self_of_nhds.hasDerivAt
    have hs := hφ_d2.self_of_nhds.hasDerivAt.smul hc
    change HasDerivAt (fun s => deriv φ s • curveLeftPreSchwarzian W (φ s))
      (deriv φ t • (deriv φ t • deriv (curveLeftPreSchwarzian W) (φ t)) +
        deriv (deriv φ) t • curveLeftPreSchwarzian W (φ t)) t at hs
    refine hs.congr_deriv ?_
    rw [smul_smul, add_comm]
    rfl
  have hdP_t : deriv (curveLeftPreSchwarzian (W ∘ φ)) t =
      algebraMap ℝ B (deriv (curvePreSchwarzian φ) t) +
        (curvePreSchwarzian φ t * deriv φ t) • curveLeftPreSchwarzian W (φ t) +
        (deriv φ t * deriv φ t) • deriv (curveLeftPreSchwarzian W) (φ t) := by
    rw [Filter.EventuallyEq.deriv_eq hP_eq]
    have hsum := (h_alg.add h_prod)
    change HasDerivAt (fun s => algebraMap ℝ B (curvePreSchwarzian φ s) +
        deriv φ s • curveLeftPreSchwarzian W (φ s)) _ t at hsum
    rw [hsum.deriv]
    have hsig : curvePreSchwarzian φ t * deriv φ t = deriv^[2] φ t := by
      simp only [curvePreSchwarzian, Ring.inverse_eq_inv']
      field_simp [hφ1]
      rfl
    rw [hsig, add_assoc]
  have hkern := schwarzian2_source_virasoro (deriv φ t) (curvePreSchwarzian φ t)
    (deriv (curvePreSchwarzian φ) t) (curveLeftPreSchwarzian W (φ t))
    (deriv (curveLeftPreSchwarzian W) (φ t))
  dsimp only at hkern
  rw [← hP_t, ← hdP_t] at hkern
  have hhalf := congrArg (fun x : B => (1 / 2 : ℝ) • x) hkern
  rw [schwarzian2_curveLeftPreSchwarzian_eq, smul_add,
    smul_comm (1 / 2 : ℝ) (deriv φ t * deriv φ t), schwarzian2_curveLeftPreSchwarzian_eq] at hhalf
  have hscalar : (1 / 2 : ℝ) • algebraMap ℝ B (scalarSchwarzian2 (curvePreSchwarzian φ t)
        (deriv (curvePreSchwarzian φ) t)) = (schwarzianScalar φ t) • (1 : B) := by
    rw [Algebra.smul_def, ← map_mul, ← schwarzianScalar_eq_half_scalarSchwarzian2 hφ hφ1,
      Algebra.smul_def, mul_one]
  rw [hscalar, ← sq] at hhalf
  exact hhalf

section AnalyticSymplecticSchwarzian

variable [StarRing B]

/-- **Derivative of the Noncommutative Siegel Möbius Action:**
`(M • W)' = J̃(M, W)⁻¹ * W' * J(M, W)⁻¹`, preserving exact noncommutative factor order. -/
theorem hasDerivAt_siegelAction (M : SymplecticBlock2 B) {W : ℝ → B} {v : B} {t : ℝ}
    (hW : HasDerivAt W v t) (hJ : IsUnit (M.autJ (W t))) :
    HasDerivAt (fun s => siegelAction M (W s))
      (Ring.inverse (M.autJTilde (W t)) * v * Ring.inverse (M.autJ (W t))) t := by
  have hnum : HasDerivAt (fun s => M.A * W s + M.B₀) (M.A * v) t := by
    have h := ((hasDerivAt_const t M.A).mul hW).add_const M.B₀
    change HasDerivAt (fun s => M.A * W s + M.B₀) (0 * W t + M.A * v) t at h
    simpa only [zero_mul, zero_add] using h
  have hJ_deriv : HasDerivAt (fun s => M.autJ (W s)) (M.C * v) t := by
    have h := ((hasDerivAt_const t M.C).mul hW).add_const M.D
    change HasDerivAt (fun s => M.C * W s + M.D) (0 * W t + M.C * v) t at h
    simpa only [SymplecticBlock2.autJ, zero_mul, zero_add] using h
  have hJinv := InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve
    hJ_deriv hJ
  have hprod := hnum.mul hJinv
  refine hprod.congr_deriv ?_
  have hS : (M.A * W t + M.B₀) * Ring.inverse (M.autJ (W t)) = siegelAction M (W t) := rfl
  calc (M.A * v) * Ring.inverse (M.autJ (W t)) +
        (M.A * W t + M.B₀) * -(Ring.inverse (M.autJ (W t)) * (M.C * v) *
          Ring.inverse (M.autJ (W t)))
      = M.A * v * Ring.inverse (M.autJ (W t)) -
          ((M.A * W t + M.B₀) * Ring.inverse (M.autJ (W t))) * M.C * v *
            Ring.inverse (M.autJ (W t)) := by noncomm_ring
    _ = (M.A - siegelAction M (W t) * M.C) * v * Ring.inverse (M.autJ (W t)) := by
          rw [hS]; noncomm_ring
    _ = Ring.inverse (M.autJTilde (W t)) * v * Ring.inverse (M.autJ (W t)) := by
          rw [← ringInverse_autJTilde_eq M hJ]

/-- Smoothness (`C^n`) of the Möbius-transformed curve `s ↦ siegelAction M (W s)`. -/
theorem contDiffAt_siegelAction (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ} {n : WithTop ℕ∞}
    (hW : ContDiffAt ℝ n W t) (hJ : IsUnit (M.autJ (W t))) :
    ContDiffAt ℝ n (fun s => siegelAction M (W s)) t := by
  have hnum : ContDiffAt ℝ n (fun s => M.A * W s + M.B₀) t :=
    (contDiffAt_const.mul hW).add contDiffAt_const
  have hJ_cd : ContDiffAt ℝ n (fun s => M.autJ (W s)) t :=
    (contDiffAt_const.mul hW).add contDiffAt_const
  exact hnum.mul (contDiffAt_ringInverse_comp hJ_cd hJ)

/-- The 3-jet of `s ↦ siegelAction M (W s)` matches `siegelActionJet M (curveJet3 W t)`. -/
theorem curveJet3_siegelAction (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) :
    curveJet3 (fun s => siegelAction M (W s)) t = siegelActionJet M (curveJet3 W t) := by
  have hV : ContDiffAt ℝ 3 (fun s => siegelAction M (W s)) t :=
    contDiffAt_siegelAction M hW hJ
  have hJ_cd : ContDiffAt ℝ 3 (fun s => M.autJ (W s)) t :=
    (contDiffAt_const.mul hW).add contDiffAt_const
  have hJ_nhds : ∀ᶠ s in 𝓝 t, IsUnit (M.autJ (W s)) :=
    hJ_cd.continuousAt.eventually (Units.isOpen.mem_nhds hJ)
  have heq : (fun s => siegelAction M (W s) * M.autJ (W s)) =ᶠ[𝓝 t]
      (fun s => M.A * W s + M.B₀) := by
    filter_upwards [hJ_nhds] with s hs
    exact siegelAction_mul_autJ M hs
  have hjet_eq := curveJet3_congr_eventuallyEq heq
  rw [curveJet3_mul hV hJ_cd, curveJet3_add (contDiffAt_const.mul hW) contDiffAt_const,
    curveJet3_mul contDiffAt_const hW, curveJet3_const, curveJet3_const] at hjet_eq
  have hJ_jet : curveJet3 (fun s => M.autJ (W s)) t =
      NoncommDiffJet3.const M.C * curveJet3 W t + NoncommDiffJet3.const M.D := by
    change curveJet3 (fun s => M.C * W s + M.D) t = _
    rw [curveJet3_add (contDiffAt_const.mul hW) contDiffAt_const,
      curveJet3_mul contDiffAt_const hW, curveJet3_const, curveJet3_const]
  rw [hJ_jet] at hjet_eq
  have hJ_val : (NoncommDiffJet3.const M.C * curveJet3 W t +
      NoncommDiffJet3.const M.D).val = M.autJ (W t) := rfl
  have hinv := NoncommDiffJet3.mul_inv_of_isUnit (hJ_val ▸ hJ)
  calc curveJet3 (fun s => siegelAction M (W s)) t
      = curveJet3 (fun s => siegelAction M (W s)) t *
          ((NoncommDiffJet3.const M.C * curveJet3 W t + NoncommDiffJet3.const M.D) *
            NoncommDiffJet3.inv (NoncommDiffJet3.const M.C * curveJet3 W t +
              NoncommDiffJet3.const M.D)) := by rw [hinv, mul_one]
    _ = (curveJet3 (fun s => siegelAction M (W s)) t *
          (NoncommDiffJet3.const M.C * curveJet3 W t + NoncommDiffJet3.const M.D)) *
          NoncommDiffJet3.inv (NoncommDiffJet3.const M.C * curveJet3 W t +
            NoncommDiffJet3.const M.D) := by rw [mul_assoc]
    _ = siegelActionJet M (curveJet3 W t) := by rw [hjet_eq]; rfl

omit [NormedAlgebra ℝ B] [CompleteSpace B] [StarRing B] in
private lemma isUnit_ringInverse {x : B} (hx : IsUnit x) : IsUnit (Ring.inverse x) :=
  ⟨hx.unit⁻¹, (Ring.inverse_unit hx.unit).symm⟩

private lemma deriv_siegelAction_isUnit (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    IsUnit (deriv (fun s => siegelAction M (W s)) t) := by
  have hW1 : DifferentiableAt ℝ W t := hW.differentiableAt (by norm_num)
  rw [(hasDerivAt_siegelAction M hW1.hasDerivAt hJ).deriv]
  have hJT : IsUnit (M.autJTilde (W t)) := autJTilde_isUnit_of_autJ_isUnit M hJ
  exact ((isUnit_ringInverse hJT).mul hWu).mul (isUnit_ringInverse hJ)

/-- **Right-Logarithmic Noncommutative Operator Schwarzian Similarity Invariance:**
`curveSchwarzianNC (M • W) t = J̃(M, W t)⁻¹ * curveSchwarzianNC W t * J̃(M, W t)`. -/
theorem curveSchwarzianNC_siegelAction (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    curveSchwarzianNC (fun s => siegelAction M (W s)) t =
      Ring.inverse (M.autJTilde (W t)) * curveSchwarzianNC W t * M.autJTilde (W t) := by
  have hV : ContDiffAt ℝ 3 (fun s => siegelAction M (W s)) t :=
    contDiffAt_siegelAction M hW hJ
  have hVu : IsUnit (deriv (fun s => siegelAction M (W s)) t) :=
    deriv_siegelAction_isUnit M hW hJ hWu
  rw [curveSchwarzianNC_eq_half_schwarzian2 hV hVu, curveJet3_siegelAction M hW hJ,
    schwarzian2_siegelAction M hJ hWu, curveSchwarzianNC_eq_half_schwarzian2 hW hWu]
  change (1 / 2 : ℝ) • (Ring.inverse (M.autJTilde (W t)) *
      NoncommDiffJet3.schwarzian2 (curveJet3 W t) * M.autJTilde (W t)) =
    Ring.inverse (M.autJTilde (W t)) *
      ((1 / 2 : ℝ) • NoncommDiffJet3.schwarzian2 (curveJet3 W t)) * M.autJTilde (W t)
  rw [mul_smul_comm, smul_mul_assoc]

/-- **Left-Logarithmic Noncommutative Operator Schwarzian Similarity Invariance:**
`curveLeftSchwarzianNC (M • W) t = J(M, W t) * curveLeftSchwarzianNC W t * J(M, W t)⁻¹`. -/
theorem curveLeftSchwarzianNC_siegelAction (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    curveLeftSchwarzianNC (fun s => siegelAction M (W s)) t =
      M.autJ (W t) * curveLeftSchwarzianNC W t * Ring.inverse (M.autJ (W t)) := by
  have hV : ContDiffAt ℝ 3 (fun s => siegelAction M (W s)) t :=
    contDiffAt_siegelAction M hW hJ
  have hVu : IsUnit (deriv (fun s => siegelAction M (W s)) t) :=
    deriv_siegelAction_isUnit M hW hJ hWu
  rw [curveLeftSchwarzianNC_eq_half_leftSchwarzian2 hV hVu, curveJet3_siegelAction M hW hJ,
    leftSchwarzian2_siegelAction M hJ hWu, curveLeftSchwarzianNC_eq_half_leftSchwarzian2 hW hWu]
  change (1 / 2 : ℝ) • (M.autJ (W t) *
      NoncommDiffJet3.leftSchwarzian2 (curveJet3 W t) * Ring.inverse (M.autJ (W t))) =
    M.autJ (W t) * ((1 / 2 : ℝ) • NoncommDiffJet3.leftSchwarzian2 (curveJet3 W t)) *
      Ring.inverse (M.autJ (W t))
  rw [mul_smul_comm, smul_mul_assoc]

omit [CompleteSpace B] [StarRing B] in
private lemma contDiffAt_linear_shift (A W₀ : B) (t : ℝ) :
    ContDiffAt ℝ 3 (fun s : ℝ => s • A + W₀) t :=
  ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffAt

omit [CompleteSpace B] [StarRing B] in
private lemma curveJet3_linear_shift (A W₀ : B) (t : ℝ) :
    curveJet3 (fun s : ℝ => s • A + W₀) t = ⟨t • A + W₀, A, 0, 0⟩ := by
  have hderiv : ∀ s : ℝ, deriv (fun r : ℝ => r • A + W₀) s = A := fun s => by
    have h := ((hasDerivAt_id s).smul_const A).add_const W₀
    change HasDerivAt (fun r : ℝ => r • A + W₀) ((1 : ℝ) • A) s at h
    simpa only [one_smul] using h.deriv
  have hd2 : ∀ s : ℝ, deriv^[2] (fun r : ℝ => r • A + W₀) s = 0 := fun s => by
    change deriv (deriv (fun r : ℝ => r • A + W₀)) s = 0
    have hfun : deriv (fun r : ℝ => r • A + W₀) = fun _ => A := funext hderiv
    rw [hfun, deriv_const]
  have hd3 : deriv^[3] (fun r : ℝ => r • A + W₀) t = 0 := by
    change deriv (deriv^[2] (fun r : ℝ => r • A + W₀)) t = 0
    have hfun : deriv^[2] (fun r : ℝ => r • A + W₀) = fun _ => (0 : B) := funext hd2
    rw [hfun, deriv_const]
  exact NoncommDiffJet3.ext rfl (hderiv t) (hd2 t) hd3

omit [StarRing B] in
/-- **Affine Vanishing (Right-Log):** `curveSchwarzianNC (s ↦ s • A + W₀) t = 0`. -/
theorem curveSchwarzianNC_affine_eq_zero (A W₀ : B) (hA : IsUnit A) (t : ℝ) :
    curveSchwarzianNC (fun s : ℝ => s • A + W₀) t = 0 := by
  have hcd := contDiffAt_linear_shift A W₀ t
  have hjet := curveJet3_linear_shift A W₀ t
  have hWu : IsUnit (deriv (fun s : ℝ => s • A + W₀) t) := by
    change IsUnit (curveJet3 (fun s : ℝ => s • A + W₀) t).d1
    rw [hjet]; exact hA
  rw [curveSchwarzianNC_eq_half_schwarzian2 hcd hWu, hjet,
    NoncommDiffJet3.schwarzian2_of_d2_d3_zero rfl rfl, smul_zero]

omit [StarRing B] in
/-- **Affine Vanishing (Left-Log):** `curveLeftSchwarzianNC (s ↦ s • A + W₀) t = 0`. -/
theorem curveLeftSchwarzianNC_affine_eq_zero (A W₀ : B) (hA : IsUnit A) (t : ℝ) :
    curveLeftSchwarzianNC (fun s : ℝ => s • A + W₀) t = 0 := by
  have hcd := contDiffAt_linear_shift A W₀ t
  have hjet := curveJet3_linear_shift A W₀ t
  have hWu : IsUnit (deriv (fun s : ℝ => s • A + W₀) t) := by
    change IsUnit (curveJet3 (fun s : ℝ => s • A + W₀) t).d1
    rw [hjet]; exact hA
  rw [curveLeftSchwarzianNC_eq_half_leftSchwarzian2 hcd hWu, hjet,
    NoncommDiffJet3.leftSchwarzian2_of_d2_d3_zero rfl rfl, smul_zero]

/-- **Consequence 1 — Exact Möbius Orbit Annihilation (Right-Log):**
Every fractional-linear orbit `s ↦ siegelAction M (s • A + W₀)` annihilates `curveSchwarzianNC`. -/
theorem curveSchwarzianNC_moebius_orbit_eq_zero (M : SymplecticBlock2 B) (A W₀ : B)
    (hA : IsUnit A) {t : ℝ} (hJ : IsUnit (M.autJ (t • A + W₀))) :
    curveSchwarzianNC (fun s : ℝ => siegelAction M (s • A + W₀)) t = 0 := by
  have hcd := contDiffAt_linear_shift A W₀ t
  have hjet := curveJet3_linear_shift A W₀ t
  have hWu : IsUnit (deriv (fun s : ℝ => s • A + W₀) t) := by
    change IsUnit (curveJet3 (fun s : ℝ => s • A + W₀) t).d1
    rw [hjet]; exact hA
  rw [curveSchwarzianNC_siegelAction M hcd hJ hWu, curveSchwarzianNC_affine_eq_zero A W₀ hA t,
    mul_zero, zero_mul]

/-- Canonical unit-slope Möbius orbit annihilation: `S_nc(M • (s • 1 + W₀)) = 0`. -/
theorem curveSchwarzianNC_unit_moebius_orbit_eq_zero (M : SymplecticBlock2 B) (W₀ : B)
    {t : ℝ} (hJ : IsUnit (M.autJ (t • (1 : B) + W₀))) :
    curveSchwarzianNC (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0 :=
  curveSchwarzianNC_moebius_orbit_eq_zero M 1 W₀ isUnit_one hJ

/-- **Consequence 1 — Exact Möbius Orbit Annihilation (Left-Log):**
Every fractional-linear orbit `s ↦ siegelAction M (s • A + W₀)` annihilates `curveLeftSchwarzianNC`. -/
theorem curveLeftSchwarzianNC_moebius_orbit_eq_zero (M : SymplecticBlock2 B) (A W₀ : B)
    (hA : IsUnit A) {t : ℝ} (hJ : IsUnit (M.autJ (t • A + W₀))) :
    curveLeftSchwarzianNC (fun s : ℝ => siegelAction M (s • A + W₀)) t = 0 := by
  have hcd := contDiffAt_linear_shift A W₀ t
  have hjet := curveJet3_linear_shift A W₀ t
  have hWu : IsUnit (deriv (fun s : ℝ => s • A + W₀) t) := by
    change IsUnit (curveJet3 (fun s : ℝ => s • A + W₀) t).d1
    rw [hjet]; exact hA
  rw [curveLeftSchwarzianNC_siegelAction M hcd hJ hWu,
    curveLeftSchwarzianNC_affine_eq_zero A W₀ hA t, mul_zero, zero_mul]

/-- Canonical unit-slope Möbius orbit annihilation (Left-Log): `S_nc^L(M • (s • 1 + W₀)) = 0`. -/
theorem curveLeftSchwarzianNC_unit_moebius_orbit_eq_zero (M : SymplecticBlock2 B) (W₀ : B)
    {t : ℝ} (hJ : IsUnit (M.autJ (t • (1 : B) + W₀))) :
    curveLeftSchwarzianNC (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0 :=
  curveLeftSchwarzianNC_moebius_orbit_eq_zero M 1 W₀ isUnit_one hJ

/-- **Consequence 2 — Strict Cyclic Trace Invariance (Right-Log):**
`τ(S_nc(M • W)) = τ(S_nc(W))` for any cyclic additive trace `τ`. -/
theorem trace_curveSchwarzianNC_siegelAction {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x)) (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    τ (curveSchwarzianNC (fun s => siegelAction M (W s)) t) = τ (curveSchwarzianNC W t) := by
  have hJT : IsUnit (M.autJTilde (W t)) := autJTilde_isUnit_of_autJ_isUnit M hJ
  rw [curveSchwarzianNC_siegelAction M hW hJ hWu, hcyc, ← mul_assoc,
    Ring.mul_inverse_cancel _ hJT, one_mul]

/-- **Consequence 2 — Strict Cyclic Trace Invariance (Left-Log):**
`τ(S_nc^L(M • W)) = τ(S_nc^L(W))` for any cyclic additive trace `τ`. -/
theorem trace_curveLeftSchwarzianNC_siegelAction {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ x y : B, τ (x * y) = τ (y * x)) (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    τ (curveLeftSchwarzianNC (fun s => siegelAction M (W s)) t) =
      τ (curveLeftSchwarzianNC W t) := by
  rw [curveLeftSchwarzianNC_siegelAction M hW hJ hWu, hcyc, ← mul_assoc,
    Ring.inverse_mul_cancel _ hJ, one_mul]

end AnalyticSymplecticSchwarzian

end BanachCurveSchwarzian

section VirasoroProjectiveBridge

section NoncommProjectiveConnection

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Noncommutative Virasoro projective connection `P_c(W)(t) = -(c / 12) • S_nc(W)(t)`. -/
noncomputable def ncProjectiveConnection (c : ℝ) (W : ℝ → B) (t : ℝ) : B :=
  -(c / 12) • curveSchwarzianNC W t

/-- Left-logarithmic noncommutative Virasoro projective connection
`P_c^L(W)(t) = -(c / 12) • S_nc^L(W)(t)`. -/
noncomputable def ncLeftProjectiveConnection (c : ℝ) (W : ℝ → B) (t : ℝ) : B :=
  -(c / 12) • curveLeftSchwarzianNC W t

/-- **Homogeneous Target-Möbius Conjugation of `ncProjectiveConnection`:**
Under target operator Möbius `W ↦ M • W`, `ncProjectiveConnection` conjugates homogeneously
by `J̃(M, W t)` with **zero** inhomogeneous Virasoro shift. -/
theorem ncProjectiveConnection_siegelAction [StarRing B] (c : ℝ) (M : SymplecticBlock2 B)
    {W : ℝ → B} {t : ℝ} (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t)))
    (hWu : IsUnit (deriv W t)) :
    ncProjectiveConnection c (fun s => siegelAction M (W s)) t =
      Ring.inverse (M.autJTilde (W t)) * ncProjectiveConnection c W t * M.autJTilde (W t) := by
  unfold ncProjectiveConnection
  rw [curveSchwarzianNC_siegelAction M hW hJ hWu, mul_smul_comm, smul_mul_assoc]

/-- **Homogeneous Target-Möbius Conjugation of `ncLeftProjectiveConnection`:**
`P_c^L(M • W) = J(M, W) * P_c^L(W) * J(M, W)⁻¹`. -/
theorem ncLeftProjectiveConnection_siegelAction [StarRing B] (c : ℝ) (M : SymplecticBlock2 B)
    {W : ℝ → B} {t : ℝ} (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t)))
    (hWu : IsUnit (deriv W t)) :
    ncLeftProjectiveConnection c (fun s => siegelAction M (W s)) t =
      M.autJ (W t) * ncLeftProjectiveConnection c W t * Ring.inverse (M.autJ (W t)) := by
  unfold ncLeftProjectiveConnection
  rw [curveLeftSchwarzianNC_siegelAction M hW hJ hWu, mul_smul_comm, smul_mul_assoc]

/-- **Affine Scalar Reparametrization Law (Virasoro Coadjoint Cocycle):**
`P_c(W ∘ φ)(t) = (φ')² • P_c(W)(φ t) - ((c / 12) * S_scalar(φ)(t)) • 1_B`. -/
theorem ncProjectiveConnection_comp (c : ℝ) {W : ℝ → B} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0)
    (hW : ContDiffAt ℝ 3 W (φ t)) (hW1 : IsUnit (deriv W (φ t))) :
    ncProjectiveConnection c (W ∘ φ) t =
      ((deriv φ t) ^ 2) • ncProjectiveConnection c W (φ t) -
        ((c / 12) * schwarzianScalar φ t) • (1 : B) := by
  unfold ncProjectiveConnection
  rw [curveSchwarzianNC_comp hφ hφ1 hW hW1, smul_add, smul_comm (-(c / 12)) ((deriv φ t) ^ 2),
    smul_smul, smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- **Affine Scalar Reparametrization Law (Left-Logarithmic):** -/
theorem ncLeftProjectiveConnection_comp (c : ℝ) {W : ℝ → B} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0)
    (hW : ContDiffAt ℝ 3 W (φ t)) (hW1 : IsUnit (deriv W (φ t))) :
    ncLeftProjectiveConnection c (W ∘ φ) t =
      ((deriv φ t) ^ 2) • ncLeftProjectiveConnection c W (φ t) -
        ((c / 12) * schwarzianScalar φ t) • (1 : B) := by
  unfold ncLeftProjectiveConnection
  rw [curveLeftSchwarzianNC_comp hφ hφ1 hW hW1, smul_add, smul_comm (-(c / 12)) ((deriv φ t) ^ 2),
    smul_smul, smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- **Relative Difference Cancellation:**
Subtracting two trajectories cancels the central `((c / 12) * S_scalar(φ)) • 1_B` cocycle term
identically, making the relative difference homogeneous of weight 2 even when `1_B ∉ S₁`. -/
theorem ncProjectiveConnection_relative_comp (c : ℝ) {W₁ W₂ : ℝ → B} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hφ1 : deriv φ t ≠ 0)
    (hW₁ : ContDiffAt ℝ 3 W₁ (φ t)) (hW₁1 : IsUnit (deriv W₁ (φ t)))
    (hW₂ : ContDiffAt ℝ 3 W₂ (φ t)) (hW₂1 : IsUnit (deriv W₂ (φ t))) :
    ncProjectiveConnection c (W₁ ∘ φ) t - ncProjectiveConnection c (W₂ ∘ φ) t =
      ((deriv φ t) ^ 2) •
        (ncProjectiveConnection c W₁ (φ t) - ncProjectiveConnection c W₂ (φ t)) := by
  rw [ncProjectiveConnection_comp c hφ hφ1 hW₁ hW₁1,
    ncProjectiveConnection_comp c hφ hφ1 hW₂ hW₂1, smul_sub]
  abel

/-- Möbius orbit vanishing for `ncProjectiveConnection`. -/
theorem ncProjectiveConnection_moebius_orbit_eq_zero [StarRing B] (c : ℝ)
    (M : SymplecticBlock2 B) (W₀ : B) {t : ℝ}
    (hJ : IsUnit (M.autJ (t • (1 : B) + W₀))) :
    ncProjectiveConnection c (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0 := by
  unfold ncProjectiveConnection
  rw [curveSchwarzianNC_unit_moebius_orbit_eq_zero M W₀ hJ, smul_zero]

/-- Möbius orbit vanishing for `ncLeftProjectiveConnection`. -/
theorem ncLeftProjectiveConnection_moebius_orbit_eq_zero [StarRing B] (c : ℝ)
    (M : SymplecticBlock2 B) (W₀ : B) {t : ℝ}
    (hJ : IsUnit (M.autJ (t • (1 : B) + W₀))) :
    ncLeftProjectiveConnection c (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0 := by
  unfold ncLeftProjectiveConnection
  rw [curveLeftSchwarzianNC_unit_moebius_orbit_eq_zero M W₀ hJ, smul_zero]

/-- Cyclic trace invariance of `ncProjectiveConnection`. -/
theorem trace_ncProjectiveConnection_siegelAction [StarRing B] {R : Type*} [AddCommGroup R]
    (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (c : ℝ) (M : SymplecticBlock2 B) {W : ℝ → B} {t : ℝ}
    (hW : ContDiffAt ℝ 3 W t) (hJ : IsUnit (M.autJ (W t))) (hWu : IsUnit (deriv W t)) :
    τ (ncProjectiveConnection c (fun s => siegelAction M (W s)) t) =
      τ (ncProjectiveConnection c W t) := by
  have hJT : IsUnit (M.autJTilde (W t)) := autJTilde_isUnit_of_autJ_isUnit M hJ
  rw [ncProjectiveConnection_siegelAction c M hW hJ hWu, hcyc, ← mul_assoc,
    Ring.mul_inverse_cancel _ hJT, one_mul]

end NoncommProjectiveConnection

section BipolarSpecialization

open Filter Topology
open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Analysis.BipolarLogDifferential
open InfoGeometry.Conformal.BipolarSchwarzianProjectiveConnection
open InfoGeometry.Conformal.BipolarVirasoroProjectiveConnection

/-- Certified 3-jet of the bipolar logarithmic coordinate `W = log (s / (1 - s))`. -/
noncomputable def bipolarLogJet (s : ℂ) : NoncommDiffJet3 ℂ :=
  ⟨bipolarLog s, logarithmicJet₁ s, logarithmicJet₂ s, logarithmicJet₃ s⟩

/-- Specialization of `NoncommDiffJet3.schwarzianNC` at `B = ℂ` to `bipolarLogJet` recovers
`bipolarSchwarzian` identically on `punctured01`. -/
theorem noncommDiffJet3_schwarzianNC_bipolarLogJet {s : ℂ} :
    NoncommDiffJet3.schwarzianNC (bipolarLogJet s) = bipolarSchwarzian s := by
  unfold NoncommDiffJet3.schwarzianNC bipolarLogJet bipolarSchwarzian
    InfoGeometry.Conformal.ComplexSchwarzianJet.schwarzianJet
  simp only [Ring.inverse_eq_inv', div_eq_mul_inv]
  rw [Rat.smul_def]
  push_cast
  rfl

/-- Specialization of the `-(c / 12)` normalization to `bipolarLogJet` recovers
`bipolarProjectiveConnection c s` on `punctured01`. -/
theorem bipolarProjectiveConnection_eq_noncommDiffJet3 (c : ℂ) {s : ℂ}
    (hs : s ∈ punctured01) :
    -(c / 12 : ℂ) • NoncommDiffJet3.schwarzianNC (bipolarLogJet s) =
      bipolarProjectiveConnection c s := by
  rw [noncommDiffJet3_schwarzianNC_bipolarLogJet, smul_eq_mul,
    ← bipolarProjectiveConnection_eq_schwarzian c hs]

private lemma bipolarLog_ofReal_eventually_derivs {t : ℝ}
    (ht : (t : ℂ) ∈ punctured01)
    (hslit : crossRatio01 (t : ℂ) ∈ Complex.slitPlane) :
    (deriv (fun r : ℝ => bipolarLog (r : ℂ)) =ᶠ[𝓝 t] fun r : ℝ => logarithmicJet₁ (r : ℂ)) ∧
      (deriv^[2] (fun r : ℝ => bipolarLog (r : ℂ)) =ᶠ[𝓝 t]
        fun r : ℝ => logarithmicJet₂ (r : ℂ)) := by
  have hq_cont : ContinuousAt crossRatio01 (t : ℂ) :=
    (hasDerivAt_crossRatio01 ht.2).continuousAt
  have h_punct_nhds : ∀ᶠ r : ℝ in 𝓝 t, (r : ℂ) ∈ punctured01 :=
    Complex.continuous_ofReal.continuousAt.eventually (isOpen_punctured01.mem_nhds ht)
  have h_slit_nhds : ∀ᶠ r : ℝ in 𝓝 t, crossRatio01 (r : ℂ) ∈ Complex.slitPlane :=
    (hq_cont.comp Complex.continuous_ofReal.continuousAt).eventually
      (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hd1_eq : deriv (fun r : ℝ => bipolarLog (r : ℂ)) =ᶠ[𝓝 t]
      fun r : ℝ => logarithmicJet₁ (r : ℂ) := by
    filter_upwards [h_punct_nhds, h_slit_nhds] with r hr hsr
    exact (hasDerivAt_bipolarLog hr hsr).comp_ofReal.deriv
  have hd2_eq : deriv^[2] (fun r : ℝ => bipolarLog (r : ℂ)) =ᶠ[𝓝 t]
      fun r : ℝ => logarithmicJet₂ (r : ℂ) := by
    filter_upwards [eventually_eventually_nhds.2 hd1_eq, h_punct_nhds] with r h1r hr
    change deriv (deriv (fun y : ℝ => bipolarLog (y : ℂ))) r = logarithmicJet₂ (r : ℂ)
    rw [Filter.EventuallyEq.deriv_eq h1r]
    exact (hasDerivAt_logarithmicJet₁ hr).comp_ofReal.deriv
  exact ⟨hd1_eq, hd2_eq⟩

/-- Real-line curve 3-jet of `r ↦ bipolarLog (r : ℂ)` matches `bipolarLogJet (t : ℂ)` whenever
`(t : ℂ) ∈ punctured01` and `crossRatio01 (t : ℂ) ∈ Complex.slitPlane`. -/
theorem curveJet3_bipolarLog_ofReal {t : ℝ}
    (ht : (t : ℂ) ∈ punctured01)
    (hslit : crossRatio01 (t : ℂ) ∈ Complex.slitPlane) :
    curveJet3 (fun r : ℝ => bipolarLog (r : ℂ)) t = bipolarLogJet (t : ℂ) := by
  obtain ⟨hd1_eq, hd2_eq⟩ := bipolarLog_ofReal_eventually_derivs ht hslit
  have hd3_t : deriv^[3] (fun r : ℝ => bipolarLog (r : ℂ)) t = logarithmicJet₃ (t : ℂ) := by
    change deriv (deriv^[2] (fun y : ℝ => bipolarLog (y : ℂ))) t = logarithmicJet₃ (t : ℂ)
    rw [Filter.EventuallyEq.deriv_eq hd2_eq]
    exact (hasDerivAt_logarithmicJet₂ ht).comp_ofReal.deriv
  exact NoncommDiffJet3.ext rfl hd1_eq.self_of_nhds hd2_eq.self_of_nhds hd3_t

/-- Analytic `curveSchwarzianNC` of `r ↦ bipolarLog (r : ℂ)` agrees with `bipolarSchwarzian`. -/
theorem curveSchwarzianNC_bipolarLog_ofReal {t : ℝ}
    (ht : (t : ℂ) ∈ punctured01)
    (hslit : crossRatio01 (t : ℂ) ∈ Complex.slitPlane) :
    curveSchwarzianNC (fun r : ℝ => bipolarLog (r : ℂ)) t = bipolarSchwarzian (t : ℂ) := by
  obtain ⟨hd1_eq, hd2_eq⟩ := bipolarLog_ofReal_eventually_derivs ht hslit
  have hW2 : DifferentiableAt ℝ (deriv (fun r : ℝ => bipolarLog (r : ℂ))) t :=
    ((hasDerivAt_logarithmicJet₁ ht).comp_ofReal.differentiableAt).congr_of_eventuallyEq
      hd1_eq
  have hW3 : DifferentiableAt ℝ (deriv^[2] (fun r : ℝ => bipolarLog (r : ℂ))) t :=
    ((hasDerivAt_logarithmicJet₂ ht).comp_ofReal.differentiableAt).congr_of_eventuallyEq
      hd2_eq
  have hd1_t : deriv (fun r : ℝ => bipolarLog (r : ℂ)) t = logarithmicJet₁ (t : ℂ) :=
    hd1_eq.self_of_nhds
  have hjet1_ne : logarithmicJet₁ (t : ℂ) ≠ 0 := by
    rw [logarithmicJet₁, dlog01_eq_one_div_mul ht]
    exact one_div_ne_zero (mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2.symm))
  have hWu : IsUnit (deriv (fun r : ℝ => bipolarLog (r : ℂ)) t) := by
    rw [hd1_t]
    exact isUnit_iff_ne_zero.mpr hjet1_ne
  rw [curveSchwarzianNC_eq_jet_of_deriv hW2 hW3 hWu, curveJet3_bipolarLog_ofReal ht hslit,
    noncommDiffJet3_schwarzianNC_bipolarLogJet]

/-- Analytic `ncProjectiveConnection` of `r ↦ bipolarLog (r : ℂ)` agrees with
`bipolarProjectiveConnection` on `(0, 1)` (and any slit-plane real point in `punctured01`). -/
theorem ncProjectiveConnection_bipolarLog_ofReal (c : ℝ) {t : ℝ}
    (ht : (t : ℂ) ∈ punctured01)
    (hslit : crossRatio01 (t : ℂ) ∈ Complex.slitPlane) :
    ncProjectiveConnection c (fun r : ℝ => bipolarLog (r : ℂ)) t =
      bipolarProjectiveConnection (c : ℂ) (t : ℂ) := by
  unfold ncProjectiveConnection
  rw [curveSchwarzianNC_bipolarLog_ofReal ht hslit, Complex.real_smul]
  push_cast
  exact (bipolarProjectiveConnection_eq_schwarzian (c : ℂ) ht).symm

end BipolarSpecialization

section WittAndSchwingerBridge

open VirasoroProject
open VirasoroProject.WittAlgebra
open InfoGeometry.Conformal.BipolarVirasoroProjectiveConnection
open InfoGeometry.OperatorAlgebra.RestrictedGlVirasoroBridge

/-- **Witt/Virasoro $\mathfrak{sl}_2$ Annihilator:**
`virasoroCocycle` vanishes identically on the projective subalgebra
`span {lgen (-1), lgen 0, lgen 1}`. -/
theorem witt_virasoroCocycle_sl2_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {m n : ℤ} (hm : m ∈ ({-1, 0, 1} : Set ℤ)) :
    virasoroCocycle 𝕜 (lgen 𝕜 m) (lgen 𝕜 n) = 0 := by
  rw [virasoroCocycle_apply_lgen_lgen]
  split_ifs with h
  · rcases hm with rfl | rfl | rfl <;> norm_num
  · rfl

/-- **Virasoro Non-Vanishing Witness at `(m, n) = (2, -2)`:**
`virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) = 1 / 2 ≠ 0`. -/
theorem witt_virasoroCocycle_two_neg_two (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) = (1 / 2 : 𝕜) ∧
      virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) ≠ 0 := by
  have hval : virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) = (1 / 2 : 𝕜) := by
    rw [virasoroCocycle_apply_lgen_lgen]
    simp only [add_neg_cancel, ↓reduceIte]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- **Virasoro $\mathfrak{sl}_2$ Projective Connection Bridge:**
Pairs the algebraic `WittAlgebra.virasoroCocycle` vanishing on `{-1, 0, 1}` (and nontriviality
`1 / 2 ≠ 0` at `(2, -2)`), the analytic `ProjectiveVectorField.third` vanishing / Ward scaling,
and the vanishing of `curveSchwarzianNC` & `ncProjectiveConnection` on noncommutative
`SymplecticBlock2 B` Möbius orbits. -/
theorem virasoro_sl2_projective_bridge (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [StarRing B] :
    (∀ m ∈ ({-1, 0, 1} : Set ℤ), ∀ n ∈ ({-1, 0, 1} : Set ℤ),
      virasoroCocycle 𝕜 (lgen 𝕜 m) (lgen 𝕜 n) = 0) ∧
      (virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) = (1 / 2 : 𝕜) ∧
        virasoroCocycle 𝕜 (lgen 𝕜 2) (lgen 𝕜 (-2)) ≠ 0) ∧
      (∀ (c : ℂ) (v : ProjectiveVectorField) (s : ℂ), (c / 12) * v.third s = 0) ∧
      (∀ (c : ℝ) (M : SymplecticBlock2 B) (W₀ : B) (t : ℝ),
        IsUnit (M.autJ (t • (1 : B) + W₀)) →
          curveSchwarzianNC (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0 ∧
            ncProjectiveConnection c (fun s : ℝ => siegelAction M (s • (1 : B) + W₀)) t = 0) := by
  refine ⟨fun _ hm _ _ => witt_virasoroCocycle_sl2_zero 𝕜 hm,
    witt_virasoroCocycle_two_neg_two 𝕜,
    fun c v s => projectiveVectorField_centralTerm_zero c v s,
    fun c M W₀ t hJ => ⟨curveSchwarzianNC_unit_moebius_orbit_eq_zero M W₀ hJ,
      ncProjectiveConnection_moebius_orbit_eq_zero c M W₀ hJ⟩⟩

/-- **Restricted General Linear / Virasoro Central Extension Bridge:**
Exposes `RestrictedGlVirasoroBridge.schwingerCentralExtension_isCentralExtension` directly
alongside `curveSchwarzianNC` and `ncProjectiveConnection` in the same Virasoro module. -/
theorem schwinger_virasoro_central_extension.{u}
    {𝕜 A 𝓪 : Type u} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    [LieRing 𝓪] [LieAlgebra 𝕜 𝓪] [IsLieAbelian 𝓪]
    (S : SchattenLinearData 𝕜 A 𝓪) :
    VirasoroProject.LieAlgebra.IsCentralExtension
      (VirasoroProject.LieTwoCocycle.CentralExtension.emb (schwingerLieTwoCocycle S))
      (VirasoroProject.LieTwoCocycle.CentralExtension.proj (schwingerLieTwoCocycle S)) :=
  schwingerCentralExtension_isCentralExtension S

end WittAndSchwingerBridge

end VirasoroProjectiveBridge

end InfoGeometry.ModularForms.OperatorSiegelExtensions
