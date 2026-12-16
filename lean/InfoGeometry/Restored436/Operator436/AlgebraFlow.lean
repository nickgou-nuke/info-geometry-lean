/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Operator436.Peirce
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Jordan associators, logistic coordinates and left/right logarithmic forms

The normalized Jordan identity follows the repository real-algebra owner.
Differentiation of the logistic coordinate is on its open interval.
-/

namespace InfoGeometry.Arithmetic.AlgebraFlow

noncomputable section
variable {A : Type*} [Ring A] [Algebra ℝ A]

def jordan (x y : A) : A := (1 / 2 : ℝ) • (x * y + y * x)

theorem associator (x y z : A) :
    jordan (jordan x y) z - jordan x (jordan y z) =
      (1 / 4 : ℝ) • (y * (x * z - z * x) - (x * z - z * x) * y) := by
  simp only [jordan, smul_add, smul_sub, add_mul, mul_add, sub_mul, mul_sub]
  norm_num [smul_smul]
  noncomm_ring

theorem associator_zero_iff (x y z : A) :
    jordan (jordan x y) z = jordan x (jordan y z) ↔
      Commute y (x * z - z * x) := by
  rw [← sub_eq_zero, associator]
  change _ ↔ y * (x * z - z * x) = (x * z - z * x) * y
  rw [smul_eq_zero_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_eq_zero]

/-- Noncommuting endpoints can still have a zero associator at a middle input. -/
theorem noncommuting_zero_associator :
    ∃ x z : Matrix (Fin 2) (Fin 2) ℝ, x * z ≠ z * x ∧
      jordan (jordan x 1) z = jordan x (jordan 1 z) := by
  obtain ⟨x, z, h⟩ := PointCount.exists_noncommuting (R := ℝ)
  exact ⟨x, z, h, (associator_zero_iff _ _ _).mpr (Commute.one_left _)⟩

def interpolation (x y : A) (p : ℝ) : A := (1 - p) • x + p • y

theorem interpolation_commutator (x y : A) (p q : ℝ) :
    interpolation x y p * interpolation x y q - interpolation x y q * interpolation x y p =
      (q - p) • (x * y - y * x) := by
  simp only [interpolation, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

def logit (p : ℝ) := Real.log (p / (1 - p))

theorem logit_derivative {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    HasDerivAt logit (1 / (p * (1 - p))) p := by
  have hp := h₀.ne'
  have hq : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  have hd := ((hasDerivAt_id p).div ((hasDerivAt_const p 1).sub (hasDerivAt_id p)) hq).log
    (div_ne_zero hp hq)
  apply hd.congr_deriv
  dsimp only [Pi.sub_apply, Pi.div_apply, id_eq]
  field_simp
  ring

theorem connection_coefficient (x y : A) {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    p⁻¹ • x + (1 - p)⁻¹ • y =
      (1 / (p * (1 - p))) • interpolation x y p := by
  have hp := h₀.ne'
  have hq : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  simp only [interpolation, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

end

section TwoActions

variable {A M : Type*} [Ring A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M]

/-- The left/right difference depends only on the two actions on the derivative value. -/
theorem left_right_difference (dx du : M) (u : Aˣ) :
    (dx - (↑u⁻¹ : A) • du) - (dx - (MulOpposite.op (↑u⁻¹ : A)) • du) =
      (MulOpposite.op (↑u⁻¹ : A)) • du - (↑u⁻¹ : A) • du := by
  abel

end TwoActions

section RingForms

variable {A : Type*} [Ring A]

theorem left_right_conjugacy (du : A) (u : Aˣ) :
    (u : A) * ((↑u⁻¹ : A) * du) * ↑u⁻¹ = du * ↑u⁻¹ := by
  simp [← mul_assoc]

/-- A Leibniz map differentiates a unit inverse in the required operator order. -/
theorem deriv_unit_inverse (d : A →+ A)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (u : Aˣ) :
    d (↑u⁻¹ : A) = -(↑u⁻¹ : A) * d (u : A) * ↑u⁻¹ := by
  have h₁ : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, one_mul] at h
    exact add_eq_left.mp h.symm
  have h := hd (u : A) ↑u⁻¹
  simp only [Units.mul_inv, h₁] at h
  have hh := congrArg (fun x : A => (↑u⁻¹ : A) * x) h
  simp only [mul_zero, mul_add, ← mul_assoc, Units.inv_mul, one_mul] at hh
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_right hh.symm

end RingForms
end InfoGeometry.Arithmetic.AlgebraFlow
