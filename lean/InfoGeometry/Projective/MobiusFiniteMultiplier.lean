/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.MobiusLoxodromicSpectralParameter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multipliers in a marked pair of projective charts

Fix the two distinct points 0 and ∞. The map in the finite chart is multiplication
by a complex unit. Exchanging the marked points inverts this unit. The multiplier
distinguishes the identity, elliptic, hyperbolic and strictly loxodromic cases.
A nonidentity parabolic has only one fixed point and lies outside this family.
The normalization agrees with the existing diagonal spin action.
-/

noncomputable section

namespace InfoGeometry.Projective.MobiusFiniteMultiplier

open InfoGeometry.Projective.MobiusLoxodromicSpectralParameter
open scoped Classical

/-- The finite chart for the ordered fixed points 0 and ∞. -/
def action (μ : ℂˣ) (z : ℂ) : ℂ := (μ : ℂ) * z

theorem action_injective : Function.Injective action := by
  intro μ ν h
  apply Units.ext
  simpa [action] using congrFun h 1

theorem action_eq_id_iff (μ : ℂˣ) : action μ = id ↔ μ = 1 := by
  have h : action 1 = id := by funext z; simp [action]
  rw [← h, action_injective.eq_iff]

/-- On the overlap the reciprocal coordinate exchanges the two markings.
The equality extends to zero with Lean's total inverse. -/
theorem reciprocal_chart (μ : ℂˣ) (z : ℂ) :
    (action μ z⁻¹)⁻¹ = action μ⁻¹ z := by
  rw [action, action, mul_inv_rev, inv_inv, Units.val_inv_eq_inv_val, mul_comm]

theorem action_hasDerivAt (μ : ℂˣ) (z : ℂ) :
    HasDerivAt (action μ) (μ : ℂ) z :=
  hasDerivAt_const_mul (μ : ℂ)

theorem reciprocal_contracts_iff (μ : ℂˣ) :
    ‖(↑(μ⁻¹) : ℂ)‖ < 1 ↔ 1 < ‖(μ : ℂ)‖ := by
  rw [Units.val_inv_eq_inv_val, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr μ.ne_zero)]

theorem reciprocal_expands_iff (μ : ℂˣ) :
    1 < ‖(↑(μ⁻¹) : ℂ)‖ ↔ ‖(μ : ℂ)‖ < 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, one_lt_inv₀ (norm_pos_iff.mpr μ.ne_zero)]

/-- The log-radius coordinate on the punctured chart converts dilation to translation. -/
theorem log_norm_action (μ : ℂˣ) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖action μ z‖ = Real.log ‖(μ : ℂ)‖ + Real.log ‖z‖ := by
  rw [action, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr μ.ne_zero) (norm_ne_zero_iff.mpr hz)]

/-- A positive real multiplier has no rotational component. -/
def PositiveReal (μ : ℂˣ) : Prop := ∃ r : ℝ, 0 < r ∧ (μ : ℂ) = (r : ℂ)

private theorem positiveReal_inv_of {μ : ℂˣ} (h : PositiveReal μ) :
    PositiveReal μ⁻¹ := by
  obtain ⟨r, hr, hμ⟩ := h
  exact ⟨r⁻¹, inv_pos.mpr hr, by rw [Units.val_inv_eq_inv_val, hμ, Complex.ofReal_inv]⟩

theorem positiveReal_inv (μ : ℂˣ) : PositiveReal μ⁻¹ ↔ PositiveReal μ := by
  refine ⟨fun h => ?_, positiveReal_inv_of⟩
  simpa only [inv_inv] using positiveReal_inv_of h

theorem eq_one_of_norm_one_of_positive {μ : ℂˣ}
    (hn : ‖(μ : ℂ)‖ = 1) (hp : PositiveReal μ) : μ = 1 := by
  obtain ⟨r, hr, hμ⟩ := hp
  rw [hμ, Complex.norm_of_nonneg hr.le] at hn
  apply Units.ext
  simp [hμ, hn]

/-- Here hyperbolic and strictly loxodromic are disjoint. -/
inductive Kind where
  | identity
  | elliptic
  | hyperbolic
  | strictlyLoxodromic

def classify (μ : ℂˣ) : Kind :=
  if μ = 1 then .identity
  else if ‖(μ : ℂ)‖ = 1 then .elliptic
  else if PositiveReal μ then .hyperbolic
  else .strictlyLoxodromic

theorem classify_identity_iff (μ : ℂˣ) : classify μ = .identity ↔ μ = 1 := by
  by_cases hμ : μ = 1
  · simp [classify, hμ]
  · by_cases hn : ‖(μ : ℂ)‖ = 1
    · simp [classify, hμ, hn]
    · by_cases hp : PositiveReal μ <;> simp [classify, hμ, hn, hp]

theorem classify_elliptic_iff (μ : ℂˣ) :
    classify μ = .elliptic ↔ μ ≠ 1 ∧ ‖(μ : ℂ)‖ = 1 := by
  by_cases hμ : μ = 1
  · simp [classify, hμ]
  · by_cases hn : ‖(μ : ℂ)‖ = 1
    · simp [classify, hμ, hn]
    · by_cases hp : PositiveReal μ <;> simp [classify, hμ, hn, hp]

theorem classify_hyperbolic_iff (μ : ℂˣ) :
    classify μ = .hyperbolic ↔ μ ≠ 1 ∧ PositiveReal μ := by
  by_cases hμ : μ = 1
  · simp [hμ, classify]
  by_cases hn : ‖(μ : ℂ)‖ = 1
  · have hp : ¬ PositiveReal μ := fun h => hμ (eq_one_of_norm_one_of_positive hn h)
    simp [classify, hμ, hn, hp]
  · by_cases hp : PositiveReal μ <;> simp [classify, hμ, hn, hp]

theorem classify_strictlyLoxodromic_iff (μ : ℂˣ) :
    classify μ = .strictlyLoxodromic ↔ ‖(μ : ℂ)‖ ≠ 1 ∧ ¬ PositiveReal μ := by
  by_cases hμ : μ = 1
  · simp [hμ, classify]
  · by_cases hn : ‖(μ : ℂ)‖ = 1
    · simp [classify, hμ, hn]
    · by_cases hp : PositiveReal μ <;> simp [classify, hμ, hn, hp]

/-- Under the broad convention, hyperbolic transformations are loxodromic as well. -/
theorem broad_loxodromic_iff (μ : ℂˣ) :
    ‖(μ : ℂ)‖ ≠ 1 ↔ classify μ = .hyperbolic ∨ classify μ = .strictlyLoxodromic := by
  by_cases hμ : μ = 1
  · simp [hμ, classify]
  · by_cases hn : ‖(μ : ℂ)‖ = 1
    · simp [classify, hμ, hn]
    · by_cases hp : PositiveReal μ <;> simp [classify, hμ, hn, hp]

theorem classify_inv (μ : ℂˣ) : classify μ⁻¹ = classify μ := by
  simp only [classify, inv_eq_one, Units.val_inv_eq_inv_val, norm_inv, positiveReal_inv]

/-- Rapidity on the diagonal spin lift gives twice the exponent downstairs. -/
def multiplier (κ : ℂ) : ℂˣ := Units.mk0 (Complex.exp (2 * κ)) (Complex.exp_ne_zero _)

theorem asMobius_eq_action (κ z : ℂ) :
    projectiveAction (asMobius κ) z = action (multiplier κ) z :=
  asMobius_action κ z

theorem log_norm_multiplier (κ : ℂ) :
    Real.log ‖(multiplier κ : ℂ)‖ = 2 * κ.re := by
  change Real.log ‖Complex.exp (2 * κ)‖ = _
  rw [Complex.norm_exp, Real.log_exp]
  simp

theorem multiplier_neg (κ : ℂ) : multiplier (-κ) = (multiplier κ)⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  change Complex.exp (2 * -κ) = (Complex.exp (2 * κ))⁻¹
  rw [mul_neg, Complex.exp_neg]

theorem multiplier_deck (κ : ℂ) (n : ℤ) :
    multiplier (deckRapidity κ n) = multiplier κ :=
  Units.ext (deckRapidity_exp_two_invariant κ n)

theorem classify_deck (κ : ℂ) (n : ℤ) :
    classify (multiplier (deckRapidity κ n)) = classify (multiplier κ) := by
  rw [multiplier_deck]

/-- A phase π on the lift has multiplier one downstairs. -/
theorem pi_phase_is_identity :
    classify (multiplier (complexRapidity 0 Real.pi)) = .identity := by
  rw [classify_identity_iff]
  apply Units.ext
  change Complex.exp (2 * complexRapidity 0 Real.pi) = 1
  have h : 2 * complexRapidity 0 Real.pi = 2 * (Real.pi : ℂ) * Complex.I := by
    simp [complexRapidity]
    ring
  rw [h, Complex.exp_two_pi_mul_I]

end InfoGeometry.Projective.MobiusFiniteMultiplier

end
