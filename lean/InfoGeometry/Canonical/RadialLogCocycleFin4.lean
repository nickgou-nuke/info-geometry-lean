/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.RelativisticLorentzMobiusBridge
import Mathlib.Tactic

/-!
# Direction-dependent radial log-cocycle of the Lorentz action on the future cone

On the future causal cone of `ℝ^{3,1}` the actual Lorentz action rescales the
affine (time) radius by a **positive, direction-dependent** factor.  Writing a
future vector as `X = r · ω` with `ω` in the time-`1` slice, the radial factor

`j(Λ, X) = (Λ · X)₀ / X₀`

is scale-invariant in `X`, hence a function of the direction `[X]` alone, and
satisfies the **multiplicative 1-cocycle** law

`j(Λ₂ Λ₁, X) = j(Λ₁, X) · j(Λ₂, Λ₁ · X)`.

Its logarithm `c = log ∘ j` is therefore an **additive** cocycle

`c(Λ₂ Λ₁, X) = c(Λ₁, X) + c(Λ₂, Λ₁ · X)`

along composed transformations.  This captures scale evolution without assuming
that every spherical direction expands equally (the factor genuinely depends on
`[X]`) and without any winding monodromy of the real logarithm (the factor is
positive, so `c` is real-valued and additive).

The direction-independent scalar law `log(J₁ J₂) = log J₁ + log J₂` proved in
`LieFlowLogJacobianBridge` is exactly the shadow of this cocycle on the
direction-independent (unimodular-radial) locus.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.RadialLogCocycleFin4

open Matrix
open InfoGeometry.Canonical.RelativisticLorentzMobiusBridge
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-- Time-component radial factor of a Lorentz matrix `Λ` on a vector `X` with
nonzero time component.  Scale-invariant in `X`, so it depends only on the
direction `[X]`. -/
def radialFactor (Λ : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  (Λ *ᵥ X) 0 / X 0

/-- Scale invariance: the radial factor depends only on the direction `[X]`. -/
theorem radialFactor_scale (Λ : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    radialFactor Λ (a • X) = radialFactor Λ X := by
  simp only [radialFactor, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

/-- Multiplicative 1-cocycle law for the radial factor over composed
transformations. -/
theorem radialFactor_mul (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ)
    (hX : X 0 ≠ 0) (h₁ : (Λ₁ *ᵥ X) 0 ≠ 0) :
    radialFactor (Λ₂ * Λ₁) X = radialFactor Λ₁ X * radialFactor Λ₂ (Λ₁ *ᵥ X) := by
  simp only [radialFactor, Matrix.mulVec_mulVec]
  field_simp [hX, h₁]

/-! ### Explicit longitudinal-boost action on `ℝ^{3,1}` -/

private lemma lorentzBoost_apply_zero (ζ : ℝ) (X : Fin 4 → ℝ) :
    (lorentzBoost ζ *ᵥ X) 0 = Real.cosh ζ * X 0 + Real.sinh ζ * X 3 := by
  simp [lorentzBoost, loxodromicFlow, Matrix.mulVec, P1, P2, P0, J3,
    Matrix.vecHead, Matrix.vecTail, Real.cosh_eq, Real.sinh_eq] <;> ring

private lemma lorentzBoost_apply_one (ζ : ℝ) (X : Fin 4 → ℝ) :
    (lorentzBoost ζ *ᵥ X) 1 = X 1 := by
  simp [lorentzBoost, loxodromicFlow, Matrix.mulVec, P1, P2, P0, J3,
    Matrix.vecHead, Matrix.vecTail]

private lemma lorentzBoost_apply_two (ζ : ℝ) (X : Fin 4 → ℝ) :
    (lorentzBoost ζ *ᵥ X) 2 = X 2 := by
  simp [lorentzBoost, loxodromicFlow, Matrix.mulVec, P1, P2, P0, J3,
    Matrix.vecHead, Matrix.vecTail]

private lemma lorentzBoost_apply_three (ζ : ℝ) (X : Fin 4 → ℝ) :
    (lorentzBoost ζ *ᵥ X) 3 = Real.sinh ζ * X 0 + Real.cosh ζ * X 3 := by
  simp [lorentzBoost, loxodromicFlow, Matrix.mulVec, P1, P2, P0, J3,
    Matrix.vecHead, Matrix.vecTail, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The future causal cone `η(X,X) ≥ 0`, `X₀ > 0`. -/
def futureCone (X : Fin 4 → ℝ) : Prop :=
  0 < X 0 ∧ X 0 ^ 2 ≥ X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

/-- On the future cone the time component of a boosted vector is **positive**
(the radial factor is positive and `X₀ > 0`). -/
theorem boost_time_pos (ζ : ℝ) {X : Fin 4 → ℝ} (hX : futureCone X) :
    0 < (lorentzBoost ζ *ᵥ X) 0 := by
  have hX3 : |X 3| ≤ X 0 := by
    have h3sq : X 3 ^ 2 ≤ X 0 ^ 2 := by nlinarith [hX.2, sq_nonneg (X 1), sq_nonneg (X 2)]
    have h := (abs_le_of_sq_le_sq h3sq) hX.1.le
    simpa only [abs_of_pos hX.1] using h
  have hc : 0 < Real.cosh ζ := Real.cosh_pos ζ
  have hsq : Real.cosh ζ ^ 2 - Real.sinh ζ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ζ
  have habs : |Real.sinh ζ| ^ 2 = Real.sinh ζ ^ 2 := sq_abs (Real.sinh ζ)
  have hcs : |Real.sinh ζ| < Real.cosh ζ := by nlinarith
  rw [lorentzBoost_apply_zero]
  have hlo := abs_le.mp hX3
  by_cases hs : 0 ≤ Real.sinh ζ
  · rw [abs_of_nonneg hs] at hcs
    have hmul := mul_le_mul_of_nonneg_left hlo.1 hs
    have hprod : 0 < (Real.cosh ζ - Real.sinh ζ) * X 0 :=
      mul_pos (by linarith) hX.1
    nlinarith
  · rw [abs_of_nonpos (by linarith : Real.sinh ζ ≤ 0)] at hcs
    have hmul := mul_le_mul_of_nonpos_left hlo.2 (by linarith : Real.sinh ζ ≤ 0)
    have hprod : 0 < (Real.cosh ζ + Real.sinh ζ) * X 0 :=
      mul_pos (by linarith) hX.1
    nlinarith

/-- On the future cone the radial factor of a boost is **positive**. -/
theorem radialFactor_pos_boost (ζ : ℝ) {X : Fin 4 → ℝ} (hX : futureCone X) :
    0 < radialFactor (lorentzBoost ζ) X :=
  div_pos (boost_time_pos ζ hX) hX.1

/-! ### Boosts preserve the future cone -/

/-- Longitudinal boosts map the future cone to itself. -/
theorem boost_futureCone (ζ : ℝ) {X : Fin 4 → ℝ} (hX : futureCone X) :
    futureCone (lorentzBoost ζ *ᵥ X) := by
  have hpos : 0 < (lorentzBoost ζ *ᵥ X) 0 := boost_time_pos ζ hX
  refine ⟨hpos, ?_⟩
  rw [lorentzBoost_apply_one, lorentzBoost_apply_two, lorentzBoost_apply_three,
    lorentzBoost_apply_zero]
  nlinarith [Real.cosh_sq_sub_sinh_sq ζ, hX.2, sq_nonneg (X 1), sq_nonneg (X 2)]

/-! ### The additive radial log-cocycle -/

/-- Logarithm of the radial factor: the additive radial cocycle. -/
def logRadialCocycle (Λ : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  Real.log (radialFactor Λ X)

/-- Additive 1-cocycle law for the radial log over composed transformations,
on the locus where both radial factors are positive. -/
theorem logRadialCocycle_mul (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ)
    (hX : X 0 ≠ 0) (h₁ : (Λ₁ *ᵥ X) 0 ≠ 0)
    (hj₁ : 0 < radialFactor Λ₁ X) (hj₂ : 0 < radialFactor Λ₂ (Λ₁ *ᵥ X)) :
    logRadialCocycle (Λ₂ * Λ₁) X =
      logRadialCocycle Λ₁ X + logRadialCocycle Λ₂ (Λ₁ *ᵥ X) := by
  simp only [logRadialCocycle]
  rw [radialFactor_mul Λ₁ Λ₂ X hX h₁, Real.log_mul (ne_of_gt hj₁) (ne_of_gt hj₂)]

/-- The radial log-cocycle over composed longitudinal boosts, on the future
cone.  The second argument is the **boosted direction** `Λ_ξ · X`, so the law
is genuinely direction-dependent. -/
theorem logRadialCocycle_boost (ζ ξ : ℝ) {X : Fin 4 → ℝ} (hX : futureCone X) :
    logRadialCocycle (lorentzBoost (ζ + ξ)) X =
      logRadialCocycle (lorentzBoost ξ) X +
        logRadialCocycle (lorentzBoost ζ) (lorentzBoost ξ *ᵥ X) := by
  rw [lorentzBoost_add]
  apply logRadialCocycle_mul
  · exact ne_of_gt hX.1
  · exact ne_of_gt (boost_futureCone ξ hX).1
  · exact radialFactor_pos_boost ξ hX
  · exact radialFactor_pos_boost ζ (boost_futureCone ξ hX)

/-! ### Genuine direction dependence and the axial reduction -/

/-- The two transverse null generators of the future cone. -/
def nullPlus : Fin 4 → ℝ := ![1, 0, 0, 1]
def nullMinus : Fin 4 → ℝ := ![1, 0, 0, -1]

theorem nullPlus_futureCone : futureCone nullPlus := by
  unfold futureCone nullPlus; norm_num

theorem nullMinus_futureCone : futureCone nullMinus := by
  unfold futureCone nullMinus; norm_num

/-- Radial factor on the `+z` null generator is `e^ζ`. -/
theorem radialFactor_nullPlus (ζ : ℝ) :
    radialFactor (lorentzBoost ζ) nullPlus = Real.exp ζ := by
  rw [radialFactor, lorentzBoost_apply_zero]
  simp [nullPlus, Real.cosh_add_sinh]

/-- Radial factor on the `-z` null generator is `e^{-ζ}`. -/
theorem radialFactor_nullMinus (ζ : ℝ) :
    radialFactor (lorentzBoost ζ) nullMinus = Real.exp (-ζ) := by
  rw [radialFactor, lorentzBoost_apply_zero]
  have h0 : nullMinus 0 = (1 : ℝ) := rfl
  have h3 : nullMinus 3 = (-1 : ℝ) := rfl
  rw [h0, h3, mul_one, mul_neg_one, div_one]
  exact Real.cosh_sub_sinh ζ

/-- Not every spherical direction expands equally: for nonzero rapidity the
`+z` and `-z` null generators have different radial factors. -/
theorem radialFactor_not_uniform (ζ : ℝ) (hζ : ζ ≠ 0) :
    radialFactor (lorentzBoost ζ) nullPlus ≠ radialFactor (lorentzBoost ζ) nullMinus := by
  rw [radialFactor_nullPlus, radialFactor_nullMinus]
  exact Real.exp_injective.ne (by intro h; apply hζ; linarith)

/-- On the loxodromic axis `nullPlus` the radial log-cocycle is the **real**
rapidity `ζ`, additive and free of winding monodromy. -/
theorem logRadialCocycle_axis (ζ : ℝ) :
    logRadialCocycle (lorentzBoost ζ) nullPlus = ζ := by
  simp [logRadialCocycle, radialFactor_nullPlus]

/-- The axis cocycle is ordinary additive rapidity composition (no winding). -/
theorem logRadialCocycle_axis_add (ζ ξ : ℝ) :
    logRadialCocycle (lorentzBoost (ζ + ξ)) nullPlus =
      logRadialCocycle (lorentzBoost ζ) nullPlus +
        logRadialCocycle (lorentzBoost ξ) nullPlus := by
  rw [logRadialCocycle_axis, logRadialCocycle_axis, logRadialCocycle_axis]

end InfoGeometry.Canonical.RadialLogCocycleFin4