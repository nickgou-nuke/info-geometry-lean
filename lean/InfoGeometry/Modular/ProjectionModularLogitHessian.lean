/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Inverse-Free Longo Polarizer Two-Sided Inverse, Dual Determinant Barriers, and Logit Pullback Hessian

This module formalizes two further pillars of the Rieffel–van Daele–Longo synthesis:

1. **Inverse-Free Longo Polarizer Two-Sided Inverse**:
   Over `[Ring R] [AddCommGroup V] [Module R V]` with projections `P Q : V →ₗ[R] V`
   and complex structure `I : V →ₗ[R] V` (`I² = -1`, `I(Ran Q) ⊆ ker P`,
   `I(ker P) ⊆ Ran Q`), the polarizer `polarizer P I v := -(P (I v))` satisfies:
   - `cutPair_of_polarizer`: for every `h ∈ Ran P`, `CutPair P Q (I (polarizer P I h)) h`.
   - `polarizer_right_inv_of_cutPair`: for any `y ∈ Ran P` with `CutPair P Q (I y) u`,
     `polarizer P I u = y` — proving the unbounded two-sided inverse without boundedness of `B⁻¹`.
   - `polarizer_injective_of_disjoint`: factoriality (`Ran P ∩ Ran Q = {0}`) implies
     injectivity of `polarizer P I` on `Ran P`.
2. **Dual Determinant Barriers (`Φ_cut`, `Φ_mod`, `Φ_joint`) & Pullback Hessian**:
   - `phiCut b := -Real.log (b ^ 2)`, `phiMod b := -Real.log (1 - b ^ 2)`,
     `phiJoint b := phiCut b + phiMod b`.
   - Exact hyperbolic substitutions `phiMod (tanh η) = 2 * log (cosh η)` and
     `phiCut (tanh η) = -2 * log |tanh η|`.
   - Exact first derivatives, global minimum `log 4 ≤ phiJoint b` on `(0, 1)` attained
     at `b = 1 / √2` (`b² = 1/2`), and the pullback Hessian factor cancellation
     `(1 / (((1 + b) / 2) * (1 - (1 + b) / 2))) * (1 / 2)² = 1 / (1 - b²)`.
-/

namespace InfoGeometry.Modular.ProjectionModularLogitHessian

open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph

section InverseFreePolarizer

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Longo's polarizer operator `D_L v = - P (I v)` on a real module `V`. -/
def polarizer (P I : V →ₗ[R] V) (v : V) : V :=
  -(P (I v))

theorem polarizer_mem_ran {P I : V →ₗ[R] V} (hP : ∀ v, P (P v) = P v) (v : V) :
    P (polarizer P I v) = polarizer P I v := by
  dsimp only [polarizer]
  rw [P.map_neg, hP (I v)]

/-- **Right/Range Inclusion for Longo's Polarizer**: for every `h ∈ Ran P`,
`(I (D_L h), h)` lies in the inverse-free cutting graph `CutPair P Q`. -/
theorem cutPair_of_polarizer {P Q I : V →ₗ[R] V}
    (hP : ∀ v, P (P v) = P v)
    (hI2 : ∀ v, I (I v) = -v)
    (hIKer : ∀ v, P v = 0 → Q (I v) = I v)
    {h : V} (hh : P h = h) :
    CutPair P Q (I (polarizer P I h)) h := by
  refine ⟨hh, ?_⟩
  let z : V := I h - P (I h)
  have hzP : P z = 0 := by
    dsimp only [z]
    rw [P.map_sub, hP (I h), sub_self]
  have hid : I (polarizer P I h) - h = I z := by
    dsimp only [polarizer, z]
    rw [I.map_neg, I.map_sub, hI2 h]
    abel
  rw [hid]
  exact hIKer z hzP

/-- **Two-Sided Unbounded Inverse (Domain Side)**: whenever `y ∈ Ran P` and `I y ∈ Dom Π_L`
via `CutPair P Q (I y) u`, applying the polarizer recovers `D_L u = y` (no `B⁻¹` boundedness!). -/
theorem polarizer_right_inv_of_cutPair {P Q I : V →ₗ[R] V}
    (hI2 : ∀ v, I (I v) = -v)
    (hIQ : ∀ v, Q v = v → P (I v) = 0)
    {y u : V} (hy : P y = y) (hcut : CutPair P Q (I y) u) :
    polarizer P I u = y := by
  have hzero : P (I (I y - u)) = 0 := hIQ (I y - u) hcut.2
  rw [I.map_sub, hI2 y, P.map_sub, P.map_neg, hy] at hzero
  dsimp only [polarizer]
  have heq : -y = P (I u) := sub_eq_zero.mp hzero
  rw [← heq, neg_neg]

/-- Under factoriality (`Ran P ∩ Ran Q = {0}`), `polarizer P I` is injective on `Ran P`. -/
theorem polarizer_injective_of_disjoint {P Q I : V →ₗ[R] V}
    (hP : ∀ v, P (P v) = P v)
    (hI2 : ∀ v, I (I v) = -v)
    (hIKer : ∀ v, P v = 0 → Q (I v) = I v)
    (hdisj : ∀ z, P z = z → Q z = z → z = 0)
    {h₁ h₂ : V} (hh₁ : P h₁ = h₁) (hh₂ : P h₂ = h₂)
    (heq : polarizer P I h₁ = polarizer P I h₂) :
    h₁ = h₂ := by
  have hc1 := cutPair_of_polarizer hP hI2 hIKer hh₁
  have hc2 := cutPair_of_polarizer hP hI2 hIKer hh₂
  rw [heq] at hc1
  exact cutPair_unique_of_disjoint hdisj hc1 hc2

end InverseFreePolarizer

section DualDeterminantBarriers

noncomputable section

/-- Cutting determinant barrier `Φ_cut(b) = -log(b²)`. -/
def phiCut (b : ℝ) : ℝ :=
  -Real.log (b ^ 2)

/-- Modular endpoint determinant barrier `Φ_mod(b) = -log(1 - b²)`. -/
def phiMod (b : ℝ) : ℝ :=
  -Real.log (1 - b ^ 2)

/-- Joint barrier `Φ_joint(b) = Φ_cut(b) + Φ_mod(b)`. -/
def phiJoint (b : ℝ) : ℝ :=
  phiCut b + phiMod b

theorem phiMod_tanh (η : ℝ) :
    phiMod (Real.tanh η) = 2 * Real.log (Real.cosh η) := by
  have hc : Real.cosh η ≠ 0 := ne_of_gt (Real.cosh_pos η)
  have hc_pos : 0 < Real.cosh η := Real.cosh_pos η
  have h1 : 1 - Real.tanh η ^ 2 = (Real.cosh η ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    field_simp [hc]
    linarith [hid]
  dsimp only [phiMod]
  rw [h1, Real.log_inv, neg_neg, Real.log_pow]
  norm_num

theorem phiCut_tanh (η : ℝ) :
    phiCut (Real.tanh η) = -2 * Real.log |Real.tanh η| := by
  dsimp only [phiCut]
  rw [← Real.log_abs (Real.tanh η ^ 2), abs_pow, Real.log_pow]
  norm_num

theorem hasDerivAt_phiCut {b : ℝ} (hb : b ≠ 0) :
    HasDerivAt phiCut (-2 / b) b := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b)
  have hlog := hsq.log (pow_ne_zero 2 hb)
  have hneg := hlog.neg
  convert hneg using 1
  · ext t; simp [phiCut]
  · field_simp [hb]

theorem hasDerivAt_phiMod {b : ℝ} (hb : 1 - b ^ 2 ≠ 0) :
    HasDerivAt phiMod (2 * b / (1 - b ^ 2)) b := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b)
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * b)) b := by
    have h := (hasDerivAt_const b (1 : ℝ)).sub hsq
    have hfun : (fun t : ℝ => 1 - t ^ 2) = (fun _ : ℝ => (1 : ℝ)) - fun t => t ^ 2 := by
      ext t; simp
    rw [zero_sub] at h
    rw [hfun]
    exact h
  have hlog := h1.log hb
  have hneg := hlog.neg
  convert hneg using 1
  · ext t; simp [phiMod]
  · ring

theorem hasDerivAt_phiJoint {b : ℝ} (hb : b ≠ 0) (hb2 : 1 - b ^ 2 ≠ 0) :
    HasDerivAt phiJoint ((4 * b ^ 2 - 2) / (b * (1 - b ^ 2))) b := by
  have hadd := (hasDerivAt_phiCut hb).add (hasDerivAt_phiMod hb2)
  convert hadd using 1
  · ext t; simp [phiJoint]
  · field_simp [hb, hb2]
    ring

/-- Global minimum of `phiJoint` on `(0, 1)` is `log 4`, attained at `b² = 1 / 2`. -/
theorem phiJoint_ge_log_four {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Real.log 4 ≤ phiJoint b := by
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have h1b2_pos : 0 < 1 - b ^ 2 := by nlinarith
  have hprod_pos : 0 < b ^ 2 * (1 - b ^ 2) := mul_pos hb2_pos h1b2_pos
  have hprod_le : b ^ 2 * (1 - b ^ 2) ≤ 1 / 4 := by
    have hsq : 0 ≤ (b ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hlog_le : Real.log (b ^ 2 * (1 - b ^ 2)) ≤ Real.log (1 / 4) :=
    Real.log_le_log hprod_pos hprod_le
  have hlog_4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  dsimp only [phiJoint, phiCut, phiMod]
  rw [← neg_add, Real.log_mul (ne_of_gt hb2_pos) (ne_of_gt h1b2_pos)] at *
  linarith [hlog_le, hlog_4]

theorem phiJoint_eq_log_four_at_inv_sqrt_two :
    phiJoint (1 / Real.sqrt 2) = Real.log 4 := by
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  dsimp only [phiJoint, phiCut, phiMod]
  rw [hsq]
  have h1 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1, ← neg_add, ← Real.log_mul (by norm_num) (by norm_num)]
  have h2 : (1 / 2 : ℝ) * (1 / 2) = (4 : ℝ)⁻¹ := by norm_num
  rw [h2, Real.log_inv, neg_neg]

/-- Exact pullback Hessian cancellation when substituting `c = (1 + b) / 2` into the
logit Hessian `1 / (c * (1 - c))`: `4 / (1 - b²) * (1 / 2)² = 1 / (1 - b²)`. -/
theorem pullback_hessian_factor_cancel {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1) :
    (1 / (((1 + b) / 2) * (1 - (1 + b) / 2))) * (1 / 2) ^ 2 = 1 / (1 - b ^ 2) := by
  have hp : 0 < 1 + b := by linarith
  have hm : 0 < 1 - b := by linarith
  have h1 : 1 - (1 + b) / 2 = (1 - b) / 2 := by ring
  have h2 : 1 - b ^ 2 = (1 + b) * (1 - b) := by ring
  rw [h1, h2]
  field_simp [ne_of_gt hp, ne_of_gt hm]

end

end DualDeterminantBarriers

end InfoGeometry.Modular.ProjectionModularLogitHessian
