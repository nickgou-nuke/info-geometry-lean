/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.IsospinMirrorDynamics

/-!
# General $A = 31$ Mirror $E1$ Isovector–Isoscalar Interference Theory

Replaces hardcoded empirical constants with the full general algebraic formulation of mirror
$E1$ isospin-symmetry breaking for arbitrary isovector amplitude `M₁ : ℝ` and induced isoscalar
amplitude `M₀ : ℝ`:
- `mirrorBE1 M₁ M₀ = (M₁ + M₀)²` and `conjugateBE1 M₁ M₀ = (M₁ - M₀)²`.
- Exact symmetry-breaking characterization: `mirrorBE1 M₁ M₀ ≠ conjugateBE1 M₁ M₀ ↔ M₁ ≠ 0 ∧ M₀ ≠ 0`.
- Exact algebraic inversion: `(√B₊ - √B₋) / (√B₊ + √B₋) = M₀ / M₁` for `0 ≤ M₀ < M₁`.
- Exact normalized asymmetry `(B₊ - B₋) / (B₊ + B₋) = 2(M₀/M₁) / (1 + (M₀/M₁)²)`.
-/

namespace InfoGeometry.Physics

/-- P-31 Nucleus (`Z = 15, N = 16`). -/
def P_31 : Nucleus := ⟨15, 16⟩

/-- S-31 Nucleus (`Z = 16, N = 15`). -/
def S_31 : Nucleus := ⟨16, 15⟩

/-- The $A = 31$ mirror pair (`P-31` and `S-31`). -/
def A31Pair : MirrorPair :=
  ⟨(P_31, S_31), rfl, rfl⟩

/-- Constructive mirror $E1$ reduced strength `B(E1; +) = (M₁ + M₀)²`. -/
def mirrorBE1 (M₁ M₀ : ℝ) : ℝ :=
  (M₁ + M₀) ^ 2

/-- Destructive mirror $E1$ reduced strength `B(E1; -) = (M₁ - M₀)²`. -/
def conjugateBE1 (M₁ M₀ : ℝ) : ℝ :=
  (M₁ - M₀) ^ 2

/-- Induced isoscalar-to-isovector amplitude ratio extracted from mirror $B(E1)$ rates. -/
noncomputable def isoscalarToIsovectorRatio (B_plus B_minus : ℝ) : ℝ :=
  (Real.sqrt B_plus - Real.sqrt B_minus) / (Real.sqrt B_plus + Real.sqrt B_minus)

/-- Exact mirror asymmetry criterion: `B(E1; +) ≠ B(E1; -) ↔ M₁ ≠ 0 ∧ M₀ ≠ 0`. -/
theorem mirrorBE1_ne_iff (M₁ M₀ : ℝ) :
    mirrorBE1 M₁ M₀ ≠ conjugateBE1 M₁ M₀ ↔ M₁ ≠ 0 ∧ M₀ ≠ 0 := by
  unfold mirrorBE1 conjugateBE1
  have hdiff : (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 = 4 * M₁ * M₀ := by ring
  constructor
  · intro hne
    have h4 : 4 * M₁ * M₀ ≠ 0 := by
      intro h0
      apply hne
      linarith [hdiff, h0]
    exact ⟨fun h1 => h4 (by rw [h1]; ring), fun h0 => h4 (by rw [h0]; ring)⟩
  · rintro ⟨h1, h0⟩ heq
    have h4 : 4 * M₁ * M₀ = 0 := by linarith [hdiff, heq]
    have hprod : M₁ * M₀ = 0 := by linarith [h4]
    exact (mul_eq_zero.mp hprod).elim h1 h0

/-- Exact algebraic inversion recovering `M₀ / M₁` from `(B(E1; +), B(E1; -))`. -/
theorem isoscalarToIsovectorRatio_eq {M₁ M₀ : ℝ} (hM0 : 0 ≤ M₀) (hlt : M₀ < M₁) :
    isoscalarToIsovectorRatio (mirrorBE1 M₁ M₀) (conjugateBE1 M₁ M₀) = M₀ / M₁ := by
  unfold isoscalarToIsovectorRatio mirrorBE1 conjugateBE1
  have hp : 0 ≤ M₁ + M₀ := by linarith [hM0, hlt]
  have hm : 0 ≤ M₁ - M₀ := by linarith [hlt]
  have hM1 : 0 < M₁ := by linarith [hM0, hlt]
  rw [Real.sqrt_sq hp, Real.sqrt_sq hm]
  have hnum : (M₁ + M₀) - (M₁ - M₀) = 2 * M₀ := by ring
  have hden : (M₁ + M₀) + (M₁ - M₀) = 2 * M₁ := by ring
  rw [hnum, hden]
  field_simp [hM1.ne']

/-- Physical amplitude ratio bounds: `0 ≤ M₀ / M₁ < 1` in the `0 ≤ M₀ < M₁` regime. -/
theorem isoscalarToIsovectorRatio_bounds {M₁ M₀ : ℝ} (hM0 : 0 ≤ M₀) (hlt : M₀ < M₁) :
    0 ≤ isoscalarToIsovectorRatio (mirrorBE1 M₁ M₀) (conjugateBE1 M₁ M₀) ∧
      isoscalarToIsovectorRatio (mirrorBE1 M₁ M₀) (conjugateBE1 M₁ M₀) < 1 := by
  rw [isoscalarToIsovectorRatio_eq hM0 hlt]
  have hM1 : 0 < M₁ := by linarith [hM0, hlt]
  exact ⟨div_nonneg hM0 hM1.le, (div_lt_one hM1).mpr hlt⟩

/-- Exact dimensionless mirror $B(E1)$ asymmetry in terms of `r = M₀ / M₁`:
`(B₊ - B₋) / (B₊ + B₋) = 2 r / (1 + r²)`. -/
theorem mirrorBE1_asymmetry {M₁ : ℝ} (hM1 : 0 < M₁) (M₀ : ℝ) :
    (mirrorBE1 M₁ M₀ - conjugateBE1 M₁ M₀) /
        (mirrorBE1 M₁ M₀ + conjugateBE1 M₁ M₀) =
      (2 * (M₀ / M₁)) / (1 + (M₀ / M₁) ^ 2) := by
  unfold mirrorBE1 conjugateBE1
  have hden : M₁ ^ 2 + M₀ ^ 2 ≠ 0 := by positivity [hM1.ne']
  have hden2 : (M₁ + M₀) ^ 2 + (M₁ - M₀) ^ 2 ≠ 0 := by
    have heq : (M₁ + M₀) ^ 2 + (M₁ - M₀) ^ 2 = 2 * (M₁ ^ 2 + M₀ ^ 2) := by ring
    rw [heq]
    exact mul_ne_zero two_ne_zero hden
  have hr : 1 + (M₀ / M₁) ^ 2 ≠ 0 := by positivity
  field_simp [hM1.ne', hden2, hr]
  ring

end InfoGeometry.Physics
