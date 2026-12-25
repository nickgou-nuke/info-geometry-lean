/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.NuclearTriaxialRotor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Davydov–Filippov Rigid Triaxial Rotor & Cranked Odd-Odd Rotation-Axis Flip

Complements `InfoGeometry.Physics.NuclearTriaxialRotor` (`triaxialInertia`) with three
exact nuclear triaxial-rotor results:

1. **Maximal-Triaxiality ($\gamma = \pi/6$) $1 : 4 : 1$ Bohr–Mottelson Inertia Ratio**:
   - `triaxialInertia B β (π / 6)` evaluates to `(B β², 4 B β², B β²)` across `k ∈ {0, 1, 2}`,
     giving the exact `4 : 1` intermediate-to-short inertia ratio (`triaxialInertia_pi_div_six_ratio`).
2. **Cranked Odd-Odd $^{66}\mathrm{As}$ Triaxial Rotation-Axis Flip**:
   - Models the cranked rotational energy `(I - j)² / (2 J)` for aligned quasiparticle spin `j`
     along the short axis (`J_short`) versus unaligned rotation along the intermediate axis
     (`J_int`), proving the exact flip threshold `(I - j)² J_int < I² J_short`, bandhead
     short-axis dominance at `I = j`, and the `2j / 3 < I < 2j` window for `J_int = 4 J_short`.
3. **Davydov–Filippov (1958) Rigid Triaxial Rotor $2^+_1, 2^+_2, 3^+_1$ Spectrum**:
   - Defines `dfDiscriminant γ = √(1 - (8/9) sin²(3γ))` and the exact secular levels
     `dfEnergy21`, `dfEnergy22`, `dfEnergy31`, proving `1/3 ≤ dfDiscriminant γ ≤ 1`,
     the exact Davydov–Filippov sum rule `E(2⁺₁) + E(2⁺₂) = E(3⁺₁)`, the maximal-triaxiality
     ratio `E(2⁺₂) / E(2⁺₁) = 2` at `γ = π / 6`, and the global lower bound `2 ≤ E(2⁺₂) / E(2⁺₁)`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Nuclear.DavydovFilippovCrankedAxisFlip

open InfoGeometry.Physics.NuclearTriaxialRotor

section MaximalTriaxialInertia

/-- Exact Bohr–Mottelson principal moments of inertia at maximal triaxiality `γ = π / 6`:
`(B β², 4 B β², B β²)`. -/
theorem triaxialInertia_pi_div_six (B beta : ℝ) :
    triaxialInertia B beta (Real.pi / 6) 0 = B * beta ^ 2 ∧
    triaxialInertia B beta (Real.pi / 6) 1 = 4 * (B * beta ^ 2) ∧
    triaxialInertia B beta (Real.pi / 6) 2 = B * beta ^ 2 := by
  unfold triaxialInertia
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
    mul_zero, zero_div, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sin_pi_div_six]
    ring
  · have harg : Real.pi / 6 - 2 * Real.pi * 1 / 3 = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · have harg : Real.pi / 6 - 2 * Real.pi * 2 / 3 = -(Real.pi / 6) - Real.pi := by ring
    rw [harg, Real.sin_sub_pi, Real.sin_neg, Real.sin_pi_div_six]
    ring

/-- Exact `1 : 4` short/long-to-intermediate Bohr–Mottelson inertia ratio at `γ = π / 6`. -/
theorem triaxialInertia_pi_div_six_ratio {B beta : ℝ} (hB : B ≠ 0) (hbeta : beta ≠ 0) :
    triaxialInertia B beta (Real.pi / 6) 1 / triaxialInertia B beta (Real.pi / 6) 0 = 4 ∧
    triaxialInertia B beta (Real.pi / 6) 1 / triaxialInertia B beta (Real.pi / 6) 2 = 4 := by
  rcases triaxialInertia_pi_div_six B beta with ⟨h0, h1, h2⟩
  have hBb : B * beta ^ 2 ≠ 0 := mul_ne_zero hB (pow_ne_zero 2 hbeta)
  rw [h0, h1, h2]
  constructor <;> field_simp [hBb]

theorem triaxialInertia_pi_div_six_intermediate_gt {B beta : ℝ}
    (hB : 0 < B) (hbeta : beta ≠ 0) :
    triaxialInertia B beta (Real.pi / 6) 0 < triaxialInertia B beta (Real.pi / 6) 1 ∧
    triaxialInertia B beta (Real.pi / 6) 2 < triaxialInertia B beta (Real.pi / 6) 1 := by
  rcases triaxialInertia_pi_div_six B beta with ⟨h0, h1, h2⟩
  have hpos : 0 < B * beta ^ 2 := mul_pos hB (sq_pos_of_ne_zero hbeta)
  rw [h0, h1, h2]
  exact ⟨by linarith, by linarith⟩

end MaximalTriaxialInertia

section CrankedAxisFlip

/-- Cranked rotational energy `(I - j)² / (2 J)` about principal axis of inertia `J`
with aligned quasiparticle angular momentum `j` at total spin `I`. -/
def crankedRotorEnergy (J I j : ℝ) : ℝ :=
  (I - j) ^ 2 / (2 * J)

theorem crankedRotorEnergy_nonneg {J : ℝ} (hJ : 0 < J) (I j : ℝ) :
    0 ≤ crankedRotorEnergy J I j :=
  div_nonneg (sq_nonneg _) (mul_pos two_pos hJ).le

/-- Exact cranked short-axis flip criterion: aligned short-axis rotation (`J_short`, `j`)
beats unaligned intermediate-axis rotation (`J_int`, `0`) iff `(I - j)² J_int < I² J_short`. -/
theorem cranked_axis_flip_iff {J_short J_int : ℝ}
    (hJs : 0 < J_short) (hJi : 0 < J_int) (I j : ℝ) :
    crankedRotorEnergy J_short I j < crankedRotorEnergy J_int I 0 ↔
      (I - j) ^ 2 * J_int < I ^ 2 * J_short := by
  unfold crankedRotorEnergy
  rw [sub_zero, div_lt_div_iff₀ (mul_pos two_pos hJs) (mul_pos two_pos hJi)]
  constructor <;> intro h <;> linarith

/-- Bandhead short-axis dominance (`I = j ≠ 0`): blocking the aligned `(πg₉/₂ ⊗ νg₉/₂)₉⁺` pair
makes short-axis rotation strictly lower in energy than intermediate-axis rotation. -/
theorem bandhead_aligned_short_axis_wins {J_short J_int j : ℝ}
    (hJs : 0 < J_short) (hJi : 0 < J_int) (hj : j ≠ 0) :
    crankedRotorEnergy J_short j j < crankedRotorEnergy J_int j 0 := by
  rw [cranked_axis_flip_iff hJs hJi j j, sub_self, zero_pow two_ne_zero, zero_mul]
  exact mul_pos (sq_pos_of_ne_zero hj) hJs

/-- At the maximal-triaxiality Bohr–Mottelson ratio `J_int = 4 J_short`, aligned short-axis
rotation wins across the full window `2j / 3 < I < 2j`. -/
theorem maximal_triaxial_axis_flip_of_spin_window {J_short I j : ℝ}
    (hJs : 0 < J_short) (hlo : 2 * j < 3 * I) (hhi : I < 2 * j) :
    crankedRotorEnergy J_short I j < crankedRotorEnergy (4 * J_short) I 0 := by
  have hJi : 0 < 4 * J_short := by linarith
  rw [cranked_axis_flip_iff hJs hJi I j]
  have hdiff : 4 * (I - j) ^ 2 < I ^ 2 := by
    have h1 : 0 < 3 * I - 2 * j := sub_pos.mpr hlo
    have h2 : 0 < 2 * j - I := sub_pos.mpr hhi
    nlinarith [mul_pos h1 h2]
  nlinarith [mul_lt_mul_of_pos_right hdiff hJs]

end CrankedAxisFlip

section DavydovFilippovSpectrum

/-- Davydov–Filippov secular discriminant `√(1 - (8 / 9) sin²(3γ))`. -/
def dfDiscriminant (γ : ℝ) : ℝ :=
  Real.sqrt (1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2)

/-- Lower `2⁺₁` triaxial rotor energy `(1 - D(γ)) * E₀`. -/
def dfEnergy21 (E₀ γ : ℝ) : ℝ :=
  (1 - dfDiscriminant γ) * E₀

/-- Upper `2⁺₂` γ-band triaxial rotor energy `(1 + D(γ)) * E₀`. -/
def dfEnergy22 (E₀ γ : ℝ) : ℝ :=
  (1 + dfDiscriminant γ) * E₀

/-- Rigid triaxial `3⁺₁` energy `2 E₀`. -/
def dfEnergy31 (E₀ : ℝ) : ℝ :=
  2 * E₀

theorem dfDiscriminant_radicand_pos (γ : ℝ) :
    (1 / 9 : ℝ) ≤ 1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2 := by
  have hsq : Real.sin (3 * γ) ^ 2 ≤ 1 := Real.sin_sq_le_one (3 * γ)
  linarith

theorem dfDiscriminant_bounds (γ : ℝ) :
    (1 / 3 : ℝ) ≤ dfDiscriminant γ ∧ dfDiscriminant γ ≤ 1 := by
  unfold dfDiscriminant
  have hrad_lo := dfDiscriminant_radicand_pos γ
  have hrad_hi : 1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2 ≤ 1 := by
    have hsq_nonneg : 0 ≤ Real.sin (3 * γ) ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, ?_⟩
  · have hsqrt : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt hrad_lo
  · calc Real.sqrt (1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt hrad_hi
      _ = 1 := Real.sqrt_one

/-- Exact Davydov–Filippov (1958) quadrupole-triaxial sum rule `E(2⁺₁) + E(2⁺₂) = E(3⁺₁)`. -/
theorem df_sum_rule_21_22_eq_31 (E₀ γ : ℝ) :
    dfEnergy21 E₀ γ + dfEnergy22 E₀ γ = dfEnergy31 E₀ := by
  unfold dfEnergy21 dfEnergy22 dfEnergy31
  ring

theorem dfEnergy21_pos {E₀ γ : ℝ} (hE₀ : 0 < E₀) (hsin : Real.sin (3 * γ) ≠ 0) :
    0 < dfEnergy21 E₀ γ := by
  unfold dfEnergy21 dfDiscriminant
  have hsq_pos : 0 < Real.sin (3 * γ) ^ 2 := sq_pos_of_ne_zero hsin
  have hlt : 1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2 < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2) < 1 := by
    calc Real.sqrt (1 - (8 / 9 : ℝ) * Real.sin (3 * γ) ^ 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith [dfDiscriminant_radicand_pos γ]) hlt
      _ = 1 := Real.sqrt_one
  exact mul_pos (sub_pos.mpr hsqrt_lt) hE₀

theorem dfEnergy21_lt_dfEnergy22 {E₀ : ℝ} (hE₀ : 0 < E₀) (γ : ℝ) :
    dfEnergy21 E₀ γ < dfEnergy22 E₀ γ := by
  unfold dfEnergy21 dfEnergy22
  have hlo : (1 / 3 : ℝ) ≤ dfDiscriminant γ := (dfDiscriminant_bounds γ).1
  nlinarith [hE₀, hlo]

/-- At maximal triaxiality `γ = π / 6`, `dfDiscriminant (π / 6) = 1 / 3`. -/
theorem dfDiscriminant_pi_div_six :
    dfDiscriminant (Real.pi / 6) = 1 / 3 := by
  unfold dfDiscriminant
  have harg : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]
  norm_num [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq]

/-- Exact rigid triaxial Davydov–Filippov minimum ratio `E(2⁺₂) / E(2⁺₁) = 2` at `γ = π / 6`. -/
theorem df_ratio_pi_div_six_eq_two {E₀ : ℝ} (hE₀ : E₀ ≠ 0) :
    dfEnergy22 E₀ (Real.pi / 6) / dfEnergy21 E₀ (Real.pi / 6) = 2 := by
  unfold dfEnergy22 dfEnergy21
  rw [dfDiscriminant_pi_div_six]
  field_simp [hE₀]
  ring

/-- Global Davydov–Filippov lower bound: `2 ≤ E(2⁺₂) / E(2⁺₁)` for all triaxial angles
`sin(3γ) ≠ 0`, with equality uniquely at maximal triaxiality `|sin(3γ)| = 1`. -/
theorem df_ratio_ge_two {E₀ γ : ℝ} (hE₀ : 0 < E₀) (hsin : Real.sin (3 * γ) ≠ 0) :
    2 ≤ dfEnergy22 E₀ γ / dfEnergy21 E₀ γ := by
  have h21_pos : 0 < dfEnergy21 E₀ γ := dfEnergy21_pos hE₀ hsin
  rw [le_div_iff₀ h21_pos]
  unfold dfEnergy22 dfEnergy21
  have hlo : (1 / 3 : ℝ) ≤ dfDiscriminant γ := (dfDiscriminant_bounds γ).1
  nlinarith [hE₀, hlo]

end DavydovFilippovSpectrum

end InfoGeometry.Nuclear.DavydovFilippovCrankedAxisFlip