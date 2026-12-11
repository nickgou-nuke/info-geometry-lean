/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Physics.NuclearGe64Valence
import InfoGeometry.Physics.NuclearIsospinSelection
import InfoGeometry.Physics.NuclearAngularMomentum
set_option autoImplicit false

/-!
# ⁶⁴Ge E3 Matrix Elements — Phase 3, item 9

Formalizes the 0⁺ → 3⁻ octupole transition in ⁶⁴Ge (Z=32, N=40) within
the Mayer–Jensen valence space 2p₃/₂⁻¹ 1g₉/₂:

1. **Parity selection** — E3 is an odd-parity (λ=3) multipole; the
   (p₃/₂⁻¹ g₉/₂) configuration has parity −1, so the 3⁻ state is accessible.
   Uses `NuclearIsospinSelection.em_parity_selection`.

2. **Angular-momentum triangle** — The 0⁺ ground state (Ji=0) couples via
   λ=3 to the 3⁻ state (Jf=3): triangle 0 ⊗ 3 → 3 is allowed.
   Uses `NuclearAngularMomentum.angular_momentum_triangle`.

3. **Reduced-strength model** — A minimal positive-definite model for
   `B(E3; 0⁺ → 3⁻)` with nonnegativity proof. Avoids importing
   `NuclearEffectiveMultipole` (prior olean unknown-identifier issues);
   reuses `NuclearGe64Valence` + `NuclearIsospinSelection` +
   `NuclearAngularMomentum` which build cleanly.

All statements are finite-dimensional/rational identities with no `sorry`s.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearGe64E3

open InfoGeometry.Physics.NuclearGe64Valence
open InfoGeometry.Physics.NuclearShellModel
open InfoGeometry.Physics.NuclearIsospinSelection
open InfoGeometry.Physics.NuclearAngularMomentum

-- -----------------------------------------------------------------------------
-- Section 1: Parity selection for E3 in ⁶⁴Ge
-- -----------------------------------------------------------------------------

/-- E3 parity flip: E3 takes initial parity `pi` to final parity `−pi`.
    The ⁶⁴Ge octupole configuration (p₃/₂⁻¹ g₉/₂) has parity −1, so a
    0⁺ (parity +1) → 3⁻ (parity −1) transition is parity-allowed. -/
theorem e3_parity_allowed_ge64 :
    em_parity_selection 3 (1 : ℝ) (-1 : ℝ) := by
  norm_num [em_parity_selection]

/-- The ⁶⁴Ge octupole configuration (p₃/₂⁻¹ g₉/₂) carries negative parity. -/
theorem ge64_octupole_parity_negative :
    orbitalParity p32_l * orbitalParity g92_l = (-1 : ℝ) :=
  octupoleConfigParityNegative

-- -----------------------------------------------------------------------------
-- Section 2: Angular-momentum triangle for 0⁺ → 3⁻
-- -----------------------------------------------------------------------------

/-- The 0⁺ ground state has Ji = 0; the E3 operator has multipole rank λ = 3;
    the final 3⁻ state has Jf = 3. The triangle condition `Ji ≤ Jf + λ`,
    `λ ≤ Jf + Ji`, `Jf ≤ Ji + λ` (i.e. 0 ≤ 6, 3 ≤ 3, 3 ≤ 3) holds. -/
theorem e3_triangle_allowed_ge64 :
    0 ≤ 3 + 3 ∧ 3 ≤ 3 + 0 ∧ 3 ≤ 0 + 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The same triangle in subtraction form, via `angular_momentum_triangle`. -/
theorem e3_triangle_subtraction_ge64 :
    0 - 3 ≤ 3 ∧ 3 - 0 ≤ 3 ∧ 3 ≤ 0 + 3 :=
  angular_momentum_triangle 0 3 3 (by norm_num) (by norm_num) (by norm_num)

-- -----------------------------------------------------------------------------
-- Section 3: Minimal reduced E3 strength model
-- -----------------------------------------------------------------------------

/-- A reduced E3 strength model for the 0⁺ → 3⁻ transition.
    The strength is parametrized by a real amplitude `α` (model input
    proportional to the deformation β₃ and the effective charge). The
    reduced strength is `|α|²`, with the `1/(2Ji+1) = 1/1 = 1` factor for Ji = 0. -/
def reducedE3Strength (α : ℝ) : ℝ := α ^ 2

/-- The reduced E3 strength is nonnegative for any real parameter `α`. -/
theorem reducedE3Strength_nonneg (α : ℝ) : 0 ≤ reducedE3Strength α := by
  unfold reducedE3Strength
  positivity

/-- A vanishing model amplitude forces the reduced strength to vanish. -/
theorem reducedE3Strength_eq_zero (α : ℝ) (hα : α = 0) : reducedE3Strength α = 0 := by
  rw [hα]
  unfold reducedE3Strength
  norm_num

/-- The reduced strength equals the squared amplitude exactly. -/
theorem reducedE3Strength_def (α : ℝ) : reducedE3Strength α = α ^ 2 := rfl

/-- Collectivity enhancement over a single-particle Weisskopf estimate.
    `B_W(E3) = c · A²` with mass number `A = 64`. The collectivity factor
    is `B(E3) / B_W(E3)`. -/
def ge64_collectivity (B c : ℝ) : ℝ :=
  B / (c * (64 : ℝ) ^ 2)

/-- The collectivity factor is nonnegative for positive Weisskopf constant `c`
    and nonnegative strength `B`. -/
theorem ge64_collectivity_nonneg (B c : ℝ) (hc : 0 < c) (hB : 0 ≤ B) :
    0 ≤ ge64_collectivity B c := by
  unfold ge64_collectivity
  exact div_nonneg hB (mul_nonneg (le_of_lt hc) (sq_nonneg 64))

/-- Recovering the strength from the collectivity factor and the Weisskopf unit. -/
theorem ge64_collectivity_mul (B c : ℝ) (hc : c ≠ 0) :
    ge64_collectivity B c * (c * (64 : ℝ) ^ 2) = B := by
  unfold ge64_collectivity
  exact div_mul_cancel₀ B (mul_ne_zero hc (by norm_num))

end InfoGeometry.Physics.NuclearGe64E3
