/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import InfoGeometry.Physics.IsospinMirrorDynamics

/-!
# General $A = 73$ Coulomb-Driven Ground-State Spin-Inversion Theory

Replaces hardcoded conditional spins with the general level-crossing / Coulomb-shift theorem
for two competing nuclear bands `(E_a, J_a)` and `(E_b, J_b)`:
- `groundSpin E_a E_b J_a J_b = if E_a < E_b then J_a else J_b`.
- `mirror_ground_spin_inversion`: if `E_a < E_b` in one mirror partner, any differential
  Coulomb shift `E_b - E_a < ΔC_a - ΔC_b` induces a ground-state spin inversion `J_a ↦ J_b`
  in its mirror partner.
- `mirror_ground_spin_preserved`: when `ΔC_a - ΔC_b < E_b - E_a`, mirror ground-state spin is
  preserved identically.
-/

namespace InfoGeometry.Physics

/-- The `Sr-73` (`Z = 38, N = 35`) nucleus. -/
def Sr73 : Nucleus := (38, 35)

/-- The `Br-73` (`Z = 35, N = 38`) nucleus. -/
def Br73 : Nucleus := (35, 38)

/-- The $A = 73$ mirror pair (`Sr-73` and `Br-73`). -/
def A73Pair : MirrorPair :=
  ⟨(Sr73, Br73), rfl, rfl⟩

/-- Lowest-energy ground-state spin assignment between two competing configurations
`(E_a, J_a)` and `(E_b, J_b)`. -/
noncomputable def groundSpin (E_a E_b : ℝ) (J_a J_b : ℚ) : ℚ :=
  if E_a < E_b then J_a else J_b

/-- **Mirror Ground-State Spin Inversion Theorem:**
If band `a` lies below band `b` (`E_a < E_b`) in one mirror partner and the differential
Coulomb shift `ΔC_a - ΔC_b` exceeds the band separation `E_b - E_a`, then the mirror
partner's ground state inverts from `J_a` to `J_b ≠ J_a`. -/
theorem mirror_ground_spin_inversion {E_a E_b ΔC_a ΔC_b : ℝ} {J_a J_b : ℚ}
    (hE : E_a < E_b) (hinv : E_b - E_a < ΔC_a - ΔC_b) (hJ : J_a ≠ J_b) :
    groundSpin E_a E_b J_a J_b = J_a ∧
      groundSpin (E_a + ΔC_a) (E_b + ΔC_b) J_a J_b = J_b ∧
      groundSpin (E_a + ΔC_a) (E_b + ΔC_b) J_a J_b ≠ groundSpin E_a E_b J_a J_b := by
  have hnot : ¬ (E_a + ΔC_a < E_b + ΔC_b) := by linarith [hinv]
  have hga : groundSpin E_a E_b J_a J_b = J_a := by simp [groundSpin, hE]
  have hgb : groundSpin (E_a + ΔC_a) (E_b + ΔC_b) J_a J_b = J_b := by simp [groundSpin, hnot]
  refine ⟨hga, hgb, ?_⟩
  rw [hga, hgb]
  exact hJ.symm

/-- **Isospin Spin-Preservation Regime:**
Whenever the differential Coulomb shift remains strictly below the band gap `E_b - E_a`,
the mirror partner preserves the ground-state spin `J_a`. -/
theorem mirror_ground_spin_preserved {E_a E_b ΔC_a ΔC_b : ℝ} (J_a J_b : ℚ)
    (hpre : ΔC_a - ΔC_b < E_b - E_a) :
    groundSpin (E_a + ΔC_a) (E_b + ΔC_b) J_a J_b = J_a := by
  have hlt : E_a + ΔC_a < E_b + ΔC_b := by linarith [hpre]
  simp [groundSpin, hlt]

end InfoGeometry.Physics
