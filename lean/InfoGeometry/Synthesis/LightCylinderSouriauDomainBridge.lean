/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotational Light-Cylinder Timelike Domain for Covariant Souriau Equilibria

Directly reuses `InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge`
(`restVelocity`, `restThermalVorticity`) and
`InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge` (`minkDot`):

1. **`killingTempField β Ω x`**: `β^μ + ∑_ν Ω^{μν} η_{νν} x^ν` in mostly-minus signature `(+,-,-,-)`.
2. **`restKillingTempField_normSq`**:
   For `β = T⁻¹ • restVelocity` and `Ω = restThermalVorticity T 0 ω`:
   `minkDot (β_field x) (β_field x) = (1 - ‖ω × r‖²) / T²`.
3. **Exact three-way horizon classification**:
   - `lightCylinder_timelike_iff`: `0 < minkDot (β_field x) (β_field x) ↔ ‖ω × r‖² < 1`
   - `lightCylinder_null_iff`: `minkDot (β_field x) (β_field x) = 0 ↔ ‖ω × r‖² = 1`
   - `lightCylinder_spacelike_iff`: `minkDot (β_field x) (β_field x) < 0 ↔ 1 < ‖ω × r‖²`
4. **Finite-nucleus confinement** (`finite_nucleus_inside_z_lightCylinder`):
   For rotation about the `z`-axis `ω = ![0, 0, ωz]`, every point with
   `x₁² + x₂² ≤ R_nuc²` lies strictly inside the timelike domain whenever
   `R_nuc² * ωz² < 1`.
5. **Concrete `⁶⁴Ge` witness** (`lightCylinder_ge64_witness`):
   `T = 1.2 MeV`, `ω_z = 0.05 c/fm`: `r = 6 fm` is strictly timelike, `r = 25 fm` is strictly spacelike.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.LightCylinderSouriauDomainBridge

open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge

/-- Mostly-minus Minkowski metric diagonal `η = diag(1, -1, -1, -1)`. -/
def etaDiag : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1

/-- Local Souriau Killing inverse-temperature 4-vector field
    `β^μ(x) = β^μ + ∑_ν Ω^{μν} η_{νν} x^ν`. -/
def killingTempField (beta : Fin 4 → ℝ) (Ω : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => beta μ + ∑ ν : Fin 4, Ω μ ν * etaDiag ν * x ν

/-- Squared Euclidean norm of the cross product `ω × r` in `ℝ³`. -/
def crossNormSq (ωx ωy ωz x1 x2 x3 : ℝ) : ℝ :=
  (ωy * x3 - ωz * x2) ^ 2 + (ωz * x1 - ωx * x3) ^ 2 + (ωx * x2 - ωy * x1) ^ 2

/-- Rest-frame rigid-rotation Killing field has exact Minkowski norm squared
    `(1 - ‖ω × r‖²) / T²`. -/
theorem restKillingTempField_normSq (T : ℝ) (hT : T ≠ 0)
    (ω : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    let βf := killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x
    minkDot βf βf =
      (1 - crossNormSq (ω 0) (ω 1) (ω 2) (x 1) (x 2) (x 3)) / T ^ 2 := by
  intro βf
  unfold minkDot βf killingTempField restVelocity restThermalVorticity etaDiag crossNormSq
  simp [Fin.sum_univ_four]
  field_simp [hT]
  ring

/-- Inside the light cylinder (`‖ω × r‖² < 1`), the Killing temperature field is timelike. -/
theorem lightCylinder_timelike_iff (T : ℝ) (hT : T ≠ 0)
    (ω : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    0 < minkDot (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x)
                (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x) ↔
      crossNormSq (ω 0) (ω 1) (ω 2) (x 1) (x 2) (x 3) < 1 := by
  rw [restKillingTempField_normSq T hT ω x]
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
  rw [div_pos_iff_of_pos_right hT2]
  constructor <;> intro h <;> linarith [h]

/-- On the light cylinder (`‖ω × r‖² = 1`), the Killing temperature field is null. -/
theorem lightCylinder_null_iff (T : ℝ) (hT : T ≠ 0)
    (ω : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    minkDot (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x)
            (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x) = 0 ↔
      crossNormSq (ω 0) (ω 1) (ω 2) (x 1) (x 2) (x 3) = 1 := by
  rw [restKillingTempField_normSq T hT ω x]
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith [h]
    · exact absurd h hT2
  · intro h; left; linarith [h]

/-- Outside the light cylinder (`1 < ‖ω × r‖²`), the Killing temperature field is spacelike. -/
theorem lightCylinder_spacelike_iff (T : ℝ) (hT : T ≠ 0)
    (ω : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    minkDot (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x)
            (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ω) x) < 0 ↔
      1 < crossNormSq (ω 0) (ω 1) (ω 2) (x 1) (x 2) (x 3) := by
  rw [restKillingTempField_normSq T hT ω x]
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · linarith [h1, h2, hT2]
    · linarith [h1]
  · intro h; right; exact ⟨by linarith [h], hT2⟩

/-- For rotation about the `z`-axis (`ω = ![0, 0, ωz]`), every point with
    `x₁² + x₂² ≤ R_nuc²` lies strictly inside the timelike equilibrium domain
    whenever `R_nuc² * ωz² < 1`. -/
theorem finite_nucleus_inside_z_lightCylinder
    (T ωz rNuc : ℝ) (hT : T ≠ 0) (x : Fin 4 → ℝ)
    (hr : x 1 ^ 2 + x 2 ^ 2 ≤ rNuc ^ 2)
    (hω : rNuc ^ 2 * ωz ^ 2 < 1) :
    0 < minkDot
      (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ![0, 0, ωz]) x)
      (killingTempField (fun μ => restVelocity μ / T) (restThermalVorticity T 0 ![0, 0, ωz]) x) := by
  rw [lightCylinder_timelike_iff T hT ![0, 0, ωz] x]
  unfold crossNormSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hprod : (x 1 ^ 2 + x 2 ^ 2) * ωz ^ 2 ≤ rNuc ^ 2 * ωz ^ 2 :=
    mul_le_mul_of_nonneg_right hr (sq_nonneg ωz)
  have hcross : (0 * x 3 - ωz * x 2) ^ 2 + (ωz * x 1 - 0 * x 3) ^ 2 +
      (0 * x 2 - 0 * x 1) ^ 2 = (x 1 ^ 2 + x 2 ^ 2) * ωz ^ 2 := by ring
  rw [hcross]
  linarith [hprod, hω]

/-- Concrete `⁶⁴Ge` witness: `T = 1.2 MeV`, `ωz = 0.05 c/fm`, `r = 6 fm` (timelike) vs.
    `r = 25 fm` (spacelike). -/
theorem lightCylinder_ge64_witness :
    0 < minkDot (killingTempField (fun μ => restVelocity μ / (1.2 : ℝ))
                  (restThermalVorticity (1.2 : ℝ) 0 ![0, 0, 0.05]) ![0, 6, 0, 0])
                (killingTempField (fun μ => restVelocity μ / (1.2 : ℝ))
                  (restThermalVorticity (1.2 : ℝ) 0 ![0, 0, 0.05]) ![0, 6, 0, 0]) ∧
    minkDot (killingTempField (fun μ => restVelocity μ / (1.2 : ℝ))
              (restThermalVorticity (1.2 : ℝ) 0 ![0, 0, 0.05]) ![0, 25, 0, 0])
            (killingTempField (fun μ => restVelocity μ / (1.2 : ℝ))
              (restThermalVorticity (1.2 : ℝ) 0 ![0, 0, 0.05]) ![0, 25, 0, 0]) < 0 := by
  constructor
  · rw [lightCylinder_timelike_iff 1.2 (by norm_num)]
    unfold crossNormSq; norm_num
  · rw [lightCylinder_spacelike_iff 1.2 (by norm_num)]
    unfold crossNormSq; norm_num

#print axioms restKillingTempField_normSq
#print axioms lightCylinder_timelike_iff
#print axioms lightCylinder_null_iff
#print axioms lightCylinder_spacelike_iff
#print axioms finite_nucleus_inside_z_lightCylinder
#print axioms lightCylinder_ge64_witness

end InfoGeometry.Synthesis.LightCylinderSouriauDomainBridge
