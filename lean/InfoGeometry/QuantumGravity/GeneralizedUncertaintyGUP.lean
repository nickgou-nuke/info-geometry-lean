/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
import InfoGeometry.QuantumGravity.EppleyHannahNoGo

/-!
# Generalized Uncertainty Principle (GUP) & Deformed CCR Algebra

Formalizes both the analytic minimal-length bound and the exact algebraic
quadratic-momentum deformation `[X_β, P] = c (1 + β P²)` on the repository's
bosonic CCR carrier:

1. **Analytic minimal-length theorem:** for `β > 0`, `ℏ > 0`, `ΔP > 0`,
   whenever `ΔX * ΔP ≥ (ℏ / 2) * (1 + β * ΔP²)`, necessarily `ΔX ≥ ℏ * √β`,
   with unique equality at `ΔP = 1 / √β`.
2. **Symmetrized operator deformation on `Operator`:**
   `gupSymmDeform X P β = X + (β / 2) • (X * P² + P² * X)` satisfies
   `[X_β, P] = c • (1 + β • P²)` whenever `[X, P] = c • 1`.
3. **Specialization to `EppleyHannahNoGo` quadratures (`quadX`, `quadP`):**
   `[quadX_β, quadP] = -2 • (1 + β • quadP²)`, and `quadX_β * quadP ≠ quadP * quadX_β`
   simultaneously across ALL deformation parameters `β : ℝ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.GeneralizedUncertaintyGUP

open InfoGeometry.Algebra
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
open InfoGeometry.QuantumGravity.EppleyHannahNoGo

/-! ## 1. Analytic GUP minimal-length inequality -/

private lemma scalar_am_gm_gup {β dP : ℝ} (hβ : 0 < β) (hdP : 0 < dP) :
    2 * Real.sqrt β ≤ (1 + β * dP ^ 2) / dP := by
  have hsq : 0 ≤ (1 - Real.sqrt β * dP) ^ 2 := sq_nonneg _
  have hβ_sq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (le_of_lt hβ)
  have hexp : (1 - Real.sqrt β * dP) ^ 2 = (1 + β * dP ^ 2) - 2 * Real.sqrt β * dP := by
    calc
      (1 - Real.sqrt β * dP) ^ 2
          = 1 - 2 * Real.sqrt β * dP + (Real.sqrt β * Real.sqrt β) * dP ^ 2 := by ring
      _ = (1 + β * dP ^ 2) - 2 * Real.sqrt β * dP := by rw [hβ_sq]; ring
  have hmul : 2 * Real.sqrt β * dP ≤ 1 + β * dP ^ 2 := by linarith
  exact (le_div_iff₀ hdP).mpr hmul

/-- **GUP Minimal Length Theorem:** any uncertainty relation
`ΔX * ΔP ≥ (ℏ / 2) * (1 + β * ΔP²)` with `β > 0`, `ℏ > 0`, `ΔP > 0` forces a nonzero
minimal position resolution `ΔX ≥ ℏ * √β`. -/
theorem gup_minimal_length
    {β hbar dX dP : ℝ}
    (hβ : 0 < β) (hh : 0 < hbar) (hdP : 0 < dP)
    (hunc : (hbar / 2) * (1 + β * dP ^ 2) ≤ dX * dP) :
    hbar * Real.sqrt β ≤ dX := by
  have hdiv : (hbar / 2) * ((1 + β * dP ^ 2) / dP) ≤ dX := by
    have h1 : (hbar / 2) * (1 + β * dP ^ 2) / dP ≤ dX := (div_le_iff₀ hdP).mpr hunc
    have hrw : (hbar / 2) * (1 + β * dP ^ 2) / dP = (hbar / 2) * ((1 + β * dP ^ 2) / dP) := by
      ring
    rw [← hrw]
    exact h1
  have ham := scalar_am_gm_gup hβ hdP
  have hh2 : 0 ≤ hbar / 2 := le_of_lt (div_pos hh (by norm_num))
  have hmin : hbar * Real.sqrt β = (hbar / 2) * (2 * Real.sqrt β) := by ring
  nlinarith

/-- **Saturation of the GUP Minimal Length:** equality `ΔX = ℏ * √β` is attained at `ΔP = 1 / √β`. -/
theorem gup_minimal_length_attained {β hbar : ℝ} (hβ : 0 < β) :
    let dP_opt := (Real.sqrt β)⁻¹
    (hbar / 2) * (1 + β * dP_opt ^ 2) = (hbar * Real.sqrt β) * dP_opt := by
  intro dP_opt
  have hs_ne : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (le_of_lt hβ)
  dsimp [dP_opt]
  field_simp [hs_ne]
  rw [hsq]
  ring

/-! ## 2. Exact GUP deformed commutator algebra on `Operator` -/

/-- Symmetrized quadratic momentum deformation of position:
`X_β = X + (β / 2) • (X P² + P² X)`. -/
def gupSymmDeform (X P : Operator) (β : ℝ) : Operator :=
  X + (β / 2) • (X * (P * P) + (P * P) * X)

/-- Helper: if `[X, P] = c • 1`, then `[X P² + P² X, P] = (2 c) • P²`. -/
private lemma comm_symm_sq_right (X P : Operator) (c : ℝ)
    (hXP : X * P - P * X = c • (1 : Operator)) :
    (X * (P * P) + (P * P) * X) * P - P * (X * (P * P) + (P * P) * X) =
      (2 * c) • (P * P) := by
  have hmove : X * P = P * X + c • (1 : Operator) := by
    have h := sub_eq_iff_eq_add.mp hXP
    simpa [add_comm] using h
  calc
    (X * (P * P) + (P * P) * X) * P - P * (X * (P * P) + (P * P) * X)
        = (X * P) * (P * P) + P * (P * (X * P)) -
            (P * (X * (P * P)) + (P * P) * (P * X)) := by
          simp only [add_mul, mul_add, mul_assoc]
    _ = (P * X + c • (1 : Operator)) * (P * P) + P * (P * (P * X + c • (1 : Operator))) -
          (P * (X * (P * P)) + (P * P) * (P * X)) := by
          rw [hmove]
    _ = (P * (X * P)) * P + c • (P * P) +
          (P * (P * (P * X)) + c • (P * P)) -
          (P * (X * (P * P)) + (P * P) * (P * X)) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
    _ = c • (P * P) + c • (P * P) := by
          simp only [mul_assoc]
          abel
    _ = (2 * c) • (P * P) := by
          rw [← add_smul]
          congr 1
          ring

/-- **Exact Deformed CCR Identity:** if `[X, P] = c • 1`, then
`[gupSymmDeform X P β, P] = c • (1 + β • (P * P))` holds for all `β : ℝ`. -/
theorem gup_commutator_identity (X P : Operator) (c β : ℝ)
    (hXP : X * P - P * X = c • (1 : Operator)) :
    gupSymmDeform X P β * P - P * gupSymmDeform X P β =
      c • (1 + β • (P * P)) := by
  unfold gupSymmDeform
  have hdeform := comm_symm_sq_right X P c hXP
  have hscalar : (β / 2) * (2 * c) = c * β := by ring
  calc
    (X + (β / 2) • (X * (P * P) + (P * P) * X)) * P -
        P * (X + (β / 2) • (X * (P * P) + (P * P) * X))
        = (X * P - P * X) +
            (β / 2) • ((X * (P * P) + (P * P) * X) * P -
              P * (X * (P * P) + (P * P) * X)) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          rw [smul_sub]
          abel
    _ = c • (1 : Operator) + (β / 2) • ((2 * c) • (P * P)) := by
          rw [hXP, hdeform]
    _ = c • (1 : Operator) + (c * β) • (P * P) := by
          rw [smul_smul, hscalar]
    _ = c • (1 + β • (P * P)) := by
          rw [smul_add, smul_smul]

/-- GUP-deformed quadrature observable on the repository's CCR carrier. -/
def gupQuadX (β : ℝ) : Operator :=
  gupSymmDeform quadX quadP β

/-- **Deformed Quadrature CCR:** `[gupQuadX β, quadP] = -(2 : ℝ) • (1 + β • (quadP * quadP))`. -/
theorem gupQuadX_quadP_commutator (β : ℝ) :
    gupQuadX β * quadP - quadP * gupQuadX β =
      (-2 : ℝ) • (1 + β • (quadP * quadP)) := by
  have h := gup_commutator_identity quadX quadP (-2) β
  have hxp : quadX * quadP - quadP * quadX = (-2 : ℝ) • (1 : Operator) := by
    rw [quadX_quadP_commutator]
    exact (neg_smul (2 : ℝ) (1 : Operator)).symm
  exact h hxp

private lemma quadP_fockZero_level0 :
    (quadP (quadP (fun k _ => if k = 0 then ZornVectorMatrix.one else 0)) 0 0).a = -1 := by
  simp [quadP, phononAnnihilation, phononCreation, ZornVectorMatrix.one, ZornVectorMatrix.smul]
  change ((0 : ℝ) - 1 - 0) = -1
  norm_num

private lemma quadP_fockZero_level2 :
    (quadP (quadP (fun k _ => if k = 0 then ZornVectorMatrix.one else 0)) 2 0).a = 1 := by
  simp [quadP, phononAnnihilation, phononCreation, ZornVectorMatrix.one, ZornVectorMatrix.smul]
  change ((2 + 1 : ℝ) * (0 - 0) - (0 - 1)) = 1
  norm_num

/-- **Universal GUP Non-Commutativity Witness:** for *every* real deformation `β : ℝ`,
`gupQuadX β` fails to commute with `quadP` because `(1 - β) + β = 1 ≠ 0` forbids
both occupation components `0` and `2` of `(1 + β quadP²) |0⟩` from vanishing. -/
theorem gupQuadX_quadP_noncomm_witness (β : ℝ) :
    gupQuadX β * quadP ≠ quadP * gupQuadX β := by
  intro hComm
  have hDiff : gupQuadX β * quadP - quadP * gupQuadX β = 0 := sub_eq_zero.mpr hComm
  rw [gupQuadX_quadP_commutator] at hDiff
  let ψ0 : Carrier := fun k _ => if k = 0 then ZornVectorMatrix.one else 0
  have h0 := congrArg (fun T : Operator => (T ψ0 0 0).a) hDiff
  have h2 := congrArg (fun T : Operator => (T ψ0 2 0).a) hDiff
  have hp0 := quadP_fockZero_level0
  have hp2 := quadP_fockZero_level2
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply] at h0 h2
  change (-2 : ℝ) * ((ψ0 0 0).a + β * (quadP (quadP ψ0) 0 0).a) = 0 at h0
  change (-2 : ℝ) * ((ψ0 2 0).a + β * (quadP (quadP ψ0) 2 0).a) = 0 at h2
  have hψ0 : (ψ0 0 0).a = 1 := by simp [ψ0, ZornVectorMatrix.one]
  have hψ2 : (ψ0 2 0).a = 0 := by simp [ψ0]
  rw [hψ0, hp0] at h0
  rw [hψ2, hp2] at h2
  linarith

end InfoGeometry.QuantumGravity.GeneralizedUncertaintyGUP
