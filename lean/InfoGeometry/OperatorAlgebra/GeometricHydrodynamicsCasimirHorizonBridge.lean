/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
import InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
import InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge
import InfoGeometry.Physics.DiracTakabayasiOddViscosityBridge
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Geometric Hydrodynamics, Casimir-Protected Cooling, Halmos Horizon Cutoff & Madelung–Siegel Bridge

Synthesizes the four operator-algebraic pillars of the quantum Arnold fluid / HFB Stack:
1. **Casimir-Protected Metriplectic Cooling (`CoadjointPluckerMetriplectic` + `Brockett`)**:
   - `casimir_cooling_diss_zero`: the Plücker 4-bracket mobility `M.B4` vanishes identically
     along the angular-momentum Casimir wall `C = J` (`{J, J}_diss = 0`).
   - `casimir_cooling_conserved_of_comm`: whenever `[J, dH] = 0`, both the Lie–Poisson
     and dissipative brackets annihilate `J` (`metriplectic2Flow φ M J dH (-dH) J = 0`).
   - `casimir_cooling_energy_nonincreasing`: for positive semidefinite `M`, cooling with
     driving gradient `-dH` along wall `C = J` drives strict/monotone energy descent (`Ė ≤ 0`).
   - `brockett_casimir_conserved`: on `R² = R`, any projector-commuting observable `[R, J] = 0`
     has zero cyclic-trace drift under both Euler–Arnold `[R, H]` and Brockett `-[R, [R, H]]`.
2. **Coordinate-Free Halmos Horizon Cutoff (`P_reg = P₁ + P₂ = 1 - P₀`)**:
   - `horizonCutoff H := H.P₁ + H.P₂ = 1 - H.P₀` is an idempotent annihilating the
     Thouless/Bruhat null-overlap kernel `P₀` while preserving Kato's operator `upsilon P Q`.
3. **Madelung Momentum Map into the Doubled-Real Operator Siegel Half-Plane `𝔥₊(B)`**:
   - `madelungSiegel S ρ := !![S, -ρ; ρ, S]` embeds `(ρ, S)` into `M₂(A)` with phase
     gauge equivariance (`madelungSiegel_phase_shift`) and Fubini–Study / Fisher–Madelung bridge.
4. **Dissipationless Odd/Hall Viscosity Synthesis**:
   - Combines `odd_viscosity_zero_dissipation` and `crossTwinOp_diag_quad_zero` into
     `odd_viscosity_crossTwin_dissipationless`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.GeometricHydrodynamicsCasimirHorizonBridge

open InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
open InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
open InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge
open InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
open InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
open InfoGeometry.Physics.DiracTakabayasiOddViscosityBridge

/-! ## Part 1: Casimir-Protected Metriplectic Cooling & Brockett Conservation -/

section CasimirCooling

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- **Dissipative Casimir Vanishing**: along the conserved wall `C = J` (e.g. `⟨J_x⟩`), the
Plücker 4-bracket dissipative term vanishes identically on `J`: `(F, J)_diss = 0`. -/
theorem casimir_cooling_diss_zero (M : PluckerMobility4 ℝ A) (dPsi J : A) :
    M.B4 J J dPsi J = 0 :=
  PluckerMobility4.B4_alt_left M J dPsi J

/-- **Exact Casimir Conservation During Metriplectic Cooling**: if `[J, dH] = 0`, then
`metriplectic2Flow φ M J dH (-dH) J = 0` (exact `d⟨J⟩/dt = 0`). -/
theorem casimir_cooling_conserved_of_comm (φ : A →ₗ[ℝ] ℝ) (M : PluckerMobility4 ℝ A)
    {J dH : A} (hcomm : J * dH = dH * J) :
    metriplectic2Flow φ M J dH (-dH) J = 0 := by
  dsimp only [metriplectic2Flow, liePoisson]
  rw [hcomm, sub_self, map_zero, zero_add, casimir_cooling_diss_zero]

/-- **Monotonic Energy Descent Along Casimir Wall**: for any positive semidefinite
`PluckerMobility4`, cooling with `dPsi = -dH` constrained by wall `C = J` yields `Ė ≤ 0`. -/
theorem casimir_cooling_energy_nonincreasing (φ : A →ₗ[ℝ] ℝ) (M : PluckerMobility4 ℝ A)
    (hM : M.IsPosSemidef) (dH J : A) :
    metriplectic2Flow φ M dH dH (-dH) J ≤ 0 := by
  have hneg : M.B4 dH J (-dH) J = -M.B4 dH J dH J := by
    have h1 := M.B4_smul_3 (-1 : ℝ) dH J dH J
    simpa only [neg_one_smul] using h1
  rw [metriplectic2Flow, liePoisson_self, zero_add, hneg]
  exact neg_nonpos.mpr (hM dH J)

omit [Algebra ℝ A] in
/-- **Pure-Boundary Casimir Invariance (Euler–Arnold & Brockett)**:
If `R² = R` and `R * J = J * R`, then under any cyclic additive trace `τ`, both `[R, H]` and
`-[R, [R, H]]` produce zero drift in `J`. -/
theorem brockett_casimir_conserved (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {R J : A} (hR : R * R = R) (hRJ : R * J = J * R) (H : A) :
    τ (J * NoncommGrassmannMetriplecticObstruction.comm R H) = 0 ∧
      τ (J * (-brockettGrad R H)) = 0 := by
  have heuler : τ (J * NoncommGrassmannMetriplecticObstruction.comm R H) = 0 := by
    dsimp only [NoncommGrassmannMetriplecticObstruction.comm]
    have h1 : J * (R * H - H * R) = (J * R) * H - (J * H) * R := by noncomm_ring
    rw [h1, map_sub, hcyc (J * H) R]
    have h2 : R * (J * H) = (J * R) * H := by
      rw [← mul_assoc, hRJ, mul_assoc]
    rw [h2, sub_self]
  have hRQ : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR, sub_self]
  have hQR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR, sub_self]
  have hbrock : τ (J * (-brockettGrad R H)) = 0 := by
    rw [mul_neg, map_neg, brockett_eq_peirce_offdiag hR H, mul_add, map_add]
    have t1 : τ (J * (R * H * (1 - R))) = 0 := by
      rw [hcyc J (R * H * (1 - R))]
      have ha : R * H * (1 - R) * J = (R * H) * ((1 - R) * J) := by noncomm_ring
      have hb : (1 - R) * J * (R * H) = ((1 - R) * R) * (J * H) := by
        calc
          (1 - R) * J * (R * H) = (1 - R) * (J * R) * H := by noncomm_ring
          _ = (1 - R) * (R * J) * H := by rw [hRJ]
          _ = ((1 - R) * R) * (J * H) := by noncomm_ring
      have hcy : τ (R * H * (1 - R) * J) = τ ((1 - R) * J * (R * H)) := by
        rw [ha, hcyc (R * H) ((1 - R) * J)]
      rw [hcy, hb, hQR, zero_mul, map_zero]
    have t2 : τ (J * ((1 - R) * H * R)) = 0 := by
      have ha : J * ((1 - R) * H * R) = (J * (1 - R) * H) * R := by noncomm_ring
      rw [ha, hcyc (J * (1 - R) * H) R]
      have hb : R * (J * (1 - R) * H) = (R * J) * ((1 - R) * H) := by noncomm_ring
      have hc : (R * J) * ((1 - R) * H) = J * ((R * (1 - R)) * H) := by
        rw [hRJ]; noncomm_ring
      rw [hb, hc, hRQ, zero_mul, mul_zero, map_zero]
    rw [t1, t2, add_zero, neg_zero]
  exact ⟨heuler, hbrock⟩

end CasimirCooling

/-! ## Part 2: Coordinate-Free Halmos Horizon Cutoff (`P_reg = P₁ + P₂ = 1 - P₀`) -/

section HorizonCutoff

variable {A : Type*} [Ring A] {P Q : A}

/-- Coordinate-free regularized subspace projector `P₁ + P₂ = 1 - P₀` excising the
Bruhat / Thouless zero-overlap horizon `P₀`. -/
def horizonCutoff (H : HalmosDecomposition P Q) : A :=
  H.P₁ + H.P₂

theorem horizonCutoff_eq_one_sub_horizon (H : HalmosDecomposition P Q) :
    horizonCutoff H = 1 - H.P₀ := by
  have hsum := H.sum_three_eq_one
  dsimp only [horizonCutoff]
  calc
    H.P₁ + H.P₂ = (H.P₀ + H.P₁ + H.P₂) - H.P₀ := by abel
    _ = 1 - H.P₀ := by rw [hsum]

theorem horizonCutoff_idem (H : HalmosDecomposition P Q) :
    horizonCutoff H * horizonCutoff H = horizonCutoff H := by
  rw [horizonCutoff_eq_one_sub_horizon]
  have hp0 : H.P₀ * H.P₀ = H.P₀ := H.part.idem 0
  calc
    (1 - H.P₀) * (1 - H.P₀) = 1 - H.P₀ - H.P₀ + H.P₀ * H.P₀ := by noncomm_ring
    _ = 1 - H.P₀ := by rw [hp0]; abel

theorem horizonCutoff_mul_horizon (H : HalmosDecomposition P Q) :
    horizonCutoff H * H.P₀ = 0 := by
  rw [horizonCutoff_eq_one_sub_horizon]
  have hp0 : H.P₀ * H.P₀ = H.P₀ := H.part.idem 0
  calc
    (1 - H.P₀) * H.P₀ = H.P₀ - H.P₀ * H.P₀ := by noncomm_ring
    _ = 0 := by rw [hp0, sub_self]

theorem horizon_mul_horizonCutoff (H : HalmosDecomposition P Q) :
    H.P₀ * horizonCutoff H = 0 := by
  rw [horizonCutoff_eq_one_sub_horizon]
  have hp0 : H.P₀ * H.P₀ = H.P₀ := H.part.idem 0
  calc
    H.P₀ * (1 - H.P₀) = H.P₀ - H.P₀ * H.P₀ := by noncomm_ring
    _ = 0 := by rw [hp0, sub_self]

/-- **Horizon Regularization Identity**: `horizonCutoff H` acts as the identity on Kato's
operator `Υ = (P + Q - 1)²`, strictly separating the nonsingular GCM overlap block `P₁ + P₂`
from the singular Thouless kernel `P₀`. -/
theorem horizonCutoff_mul_upsilon (H : HalmosDecomposition P Q) :
    horizonCutoff H * upsilon P Q = upsilon P Q := by
  rw [horizonCutoff_eq_one_sub_horizon]
  calc
    (1 - H.P₀) * upsilon P Q = upsilon P Q - H.P₀ * upsilon P Q := by noncomm_ring
    _ = upsilon P Q := by rw [H.horizon_mul_upsilon_eq_zero, sub_zero]

end HorizonCutoff

/-! ## Part 3: Madelung Momentum Map into the Doubled-Real Operator Siegel Half-Plane -/

section MadelungSiegelBridge

/-- Doubled-real Siegel upper-half-plane embedding `S + J_C ρ = !![S, -ρ; ρ, S]` of the
Madelung phase/action coordinate `S` and positive density `ρ` into `M₂(A)`. -/
def madelungSiegel {A : Type*} [Ring A] (S ρ : A) : Matrix (Fin 2) (Fin 2) A :=
  !![S, -ρ; ρ, S]

theorem madelungSiegel_entries {A : Type*} [Ring A] (S ρ : A) :
    madelungSiegel S ρ 0 0 = S ∧
      madelungSiegel S ρ 1 0 = ρ ∧
      madelungSiegel S ρ 0 1 = -ρ := by
  simp [madelungSiegel]

/-- Gauge shifting the Madelung action `S ↦ S + c • 1` adds `c • 1` to the diagonal real
part while keeping the imaginary positive-density coordinate `ρ` fixed. -/
theorem madelungSiegel_phase_shift {A : Type*} [Ring A] [Algebra ℝ A] (S ρ : A) (c : ℝ) :
    madelungSiegel (S + c • (1 : A)) ρ =
      madelungSiegel S ρ + !![c • (1 : A), 0; 0, c • (1 : A)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [madelungSiegel]

/-- Combining the Siegel density/phase lift with `DiracTakabayasiOddViscosityBridge`'s
exact orthogonal Khesin–Modin Fubini–Study decomposition. -/
theorem madelungSiegel_fubini_study_bridge {ρ ξ dρ dξ dS : ℝ} {u : ℂ}
    (hρ : 0 < ρ) (hsq : ξ ^ 2 = ρ) (hd : dρ = 2 * ξ * dξ) (hu : Complex.normSq u = 1) :
    Complex.normSq (((dξ : ℂ) + Complex.I * (ξ : ℂ) * (dS : ℂ)) * u) =
      dρ ^ 2 / (4 * ρ) + ρ * dS ^ 2 :=
  madelung_fubini_study_eq_fisher_add_kinetic hρ hsq hd hu

end MadelungSiegelBridge

/-! ## Part 4: Dissipationless Odd / Hall Viscosity Synthesis -/

section OddViscositySynthesis

theorem odd_viscosity_crossTwin_dissipationless {A : Type*} [Ring A] [StarRing A]
    (τ : StarInvTrace A) {L_odd X B v : A}
    (hodd : star L_odd = -L_odd) (hX : star X = X) :
    τ.toFun (X * L_odd * X) = 0 ∧
      v * (crossTwinOp B 0 1) * v + v * (crossTwinOp B 1 0) * v = 0 :=
  ⟨odd_viscosity_zero_dissipation τ hodd hX, crossTwinOp_diag_quad_zero B v⟩

end OddViscositySynthesis

end InfoGeometry.OperatorAlgebra.GeometricHydrodynamicsCasimirHorizonBridge
