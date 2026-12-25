/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Density-Dependent Relativistic Functionals & Hugenholtz–Van Hove Rearrangement Consistency

Formalizes the thermodynamic Hugenholtz–Van Hove (HvH) consistency of density-dependent
relativistic mean-field (DD-ME2 meson-exchange) and point-coupling (DD-PC1) nuclear matter
functionals, building on `InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH`:

1. **DD-PC1 Point-Coupling Functional & Rearrangement Potential `Σ_R`**:
   - Total energy density
     `ε_DDPC(ρ) = ε_kin(ρ, M*(ρ)) - (1/2) α_S(ρ) ρ_s(ρ)² + (1/2) α_V(ρ) ρ² + (1/2) α_TV(ρ) (δ ρ)²`.
   - Under the scalar self-consistency chain rule `∂ε_kin/∂M* = ρ_s`, derivatives of `ρ_s(ρ)`
     cancel identically, leaving the exact rearrangement self-energy
     `Σ_R = (1/2) (α_S'(ρ) ρ_s² + α_V'(ρ) ρ² + α_TV'(ρ) (δ ρ)²)`.
2. **DD-ME2 Meson-Exchange Functional & Rearrangement Potential `Σ_R`**:
   - Total energy density with density-dependent couplings `g_σ(ρ), g_ω(ρ), g_ρ(ρ)` and static
     meson fields `σ(ρ), ω₀(ρ), ρ₀₃(ρ)` satisfying the Klein–Gordon equations
     `m_σ² σ = g_σ ρ_s`, `m_ω² ω₀ = g_ω ρ`, `m_ρ² ρ₀₃ = g_ρ δ ρ`.
   - Meson-field derivative terms cancel identically via the Klein–Gordon equations, yielding
     `Σ_R^{DDME} = -g_σ'(ρ) ρ_s σ + g_ω'(ρ) ρ ω₀ + g_ρ'(ρ) (δ ρ) ρ₀₃`.
3. **Exact Density-Dependent HvH Equivalence & Omission Defect**:
   - `dd_hugenholtz_van_hove_iff`: `pressure ε ρ = 0 ↔ μ_noRearr + Σ_R = energyPerNucleon ε ρ`.
   - `hvh_defect_without_rearrangement`: omitting `Σ_R` at saturation produces an exact HvH
     residual equal to `-Σ_R`.
4. **Concrete Rational Saturation Witness**:
   - Explicit density-dependent model saturating at `ρ₀ = 1` with `Σ_R(1) = 5 ≠ 0`,
     `pressure ε 1 = 0`, `μ_DD(1) = ε(1)/1`, and nonzero omission defect `-5`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.DensityDependentHvHRearrangement

open InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH

noncomputable section

section PointCouplingRearrangement

/-- Parameters and profile functions defining a uniform nuclear matter density-dependent
point-coupling (DD-PC1) functional at fixed isospin asymmetry `delta`. -/
structure DDPointCouplingFunctional where
  mNucleon : ℝ
  delta : ℝ
  alphaS : ℝ → ℝ
  alphaV : ℝ → ℝ
  alphaTV : ℝ → ℝ
  rhoS : ℝ → ℝ
  epsFG : ℝ → ℝ → ℝ

/-- Constructive flat nuclear-matter inhabitant of `DDPointCouplingFunctional` (zero-coupling
free Fermi gas baseline). -/
def defaultDDPointCouplingFunctional : DDPointCouplingFunctional where
  mNucleon := 939
  delta := 0
  alphaS := fun _ => 0
  alphaV := fun _ => 0
  alphaTV := fun _ => 0
  rhoS := fun ρ => ρ
  epsFG := fun ρ _ => ρ

/-- Scalar self-energy `S(ρ) = α_S(ρ) ρ_s(ρ)`. -/
def ddpcScalarPotential (f : DDPointCouplingFunctional) (ρ : ℝ) : ℝ :=
  f.alphaS ρ * f.rhoS ρ

/-- Dirac effective mass `M*(ρ) = M_N + α_S(ρ) ρ_s(ρ)`. -/
def ddpcEffectiveMass (f : DDPointCouplingFunctional) (ρ : ℝ) : ℝ :=
  f.mNucleon + ddpcScalarPotential f ρ

/-- Total DD-PC1 nuclear matter energy density `ε_DDPC(ρ)`. -/
def ddpcEnergyDensity (f : DDPointCouplingFunctional) (ρ : ℝ) : ℝ :=
  f.epsFG ρ (ddpcEffectiveMass f ρ)
    - (1 / 2) * f.alphaS ρ * (f.rhoS ρ) ^ 2
    + (1 / 2) * f.alphaV ρ * ρ ^ 2
    + (1 / 2) * f.alphaTV ρ * (f.delta * ρ) ^ 2

/-- Meson/point-coupling vector potential excluding rearrangement:
`V₀^{meson}(ρ) = α_V(ρ) ρ + δ α_TV(ρ) (δ ρ)`. -/
def ddpcVectorPotentialNoRearr (f : DDPointCouplingFunctional) (ρ : ℝ) : ℝ :=
  f.alphaV ρ * ρ + f.delta * f.alphaTV ρ * (f.delta * ρ)

/-- Exact DD-PC1 rearrangement self-energy:
`Σ_R(ρ) = (1/2) (α_S'(ρ) ρ_s² + α_V'(ρ) ρ² + α_TV'(ρ) (δ ρ)²)`. -/
def ddpcRearrangement (αS' αV' αTV' ρS ρ δ : ℝ) : ℝ :=
  (1 / 2) * (αS' * ρS ^ 2 + αV' * ρ ^ 2 + αTV' * (δ * ρ) ^ 2)

/-- Exact derivative of the DD-PC1 energy density: the `ρ_s'(ρ)` chain-rule terms from
`ε_FG(ρ, M*(ρ))` and `-(1/2) α_S(ρ) ρ_s(ρ)²` cancel identically when `∂ε_FG/∂M* = ρ_s`,
leaving `E_F^{kin} + V₀^{meson} + Σ_R`. -/
theorem hasDerivAt_ddpcEnergyDensity (f : DDPointCouplingFunctional) (ρ : ℝ)
    (eKin αS' αV' αTV' ρS' : ℝ)
    (hFG : HasDerivAt (fun r => f.epsFG r (ddpcEffectiveMass f r))
      (eKin + f.rhoS ρ * (αS' * f.rhoS ρ + f.alphaS ρ * ρS')) ρ)
    (hαS : HasDerivAt f.alphaS αS' ρ)
    (hαV : HasDerivAt f.alphaV αV' ρ)
    (hαTV : HasDerivAt f.alphaTV αTV' ρ)
    (hρS : HasDerivAt f.rhoS ρS' ρ) :
    HasDerivAt (ddpcEnergyDensity f)
      (eKin + ddpcVectorPotentialNoRearr f ρ +
        ddpcRearrangement αS' αV' αTV' (f.rhoS ρ) ρ f.delta) ρ := by
  have hρS_sq : HasDerivAt (fun r => (f.rhoS r) ^ 2) (2 * f.rhoS ρ * ρS') ρ := by
    refine (hρS.pow 2).congr_deriv ?_
    ring
  have hS_term : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaS r * (f.rhoS r) ^ 2)
      ((1 / 2 : ℝ) * (αS' * (f.rhoS ρ) ^ 2) + (1 / 2 : ℝ) * f.alphaS ρ * (2 * f.rhoS ρ * ρS')) ρ := by
    have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaS r) ((1 / 2 : ℝ) * αS') ρ :=
      hαS.const_mul (1 / 2 : ℝ)
    refine (h1.mul hρS_sq).congr_deriv ?_
    ring
  have hρ_sq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ρ) ρ := by
    refine ((hasDerivAt_id ρ).pow 2).congr_deriv ?_
    simp [id]
  have hV_term : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaV r * r ^ 2)
      ((1 / 2 : ℝ) * (αV' * ρ ^ 2) + (1 / 2 : ℝ) * f.alphaV ρ * (2 * ρ)) ρ := by
    have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaV r) ((1 / 2 : ℝ) * αV') ρ :=
      hαV.const_mul (1 / 2 : ℝ)
    refine (h1.mul hρ_sq).congr_deriv ?_
    ring
  have hρtv_sq : HasDerivAt (fun r : ℝ => (f.delta * r) ^ 2) (2 * f.delta * (f.delta * ρ)) ρ := by
    have hid : HasDerivAt (fun r : ℝ => f.delta * r) (f.delta * 1) ρ :=
      (hasDerivAt_id ρ).const_mul f.delta
    have hpow := hid.pow 2
    refine hpow.congr_deriv ?_
    ring
  have hTV_term : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaTV r * (f.delta * r) ^ 2)
      ((1 / 2 : ℝ) * (αTV' * (f.delta * ρ) ^ 2) +
        (1 / 2 : ℝ) * f.alphaTV ρ * (2 * f.delta * (f.delta * ρ))) ρ := by
    have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * f.alphaTV r) ((1 / 2 : ℝ) * αTV') ρ :=
      hαTV.const_mul (1 / 2 : ℝ)
    refine (h1.mul hρtv_sq).congr_deriv ?_
    ring
  have htot := ((hFG.sub hS_term).add hV_term).add hTV_term
  refine htot.congr_deriv ?_
  unfold ddpcVectorPotentialNoRearr ddpcRearrangement
  ring

end PointCouplingRearrangement

section MesonExchangeRearrangement

/-- Parameters and profile functions defining a density-dependent meson-exchange (DD-ME2)
nuclear matter functional with `σ, ω, ρ` mesons at fixed asymmetry `delta`. -/
structure DDMesonExchangeFunctional where
  mNucleon : ℝ
  mSigma : ℝ
  mOmega : ℝ
  mRho : ℝ
  delta : ℝ
  gSigma : ℝ → ℝ
  gOmega : ℝ → ℝ
  gRho : ℝ → ℝ
  sigmaField : ℝ → ℝ
  omegaField : ℝ → ℝ
  rhoField : ℝ → ℝ
  rhoS : ℝ → ℝ
  epsFG : ℝ → ℝ → ℝ

/-- Constructive inhabitant of `DDMesonExchangeFunctional`. -/
def defaultDDMesonExchangeFunctional : DDMesonExchangeFunctional where
  mNucleon := 939
  mSigma := 550
  mOmega := 783
  mRho := 763
  delta := 0
  gSigma := fun _ => 0
  gOmega := fun _ => 0
  gRho := fun _ => 0
  sigmaField := fun _ => 0
  omegaField := fun _ => 0
  rhoField := fun _ => 0
  rhoS := fun ρ => ρ
  epsFG := fun ρ _ => ρ

/-- DD-ME2 effective mass `M*(ρ) = M_N - g_σ(ρ) σ(ρ)`. -/
def ddmeEffectiveMass (f : DDMesonExchangeFunctional) (ρ : ℝ) : ℝ :=
  f.mNucleon - f.gSigma ρ * f.sigmaField ρ

/-- Total DD-ME2 nuclear matter energy density `ε_DDME(ρ)`. -/
def ddmeEnergyDensity (f : DDMesonExchangeFunctional) (ρ : ℝ) : ℝ :=
  f.epsFG ρ (ddmeEffectiveMass f ρ)
    + (1 / 2) * f.mSigma ^ 2 * (f.sigmaField ρ) ^ 2
    + f.gOmega ρ * ρ * f.omegaField ρ - (1 / 2) * f.mOmega ^ 2 * (f.omegaField ρ) ^ 2
    + f.gRho ρ * (f.delta * ρ) * f.rhoField ρ - (1 / 2) * f.mRho ^ 2 * (f.rhoField ρ) ^ 2

/-- DD-ME2 meson vector potential excluding rearrangement:
`V₀^{meson}(ρ) = g_ω(ρ) ω₀(ρ) + δ g_ρ(ρ) ρ₀₃(ρ)`. -/
def ddmeVectorPotentialNoRearr (f : DDMesonExchangeFunctional) (ρ : ℝ) : ℝ :=
  f.gOmega ρ * f.omegaField ρ + f.delta * f.gRho ρ * f.rhoField ρ

/-- Exact DD-ME2 rearrangement self-energy:
`Σ_R^{DDME} = -g_σ'(ρ) ρ_s σ + g_ω'(ρ) ρ ω₀ + g_ρ'(ρ) (δ ρ) ρ₀₃`. -/
def ddmeRearrangement (gσ' gω' gρ' ρS ρ δ σ ω₀ ρ₀₃ : ℝ) : ℝ :=
  -(gσ' * ρS * σ) + gω' * ρ * ω₀ + gρ' * (δ * ρ) * ρ₀₃

/-- Exact derivative of the DD-ME2 effective mass `M*(ρ) = M_N - g_σ(ρ) σ(ρ)`. -/
theorem hasDerivAt_ddmeEffectiveMass (f : DDMesonExchangeFunctional) (ρ gσ' σ' : ℝ)
    (hgσ : HasDerivAt f.gSigma gσ' ρ) (hσ : HasDerivAt f.sigmaField σ' ρ) :
    HasDerivAt (ddmeEffectiveMass f) (-(gσ' * f.sigmaField ρ + f.gSigma ρ * σ')) ρ := by
  have hm : HasDerivAt (fun r => f.gSigma r * f.sigmaField r)
      (gσ' * f.sigmaField ρ + f.gSigma ρ * σ') ρ := hgσ.mul hσ
  have hc := (hasDerivAt_const ρ f.mNucleon).sub hm
  refine hc.congr_deriv ?_
  ring

/-- Exact DD-ME2 energy-density derivative: under the static Klein–Gordon meson equations
`m_σ² σ = g_σ ρ_s`, `m_ω² ω₀ = g_ω ρ`, `m_ρ² ρ₀₃ = g_ρ δ ρ`, all meson-field derivatives
`σ', ω₀', ρ₀₃'` cancel identically, leaving `E_F^{kin} + V₀^{meson} + Σ_R^{DDME}`. -/
theorem hasDerivAt_ddmeEnergyDensity (f : DDMesonExchangeFunctional) (ρ : ℝ)
    (eKin gσ' gω' gρ' σ' ω' ρ3' : ℝ)
    (hFG : HasDerivAt (fun r => f.epsFG r (ddmeEffectiveMass f r))
      (eKin - f.rhoS ρ * (gσ' * f.sigmaField ρ + f.gSigma ρ * σ')) ρ)
    (hgω : HasDerivAt f.gOmega gω' ρ)
    (hgρ : HasDerivAt f.gRho gρ' ρ)
    (hσ : HasDerivAt f.sigmaField σ' ρ)
    (hω : HasDerivAt f.omegaField ω' ρ)
    (hρ3 : HasDerivAt f.rhoField ρ3' ρ)
    (h_eom_σ : f.mSigma ^ 2 * f.sigmaField ρ = f.gSigma ρ * f.rhoS ρ)
    (h_eom_ω : f.mOmega ^ 2 * f.omegaField ρ = f.gOmega ρ * ρ)
    (h_eom_ρ : f.mRho ^ 2 * f.rhoField ρ = f.gRho ρ * (f.delta * ρ)) :
    HasDerivAt (ddmeEnergyDensity f)
      (eKin + ddmeVectorPotentialNoRearr f ρ +
        ddmeRearrangement gσ' gω' gρ' (f.rhoS ρ) ρ f.delta
          (f.sigmaField ρ) (f.omegaField ρ) (f.rhoField ρ)) ρ := by
  have hσ_sq : HasDerivAt (fun r => (1 / 2 : ℝ) * f.mSigma ^ 2 * (f.sigmaField r) ^ 2)
      ((1 / 2 : ℝ) * f.mSigma ^ 2 * (2 * f.sigmaField ρ * σ')) ρ := by
    have hp := (hσ.pow 2).const_mul ((1 / 2 : ℝ) * f.mSigma ^ 2)
    refine hp.congr_deriv ?_
    ring
  have hω_lin : HasDerivAt (fun r => f.gOmega r * r * f.omegaField r)
      ((gω' * ρ + f.gOmega ρ * 1) * f.omegaField ρ + f.gOmega ρ * ρ * ω') ρ :=
    ((hgω.mul (hasDerivAt_id ρ)).mul hω)
  have hω_sq : HasDerivAt (fun r => (1 / 2 : ℝ) * f.mOmega ^ 2 * (f.omegaField r) ^ 2)
      ((1 / 2 : ℝ) * f.mOmega ^ 2 * (2 * f.omegaField ρ * ω')) ρ := by
    have hp := (hω.pow 2).const_mul ((1 / 2 : ℝ) * f.mOmega ^ 2)
    refine hp.congr_deriv ?_
    ring
  have hδ : HasDerivAt (fun r : ℝ => f.delta * r) (f.delta * 1) ρ :=
    (hasDerivAt_id ρ).const_mul f.delta
  have hρ_lin : HasDerivAt (fun r => f.gRho r * (f.delta * r) * f.rhoField r)
      ((gρ' * (f.delta * ρ) + f.gRho ρ * (f.delta * 1)) * f.rhoField ρ +
        f.gRho ρ * (f.delta * ρ) * ρ3') ρ :=
    ((hgρ.mul hδ).mul hρ3)
  have hρ_sq : HasDerivAt (fun r => (1 / 2 : ℝ) * f.mRho ^ 2 * (f.rhoField r) ^ 2)
      ((1 / 2 : ℝ) * f.mRho ^ 2 * (2 * f.rhoField ρ * ρ3')) ρ := by
    have hp := (hρ3.pow 2).const_mul ((1 / 2 : ℝ) * f.mRho ^ 2)
    refine hp.congr_deriv ?_
    ring
  have htot := ((((hFG.add hσ_sq).add hω_lin).sub hω_sq).add hρ_lin).sub hρ_sq
  refine htot.congr_deriv ?_
  unfold ddmeVectorPotentialNoRearr ddmeRearrangement
  have hcσ : f.mSigma ^ 2 * f.sigmaField ρ * σ' = f.gSigma ρ * f.rhoS ρ * σ' := by
    rw [h_eom_σ]
  have hcω : f.mOmega ^ 2 * f.omegaField ρ * ω' = f.gOmega ρ * ρ * ω' := by
    rw [h_eom_ω]
  have hcρ : f.mRho ^ 2 * f.rhoField ρ * ρ3' = f.gRho ρ * (f.delta * ρ) * ρ3' := by
    rw [h_eom_ρ]
  linarith [hcσ, hcω, hcρ]

end MesonExchangeRearrangement

section DensityDependentHvH

/-- **Density-Dependent Hugenholtz–Van Hove Theorem**: at any nonzero nuclear density `ρ ≠ 0`
where the total energy density `ε` has derivative `μ_noRearr + Σ_R`, thermodynamic pressure
vanishes (`P(ρ) = 0`) if and only if the rearrangement-corrected chemical potential
`μ_noRearr + Σ_R` equals the energy per nucleon `ε(ρ) / ρ`. -/
theorem dd_hugenholtz_van_hove_iff {ε : ℝ → ℝ} {ρ μ_noRearr SigmaR : ℝ}
    (h_deriv : HasDerivAt ε (μ_noRearr + SigmaR) ρ) (hρ : ρ ≠ 0) :
    pressure ε ρ = 0 ↔ μ_noRearr + SigmaR = energyPerNucleon ε ρ := by
  have hdiff : DifferentiableAt ℝ ε ρ := h_deriv.differentiableAt
  rw [hugenholtz_van_hove_iff hdiff hρ, h_deriv.deriv]

/-- **Exact HvH Omission Defect**: at saturation (`pressure ε ρ = 0`, `ρ ≠ 0`), omitting the
rearrangement potential `SigmaR` produces an exact chemical-potential residual equal to `-SigmaR`. -/
theorem hvh_defect_without_rearrangement {ε : ℝ → ℝ} {ρ μ_noRearr SigmaR : ℝ}
    (h_deriv : HasDerivAt ε (μ_noRearr + SigmaR) ρ) (hρ : ρ ≠ 0)
    (h_sat : pressure ε ρ = 0) :
    μ_noRearr - energyPerNucleon ε ρ = -SigmaR := by
  have h_eq := (dd_hugenholtz_van_hove_iff h_deriv hρ).mp h_sat
  linarith

/-- Whenever `SigmaR ≠ 0`, omitting the rearrangement term strictly violates the HvH theorem at
saturation (`μ_noRearr ≠ energyPerNucleon ε ρ`). -/
theorem hvh_violated_without_rearrangement_of_nonzero {ε : ℝ → ℝ} {ρ μ_noRearr SigmaR : ℝ}
    (h_deriv : HasDerivAt ε (μ_noRearr + SigmaR) ρ) (hρ : ρ ≠ 0)
    (h_sat : pressure ε ρ = 0) (hSigma : SigmaR ≠ 0) :
    μ_noRearr ≠ energyPerNucleon ε ρ := by
  intro h_eq
  have h_def := hvh_defect_without_rearrangement h_deriv hρ h_sat
  rw [h_eq, sub_self] at h_def
  exact hSigma (by linarith)

end DensityDependentHvH

section ConcreteSaturationWitness

/-- Concrete polynomial DD-PC model with `ε_kin(ρ) = -10 ρ` and density-dependent vector
coupling `α_V(ρ) = -20 + 10 ρ`:
`ε(ρ) = -10 ρ + (1/2) (-20 + 10 ρ) ρ² = -10 ρ - 10 ρ² + 5 ρ³`. -/
def concreteDDFunctional : DDPointCouplingFunctional where
  mNucleon := 939
  delta := 0
  alphaS := fun _ => 0
  alphaV := fun ρ => -20 + 10 * ρ
  alphaTV := fun _ => 0
  rhoS := fun _ => 0
  epsFG := fun ρ _ => -10 * ρ

theorem concreteDDFunctional_energy_formula (ρ : ℝ) :
    ddpcEnergyDensity concreteDDFunctional ρ = -10 * ρ - 10 * ρ ^ 2 + 5 * ρ ^ 3 := by
  unfold ddpcEnergyDensity concreteDDFunctional ddpcEffectiveMass ddpcScalarPotential
  ring

theorem concreteDDFunctional_hasDerivAt_one :
    HasDerivAt (ddpcEnergyDensity concreteDDFunctional)
      (-10 + ddpcVectorPotentialNoRearr concreteDDFunctional 1 +
        ddpcRearrangement 0 10 0 0 1 0) 1 := by
  refine hasDerivAt_ddpcEnergyDensity concreteDDFunctional 1 (-10) 0 10 0 0 ?_ ?_ ?_ ?_ ?_
  · have hfg : (fun r => concreteDDFunctional.epsFG r (ddpcEffectiveMass concreteDDFunctional r)) =
        (fun r : ℝ => (-10 : ℝ) * r) := rfl
    rw [hfg]
    have h1 : HasDerivAt (fun r : ℝ => (-10 : ℝ) * r) ((-10 : ℝ) * 1) 1 :=
      (hasDerivAt_id (1 : ℝ)).const_mul (-10 : ℝ)
    refine h1.congr_deriv ?_
    simp [concreteDDFunctional]
  · exact hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · have h1 : HasDerivAt (fun r : ℝ => (-20 : ℝ) + 10 * r) (0 + 10 * 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (-20 : ℝ)).add ((hasDerivAt_id (1 : ℝ)).const_mul (10 : ℝ))
    refine h1.congr_deriv ?_
    ring
  · exact hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (1 : ℝ) (0 : ℝ)

/-- Concrete saturation witness at `ρ₀ = 1`:
1. `Σ_R(1) = 5 ≠ 0`,
2. `pressure (ddpcEnergyDensity concreteDDFunctional) 1 = 0`,
3. `μ_DD(1) = energyPerNucleon (ddpcEnergyDensity concreteDDFunctional) 1 = -15`,
4. omitting `Σ_R` leaves an HvH defect of `-5 ≠ 0`. -/
theorem concreteDDFunctional_saturation_witness :
    let ε := ddpcEnergyDensity concreteDDFunctional
    let SigmaR := ddpcRearrangement 0 10 0 0 1 0
    let μ_noRearr := -10 + ddpcVectorPotentialNoRearr concreteDDFunctional 1
    SigmaR = 5 ∧
    pressure ε 1 = 0 ∧
    μ_noRearr + SigmaR = energyPerNucleon ε 1 ∧
    μ_noRearr - energyPerNucleon ε 1 = -5 := by
  intro ε SigmaR μ_noRearr
  have hderiv := concreteDDFunctional_hasDerivAt_one
  have hε1 : energyPerNucleon ε 1 = -15 := by
    simp [ε, energyPerNucleon, concreteDDFunctional_energy_formula]
    ring
  have hSigma : SigmaR = 5 := by
    simp [SigmaR, ddpcRearrangement]
    ring
  have hμ : μ_noRearr = -20 := by
    simp [μ_noRearr, ddpcVectorPotentialNoRearr, concreteDDFunctional]
  have hP : pressure ε 1 = 0 := by
    rw [dd_hugenholtz_van_hove_iff hderiv one_ne_zero]
    change μ_noRearr + SigmaR = energyPerNucleon ε 1
    rw [hμ, hSigma, hε1]
    ring
  refine ⟨hSigma, hP, ?_, ?_⟩
  · rw [hμ, hSigma, hε1]; ring
  · rw [hμ, hε1]; ring

end ConcreteSaturationWitness

end

end InfoGeometry.Nuclear.DensityDependentHvHRearrangement
