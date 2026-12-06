/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.QuantumRelativeEntropyLawOfCosinesScalar

set_option autoImplicit false

namespace InfoGeometry.Canonical.ModularSurprisalScalar

open InfoGeometry.Canonical.QuantumRelativeEntropyLawOfCosinesScalar

/-- The modular (entanglement) Hamiltonian `K_rho = -ln rho`, in the scalar
(commuting, `1 x 1`) shadow. -/
noncomputable def modHam (ρ : ℝ) : ℝ :=
  -Real.log ρ

/-- Every full-rank state is thermal with respect to its own modular
Hamiltonian at modular inverse temperature `1`: `exp(-K_rho) = rho`. -/
theorem exp_neg_modHam (ρ : ℝ) (hρ : 0 < ρ) :
    Real.exp (-modHam ρ) = ρ := by
  dsimp [modHam]
  rw [neg_neg]
  exact Real.exp_log hρ

/-- The von Neumann entropy as the modular-surprisal moment
`S(rho) = Tr(rho K_rho) = -rho ln rho`. -/
noncomputable def vNEntropy (ρ : ℝ) : ℝ :=
  ρ * modHam ρ

theorem vNEntropy_eq (ρ : ℝ) :
    vNEntropy ρ = -ρ * Real.log ρ := by
  dsimp [vNEntropy, modHam]
  ring

/-- Relative entropy as the difference of modular-surprisal moments
`D(rho || sigma) = Tr(rho (K_sigma - K_rho))`. -/
theorem relEntropy_eq_modular (ρ σ : ℝ) :
    relEntropy ρ σ = ρ * (modHam σ - modHam ρ) := by
  dsimp [relEntropy, modHam]
  ring

/-- Equivalently `D(rho || sigma) = Tr(rho K_sigma) - S(rho)`, the expected
modular surprisal minus the entropy. -/
theorem relEntropy_eq_expectationGap (ρ σ : ℝ) :
    relEntropy ρ σ = ρ * modHam σ - vNEntropy ρ := by
  dsimp [relEntropy, modHam, vNEntropy]
  ring

/-- For a thermal state `rho_beta = exp(-beta H) / Z` on a bounded system, the
modular Hamiltonian is `K = beta H + ln Z`; crossing `beta -> -beta` flips the
sign of `H` with no singularity. -/
noncomputable def thermal (β H Z : ℝ) : ℝ :=
  Real.exp (-β * H) / Z

theorem modHam_thermal (β H Z : ℝ) (hZ : 0 < Z) :
    modHam (thermal β H Z) = β * H + Real.log Z := by
  dsimp [modHam, thermal]
  rw [Real.log_div (by positivity) hZ.ne', Real.log_exp]
  ring

end InfoGeometry.Canonical.ModularSurprisalScalar