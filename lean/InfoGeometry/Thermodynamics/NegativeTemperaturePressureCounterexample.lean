/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumGeometry.QubitNegativeTemperatureGibbsBridge
import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false

/-!
# Negative temperature does not determine pressure sign

The two-level Hamiltonian is finite-dimensional and independent of volume.
Its canonical partition function therefore has zero volume derivative and
zero mechanical pressure for every nonzero inverse temperature, including
negative inverse temperature. This is a counterexample to a universal
implication from negative temperature to negative pressure. It does not
contradict claims about particular interacting gases or cosmological models.
-/

namespace InfoGeometry.Thermodynamics.NegativeTemperaturePressureCounterexample

/-- Matrix partition trace for the existing two-level Hamiltonian, viewed as
a volume-independent family. -/
noncomputable def qubitPartitionTrace (β _V : ℝ) : ℝ :=
  (Matrix.trace (NormedSpace.exp ((-β) • qubitHamiltonian))).re

/-- Canonical mechanical pressure `β⁻¹ ∂ᵥ log Z` for this model. -/
noncomputable def qubitMechanicalPressure (β V : ℝ) : ℝ :=
  β⁻¹ * deriv (fun v => Real.log (qubitPartitionTrace β v)) V

/-- The matrix partition trace is strictly positive. -/
theorem qubitPartitionTrace_pos (β V : ℝ) : 0 < qubitPartitionTrace β V := by
  unfold qubitPartitionTrace
  rw [← qubitGibbsDensity_eq_exp, qubitGibbsPartition_eq_exp_sum]
  positivity

/-- The canonical pressure is zero for this volume-independent Hamiltonian. -/
theorem qubitMechanicalPressure_eq_zero (β V : ℝ) :
    qubitMechanicalPressure β V = 0 := by
  simp [qubitMechanicalPressure, qubitPartitionTrace]

/-- There is a negative inverse-temperature state with zero pressure, so
negative inverse temperature alone does not force negative pressure. -/
theorem exists_negative_beta_with_zero_pressure :
    ∃ β V : ℝ, β < 0 ∧ qubitMechanicalPressure β V = 0 := by
  refine ⟨-1, 0, by norm_num, ?_⟩
  exact qubitMechanicalPressure_eq_zero (-1) 0

end InfoGeometry.Thermodynamics.NegativeTemperaturePressureCounterexample
