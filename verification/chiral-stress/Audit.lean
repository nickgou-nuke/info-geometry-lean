/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance
import InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge
import InfoGeometry.OperatorAlgebra.ClockPotentialConnection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-! Axiom audit of every public declaration in the three new owners, with
finite matrix witnesses for noncommutation and for the distinction between
an ordinary commutator and a weighted curvature force.
Run through `check.py --lean` after building.
-/

namespace InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance

/-- The potential and weighting matrices used below supply a noncommuting pair. -/
theorem realMatrix_potential_weight_noncommute :
    ∃ mu weight : Matrix (Fin 2) (Fin 2) ℝ,
      mu * weight ≠ weight * mu := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- A weighted curvature commutator can have nonzero ordinary matrix trace. -/
theorem realMatrix_weighted_curvature_trace_eight :
    let μ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let u : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    Matrix.trace (jordanProduct u (F * μ - μ * F)) = 8 := by
  norm_num [jordanProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]

#print axioms jordanProduct
#print axioms quadraticEnergy
#print axioms quadraticStress
#print axioms quadraticStress_symmetric
#print axioms tensorDivergence
#print axioms oneFormDivergence
#print axioms oneFormCurl
#print axioms quadraticStress_divergence
#print axioms quadraticStress_divergence_of_curl_zero
#print axioms quadraticStress_divergence_eq_zero
#print axioms potentialConnection_curvature
#print axioms potentialConnection_covariantDerivative
#print axioms covariantEndomorphism
#print axioms covariantEndomorphism_apply
#print axioms covariantEndomorphism_leibniz
#print axioms covariantGradient
#print axioms covariantGradient_curl
#print axioms covariantGradient_stress_balance
#print axioms covariantGradient_stress_conserved
#print axioms frameTransportAddHom
#print axioms frameTransportAddHom_apply
#print axioms quadraticStress_frameTransport
#print axioms quadraticStress_divergence_frameTransport
#print axioms cyclicReadout_commutator
#print axioms cyclicReadout_jordan_curvature_force
#print axioms cyclicReadout_jordan_curvature_force_eq_zero_of_commute
#print axioms cyclicReadout_frameTransport
#print axioms cyclicReadout_quadraticStress_frameTransport
#print axioms realMatrix_weighted_curvature_trace_eight
#print axioms realMatrix_potential_weight_noncommute

end InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance

namespace InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge

#print axioms pauli_square_eq_curvature_and_frame_brackets
#print axioms pauli_square_of_commuting_directions
#print axioms mass_mulLeft_commutator
#print axioms mass_pauli_commutator
#print axioms dirac_square_eq_curvature_and_mass_gradient

end InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge

namespace InfoGeometry.OperatorAlgebra.ClockPotentialConnection

#print axioms clockPotential
#print axioms clockPotential_apply
#print axioms clockPotential_values_commute
#print axioms clockPotential_curvature
#print axioms clockPotential_curvature_of_clock_bracket_zero
#print axioms clockPotential_spatial_temporal_curvature

end InfoGeometry.OperatorAlgebra.ClockPotentialConnection
