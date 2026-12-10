/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachReduction
import InfoGeometry.Physics.NuclearFeshbachStarRing
import InfoGeometry.Canonical.FeshbachBoundaryCounterexamples
set_option autoImplicit false

/-! The compression-product defect characterization is not part of the current
owner API; this audit covers the proved support and reconstruction results. -/

#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.projection_mul_resolvent_eq_zero
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.waveOperator_idempotent
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.projection_mul_waveOperator
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.waveOperator_mul_projection
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.effectiveHamiltonian_supported
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.waveOperator_injective_on_model
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.residual_identity
#print axioms InfoGeometry.Physics.NuclearFeshbachReduction.eigen_equation_iff
#print axioms InfoGeometry.Physics.NuclearFeshbachStarRing.star_graph_gram_one_sided
#print axioms InfoGeometry.Physics.NuclearFeshbachStarRing.graph_idempotent_two_sided
#print axioms InfoGeometry.Physics.NuclearFeshbachStarRing.feshbach_wave_gram
#print axioms InfoGeometry.Physics.NuclearFeshbachStarRing.feshbach_wave_gram_correction_in_model_corner
#print axioms InfoGeometry.Canonical.FeshbachBoundaryCounterexamples.matRZ_complement_gram_commutes
