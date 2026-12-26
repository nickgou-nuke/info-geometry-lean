/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness
import InfoGeometry.Canonical.PrimeMellinJetSynthesis
import InfoGeometry.Canonical.PrimeMellinSeparation
import InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula

/-!
# Arithmetic Spectral Monodromy Explicit Formula Axiom Audit

Verifies that all 45 public declarations across the 4 ASME modules depend only on
standard Lean foundational axioms.
-/

set_option autoImplicit false

section
open InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness

#print axioms reflection
#print axioms reflection_involutive
#print axioms reflection_id_iff
#print axioms mirror
#print axioms mirror_fixed_iff
#print axioms reflection_critical_iff
#print axioms PairVisible
#print axioms relative_faithfulness_iff
#print axioms finite_pair_visibility
#print axioms drazin_pair_visibility_iff
#print axioms arithmetic_reduction
end

section
open InfoGeometry.Canonical.PrimeMellinJetSynthesis

#print axioms Stage
#print axioms scale
#print axioms scale_pos
#print axioms mangoldt_scale
#print axioms scale_complex_ne_zero
#print axioms coefficient_formula
#print axioms channel
#print axioms channel_apply
#print axioms visible_coefficient_zero
#print axioms joint_kernel_iff
#print axioms drazinFeature
#print axioms drazinFeature_truncates
#print axioms drazin_channel_truncates
#print axioms drazinFeature_seed_factor
#print axioms drazin_seed_visible_iff
#print axioms channel_relabel
#print axioms channel_transport
end

section
open InfoGeometry.Canonical.PrimeMellinSeparation

#print axioms node
#print axioms log_prime_pos
#print axioms node_ne_zero
#print axioms node_pow
#print axioms collision_period
#print axioms prime_eq_of_log_relation
#print axioms collision_unique
#print axioms exists_separating_prime
#print axioms positive_power_separation
#print axioms finite_prime_power_separation
end

section
open InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula

#print axioms bkm_positivity_iff_critical
#print axioms bkm_monodromy_covariance
#print axioms central_sign_adjoint
#print axioms ApproximateRealization
#print axioms approximate_odd_zero
#print axioms
  arithmetic_spectral_monodromy_explicit_formula_relative_faithfulness
#print axioms artin_channel_invariance
end
