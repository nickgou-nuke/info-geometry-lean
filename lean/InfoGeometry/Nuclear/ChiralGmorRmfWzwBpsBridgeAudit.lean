/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.ChiralGmorRmfWzwBpsBridge

/-!
# Axiom Audit: Chiral / GMOR / Walecka RMF / WZW / Skyrmion / BPS / Seiberg–Witten

Verifies that every exported theorem in
`InfoGeometry.Nuclear.ChiralGmorRmfWzwBpsBridge` depends strictly on
`{propext, Classical.choice, Quot.sound}` with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.ChiralGmorRmfWzwBpsBridgeAudit

open InfoGeometry.Nuclear.ChiralGmorRmfWzwBpsBridge

#print axioms kahlerComplement_nonneg
#print axioms kahlerComplement_eq_one_sub_exp_neg_paraKahlerPotential1D
#print axioms kahlerComplement_eq_zero_iff
#print axioms kahlerComplement_strictMonoOn
#print axioms hasDerivAt_chiralPotential_sigma
#print axioms hasDerivAt_chiralPotential_sigma_second
#print axioms sigma_mass_sq_at_vacuum
#print axioms gmor_exact_identity
#print axioms gmor_isospin_factor
#print axioms chiralPotential_shift_deriv
#print axioms rmf_scalar_potential_exact
#print axioms rmf_vector_potential_exact
#print axioms thermalFpi_pos
#print axioms thermalFpi_lt_of_ne_zero
#print axioms thermalFpi_tendsto_zero
#print axioms wzw_level_quantization_iff
#print axioms alternating_fiveForm_vanishes_on_dim3
#print axioms delta_nucleon_mass_splitting
#print axioms skyrmion_magnetic_moment_product
#print axioms su2_generators_noncommute
#print axioms symmetrized_product_leaves_SU2_witness
#print axioms deuteron_spin_isospin_values
#print axioms bogomolnyi_square_bound
#print axioms bps_mass_bound_of_supercharge_pos
#print axioms seibergWitten_kahler_sl2z_invariant
#print axioms seibergWitten_s_duality_invariant
#print axioms seibergWitten_t_monodromy_invariant
#print axioms sl2z_S_T_noncommute

end InfoGeometry.Nuclear.ChiralGmorRmfWzwBpsBridgeAudit
