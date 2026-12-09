/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts
import InfoGeometry.Canonical.CyclotomicOperatorSpine
import InfoGeometry.Canonical.DrazinCoreFlow
import Omega.Zeta.SyntaxTraceLinearRecurrence

/-! Axiom audit for the two smallest formalization targets of the Alpöge-41
cross-repository assessment:

1. Hecke GRH ⇒ Dedekind-zeta GRH via the trivial character
   (`GeneralizedRiemannHypothesisContracts`).
2. The eventual-periodicity finite-search family, the Drazin period
   certificate, and the `a * (a^24 - 1) = 0` master-polynomial bridge
   (`CyclotomicOperatorSpine`, `DrazinCoreFlow`,
   `Omega.Zeta.SyntaxTraceLinearRecurrence`).

This is verification tooling: it prints the transitive axiom dependencies of
the declarations added for these targets.  Permitted foundational axioms are
`propext`, `Classical.choice`, and `Quot.sound`.
-/

-- Target 1: unitary Hecke GRH specializes to Dedekind-zeta GRH.
#print axioms InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.heckeLZerosOnLine_implies_dedekindZetaZerosOnLine

-- Target 2a: eventual-periodicity finite-search family.
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.exists_lt_add_eq_of_eventually_periodic
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.exists_iff_exists_lt_add_of_eventually_periodic
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.forall_iff_forall_lt_add_of_eventually_periodic
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.exists_eq_zero_iff_exists_lt_of_eventually_periodic

-- Target 2b: masterP25 observation periodicity and finite zero/sign checks.
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_periodic
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_eq_zero_iff_exists_lt_25
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_forall_iff_lt_25
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_pow_add_24_eq_pow
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_eq_zero_iff_exists_lt_25_of_commRing
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_nonneg_iff_forall_lt_25

-- Target 2c: Mathlib `LinearRecurrence` bridge (Cayley–Hamilton readouts).
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.recurrenceOfPoly
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.isSolution_of_aeval_monic_eq_zero
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.powerReadout_isSolution_of_aeval_monic_eq_zero
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.matrix_powerReadout_isSolution
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.matrix_entry_isSolution
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25Poly
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25Poly_monic
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.masterP25_observation_isSolution
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.nilpotent_rotation_block_pow_six_eq_pow_two
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.matI
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.matJ
#print axioms InfoGeometry.Canonical.CyclotomicOperatorSpine.matI_mul_matJ_ne_matJ_mul_matI

-- Target 2d: Drazin transient + core-period certificate.
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.pow_add_eq_pow_of_projection_period
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.pow_mul_pow_sub_one_eq_zero_of_projection_period
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.pow_add_eq_pow_of_pow_mul_pow_sub_one_eq_zero
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.pow_add_mul_eq_pow_of_pow_mul_pow_sub_one_eq_zero
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.isDrazinInverse_of_pow_mul_pow_sub_one_eq_zero
#print axioms InfoGeometry.Canonical.Drazin.IsDrazinInverse.isDrazinInverse_of_mul_pow24_sub_one_eq_zero

-- Target 2e: Cayley–Hamilton trace recurrence as a native `LinearRecurrence` solution.
#print axioms Omega.Zeta.paper_zeta_syntax_trace_isLinearRecurrence