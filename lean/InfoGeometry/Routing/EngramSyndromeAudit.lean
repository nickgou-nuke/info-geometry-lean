/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.EngramSyndrome

/-!
# Audit and Concrete Witnesses for Systematic Golay, Sextets, Octads, LeechBall, and EngramSyndrome

Collects concrete witnesses and transitive axiom audits (`#print axioms`) across all seven
modules (`GolaySystematic`, `GolayPuncture`, `GolayLookup`, `GolaySextets`, `GolayOctads`,
`LeechBall`, `EngramSyndrome`).
-/

namespace InfoGeometry.Routing.EngramSyndromeAudit

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Combinatorics.GolaySextets
open InfoGeometry.Combinatorics.GolayOctads
open InfoGeometry.Combinatorics.LeechBall
open InfoGeometry.Routing.EngramSyndrome

set_option autoImplicit false

theorem audit_roundtrip_zero_error :
    readBinary (frame 0) = some 0 := by
  simpa using readBinary_correct 0 0 (by simp [hammingWeight])

theorem audit_sharp_midpoint_failure :
    errorSq 0 boundaryPoint = 1 ∧ errorSq boundaryLatticePoint boundaryPoint = 1 :=
  ⟨errorSq_zero_boundaryPoint, errorSq_boundaryLatticePoint_boundaryPoint⟩

theorem audit_incidence_counts (i j : Fin 24) (hij : i ≠ j) :
    (containingOctads ∅).card = 759 ∧
    (containingOctads {i}).card = 253 ∧
    (containingOctads {i, j}).card = 77 :=
  ⟨card_containingOctads_zero, card_containingOctads_one i, card_containingOctads_two hij⟩

#print axioms InfoGeometry.Combinatorics.GolaySystematic.prefixMatrix_mul_invPrefixMatrix
#print axioms InfoGeometry.Combinatorics.GolaySystematic.parityMatrix_mul_transpose
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_eq_zero_iff
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_inj_on_weight_le_three
#print axioms InfoGeometry.Combinatorics.GolayPuncture.cyclicCode_perfect_packing
#print axioms InfoGeometry.Combinatorics.GolayPuncture.golay24_covering_radius_four
#print axioms InfoGeometry.Combinatorics.GolayLookup.syndrome_partition_total
#print axioms InfoGeometry.Combinatorics.GolayLookup.lookup_eq_decode
#print axioms InfoGeometry.Combinatorics.GolayLookup.miscorrect_odd
#print axioms InfoGeometry.Combinatorics.GolaySextets.tetradSet_card
#print axioms InfoGeometry.Combinatorics.GolaySextets.tetradSet_biUnion_eq_univ
#print axioms InfoGeometry.Combinatorics.GolaySextets.sextet_competing_codewords
#print axioms InfoGeometry.Combinatorics.GolaySextets.one_or_six
#print axioms InfoGeometry.Combinatorics.GolayOctads.octads_card_from_sextets
#print axioms InfoGeometry.Combinatorics.GolayOctads.weightEnumeratorPoly_eq
#print axioms InfoGeometry.Combinatorics.GolayOctads.golay_steiner
#print axioms InfoGeometry.Combinatorics.GolayOctads.normIncidenceGram_spectral
#print axioms InfoGeometry.Combinatorics.GolayOctads.sinkhornCoupling_row_sum
#print axioms InfoGeometry.Combinatorics.LeechBall.min_distSq_ge_four
#print axioms InfoGeometry.Combinatorics.LeechBall.decodeLeech_add_perturbation
#print axioms InfoGeometry.Combinatorics.LeechBall.no_universal_closed_unit_ball_decoder
#print axioms InfoGeometry.Combinatorics.LeechBall.leechContacts_ncard
#print axioms InfoGeometry.Combinatorics.LeechBall.signed_shell_iff
#print axioms InfoGeometry.Combinatorics.LeechBall.oddShell_message_recovery_three_errors
#print axioms InfoGeometry.Routing.EngramSyndrome.real_iff
#print axioms InfoGeometry.Routing.EngramSyndrome.readReal_rejects_nonCodebook
#print axioms InfoGeometry.Routing.EngramSyndrome.binaryLift_channel_drift_immunity
#print axioms InfoGeometry.Routing.EngramSyndrome.decodePacketBinary_correct
#print axioms InfoGeometry.Routing.EngramSyndrome.decodePacketReal_correct
#print axioms InfoGeometry.Routing.EngramSyndrome.engram_binary_lookup_recovered
#print axioms InfoGeometry.Routing.EngramSyndrome.pCorrect_eq
#print axioms InfoGeometry.Routing.EngramSyndrome.pUndetected_eq

end InfoGeometry.Routing.EngramSyndromeAudit
