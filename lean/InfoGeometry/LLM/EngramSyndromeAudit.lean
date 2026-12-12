/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramSyndrome
import InfoGeometry.Combinatorics.GolayOctads

/-!
# Systematic packet conventions and public declaration audit

The two message labels of one codeword are related by a change of basis.
An erasure has exactly six nearest messages in the polynomial convention.
-/

namespace InfoGeometry.LLM.Engram.SyndromeAudit

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolayDecoder GolaySystematic GolayLookup

theorem first_row : G 0 = (fun j => if (0xC75001 : ℕ).testBit j.val then 1 else 0) := by
  decide +kernel

theorem two_labels (m : Message) :
    readSlot (encode m) = some (low (encode m)) ∧
    readPolynomial (encode m) = some m := by
  rw [slot_iff, frame, coefficients_low, lookup_eq_decode, GolayDecoder.accepted_iff]
  simp

theorem erasure_six (r : Word24) (hr : readSlot r = none) :
    (Finset.univ.filter fun m : Message => hammingDist (encode m) r = 4).card = 6 := by
  apply GolaySextets.six_nearest
  apply (erasure_iff _).mp
  simpa [readSlot] using hr

end InfoGeometry.LLM.Engram.SyndromeAudit

#print axioms InfoGeometry.Combinatorics.GolaySystematic.low
#print axioms InfoGeometry.Combinatorics.GolaySystematic.high
#print axioms InfoGeometry.Combinatorics.GolaySystematic.rowInput
#print axioms InfoGeometry.Combinatorics.GolaySystematic.G
#print axioms InfoGeometry.Combinatorics.GolaySystematic.P
#print axioms InfoGeometry.Combinatorics.GolaySystematic.coefficients
#print axioms InfoGeometry.Combinatorics.GolaySystematic.frame
#print axioms InfoGeometry.Combinatorics.GolaySystematic.low_row
#print axioms InfoGeometry.Combinatorics.GolaySystematic.left_identity
#print axioms InfoGeometry.Combinatorics.GolaySystematic.frame_rows
#print axioms InfoGeometry.Combinatorics.GolaySystematic.generator
#print axioms InfoGeometry.Combinatorics.GolaySystematic.systematic
#print axioms InfoGeometry.Combinatorics.GolaySystematic.check_bits
#print axioms InfoGeometry.Combinatorics.GolaySystematic.coefficients_bijective
#print axioms InfoGeometry.Combinatorics.GolaySystematic.coefficients_low
#print axioms InfoGeometry.Combinatorics.GolaySystematic.frame_low
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_blocks
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_sub
#print axioms InfoGeometry.Combinatorics.GolaySystematic.zero_iff
#print axioms InfoGeometry.Combinatorics.GolaySystematic.parity_orthogonal
#print axioms InfoGeometry.Combinatorics.GolaySystematic.first
#print axioms InfoGeometry.Combinatorics.GolaySystematic.parity_projection_ne
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_noise
#print axioms InfoGeometry.Combinatorics.GolaySystematic.detect_seven
#print axioms InfoGeometry.Combinatorics.GolaySystematic.syndrome_unique
#print axioms InfoGeometry.Combinatorics.GolayPuncture.card_weight
#print axioms InfoGeometry.Combinatorics.GolayPuncture.card_weight_le
#print axioms InfoGeometry.Combinatorics.GolayPuncture.card_short23
#print axioms InfoGeometry.Combinatorics.GolayPuncture.card_short24
#print axioms InfoGeometry.Combinatorics.GolayPuncture.puncture
#print axioms InfoGeometry.Combinatorics.GolayPuncture.puncture_encode
#print axioms InfoGeometry.Combinatorics.GolayPuncture.dist_split
#print axioms InfoGeometry.Combinatorics.GolayPuncture.distance_seven
#print axioms InfoGeometry.Combinatorics.GolayPuncture.distance_attained
#print axioms InfoGeometry.Combinatorics.GolayPuncture.unique
#print axioms InfoGeometry.Combinatorics.GolayPuncture.packing_bijective
#print axioms InfoGeometry.Combinatorics.GolayPuncture.perfect
#print axioms InfoGeometry.Combinatorics.GolayPuncture.covering_four
#print axioms InfoGeometry.Combinatorics.GolayLookup.short
#print axioms InfoGeometry.Combinatorics.GolayLookup.occupied
#print axioms InfoGeometry.Combinatorics.GolayLookup.emptySlots
#print axioms InfoGeometry.Combinatorics.GolayLookup.occupied_card
#print axioms InfoGeometry.Combinatorics.GolayLookup.empty_card
#print axioms InfoGeometry.Combinatorics.GolayLookup.mem_empty
#print axioms InfoGeometry.Combinatorics.GolayLookup.bucket
#print axioms InfoGeometry.Combinatorics.GolayLookup.leader
#print axioms InfoGeometry.Combinatorics.GolayLookup.bucket_spec
#print axioms InfoGeometry.Combinatorics.GolayLookup.leader_hit
#print axioms InfoGeometry.Combinatorics.GolayLookup.leader_spec
#print axioms InfoGeometry.Combinatorics.GolayLookup.erasure_iff
#print axioms InfoGeometry.Combinatorics.GolayLookup.readSlot
#print axioms InfoGeometry.Combinatorics.GolayLookup.readPolynomial
#print axioms InfoGeometry.Combinatorics.GolayLookup.weight_sub
#print axioms InfoGeometry.Combinatorics.GolayLookup.correct_frame
#print axioms InfoGeometry.Combinatorics.GolayLookup.slot_iff
#print axioms InfoGeometry.Combinatorics.GolayLookup.lookup_eq_decode
#print axioms InfoGeometry.Combinatorics.GolayLookup.flagged_iff
#print axioms InfoGeometry.Combinatorics.GolaySextets.tetrads
#print axioms InfoGeometry.Combinatorics.GolaySextets.support
#print axioms InfoGeometry.Combinatorics.GolaySextets.mem_tetrads
#print axioms InfoGeometry.Combinatorics.GolaySextets.coset_distance
#print axioms InfoGeometry.Combinatorics.GolaySextets.weight_four_slot
#print axioms InfoGeometry.Combinatorics.GolaySextets.disjoint_tetrads
#print axioms InfoGeometry.Combinatorics.GolaySextets.union_card
#print axioms InfoGeometry.Combinatorics.GolaySextets.at_most_six
#print axioms InfoGeometry.Combinatorics.GolaySextets.total_tetrads
#print axioms InfoGeometry.Combinatorics.GolaySextets.six_tetrads
#print axioms InfoGeometry.Combinatorics.GolaySextets.partition
#print axioms InfoGeometry.Combinatorics.GolaySextets.six_nearest
#print axioms InfoGeometry.Combinatorics.GolayOctads.layer
#print axioms InfoGeometry.Combinatorics.GolayOctads.octads
#print axioms InfoGeometry.Combinatorics.GolayOctads.complement_weight
#print axioms InfoGeometry.Combinatorics.GolayOctads.layer_symmetry
#print axioms InfoGeometry.Combinatorics.GolayOctads.allowed_weights
#print axioms InfoGeometry.Combinatorics.GolayOctads.weight_distribution
#print axioms InfoGeometry.Canonical.LeechBall.even_sum_lower
#print axioms InfoGeometry.Canonical.LeechBall.numerator_lower
#print axioms InfoGeometry.Canonical.LeechBall.errorSq
#print axioms InfoGeometry.Canonical.LeechBall.errorSq_scaled
#print axioms InfoGeometry.Canonical.LeechBall.separation
#print axioms InfoGeometry.Canonical.LeechBall.two_point_bound
#print axioms InfoGeometry.Canonical.LeechBall.unique_nearest
#print axioms InfoGeometry.Canonical.LeechBall.decode
#print axioms InfoGeometry.Canonical.LeechBall.decode_eq_some_iff
#print axioms InfoGeometry.Canonical.LeechBall.decode_lift_iff
#print axioms InfoGeometry.Canonical.LeechBall.sharp_midpoint
#print axioms InfoGeometry.Canonical.LeechBall.no_closed_radius_one
#print axioms InfoGeometry.LLM.Engram.Syndrome.packet
#print axioms InfoGeometry.LLM.Engram.Syndrome.readWith
#print axioms InfoGeometry.LLM.Engram.Syndrome.packet_correct
#print axioms InfoGeometry.LLM.Engram.Syndrome.legacy_packet
#print axioms InfoGeometry.LLM.Engram.Syndrome.legacy_row
#print axioms InfoGeometry.LLM.Engram.Syndrome.weight_cast
#print axioms InfoGeometry.LLM.Engram.Syndrome.distance_parity
#print axioms InfoGeometry.LLM.Engram.Syndrome.miscorrect_odd
#print axioms InfoGeometry.LLM.Engram.Syndrome.continuous_slot
#print axioms InfoGeometry.LLM.Engram.Syndrome.payload
#print axioms InfoGeometry.LLM.Engram.Syndrome.payload_iff
#print axioms InfoGeometry.LLM.Engram.Syndrome.readReal
#print axioms InfoGeometry.LLM.Engram.Syndrome.real_iff
#print axioms InfoGeometry.LLM.Engram.SyndromeAudit.first_row
#print axioms InfoGeometry.LLM.Engram.SyndromeAudit.two_labels
#print axioms InfoGeometry.LLM.Engram.SyndromeAudit.erasure_six
