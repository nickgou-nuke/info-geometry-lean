/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramGolayRadius
import InfoGeometry.Canonical.GolayLeechDecoder

/-!
# Regression witnesses and public declaration audit

Bit index zero is the constant coefficient. An octad gives a four-bit
tie and a five-bit miscorrection. The geometric witness separates
uniqueness of a decoded word from uniqueness of a minimizing point.
-/

namespace InfoGeometry.LLM.Engram.GolayAudit

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolayDecoder LeechLattice
open InfoGeometry.Canonical.GolayToLeech InfoGeometry.Canonical.GolayLeechDecoder

def raw (x : ℕ) : Word24 := fun i => if x.testBit i.val then 1 else 0

theorem first_generator : encode (bits 1) = raw 0x800C75 := by decide

theorem block_boundary :
    hammingDist (encode 0) (raw 0x35) = 4 ∧
    hammingDist (encode (bits 1)) (raw 0x35) = 4 ∧
    GolayDecoder.decode (raw 0x35) = none ∧
    hammingDist (encode 0) (raw 0x75) = 5 ∧
    GolayDecoder.decode (raw 0x75) = some (bits 1) := by
  rw [encode_zero, first_generator]
  exact ⟨by decide, by decide, reject_four (m := 0) (by rw [encode_zero]; decide),
    by decide, correct (by rw [first_generator]; decide)⟩

/-- With the all-zero message sent, flipping the first two bits gives
two distinct closest points. They represent the same decoded message. -/
theorem nearest_tie :
    let v := evenNumerator 0 twoCoordinateParameter
    v ≠ golayNumeratorLift 0 ∧ v ∈ numerator ∧
    score v (raw 3) = score (golayNumeratorLift 0) (raw 3) ∧
    ∀ y ∈ numerator, score v (raw 3) ≤ score y (raw 3) := by
  let v := evenNumerator 0 twoCoordinateParameter
  have hv : v ∈ numerator := evenNumerator_mem codeSubmodule.zero_mem ⟨1, by decide⟩
  have h : score v (raw 3) = score (golayNumeratorLift 0) (raw 3) := by unfold v; decide
  have he : hammingDist (encode 0) (raw 3) ≤ 3 := by rw [encode_zero]; decide
  have hmin := (attains_minimum he).2
  rw [encode_zero] at hmin
  exact ⟨by decide, hv, h, fun y hy => h.le.trans (hmin y hy)⟩

end InfoGeometry.LLM.Engram.GolayAudit

#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.RootField
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.instFintypeRootField
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.rootField_card
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.rootField_units_natCard
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.twentyThree_dvd_rootField_units_natCard
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.exists_root_of_order_twentyThree
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.root_powers_injective
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.exists_root_with_injective_powers
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.root_twentyThree_power_eq_one
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.root_is_generator_or_checkPolynomial
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.generator_dvd_rootField_card_sub_X
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.mapped_generator_splits
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.mapped_generator_degree_ne_zero
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.exists_generator_root
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.eval₂_frobenius_square
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.generator_root_frobenius_square
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.generator_root_frobenius_pow
#print axioms InfoGeometry.Combinatorics.BinaryGolayRootField.exists_generator_root_order_twenty_three
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.F₂
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.Message
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.Word23
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.Word24
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generatorSupport
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generatorCoefficient
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generatorCoefficient_add_23
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generatorCoefficient_zero_of_range
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generatorCoefficient_eq_generator_coeff
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGolayWord
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGeneratorCoefficient_eq
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGolayWord_coeff_mul_generator
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.generator_coeff_zero_of_ge
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.wordPolynomial
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.wordPolynomial_coeff_of_lt
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.wordPolynomial_coeff_zero_of_ge
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.wordPolynomial_cyclicGolayWord_eq_message_mul_generator
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.parityBit
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.code
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.hammingWeight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGolayWord_zero
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode_zero
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGolayWord_add
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.cyclicGolayWord_smul
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.parityBit_add
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.parityBit_smul
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode_add
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode_smul
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encodeLinear
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.codeSubmodule
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dotBilin
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dotBilin_apply
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dotBilin_isSymm
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dotBilin_isRefl
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dotBilin_nondegenerate
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode_injective
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encodeLinear_injective
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.finrank_codeSubmodule
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.mem_code_iff_mem_codeSubmodule
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.card_code
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.basisMessage
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.basisWord
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.message_decomp
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.encode_sum
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.basisDotMatrix
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.basisDotMatrix_zero
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot_add_left
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot_smul_left
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot_smul_right
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot_sum_left
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.dot_sum_right
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.self_orthogonal
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.hammingWeight_pos
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.minimumWeight_encode_of_four_dvd
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.no_weight_four_encode_of_qr_bound
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.no_weight_four_encode_of_qr_injection
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.minimumWeight_eight_lower_bound
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.weightEightMessage
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.exists_weight_eight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.minimumWeight_eq_eight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.codeSubmodule_le_orthogonal
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.finrank_orthogonal_codeSubmodule
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.codeSubmodule_selfDual
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.basis_weight_eight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.four_dvd_hammingWeight_encode
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.minimumWeight_encode_finite
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.minimumWeight_eq_eight_finite
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.four_dvd_hammingWeight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.even_hammingWeight
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.reciprocalGeneratorMessage
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.one_mem_code
#print axioms InfoGeometry.Combinatorics.ExtendedBinaryGolay.one_mem_codeSubmodule
#print axioms InfoGeometry.Combinatorics.GolayDecoder.distance_eight
#print axioms InfoGeometry.Combinatorics.GolayDecoder.unique
#print axioms InfoGeometry.Combinatorics.GolayDecoder.candidates
#print axioms InfoGeometry.Combinatorics.GolayDecoder.decode
#print axioms InfoGeometry.Combinatorics.GolayDecoder.correct
#print axioms InfoGeometry.Combinatorics.GolayDecoder.accepted_iff
#print axioms InfoGeometry.Combinatorics.GolayDecoder.reject_four
#print axioms InfoGeometry.Combinatorics.GolayDecoder.short_error_unique
#print axioms InfoGeometry.Combinatorics.GolayDecoder.bits
#print axioms InfoGeometry.Combinatorics.GolayDecoder.number
#print axioms InfoGeometry.Combinatorics.GolayDecoder.number_bits
#print axioms InfoGeometry.Combinatorics.GolayDecoder.Packet
#print axioms InfoGeometry.Combinatorics.GolayDecoder.pack
#print axioms InfoGeometry.Combinatorics.GolayDecoder.unpack
#print axioms InfoGeometry.Combinatorics.GolayDecoder.unpack_correct
#print axioms InfoGeometry.Combinatorics.GolayDecoder.cost
#print axioms InfoGeometry.Combinatorics.GolayDecoder.cost_triangle
#print axioms InfoGeometry.Combinatorics.GolayDecoder.cost_lower
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.score
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.mismatch_sum
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.lift_score
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.scaled_distance
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.even_lower
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.odd_lower
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.closest_class
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.attains_minimum
#print axioms InfoGeometry.Canonical.GolayLeechDecoder.accepts_iff_near
#print axioms InfoGeometry.LLM.Engram.V41.Protected.Band
#print axioms InfoGeometry.LLM.Engram.V41.Protected.distance
#print axioms InfoGeometry.LLM.Engram.V41.Protected.triangle
#print axioms InfoGeometry.LLM.Engram.V41.Protected.fits24
#print axioms InfoGeometry.LLM.Engram.V41.Protected.residue_lt
#print axioms InfoGeometry.LLM.Engram.V41.Protected.send
#print axioms InfoGeometry.LLM.Engram.V41.Protected.separation
#print axioms InfoGeometry.LLM.Engram.V41.Protected.unique_word_bits
#print axioms InfoGeometry.LLM.Engram.V41.Protected.localRow
#print axioms InfoGeometry.LLM.Engram.V41.Protected.three_correct
#print axioms InfoGeometry.LLM.Engram.V41.Protected.trial
#print axioms InfoGeometry.LLM.Engram.V41.Protected.viable
#print axioms InfoGeometry.LLM.Engram.V41.Protected.mem_viable
#print axioms InfoGeometry.LLM.Engram.V41.Protected.receive
#print axioms InfoGeometry.LLM.Engram.V41.Protected.receive_correct
#print axioms InfoGeometry.LLM.Engram.V41.Protected.reject_24
#print axioms InfoGeometry.LLM.Engram.V41.Protected.transmit
#print axioms InfoGeometry.LLM.Engram.V41.Protected.readFive
#print axioms InfoGeometry.LLM.Engram.V41.Protected.readFive_correct
#print axioms InfoGeometry.LLM.Engram.V41.Protected.witnesses
#print axioms InfoGeometry.LLM.Engram.V41.Protected.halfway
#print axioms InfoGeometry.LLM.Engram.V41.Protected.witness_bounds
#print axioms InfoGeometry.LLM.Engram.V41.Protected.midpoint_cost
#print axioms InfoGeometry.LLM.Engram.V41.Protected.separation_sharp
#print axioms InfoGeometry.LLM.Engram.V41.Protected.no_uniform_radius_24
#print axioms InfoGeometry.LLM.Engram.GolayAudit.raw
#print axioms InfoGeometry.LLM.Engram.GolayAudit.first_generator
#print axioms InfoGeometry.LLM.Engram.GolayAudit.block_boundary
#print axioms InfoGeometry.LLM.Engram.GolayAudit.nearest_tie
