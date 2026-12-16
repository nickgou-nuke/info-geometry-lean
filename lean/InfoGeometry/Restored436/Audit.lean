/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

import InfoGeometry.Restored436.Digit436


-- CantorLattice
#print axioms InfoGeometry.Arithmetic.CantorLattice.Word
#print axioms InfoGeometry.Arithmetic.CantorLattice.code
#print axioms InfoGeometry.Arithmetic.CantorLattice.code_lt
#print axioms InfoGeometry.Arithmetic.CantorLattice.code_injective
#print axioms InfoGeometry.Arithmetic.CantorLattice.stage
#print axioms InfoGeometry.Arithmetic.CantorLattice.stage_card
#print axioms InfoGeometry.Arithmetic.CantorLattice.box_count
#print axioms InfoGeometry.Arithmetic.CantorLattice.cylinder_mem
#print axioms InfoGeometry.Arithmetic.CantorLattice.endpoint_mem
#print axioms InfoGeometry.Arithmetic.CantorLattice.scaling
#print axioms InfoGeometry.Arithmetic.CantorLattice.join
#print axioms InfoGeometry.Arithmetic.CantorLattice.code_join
#print axioms InfoGeometry.Arithmetic.CantorLattice.join_mod
#print axioms InfoGeometry.Arithmetic.CantorLattice.join_bijective
#print axioms InfoGeometry.Arithmetic.CantorLattice.residue_card

-- Grid
#print axioms InfoGeometry.Arithmetic.CantorLattice.one_mem
#print axioms InfoGeometry.Arithmetic.CantorLattice.even_code
#print axioms InfoGeometry.Arithmetic.CantorLattice.high_digit
#print axioms InfoGeometry.Arithmetic.CantorLattice.grid
#print axioms InfoGeometry.Arithmetic.CantorLattice.grid_card
#print axioms InfoGeometry.Arithmetic.CantorLattice.high_grid
#print axioms InfoGeometry.Arithmetic.CantorLattice.mem_grid_iff
#print axioms InfoGeometry.Arithmetic.CantorLattice.gridEquiv
#print axioms InfoGeometry.Arithmetic.CantorLattice.lattice_point_count

-- Incidence
#print axioms InfoGeometry.Arithmetic.Incidence.incident_square_zero
#print axioms InfoGeometry.Arithmetic.Incidence.projector
#print axioms InfoGeometry.Arithmetic.Incidence.projector_idem
#print axioms InfoGeometry.Arithmetic.Incidence.projector_rescale
#print axioms InfoGeometry.Arithmetic.Incidence.mixed
#print axioms InfoGeometry.Arithmetic.Incidence.mixed_left
#print axioms InfoGeometry.Arithmetic.Incidence.mixed_right
#print axioms InfoGeometry.Arithmetic.Incidence.projector_zero_momentum

-- LabelRank
#print axioms InfoGeometry.Arithmetic.LabelRank.column
#print axioms InfoGeometry.Arithmetic.LabelRank.indicator
#print axioms InfoGeometry.Arithmetic.LabelRank.pullback
#print axioms InfoGeometry.Arithmetic.LabelRank.rank_indicator
#print axioms InfoGeometry.Arithmetic.LabelRank.rank_as_count
#print axioms InfoGeometry.Arithmetic.LabelRank.total_class
#print axioms InfoGeometry.Arithmetic.LabelRank.mask_ranks
#print axioms InfoGeometry.Arithmetic.LabelRank.lattice_rank
#print axioms InfoGeometry.Arithmetic.LabelRank.arithmetic_rank
#print axioms InfoGeometry.Arithmetic.LabelRank.quotient_rank

-- LatticeIndex
#print axioms InfoGeometry.Arithmetic.LatticeIndex.Plane
#print axioms InfoGeometry.Arithmetic.LatticeIndex.lattice
#print axioms InfoGeometry.Arithmetic.LatticeIndex.difference
#print axioms InfoGeometry.Arithmetic.LatticeIndex.difference_surjective
#print axioms InfoGeometry.Arithmetic.LatticeIndex.mem_lattice
#print axioms InfoGeometry.Arithmetic.LatticeIndex.lattice_eq_ker
#print axioms InfoGeometry.Arithmetic.LatticeIndex.cokernelEquiv
#print axioms InfoGeometry.Arithmetic.LatticeIndex.lattice_index
#print axioms InfoGeometry.Arithmetic.LatticeIndex.kernel_jump_iff_index

-- LogPairing
#print axioms InfoGeometry.Arithmetic.Incidence.mixed_log

-- Mask
#print axioms InfoGeometry.Arithmetic.Mask.Digits
#print axioms InfoGeometry.Arithmetic.Mask.Row
#print axioms InfoGeometry.Arithmetic.Mask.signal
#print axioms InfoGeometry.Arithmetic.Mask.clear
#print axioms InfoGeometry.Arithmetic.Mask.masked
#print axioms InfoGeometry.Arithmetic.Mask.appendSignal
#print axioms InfoGeometry.Arithmetic.Mask.clear_surjective
#print axioms InfoGeometry.Arithmetic.Mask.masked_surjective
#print axioms InfoGeometry.Arithmetic.Mask.labelCount
#print axioms InfoGeometry.Arithmetic.Mask.low_count
#print axioms InfoGeometry.Arithmetic.Mask.pair_count
#print axioms InfoGeometry.Arithmetic.Mask.before_counts
#print axioms InfoGeometry.Arithmetic.Mask.clear_count
#print axioms InfoGeometry.Arithmetic.Mask.masked_injective
#print axioms InfoGeometry.Arithmetic.Mask.masked_count
#print axioms InfoGeometry.Arithmetic.Mask.gain_factor

-- PointCount
#print axioms InfoGeometry.Arithmetic.PointCount.Virtual
#print axioms InfoGeometry.Arithmetic.PointCount.finiteClass
#print axioms InfoGeometry.Arithmetic.PointCount.count
#print axioms InfoGeometry.Arithmetic.PointCount.count_finiteClass
#print axioms InfoGeometry.Arithmetic.PointCount.finiteClass_congr
#print axioms InfoGeometry.Arithmetic.PointCount.finiteClass_sum
#print axioms InfoGeometry.Arithmetic.PointCount.scissors
#print axioms InfoGeometry.Arithmetic.PointCount.count_prod
#print axioms InfoGeometry.Arithmetic.PointCount.count_virtual_product
#print axioms InfoGeometry.Arithmetic.PointCount.count_binary_words
#print axioms InfoGeometry.Arithmetic.PointCount.hiddenMatrix
#print axioms InfoGeometry.Arithmetic.PointCount.hidden_det
#print axioms InfoGeometry.Arithmetic.PointCount.hiddenMatrix_noncomm
#print axioms InfoGeometry.Arithmetic.PointCount.exists_noncommuting
#print axioms InfoGeometry.Arithmetic.PointCount.mem_kernel_iff
#print axioms InfoGeometry.Arithmetic.PointCount.kernelEquiv
#print axioms InfoGeometry.Arithmetic.PointCount.Fiber
#print axioms InfoGeometry.Arithmetic.PointCount.det_zero_iff
#print axioms InfoGeometry.Arithmetic.PointCount.kernel_count
#print axioms InfoGeometry.Arithmetic.PointCount.kernel_excess_ne_zero_iff
#print axioms InfoGeometry.Arithmetic.PointCount.binary_kernel_excess

-- SpinDet
#print axioms InfoGeometry.Arithmetic.SpinDet.momentum
#print axioms InfoGeometry.Arithmetic.SpinDet.det_momentum
#print axioms InfoGeometry.Arithmetic.SpinDet.hiddenMatrix_sq
#print axioms InfoGeometry.Arithmetic.SpinDet.spin_kernel_count
#print axioms InfoGeometry.Arithmetic.SpinDet.spin
#print axioms InfoGeometry.Arithmetic.SpinDet.dual
#print axioms InfoGeometry.Arithmetic.SpinDet.pairing
#print axioms InfoGeometry.Arithmetic.SpinDet.scale_tests
#print axioms InfoGeometry.Arithmetic.SpinDet.independent_pair
#print axioms InfoGeometry.Arithmetic.SpinDet.realize
#print axioms InfoGeometry.Arithmetic.SpinDet.nonincident_zero_det
#print axioms InfoGeometry.Arithmetic.SpinDet.incident_unit_det

-- Synthesis
#print axioms InfoGeometry.Arithmetic.Synthesis.latticeEquiv
#print axioms InfoGeometry.Arithmetic.Synthesis.tensorEquiv
#print axioms InfoGeometry.Arithmetic.Synthesis.latticeToTensor
#print axioms InfoGeometry.Arithmetic.Synthesis.preserves_address
#print axioms InfoGeometry.Arithmetic.Synthesis.virtual_loss
#print axioms InfoGeometry.Arithmetic.Synthesis.local_count
#print axioms InfoGeometry.Arithmetic.Synthesis.Total
#print axioms InfoGeometry.Arithmetic.Synthesis.total_count
#print axioms InfoGeometry.Arithmetic.Synthesis.total_excess
#print axioms InfoGeometry.Arithmetic.Synthesis.no_clifford_readout

-- Virtual
#print axioms InfoGeometry.Arithmetic.PointCount.unique_additive_map
#print axioms InfoGeometry.Arithmetic.PointCount.countEquiv
#print axioms InfoGeometry.Arithmetic.PointCount.finiteClass_sigma
#print axioms InfoGeometry.Arithmetic.PointCount.finiteClass_fibers

-- WordClifford
#print axioms InfoGeometry.Algebra.WordClifford.project
#print axioms InfoGeometry.Algebra.WordClifford.project_surjective
#print axioms InfoGeometry.Algebra.WordClifford.project_ι
#print axioms InfoGeometry.Algebra.WordClifford.tensorWord
#print axioms InfoGeometry.Algebra.WordClifford.tensorWord_nil
#print axioms InfoGeometry.Algebra.WordClifford.tensorWord_cons
#print axioms InfoGeometry.Algebra.WordClifford.project_tensorWord
#print axioms InfoGeometry.Algebra.WordClifford.project_pair
#print axioms InfoGeometry.Algebra.WordClifford.tensorWord_linearIndependent
#print axioms InfoGeometry.Algebra.WordClifford.tensorWord_injective
#print axioms InfoGeometry.Algebra.WordClifford.doubled
#print axioms InfoGeometry.Algebra.WordClifford.doubled_injective
#print axioms InfoGeometry.Algebra.WordClifford.doubled_length
#print axioms InfoGeometry.Algebra.WordClifford.project_doubled
#print axioms InfoGeometry.Algebra.WordClifford.bitForm
#print axioms InfoGeometry.Algebra.WordClifford.bitForm_basis
#print axioms InfoGeometry.Algebra.WordClifford.bitForm_ortho
#print axioms InfoGeometry.Algebra.WordClifford.address
#print axioms InfoGeometry.Algebra.WordClifford.project_address
#print axioms InfoGeometry.Algebra.WordClifford.stage
#print axioms InfoGeometry.Algebra.WordClifford.stage_card
#print axioms InfoGeometry.Algebra.WordClifford.stage_in_unit_fiber
#print axioms InfoGeometry.Algebra.WordClifford.address_linearIndependent
#print axioms InfoGeometry.Algebra.WordClifford.addressSpan
#print axioms InfoGeometry.Algebra.WordClifford.restricted
#print axioms InfoGeometry.Algebra.WordClifford.addressSpan_finrank
#print axioms InfoGeometry.Algebra.WordClifford.restricted_rank
#print axioms InfoGeometry.Algebra.WordClifford.restricted_nullity
#print axioms InfoGeometry.Algebra.WordClifford.swapped_products_ne
