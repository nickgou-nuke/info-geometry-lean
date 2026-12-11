/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlap

set_option autoImplicit false

/-!
# Axiom audit for three-sector overlap factorization and boost cancellation
-/

namespace InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlapAudit

open InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlap

#print axioms sectorProj_mul
#print axioms sum_sectorProj
#print axioms sectorProj_transpose
#print axioms sectorScale_mul
#print axioms sectorScale_one
#print axioms sectorScale_transpose
#print axioms lightconeBasis_mul_inv
#print axioms lightconeBasisInv_mul
#print axioms lightconeBasis_inv_eq
#print axioms lightconeBasis_isUnit
#print axioms sectorScale_lightcone
#print axioms det_sectorScale
#print axioms det_two_sided_sectorScale
#print axioms boost_eq_loxodromicFlow
#print axioms det_boost
#print axioms boost_transpose
#print axioms boost_mul
#print axioms exp_smul_K3
#print axioms sector_two_sided_expansion
#print axioms sector_block_decomposition
#print axioms sectorProj_block_extract
#print axioms boost_overlap_expansion
#print axioms boost_invariant_of_neutral
#print axioms neutral_of_boost_invariant
#print axioms boost_invariant_iff
#print axioms eta4_boostNeutral
#print axioms boost_preserves_eta
#print axioms one_not_boostNeutral
#print axioms boost_euclidean_gram
#print axioms boost_unscale_cancel
#print axioms P1_K1_noncommutative
#print axioms det_two_sided_diagonal_scaling
#print axioms diagonal_exp_boost_cancel

end InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlapAudit
