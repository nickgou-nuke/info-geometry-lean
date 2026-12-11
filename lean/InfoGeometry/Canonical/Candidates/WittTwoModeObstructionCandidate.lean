/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.WittFiniteRankCocycleBridge
set_option autoImplicit false

/-!
# Candidate two-mode readout for the actual Witt compression cocycle

This file specializes the repository's existing finite-rank projector
construction. It proves the two mode values and invokes the already-proved
nontriviality of the resulting cohomology class. It does not claim a
choice-free `Finsupp ℤ R` trace construction.
-/

namespace InfoGeometry.Canonical.Candidates.WittTwoModeObstruction

open InfoGeometry.Canonical.WittFiniteRankCocycleBridge
open InfoGeometry.OperatorAlgebra.WittHalfDensitySea
open VirasoroProject

theorem virasoro_two_mode_not_coboundary
    (β : LieOneCochain ℚ (WittAlgebra ℚ) ℚ)
    (hβ : ∀ n : ℤ,
      WittAlgebra.virasoroCocycle ℚ (WittAlgebra.lgen ℚ n)
        (WittAlgebra.lgen ℚ (-n)) =
      β.bdry (WittAlgebra.lgen ℚ n) (WittAlgebra.lgen ℚ (-n))) : False := by
  have h1 := hβ 1
  have h2 := hβ 2
  rw [WittAlgebra.virasoroCocycle_apply_lgen_lgen,
    WittAlgebra.bdry_lgen_lgen_neg_eq] at h1 h2
  norm_num at h1 h2
  rw [h1] at h2
  norm_num at h2

theorem sea_modes_one_and_two_and_nontriviality :
    seaCompressionCocycle (WittAlgebra.lgen ℚ 1) (WittAlgebra.lgen ℚ (-1)) = 0 ∧
    seaCompressionCocycle (WittAlgebra.lgen ℚ (-2)) (WittAlgebra.lgen ℚ 2) =
      (-1 / 2 : ℚ) ∧
    seaCompressionCocycle.cohomologyClass ≠ 0 := by
  refine ⟨?_, ?_, seaCompressionCocycle_class_ne_zero⟩
  · rw [seaCompressionCocycle_lgen]
    norm_num
  · rw [seaCompressionCocycle_lgen]
    norm_num

end InfoGeometry.Canonical.Candidates.WittTwoModeObstruction

#print axioms InfoGeometry.Canonical.Candidates.WittTwoModeObstruction.sea_modes_one_and_two_and_nontriviality
#print axioms InfoGeometry.Canonical.Candidates.WittTwoModeObstruction.virasoro_two_mode_not_coboundary
