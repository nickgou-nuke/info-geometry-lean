/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.VonNeumannFactorK0

set_option autoImplicit false

/-! Kernel axiom audit for the concrete operator-algebra statements and the
repository-owned Grothendieck-group criterion. These declarations do not
identify that group with analytic K-theory of arbitrary von Neumann factors. -/

#check VonNeumannFactorK0.vNClosure
#check VonNeumannFactorK0.vNClosure_le_iff
#check VonNeumannFactorK0.centralizer_isClosed_WOT
#check VonNeumannFactorK0.vonNeumannAlgebra_isClosed_WOT_set
#check VonNeumannFactorK0.isFactor_iff_commutant
#check VonNeumannFactorK0.top_isFactor
#check VonNeumannFactorK0.diagonalRankOneOperator_idempotent
#check VonNeumannFactorK0.diagonalRankOneOperator_selfAdjoint
#check VonNeumannFactorK0.diagonal_generated_bicommutant_not_factor
#check VonNeumannFactorK0.mvNEquiv_equivalence
#check grothendieckEquivInt
#check VonNeumannFactorK0.grothendieckMap_eq_zero_iff_absorbed
#check VonNeumannFactorK0.K0_trivial_iff_each_generator_absorbed
#check VonNeumannFactorK0.K0_collapse_of_absorbing
#check VonNeumannFactorK0.idempotent_alone_does_not_collapse_K0

#print axioms VonNeumannFactorK0.vNClosure_le_iff
#print axioms VonNeumannFactorK0.centralizer_isClosed_WOT
#print axioms VonNeumannFactorK0.vonNeumannAlgebra_isClosed_WOT_set
#print axioms VonNeumannFactorK0.isFactor_iff_commutant
#print axioms VonNeumannFactorK0.top_isFactor
#print axioms VonNeumannFactorK0.diagonalRankOneOperator_idempotent
#print axioms VonNeumannFactorK0.diagonalRankOneOperator_selfAdjoint
#print axioms VonNeumannFactorK0.diagonal_generated_bicommutant_not_factor
#print axioms VonNeumannFactorK0.mvNEquiv_equivalence
#print axioms grothendieckEquivInt
#print axioms VonNeumannFactorK0.grothendieckMap_eq_zero_iff_absorbed
#print axioms VonNeumannFactorK0.K0_trivial_iff_each_generator_absorbed
#print axioms VonNeumannFactorK0.K0_collapse_of_absorbing
#print axioms VonNeumannFactorK0.idempotent_alone_does_not_collapse_K0
