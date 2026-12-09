/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.ConnesHodgeBridge

set_option autoImplicit false

/-!
# The two finite Hodge bridge constructors disagree without the chain law

`CocycleBridge.fromTwoComplex` records the rank-difference Betti value after
conversion to `Nat`, whereas `ConnesHodgeBridge.fromTwoComplex` uses the
nullity of the Hodge Laplacian. Without `∂₂ ∂₁ = 0`, these need not agree.
-/

namespace DAG.ConnesHodgeBridgeCounterexample

open DAG

/-- Two parallel edges with identical orientation and a declared digon. The
digon boundary is parallel to the image of the vertex boundary, so the two
Gram terms in Δ₁ have overlapping ranges. -/
def overlappingBoundaryComplex : TwoComplex Nat where
  base := canonicalChainComplex.base
  edges := #[(0, 1), (0, 1)]
  faces := #[]
  digons := #[(0, 1)]

theorem overlapping_boundary_complex_is_not_chain :
    boundarySquaredZero overlappingBoundaryComplex = false := by
  decide

/-- The raw rank difference is zero after its `Int.toNat` conversion. -/
theorem packaged_rank_difference_is_zero :
    (DAG.CocycleBridge.fromTwoComplex overlappingBoundaryComplex).betti1 = 0 := by
  decide

/-- The Laplacian nullity is one: the two rank-one Gram terms have the same
image, so their sum has rank one on a two-dimensional edge space. -/
theorem direct_hodge_nullity_is_one :
    betti1Hodge overlappingBoundaryComplex = 1 := by
  decide

/-- Consequently, the direct constructor and the route through
`HodgeCocycleData` report different harmonic dimensions. -/
theorem connes_bridge_routes_disagree :
    (DAG.ConnesHodgeBridge.fromTwoComplex overlappingBoundaryComplex).harmonicDim = 1 ∧
    (DAG.ConnesHodgeBridge.fromHodgeData
      (DAG.CocycleBridge.fromTwoComplex overlappingBoundaryComplex)).harmonicDim = 0 := by
  decide

end DAG.ConnesHodgeBridgeCounterexample
