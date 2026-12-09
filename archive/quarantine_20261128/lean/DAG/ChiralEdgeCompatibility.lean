/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.VertexEdgeChiralityCounterexample

set_option autoImplicit false

/-! For the repository's extended vertex/edge grading, an oriented edge
contributes the difference of its endpoint weights to the corresponding
vertex-edge anticommutator entry. This is the local compatibility condition
behind the executable whole-matrix check. -/
namespace DAG.ChiralEdgeCompatibility

open DAG

open DAG.VertexEdgeChiralityCounterexample

/-- On the unique edge of `oneEdge`, the target-vertex/edge entry of
`ΓD + DΓ` is the target weight minus the source weight. Thus, for this
extension convention, anticommutation forces equal weights at the endpoints.
The identity holds for arbitrary rational weights, including weights that are
not signs. -/
theorem target_edge_anticommutator_entry_eq_endpoint_difference
    (γ : ChiralGrading 2) :
    (((matAdd
      (matMul (extendedChiralGrading oneEdge γ) (graphDirac oneEdge))
      (matMul (graphDirac oneEdge) (extendedChiralGrading oneEdge)))[2]!)[1]!) =
      γ.signs[1]! - γ.signs[0]! := by
  simp [oneEdge, extendedChiralGrading, graphDirac, boundary1, incidenceBoundaryCoeff,
    matTranspose, matMul, matAdd, ChiralGrading.signs]

end DAG.ChiralEdgeCompatibility
