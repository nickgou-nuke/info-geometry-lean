/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.DiracLaplacian

/-!
# A source vertex need not be a Dirac zero mode

The declaration-DAG Dirac operator acts on the direct sum of vertex and edge
coordinates.  A source has no incoming boundary, but its outgoing incidence
still contributes to the coboundary part of the Dirac operator.  This file
records that distinction on the existing three-vertex chain carrier.
-/

namespace DAG.RootDiracCounterexample

open DAG.DiracLaplacian

/-- The column of the existing chain Dirac matrix obtained by applying it to
the basis vector at the source vertex `0`. -/
def chainRootDiracImage : Array Rat :=
  Array.ofFn (fun i : Fin 5 =>
    ((DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex)[i.val]!)[0]!)

/-- Vertex `0` is a source in the chain: it has no incoming edges. -/
theorem chainRoot_has_no_incoming_edges :
    DAG.DiracLaplacian.chainComplex.base.preds[0]! = #[] := rfl

/-- Nevertheless, the Dirac image of its basis vector has a nonzero component
on the first edge. -/
theorem chainRootDiracImage_eq :
    chainRootDiracImage = #[0, 0, 0, -1, 0] := by
  rfl

/-- Thus a source vertex is not automatically a zero mode of `D = d + ∂`.
The missing outgoing-differential contribution is nonzero in this minimal DAG. -/
theorem source_vertex_not_a_dirac_zero_mode :
    chainRootDiracImage ≠ Array.replicate 5 (0 : Rat) := by
  rw [chainRootDiracImage_eq]
  decide

end DAG.RootDiracCounterexample
