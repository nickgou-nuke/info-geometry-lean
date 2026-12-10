/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.ConnesHodgeBridgeCounterexample
import DAG.SelfLoopIncidenceRegression
import Mathlib.Tactic

/-! The malformed digon witness also fails the chain condition in the
dimension-indexed matrix carrier used by the general Eckmann--Hodge theorem.
This connects the executable diagnostic counterexample to the theorem's exact
typed-matrix hypothesis. -/
namespace DAG.ConnesHodgeTypedBoundaryCounterexample

open DAG
open DAG.SelfLoopIncidenceRegression
open DAG.ConnesHodgeBridgeCounterexample

/-- Two parallel edges in the same direction with a declared digon `(0, 1)`. -/
def sameOrientationDigon : DAG.TwoComplex Nat :=
  { oneLoop with
    base := { oneLoop.base with
      toGraph := { oneLoop.base.toGraph with
        nodes := #[0, 1]
        forward := #[#[(1, DAG.EdgeKind.type), (1, DAG.EdgeKind.value)], #[]] } }
    edges := #[(0, 1), (0, 1)]
    faces := #[]
    digons := #[(0, 1)] }

/-- The two identically oriented digon edges give a nonzero typed composite
`d₂ d₁`; its vertex-zero coefficient is `-2`. -/
theorem same_orientation_digon_typed_boundary_composite_entry :
    (boundary2Matrix sameOrientationDigon * boundary1Matrix sameOrientationDigon)
      (⟨0, by decide⟩ : Fin (sameOrientationDigon.faces.size +
        sameOrientationDigon.digons.size))
      (⟨0, by decide⟩ : Fin sameOrientationDigon.base.toGraph.nodes.size) = -2 := by
  rw [Matrix.mul_apply]
  have hlen : sameOrientationDigon.edges.size = 2 := rfl
  have hsum :
      (∑ x : Fin sameOrientationDigon.edges.size,
        boundary2Matrix sameOrientationDigon
          (⟨0, by decide⟩ : Fin (sameOrientationDigon.faces.size + sameOrientationDigon.digons.size)) x *
        boundary1Matrix sameOrientationDigon x (⟨0, by decide⟩ : Fin sameOrientationDigon.base.toGraph.nodes.size)) =
      ∑ k : Fin 2,
        boundary2Matrix sameOrientationDigon
          (⟨0, by decide⟩ : Fin (sameOrientationDigon.faces.size + sameOrientationDigon.digons.size))
          ((finCongr hlen).symm k) *
        boundary1Matrix sameOrientationDigon ((finCongr hlen).symm k)
          (⟨0, by decide⟩ : Fin sameOrientationDigon.base.toGraph.nodes.size) :=
    Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => by simp)
  rw [hsum]
  simp only [Fin.sum_univ_two, finCongr_symm_apply]
  simp only [boundary2Matrix, boundary1Matrix,
    digonBoundaryCoeff, incidenceBoundaryCoeff, sameOrientationDigon, oneLoop]
  norm_num

/-- Hence the matrix chain-condition premise of the general Hodge-nullity
theorem is false for this payload. -/
theorem same_orientation_digon_fails_typed_chain_condition :
    boundary2Matrix sameOrientationDigon * boundary1Matrix sameOrientationDigon ≠ 0 := by
  intro h
  have hentry := congrFun (congrFun h
    (⟨0, by decide⟩ : Fin (sameOrientationDigon.faces.size +
      sameOrientationDigon.digons.size)))
    (⟨0, by decide⟩ : Fin sameOrientationDigon.base.toGraph.nodes.size)
  rw [same_orientation_digon_typed_boundary_composite_entry] at hentry
  norm_num at hentry

end DAG.ConnesHodgeTypedBoundaryCounterexample
