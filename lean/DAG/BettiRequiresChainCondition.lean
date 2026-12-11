/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
set_option autoImplicit false
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.SelfLoopIncidenceRegression
import Mathlib.Tactic
set_option autoImplicit false

/-! The rank-difference diagnostic `betti1` need not be a homology dimension
without the chain condition. -/
namespace DAG.BettiRequiresChainCondition

open SelfLoopIncidenceRegression

/-- One non-loop edge with a degenerate face whose three boundary occurrences
all refer to that same edge. -/
def malformedFace : TwoComplex Nat :=
  { oneLoop with
    base := { oneLoop.base with
      toGraph := { oneLoop.base.toGraph with
        nodes := #[0, 1]
        forward := #[#[(1, EdgeKind.type)], #[]] } }
    edges := #[(0, 1)]
    faces := #[(0, 0, 0)] }

/-- The matrix owners expose the actual failure of the chain condition on this
malformed face: its repeated edge occurrences give a nonzero `∂₂ * ∂₁`
coefficient. This is a kernel proof on the Mathlib matrices, independent of
the executable array-based rank diagnostic. -/
theorem malformed_face_has_nonzero_boundary_composition :
    ∃ i : Fin (malformedFace.faces.size + malformedFace.digons.size),
      ∃ j : Fin malformedFace.base.toGraph.nodes.size,
        (DAG.boundary2Matrix malformedFace * DAG.boundary1Matrix malformedFace) i j ≠ 0 := by
  let i : Fin (malformedFace.faces.size + malformedFace.digons.size) :=
    ⟨0, by simp [malformedFace]⟩
  let j : Fin malformedFace.base.toGraph.nodes.size := ⟨0, by simp [malformedFace]⟩
  refine ⟨i, j, ?_⟩
  have hcomp :
      (DAG.boundary2Matrix malformedFace * DAG.boundary1Matrix malformedFace) i j = -1 := by
    change (∑ k : Fin 1,
      DAG.boundary2Matrix malformedFace i k * DAG.boundary1Matrix malformedFace k j) = -1
    rw [Fin.sum_univ_one]
    norm_num [DAG.boundary2Matrix, DAG.boundary1Matrix, DAG.faceBoundaryCoeff,
      DAG.incidenceBoundaryCoeff, malformedFace, oneLoop, i, j]
  rw [hcomp]
  norm_num

end DAG.BettiRequiresChainCondition
