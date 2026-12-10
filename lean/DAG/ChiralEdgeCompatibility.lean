/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.VertexEdgeChiralityCounterexample
import Mathlib.Tactic.Ring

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
      (matMul (graphDirac oneEdge) (extendedChiralGrading oneEdge γ)))[2]!)[1]!) =
      γ.signs[1]! - γ.signs[0]! := by
  have hΓ : extendedChiralGrading oneEdge γ =
      #[#[γ.signs[0]!, 0, 0], #[0, γ.signs[1]!, 0], #[0, 0, -γ.signs[0]!]] := by
    rfl
  have hb1 : boundary1 oneEdge = #[#[(-1 : Rat), 1]] := by
    apply Array.ext
    · simp [boundary1, oneEdge, SelfLoopIncidenceRegression.oneLoop]
    · intro i hi₁ hi₂
      have hi : i = 0 := by
        have : i < 1 := by
          simpa [boundary1, oneEdge, SelfLoopIncidenceRegression.oneLoop] using hi₁
        omega
      subst i
      apply Array.ext
      · simp [boundary1, oneEdge, SelfLoopIncidenceRegression.oneLoop]
      · intro j hj₁ hj₂
        have hj : j = 0 ∨ j = 1 := by
          have : j < 2 := by
            simpa [boundary1, oneEdge, SelfLoopIncidenceRegression.oneLoop] using hj₁
          omega
        rcases hj with rfl | rfl <;>
          simp [boundary1, incidenceBoundaryCoeff, oneEdge, SelfLoopIncidenceRegression.oneLoop]
  have hD : graphDirac oneEdge =
      #[#[0, 0, -1], #[0, 0, 1], #[-1, 1, 0]] := by
    dsimp only [graphDirac]
    rw [hb1]
    rfl
  rw [hΓ, hD]
  have hcalc : ∀ (a b : Rat),
      (((matAdd
        (matMul #[#[a, 0, 0], #[0, b, 0], #[0, 0, -a]] #[#[0, 0, -1], #[0, 0, 1], #[-1, 1, 0]])
        (matMul #[#[0, 0, -1], #[0, 0, 1], #[-1, 1, 0]] #[#[a, 0, 0], #[0, b, 0], #[0, 0, -a]]))[2]!)[1]!) =
        b - a := by
    intro a b
    dsimp [matAdd, matMul, Array.getElem!_eq_getD, Array.getD]
    change (((0 + 0 * 0 + 0 * 0 + (-a) * 1) + (0 + (-1) * 0 + 1 * b + 0 * 0))) = b - a
    ring
  exact hcalc _ _

end DAG.ChiralEdgeCompatibility
