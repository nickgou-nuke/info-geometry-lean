/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Graph.FiniteDirectedGraphHodge
import Omega.SPG.HypercubeGradientConsistency

set_option autoImplicit false

/-!
# Hodge realization of the oriented square cycle

The four-edge square from the SPG owner is realized as an actual finite
directed graph. Its constant unit edge flow is a cycle (zero incidence
boundary), hence harmonic for the unfilled two-term graph complex.
-/

namespace Omega.SPG

open InfoGeometry.Graph.FiniteDirectedGraphHodge
open InfoGeometry.OperatorAlgebra.FiniteTwoTermDiracHodgeZorn

/-- Source endpoint of edge `i` in the oriented four-cycle. -/
def squareCycleSource : Fin 4 → Fin 4 := id

/-- Target endpoint of edge `i` in the oriented four-cycle. -/
def squareCycleTarget : Fin 4 → Fin 4 := squareNext

/-- The unit flow on each of the four oriented edges. -/
def squareCycleUnitFlow : Fin 4 → ℝ := fun _ => 1

/-- At every vertex of the directed square, the unit flow has one entering
and one leaving edge, so its incidence boundary vanishes. -/
theorem square_cycle_unit_flow_zero_boundary :
    (incidenceTranspose squareCycleSource squareCycleTarget).transpose.mulVec
      squareCycleUnitFlow = 0 := by
  funext v
  change (∑ e : Fin 4,
    ((if squareNext e = v then (1 : ℝ) else 0) -
      (if e = v then 1 else 0)) * 1) = 0
  simp only [Fin.sum_univ_succ]
  fin_cases v <;> norm_num [squareNext]

/-- The oriented square's unit flow is closed, coclosed, and annihilated by
the graph Hodge Laplacian in the finite two-term complex. -/
theorem square_cycle_unit_flow_harmonic :
    graphDifferential squareCycleSource squareCycleTarget (0, squareCycleUnitFlow) = 0 ∧
    graphCodifferential squareCycleSource squareCycleTarget (0, squareCycleUnitFlow) = 0 ∧
    hodgeLaplacian (incidenceTranspose squareCycleSource squareCycleTarget)
      (0, squareCycleUnitFlow) = 0 := by
  exact zero_boundary_flow_is_harmonic squareCycleSource squareCycleTarget
    squareCycleUnitFlow square_cycle_unit_flow_zero_boundary

end Omega.SPG
