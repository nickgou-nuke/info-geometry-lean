/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.TwoComplex

/-!
# Additive incidence boundaries

The oriented incidence coefficient is the sum of the source contribution
`-1` and target contribution `+1`. This agrees with the existing priority
conditional when every edge has distinct endpoints, and correctly cancels on
self-loops.
-/

namespace DAG.IncidenceBoundaryCorrection

/-- Additive array incidence boundary, retaining both endpoint contributions. -/
def boundary1Additive {α} [BEq α] [Hashable α] (tc : TwoComplex α) :
    Array (Array Rat) :=
  Array.ofFn (fun i : Fin tc.edges.size =>
    Array.ofFn (fun j : Fin tc.base.toGraph.nodes.size =>
      let (u, v) := tc.edges[i.val]
      (if j.val = u then (-1 : Rat) else 0) +
        (if j.val = v then (1 : Rat) else 0)))

/-- Matrix form of the additive oriented incidence boundary. -/
def boundary1AdditiveMatrix {α} [BEq α] [Hashable α]
    (tc : TwoComplex α) :
    Matrix (Fin tc.edges.size) (Fin tc.base.toGraph.nodes.size) ℚ :=
  fun i j =>
    let (u, v) := tc.edges[i.val]
    (if j.val = u then (-1 : ℚ) else 0) +
      (if j.val = v then (1 : ℚ) else 0)

/-- The additive array formula agrees identically with `DAG.boundary1` (which
uses `incidenceBoundaryCoeff`). -/
theorem boundary1Additive_eq_owner
    {α} [BEq α] [Hashable α] (tc : TwoComplex α) :
    boundary1Additive tc = boundary1 tc := by
  simp only [boundary1Additive, boundary1, incidenceBoundaryCoeff]

/-- Pointwise agreement of the additive array boundary with `DAG.boundary1`. -/
theorem boundary1Additive_apply_eq_owner
    {α} [BEq α] [Hashable α] (tc : TwoComplex α)
    (i : Fin tc.edges.size) (j : Fin tc.base.toGraph.nodes.size) :
    ((boundary1Additive tc)[i.val]!)[j.val]! = ((boundary1 tc)[i.val]!)[j.val]! := by
  rw [boundary1Additive_eq_owner]

/-- The additive Mathlib matrix formula agrees identically with `DAG.boundary1Matrix`. -/
theorem boundary1AdditiveMatrix_eq_owner
    {α} [BEq α] [Hashable α] (tc : TwoComplex α) :
    boundary1AdditiveMatrix tc = boundary1Matrix tc := by
  ext i j
  simp only [boundary1AdditiveMatrix, boundary1Matrix, incidenceBoundaryCoeff]

/-- Pointwise agreement of the additive matrix boundary with `DAG.boundary1Matrix`. -/
theorem boundary1AdditiveMatrix_apply_eq_owner
    {α} [BEq α] [Hashable α] (tc : TwoComplex α)
    (i : Fin tc.edges.size) (j : Fin tc.base.toGraph.nodes.size) :
    boundary1AdditiveMatrix tc i j = boundary1Matrix tc i j := by
  rw [boundary1AdditiveMatrix_eq_owner]

end DAG.IncidenceBoundaryCorrection
