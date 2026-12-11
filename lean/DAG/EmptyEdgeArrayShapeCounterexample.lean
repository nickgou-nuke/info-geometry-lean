/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.SelfLoopIncidenceRegression
import DAG.GraphHodge
import Mathlib.Tactic
set_option autoImplicit false

/-! The array representation loses the vertex dimension when the edge array is empty;
the dimension-indexed matrix formulation retains it. -/
namespace DAG.EmptyEdgeArrayShapeCounterexample

open SelfLoopIncidenceRegression

/-- Three isolated vertices and no edges, faces, or digons. -/
def isolatedVertices : TwoComplex Nat :=
  { oneLoop with
    base := { oneLoop.base with
      toGraph := { oneLoop.base.toGraph with
        nodes := #[0, 1, 2]
        forward := #[] } }
    edges := #[]
    faces := #[]
    digons := #[] }

/-- With no edges, the array incidence constructor has zero rows. -/
theorem boundary1_isolatedVertices_empty :
    DAG.boundary1 isolatedVertices = #[] := by
  simp [DAG.boundary1, isolatedVertices, oneLoop]

/-- Transposing the empty row array returns an empty array. -/
theorem matTranspose_empty :
    DAG.matTranspose (#[] : Array (Array Rat)) = #[] := by
  simp [DAG.matTranspose]

/-- The array matrix product returns empty when its left factor has no rows. -/
theorem matMul_empty_left (m : Array (Array Rat)) :
    DAG.matMul (#[] : Array (Array Rat)) m = #[] := by
  simp [DAG.matMul]

/-- The generic array transpose cannot infer three columns from zero edge rows,
so the array Laplacian has shape `0 × 0` rather than `3 × 3`. -/
theorem array_laplacian0_loses_vertex_shape :
    DAG.laplacian0 isolatedVertices = #[] := by
  unfold DAG.laplacian0
  rw [boundary1_isolatedVertices_empty]
  dsimp only
  rw [matTranspose_empty]
  exact matMul_empty_left _

/-- The typed incidence Laplacian retains its actual vertex carrier and is the
zero endomorphism on the three isolated vertices. -/
theorem typed_laplacian0_is_zero :
    Matrix.transpose (DAG.boundary1Matrix isolatedVertices) *
      DAG.boundary1Matrix isolatedVertices = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact Fin.elim0 (by simpa [isolatedVertices] using k)

end DAG.EmptyEdgeArrayShapeCounterexample
