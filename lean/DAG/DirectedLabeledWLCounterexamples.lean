/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.DirectedLabeledWL

/-!
# A finite witness that 1-WL does not characterize graph isomorphism

The two graphs below have the same one-vertex color neighborhoods at every
refinement depth, but differ by the presence of self-loops. Thus the proved
invariance theorem for 1-WL has no converse in this graph model.
-/

namespace DAG.DirectedLabeledWLCounterexamples

open DirectedLabeledWL

inductive Vertex where
  | left
  | right
  deriving DecidableEq, Repr

def loopGraph : LabeledDigraph Vertex Unit Unit where
  vertices := [.left, .right]
  vertexLabel := fun _ => ()
  outEdges := fun v => [((), v)]
  inEdges := fun v => [((), v)]

def swapGraph : LabeledDigraph Vertex Unit Unit where
  vertices := [.left, .right]
  vertexLabel := fun _ => ()
  outEdges
    | .left => [((), .right)]
    | .right => [((), .left)]
  inEdges
    | .left => [((), .right)]
    | .right => [((), .left)]

private theorem wlColor_loop_left_eq_right :
    ∀ h, wlColor loopGraph h Vertex.left = wlColor loopGraph h Vertex.right
  | 0 => rfl
  | h + 1 => by
      have ih := wlColor_loop_left_eq_right h
      have hlo : loopGraph.outEdges Vertex.left = [((), Vertex.left)] := rfl
      have hro : loopGraph.outEdges Vertex.right = [((), Vertex.right)] := rfl
      have hli : loopGraph.inEdges Vertex.left = [((), Vertex.left)] := rfl
      have hri : loopGraph.inEdges Vertex.right = [((), Vertex.right)] := rfl
      dsimp only [wlColor]
      rw [hlo, hro, hli, hri, List.map_cons, List.map_nil, List.map_cons, List.map_nil, ih]

theorem wlColor_loop_swap_eq :
    ∀ h v, wlColor loopGraph h v = wlColor swapGraph h v := by
  intro h
  induction h with
  | zero => intro v; cases v <;> rfl
  | succ h ih =>
      have hlr := wlColor_loop_left_eq_right h
      have hlo : loopGraph.outEdges Vertex.left = [((), Vertex.left)] := rfl
      have hro : loopGraph.outEdges Vertex.right = [((), Vertex.right)] := rfl
      have hli : loopGraph.inEdges Vertex.left = [((), Vertex.left)] := rfl
      have hri : loopGraph.inEdges Vertex.right = [((), Vertex.right)] := rfl
      have hso : swapGraph.outEdges Vertex.left = [((), Vertex.right)] := rfl
      have hsro : swapGraph.outEdges Vertex.right = [((), Vertex.left)] := rfl
      have hsi : swapGraph.inEdges Vertex.left = [((), Vertex.right)] := rfl
      have hsri : swapGraph.inEdges Vertex.right = [((), Vertex.left)] := rfl
      intro v
      cases v <;> dsimp only [wlColor]
      · rw [hlo, hli, hso, hsi, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
          ← ih Vertex.right, ← hlr, ih Vertex.left]
      · rw [hro, hri, hsro, hsri, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
          ← ih Vertex.left, hlr, ih Vertex.right]

theorem wlGraphMultiset_loop_swap_eq (h : Nat) :
    wlGraphMultiset loopGraph h = wlGraphMultiset swapGraph h := by
  have hlv : loopGraph.vertices = [.left, .right] := rfl
  have hsv : swapGraph.vertices = [.left, .right] := rfl
  simp only [wlGraphMultiset, hlv, hsv, List.map_cons, List.map_nil, wlColor_loop_swap_eq]

theorem loopGraph_not_iso_swapGraph : (loopGraph ≃ᵍ swapGraph) → False := by
  intro iso
  have hperm := iso.map_out Vertex.left
  have hmem := Perm.mem_iff hperm ((), iso.toFun Vertex.left)
  have hright : ((), iso.toFun Vertex.left) ∈
      (loopGraph.outEdges Vertex.left).map
        (fun e => (e.1, iso.toFun e.2)) := by
    simp [loopGraph]
  have hleft := hmem.mpr hright
  cases himage : iso.toFun Vertex.left <;>
    simp [swapGraph, himage] at hleft

end DAG.DirectedLabeledWLCounterexamples
