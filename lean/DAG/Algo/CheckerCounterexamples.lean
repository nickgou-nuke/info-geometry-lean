/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.Algo.Check

set_option autoImplicit false

/-!
# BFS parent checker: local edge validity does not certify a rooted tree

The lightweight checker verifies array shape and parent-edge membership. It
does not establish that every parent chain reaches the requested source or
that parentless vertices are exactly the unreachable vertices.
-/

namespace DAG.Algo.CheckerCounterexamples

open DAG.Algo

/-- Vertex `0` is the source; vertices `1` and `2` form a disconnected cycle. -/
def disconnectedParentCycle : Adj := #[#[1], #[2], #[1]]

def disconnectedParentCycleParents : Array (Option Nat) :=
  #[none, some 2, some 1]

/-- Every supplied parent is an actual edge and the source has no parent, so
the current local checker accepts this non-rooted parent cycle. -/
theorem local_checker_accepts_disconnected_parent_cycle :
    checkBfsParents disconnectedParentCycle 0 disconnectedParentCycleParents = true := by
  decide

/-- A strict executable contract for the canonical BFS parent output. This
checks the actual deterministic result, including source reachability. -/
def checkCanonicalBfsParents (adj : Adj) (src : Nat)
    (parent : Array (Option Nat)) : Bool :=
  src < adj.size && parent == bfsTreeParents adj src

theorem canonical_checker_rejects_disconnected_parent_cycle :
    checkCanonicalBfsParents disconnectedParentCycle 0
      disconnectedParentCycleParents = false := by
  decide

/-- An out-of-range source is rejected by the canonical checker. -/
theorem canonical_checker_rejects_out_of_range_source :
    checkCanonicalBfsParents (#[] : Adj) 0 (#[] : Array (Option Nat)) = false := by
  decide

end DAG.Algo.CheckerCounterexamples
