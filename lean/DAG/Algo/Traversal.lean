/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.Algo.Core

/-!
# DAG.Algo.Traversal

Reusable BFS traversal routines over finite indexed adjacency arrays.
-/

namespace DAG.Algo

/-- Unweighted BFS distances from `src`. Unreachable vertices are `none`. -/
def bfsDistances (adj : Adj) (src : Nat) : Array (Option Nat) :=
  Id.run do
    let mut dist : Array (Option Nat) := Array.replicate adj.size none

    if src < adj.size then
      dist := dist.set! src (some 0)

      let mut q : Array Nat := #[src]
      let mut head : Nat := 0

      while head < q.size do
        let u := q[head]!
        head := head + 1

        let some du := dist[u]! | continue

        for v in adj[u]! do
          if v < adj.size && dist[v]!.isNone then
            dist := dist.set! v (some (du + 1))
            q := q.push v

    dist

/-- Reachability mask from `src`. -/
def reachableFrom (adj : Adj) (src : Nat) : Array Bool :=
  (bfsDistances adj src).map Option.isSome

/-- BFS tree parent array from `src`. The source and unreachable vertices have no parent. -/
def bfsTreeParents (adj : Adj) (src : Nat) : Array (Option Nat) :=
  let n := adj.size
  let parent : Array (Option Nat) := Array.replicate n none
  if src < n then
    let seen : Array Bool := (Array.replicate n false).set! src true
    go (n + 1) parent seen #[src] 0
  else
    parent
where
  go : Nat → Array (Option Nat) → Array Bool → Array Nat → Nat → Array (Option Nat)
    | 0, parent, _, _, _ => parent
    | fuel + 1, parent, seen, q, head =>
      if head < q.size then
        let u := q[head]!
        let (parent', seen', q') := (adj[u]!).foldl
          (fun (acc : Array (Option Nat) × Array Bool × Array Nat) v =>
            let (p, s, qAcc) := acc
            if v < adj.size && !s[v]! then
              (p.set! v (some u), s.set! v true, qAcc.push v)
            else
              (p, s, qAcc))
          (parent, seen, q)
        go fuel parent' seen' q' (head + 1)
      else
        parent

end DAG.Algo
