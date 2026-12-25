/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Matrix.Basic
import Omega.Folding.MomentSum

open scoped BigOperators

/-!
# Finite-state moment-kernel certificates

A kernel's count is defined by its weighted adjacency walks and boundary
weights. Representing the repository's collision moments is an explicit
certificate, not an unconditional existence result: the current owners do not
construct such a kernel for every moment order.
-/

namespace Omega.POM

/-- A finite weighted directed graph with initial and final boundary weights. -/
structure MomentKernel where
  State : Type
  fintype : Fintype State
  decidableEq : DecidableEq State
  adjacency : Matrix State State ℕ
  initialWeight : State → ℕ
  finalWeight : State → ℕ

namespace MomentKernel

/-- Total weighted number of length-`m` walks between the supplied boundaries. -/
def pathCount (K : MomentKernel) (m : ℕ) : ℕ := by
  classical
  letI : Fintype K.State := K.fintype
  letI : DecidableEq K.State := K.decidableEq
  exact ∑ i : K.State, ∑ j : K.State,
    K.initialWeight i * (K.adjacency ^ m) i j * K.finalWeight j

end MomentKernel

/-- A kernel represents the repository's moment sequence at order `q`. This
is a predicate only; the current owners do not prove that such a kernel exists
for every `q`. -/
def MomentKernel.represents (K : MomentKernel) (q : ℕ) : Prop :=
  ∀ m, K.pathCount m = Omega.momentSum q m

/-- The finite-state representation claim for order `q`, kept explicit while
its existence remains open. -/
def HasMomentKernelRepresentation (q : ℕ) : Prop :=
  ∃ K : MomentKernel, K.represents q

end Omega.POM
