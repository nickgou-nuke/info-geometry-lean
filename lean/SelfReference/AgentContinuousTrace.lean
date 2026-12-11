/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Continuous
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Algebra.MulAction
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# Continuity of finite agent traces

For a deterministic agent whose one-step state update is jointly continuous
in state and input, every fixed finite input trace induces a continuous map
on states. This is a topological bridge for agent dynamics; it does not assert
that the input/output carriers are manifolds or that an acting group is a Lie
group or acts smoothly.
-/

namespace SelfReference.AgentTraceCategory

universe u

variable (A : Agent.{u})

/-- The state reached by a fixed finite input trace depends continuously on
its initial state when the one-step state update is jointly continuous. -/
theorem continuous_runInputs [TopologicalSpace A.State] [TopologicalSpace A.Input]
    (hstep : Continuous (fun p : A.State × A.Input => (A.step p.1 p.2).1))
    (xs : List A.Input) :
    Continuous (fun s => runInputs A s xs) := by
  induction xs with
  | nil => exact continuous_id
  | cons i xs ih =>
      change Continuous (fun s => runInputs A ((A.step s i).1) xs)
      apply ih.comp
      have hpair : Continuous (fun s : A.State => (s, i)) :=
        continuous_id.prodMk continuous_const
      exact hstep.comp hpair

/-- A trace category arrow induces a continuous map on its source state when
its inputs are fixed and the one-step state update is jointly continuous. -/
theorem continuous_runInputs_of_hom [TopologicalSpace A.State]
    [TopologicalSpace A.Input]
    (hstep : Continuous (fun p : A.State × A.Input => (A.step p.1 p.2).1))
    {s t : A.State} (f : s ⟶ t) :
    Continuous (fun x : A.State => runInputs A x f.1) :=
  continuous_runInputs A hstep f.1

/-- Jointly varying the initial state by a continuous monoid action and every
input in a fixed trace by the corresponding input action still gives a
continuous execution map. This supplies a topological (not smooth) action-level
strengthening of `continuous_runInputs`. -/
theorem continuous_runInputs_smul {G : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace A.State] [TopologicalSpace A.Input]
    [MulAction G A.State] [MulAction G A.Input]
    [ContinuousSMul G A.State] [ContinuousSMul G A.Input]
    (hstep : Continuous (fun p : A.State × A.Input => (A.step p.1 p.2).1))
    (xs : List A.Input) :
    Continuous (fun p : G × A.State =>
      runInputs A (p.1 • p.2) (xs.map (fun i => p.1 • i))) := by
  have htrace : ∀ (ys : List A.Input) (f : G × A.State → A.State),
      Continuous f → Continuous (fun p => runInputs A (f p)
        (ys.map (fun i => p.1 • i))) := by
    intro ys
    induction ys with
    | nil =>
        intro f hf
        exact hf
    | cons i ys ih =>
        intro f hf
        change Continuous (fun p => runInputs A
          ((A.step (f p) (p.1 • i)).1) (ys.map (fun i => p.1 • i)))
        apply ih
        exact hstep.comp (hf.prodMk
          (continuous_smul.comp (continuous_fst.prodMk continuous_const)))
  exact htrace xs (fun p : G × A.State => p.1 • p.2) continuous_smul

end SelfReference.AgentTraceCategory
