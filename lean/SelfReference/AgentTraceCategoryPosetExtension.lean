/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentTraceCategoryFunctor

set_option autoImplicit false

/-!
# Local causal DAG for the agent-to-trace-category bridge

This finite dependency graph records the concrete interfaces used by the
agent-to-trace functor and its Curry--Howard task-proof transport. It is a
local sub-DAG: its vertices name the agent category, trace category, trace-map
interface, invariant-proof functor, concrete functor, and proof transport. No
identification with a larger repository DAG is asserted here.
-/

namespace SelfReference.AgentTraceCategoryPosetExtension

/-- Vertices of this bridge-local dependency graph. -/
local notation "Vertex" => Fin 6

def agentCategory : Vertex := 0
def traceCategory : Vertex := 1
def traceMap : Vertex := 2
def invariantProofFunctor : Vertex := 3
def concreteAgentTraceFunctor : Vertex := 4
def taskProofTransport : Vertex := 5

/-- Direct uses among the six concrete interfaces in this bridge. -/
def dependsOn (x y : Vertex) : Prop :=
  (x = agentCategory ∧ y = concreteAgentTraceFunctor) ∨
  (x = traceCategory ∧ y = concreteAgentTraceFunctor) ∨
  (x = traceMap ∧ y = concreteAgentTraceFunctor) ∨
  (x = traceCategory ∧ y = taskProofTransport) ∨
  (x = invariantProofFunctor ∧ y = taskProofTransport) ∨
  (x = concreteAgentTraceFunctor ∧ y = taskProofTransport)

/-- Every direct dependency advances the displayed finite rank. -/
theorem rank_strict_of_dependsOn {x y : Vertex} (h : dependsOn x y) :
    x.val < y.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Reachability is the reflexive-transitive closure of the local dependency
relation. -/
def CausallyPrecedes (x y : Vertex) : Prop :=
  Relation.ReflTransGen dependsOn x y

/-- Rank is monotone along every dependency path. -/
theorem rank_monotone_of_causal {x y : Vertex}
    (h : CausallyPrecedes x y) : x.val ≤ y.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | @tail b c hab hbc ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (rank_strict_of_dependsOn hbc))

/-- Reachability in the local graph is antisymmetric. -/
theorem causal_antisymm {x y : Vertex} (hxy : CausallyPrecedes x y)
    (hyx : CausallyPrecedes y x) : x = y := by
  apply Fin.ext
  exact Nat.le_antisymm (rank_monotone_of_causal hxy)
    (rank_monotone_of_causal hyx)

/-- The declared arrows correspond to the carriers used by the functor and
the task-proof transformation. -/
theorem concreteAgentTraceFunctor_dependencies :
    dependsOn agentCategory concreteAgentTraceFunctor ∧
    dependsOn traceCategory concreteAgentTraceFunctor ∧
    dependsOn traceMap concreteAgentTraceFunctor := by
  exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Task-proof transport depends on the source task functor and on the
trace-category map along which it is natural. -/
theorem taskProofTransport_dependencies :
    dependsOn traceCategory taskProofTransport ∧
    dependsOn invariantProofFunctor taskProofTransport ∧
    dependsOn concreteAgentTraceFunctor taskProofTransport := by
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

end SelfReference.AgentTraceCategoryPosetExtension
