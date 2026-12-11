/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Cat
import SelfReference.AgentCategory

set_option autoImplicit false

/-!
# Agent morphisms act functorially on execution-trace categories

An agent morphism preserves a complete one-step transition, including its
output. Forgetting the output component gives a functor between the categories
of execution traces. Identity and composition of agent morphisms induce the
corresponding identity and composite trace functors. This is the bridge from
the category of agent implementations to their state-and-trace presentations.
-/

namespace SelfReference.AgentTraceCategoryFunctor

open CategoryTheory

universe u

/-- The trace category carried by an agent's state space. -/
def traceCategory (A : Agent.{u}) : Cat.{u, u} := Cat.of A.State

/-- An agent morphism transports each execution trace by mapping its inputs.
The transition-commutation law supplies the endpoint proof. -/
def mapTraceCategory {A B : Agent.{u}} (f : A ⟶ B) :
    traceCategory A ⟶ traceCategory B :=
  (AgentTraceCategory.traceMapFunctor A f.stateMap f.inputMap (by
    intro s i
    exact congrArg Prod.fst (f.step_commutes s i))).toCatHom

/-- The identity agent morphism induces the identity trace functor. -/
theorem mapTraceCategory_id (A : Agent.{u}) :
    mapTraceCategory (𝟙 A) = 𝟙 (traceCategory A) := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.hext ?_ ?_
  · intro s
    rfl
  · intro s t trace
    apply (Subtype.heq_iff_coe_eq (fun _ => Iff.rfl)).2
    change List.map id trace.1 = trace.1
    simp

/-- Composition of agent morphisms transports a trace by the composite input
map, exactly as composition of the induced trace functors. -/
theorem mapTraceCategory_comp {A B C : Agent.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapTraceCategory (f ≫ g) = mapTraceCategory f ≫ mapTraceCategory g := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.hext ?_ ?_
  · intro s
    rfl
  · intro s t trace
    apply (Subtype.heq_iff_coe_eq (fun _ => Iff.rfl)).2
    change List.map (g.inputMap ∘ f.inputMap) trace.1 =
      List.map g.inputMap (List.map f.inputMap trace.1)
    rw [List.map_map]

/-- The assignment from an agent to its state-and-trace category is a functor
from deterministic agents to small categories. This packages the identity and
composition laws above as the categorical interface for the agent execution
semantics. -/
def agentTraceFunctor : Agent.{u} ⥤ Cat.{u, u} where
  obj := traceCategory
  map := mapTraceCategory
  map_id := mapTraceCategory_id
  map_comp := mapTraceCategory_comp

/-- The induced trace functor sends a primitive input arrow to the arrow of
the mapped input from the mapped state. -/
theorem mapTraceCategory_inputStep {A B : Agent.{u}} (f : A ⟶ B)
    (s : A.State) (i : A.Input) :
    ((mapTraceCategory f).toFunctor.map
      (AgentTraceCategory.inputStepHom A s i)).1 = [f.inputMap i] := by
  rfl

/-- A pointwise proof-preserving contract between agents induces a natural
transformation between their Curry--Howard task functors, after transporting
execution traces along the agent morphism. The entailment is required only for
source states; no surjectivity of `stateMap` is assumed. -/
def taskProofTransport {A B : Agent.{u}} (f : A ⟶ B)
    (TaskA : A.State → Prop) (TaskB : B.State → Prop)
    (preservesA : ∀ s i, TaskA s → TaskA (A.step s i).1)
    (preservesB : ∀ s i, TaskB s → TaskB (B.step s i).1)
    (entails : ∀ s, TaskA s → TaskB (f.stateMap s)) :
    AgentTraceCategory.taskFunctor A TaskA preservesA ⟶
      (mapTraceCategory f).toFunctor ⋙
        AgentTraceCategory.taskFunctor B TaskB preservesB where
  app s := TypeCat.ofHom fun proof =>
    ⟨entails s proof.down⟩
  naturality := by
    intro s t trace
    ext proof
    apply congrArg PLift.up
    exact Subsingleton.elim _ _

/-- Components of task-proof transport are exactly the supplied statewise
entailment. -/
@[simp] theorem taskProofTransport_app {A B : Agent.{u}} (f : A ⟶ B)
    (TaskA : A.State → Prop) (TaskB : B.State → Prop)
    (preservesA : ∀ s i, TaskA s → TaskA (A.step s i).1)
    (preservesB : ∀ s i, TaskB s → TaskB (B.step s i).1)
    (entails : ∀ s, TaskA s → TaskB (f.stateMap s))
    (s : A.State) (proof : PLift (TaskA s)) :
    (taskProofTransport f TaskA TaskB preservesA preservesB entails).app s proof =
      ⟨entails s proof.down⟩ := rfl

end SelfReference.AgentTraceCategoryFunctor
