/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import SelfReference.Core
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# The category of deterministic agents

Objects are deterministic transition systems. A morphism consists of maps on
states, inputs, and outputs that preserve the full transition function. Thus
the commuting law includes both the next state and emitted output. Identity
and composition are inherited from the underlying maps and proved to preserve
the transition law.
-/

namespace SelfReference.AgentCategory

open CategoryTheory

universe u

/-- A map of agents is a triple of carrier maps satisfying the complete
one-step transition equation, including the emitted output. -/
def AgentMorphism (A B : Agent.{u}) :=
  { f : (A.State → B.State) × ((A.Input → B.Input) × (A.Output → B.Output)) //
    ∀ s i, B.step (f.1 s) (f.2.1 i) =
      (f.1 (A.step s i).1, f.2.2 (A.step s i).2) }

def AgentMorphism.stateMap {A B : Agent.{u}} (f : AgentMorphism A B) := f.1.1
def AgentMorphism.inputMap {A B : Agent.{u}} (f : AgentMorphism A B) := f.1.2.1
def AgentMorphism.outputMap {A B : Agent.{u}} (f : AgentMorphism A B) := f.1.2.2
theorem AgentMorphism.step_commutes {A B : Agent.{u}} (f : AgentMorphism A B) (s i) :
    B.step (f.stateMap s) (f.inputMap i) =
      (f.stateMap (A.step s i).1, f.outputMap (A.step s i).2) := f.2 s i

@[ext]
theorem AgentMorphism.ext {A B : Agent.{u}} (f g : AgentMorphism A B)
    (hs : f.stateMap = g.stateMap) (hi : f.inputMap = g.inputMap)
    (ho : f.outputMap = g.outputMap) : f = g := by
  apply Subtype.ext
  apply Prod.ext
  · exact hs
  · apply Prod.ext
    · exact hi
    · exact ho

instance : Category (Agent.{u}) where
  Hom A B := AgentMorphism A B
  id A := ⟨(id, (id, id)), by intro s i; rfl⟩
  comp := fun {A B C} f g => {
    val := (g.stateMap ∘ f.stateMap,
      (g.inputMap ∘ f.inputMap, g.outputMap ∘ f.outputMap))
    property := by
      intro s i
      calc
        _ = (g.stateMap ((B.step (f.stateMap s) (f.inputMap i)).1),
            g.outputMap ((B.step (f.stateMap s) (f.inputMap i)).2)) :=
              g.step_commutes (f.stateMap s) (f.inputMap i)
        _ = (g.stateMap (f.stateMap (A.step s i).1),
            g.outputMap (f.outputMap (A.step s i).2)) := by
              rw [f.step_commutes]
  }
  id_comp f := by
    apply AgentMorphism.ext <;> rfl
  comp_id f := by
    apply AgentMorphism.ext <;> rfl
  assoc f g h := by
    apply AgentMorphism.ext <;> rfl

/-! ## Group actions by full automorphisms of an agent -/

/-- A monoid action that preserves the complete transition pair, including
outputs, determines an endomorphism of the agent in `AgentCategory`. -/
def actionAgentMorphism {A : Agent.{u}} {G : Type*} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input] [MulAction G A.Output]
    (g : G)
    (step_equivariant : ∀ s i,
      A.step (g • s) (g • i) =
        (g • (A.step s i).1, g • (A.step s i).2)) :
    AgentMorphism A A :=
  ⟨(fun s => g • s, (fun i => g • i, fun o => g • o)), step_equivariant⟩

/-- Composing the full agent morphisms for `g` and then `h` gives the
full agent morphism for the product action `h * g`. -/
theorem actionAgentMorphism_mul {A : Agent.{u}} {G : Type*} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input] [MulAction G A.Output]
    (g h : G)
    (step_g : ∀ s i,
      A.step (g • s) (g • i) =
        (g • (A.step s i).1, g • (A.step s i).2))
    (step_h : ∀ s i,
      A.step (h • s) (h • i) =
        (h • (A.step s i).1, h • (A.step s i).2)) :
    ((actionAgentMorphism (A := A) g step_g : A ⟶ A) ≫
      (actionAgentMorphism (A := A) h step_h : A ⟶ A)) =
      (show A ⟶ A from actionAgentMorphism (A := A) (h * g) (by
        intro s i
        calc
          A.step ((h * g) • s) ((h * g) • i) =
              (h • (A.step (g • s) (g • i)).1,
                h • (A.step (g • s) (g • i)).2) := by
                  rw [mul_smul, mul_smul]
                  exact step_h (g • s) (g • i)
          _ = ((h * g) • (A.step s i).1,
                (h * g) • (A.step s i).2) := by
                  rw [step_g]
                  simp [mul_smul])) := by
  apply AgentMorphism.ext
  · funext s
    change h • (g • s) = (h * g) • s
    exact (mul_smul h g s).symm
  · funext i
    change h • (g • i) = (h * g) • i
    exact (mul_smul h g i).symm
  · funext o
    change h • (g • o) = (h * g) • o
    exact (mul_smul h g o).symm

/-- The identity action is the identity agent morphism. -/
theorem actionAgentMorphism_one {A : Agent.{u}} {G : Type*} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input] [MulAction G A.Output] :
    actionAgentMorphism (A := A) (1 : G) (by
      intro s i
      simp) = 𝟙 A := by
  apply AgentMorphism.ext
  · funext s
    change (1 : G) • s = s
    simp
  · funext i
    change (1 : G) • i = i
    simp
  · funext o
    change (1 : G) • o = o
    simp

/-- A group action preserving all three carriers and the complete transition
rule acts on a fixed agent by category isomorphisms. -/
def actionAgentIso {A : Agent.{u}} {G : Type*} [Group G]
    [MulAction G A.State] [MulAction G A.Input] [MulAction G A.Output]
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      A.step (g • s) (g • i) =
        (g • (A.step s i).1, g • (A.step s i).2)) (g : G) :
    A ≅ A where
  hom := actionAgentMorphism (A := A) g (step_equivariant g)
  inv := actionAgentMorphism (A := A) g⁻¹ (step_equivariant g⁻¹)
  hom_inv_id := by
    rw [actionAgentMorphism_mul]
    simp [actionAgentMorphism_one]
  inv_hom_id := by
    rw [actionAgentMorphism_mul]
    simp [actionAgentMorphism_one]

/-- Agent morphisms preserve the state reached by every mapped input trace. -/
theorem AgentMorphism.runInputs_map {A B : Agent.{u}}
    (f : AgentMorphism A B) (s : A.State) (xs : List A.Input) :
    AgentTraceCategory.runInputs B (f.stateMap s) (xs.map f.inputMap) =
      f.stateMap (AgentTraceCategory.runInputs A s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, AgentTraceCategory.runInputs]
      rw [congrArg Prod.fst (f.step_commutes s i)]
      exact ih (A.step s i).1

/-- Agent morphisms preserve emitted logs after mapping each input. -/
theorem AgentMorphism.runExecution_map {A B : Agent.{u}}
    (f : AgentMorphism A B) (s : A.State) (xs : List A.Input) :
    AgentTraceCategory.runExecution B (f.stateMap s) (xs.map f.inputMap) =
      (f.stateMap (AgentTraceCategory.runInputs A s xs),
        (AgentTraceCategory.runExecution A s xs).2.map f.outputMap) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, AgentTraceCategory.runExecution,
        AgentTraceCategory.runInputs]
      have hstate := congrArg Prod.fst (f.step_commutes s i)
      have houtput := congrArg Prod.snd (f.step_commutes s i)
      rw [hstate, houtput]
      rw [ih (A.step s i).1]

/-- A transition-preserving monoid action transports the full execution:
the terminal state and the emitted output log both transform pointwise. -/
theorem actionAgentMorphism_runExecution_map {A : Agent.{u}} {G : Type*}
    [Monoid G] [MulAction G A.State] [MulAction G A.Input]
    [MulAction G A.Output] (g : G)
    (step_equivariant : ∀ s i,
      A.step (g • s) (g • i) =
        (g • (A.step s i).1, g • (A.step s i).2))
    (s : A.State) (xs : List A.Input) :
    AgentTraceCategory.runExecution A (g • s) (xs.map (fun i => g • i)) =
      (g • AgentTraceCategory.runInputs A s xs,
        (AgentTraceCategory.runExecution A s xs).2.map (fun o => g • o)) := by
  simpa [actionAgentMorphism, AgentMorphism.stateMap,
    AgentMorphism.inputMap, AgentMorphism.outputMap] using
    (AgentMorphism.runExecution_map
      (actionAgentMorphism (A := A) g step_equivariant) s xs)

end SelfReference.AgentCategory
