/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.FreeMonoid.Basic
import SelfReference.Core

set_option autoImplicit false

/-!
# Agent execution traces as a category

Objects are states of a deterministic `SelfReference.Agent`. A morphism is a
finite input trace together with a proof that executing it reaches the target
state. Composition concatenates traces. A state predicate preserved by every
single transition induces a functor to `TypeCat`; on each object it returns the
type of proofs of the predicate. This is a precise Curry–Howard interpretation
of validated transitions, rather than an identification of a declaration DAG
with a proof category.
-/

namespace SelfReference.AgentTraceCategory

open CategoryTheory

universe u v

variable (A : Agent.{u})

/-- The final state reached by applying a finite list of inputs in order. -/
def runInputs (s : A.State) : List A.Input → A.State
  | [] => s
  | i :: is => runInputs (A.step s i).1 is

/-- Full operational semantics of a trace: its final state and the outputs
emitted at each input, in execution order. -/
def runExecution (s : A.State) : List A.Input → A.State × List A.Output
  | [] => (s, [])
  | i :: is =>
      let (next, output) := A.step s i
      let (final, outputs) := runExecution next is
      (final, output :: outputs)

theorem runExecution_state (s : A.State) (xs : List A.Input) :
    (runExecution A s xs).1 = runInputs A s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (A.step s i).1

theorem runInputs_append (s : A.State) (xs ys : List A.Input) :
    runInputs A s (xs ++ ys) = runInputs A (runInputs A s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (A.step s i).1

/-- A fixed input trace acts on every initial state by its actual execution
map. -/
def traceStateEndomorphism (xs : FreeMonoid A.Input) : Function.End A.State :=
  fun s => runInputs A s xs.toList

/-- Appending traces composes their state endomorphisms in execution order.
Since `Function.End` multiplies by `f * g = f ∘ g`, the later trace occurs on
the left. -/
theorem traceStateEndomorphism_append (xs ys : FreeMonoid A.Input) :
    traceStateEndomorphism A (xs * ys) =
      traceStateEndomorphism A ys * traceStateEndomorphism A xs := by
  funext s
  change runInputs A s (xs.toList ++ ys.toList) =
    runInputs A (runInputs A s xs.toList) ys.toList
  rw [runInputs_append]

/-- The trace monoid represents on the state space by endomorphisms. The
opposite monoid records the chronological convention: list append executes
the left trace first, then the right trace. No invertibility or faithfulness
of these state updates is assumed. -/
def traceStateEndomorphismRepresentation :
    FreeMonoid A.Input →* (Function.End A.State)ᵐᵒᵖ where
  toFun xs := MulOpposite.op (traceStateEndomorphism A xs)
  map_one' := by
    change MulOpposite.op (traceStateEndomorphism A 1) =
      (1 : (Function.End A.State)ᵐᵒᵖ)
    apply congrArg MulOpposite.op
    funext s
    rfl
  map_mul' xs ys := by
    exact (congrArg MulOpposite.op (traceStateEndomorphism_append A xs ys)).trans
      (MulOpposite.op_mul (traceStateEndomorphism A ys)
        (traceStateEndomorphism A xs))

@[simp] theorem traceStateEndomorphismRepresentation_unop_apply
    (xs : FreeMonoid A.Input) (s : A.State) :
    (MulOpposite.unop (traceStateEndomorphismRepresentation A xs)) s =
      runInputs A s xs.toList := rfl

/-- Equality in the endomorphism representation is exactly equality of the
observable final-state maps. In particular, this representation is faithful
precisely when no distinct input traces act identically on every state. -/
theorem traceStateEndomorphismRepresentation_eq_iff
    (xs ys : FreeMonoid A.Input) :
    traceStateEndomorphismRepresentation A xs =
        traceStateEndomorphismRepresentation A ys ↔
      ∀ s : A.State, runInputs A s xs.toList = runInputs A s ys.toList := by
  constructor
  · intro h s
    have h' := congrArg
      (fun f : (Function.End A.State)ᵐᵒᵖ => (MulOpposite.unop f) s) h
    simpa [traceStateEndomorphismRepresentation, traceStateEndomorphism] using h'
  · intro h
    change MulOpposite.op (traceStateEndomorphism A xs) =
      MulOpposite.op (traceStateEndomorphism A ys)
    exact congrArg (MulOpposite.op) (funext h)

/-- If a monoid acts on states and inputs and commutes with each primitive
transition, it commutes with execution of every finite input trace. -/
theorem runInputs_equivariant {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input]
    (g : G) (s : A.State) (xs : List A.Input)
    (step_equivariant : ∀ s i,
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    runInputs A (g • s) (xs.map (fun i => g • i)) =
      g • runInputs A s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, runInputs]
      rw [step_equivariant]
      exact ih (A.step s i).1

/-- A state/input map that intertwines primitive state transitions also
intertwines execution of every finite trace. Output preservation is not
required here because the trace category records endpoints, not output logs. -/
theorem runInputs_map {B : Agent.{v}} (stateMap : A.State → B.State)
    (inputMap : A.Input → B.Input) (s : A.State) (xs : List A.Input)
    (step_compatible : ∀ s i,
      (B.step (stateMap s) (inputMap i)).1 = stateMap (A.step s i).1) :
    runInputs B (stateMap s) (xs.map inputMap) =
      stateMap (runInputs A s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.map_cons, runInputs]
      rw [step_compatible]
      exact ih (A.step s i).1

/-- Execution of a concatenated trace is execution of the first trace followed
by execution of the second; the observable output logs concatenate in order. -/
theorem runExecution_append (s : A.State) (xs ys : List A.Input) :
    runExecution A s (xs ++ ys) =
      let first := runExecution A s xs
      let second := runExecution A first.1 ys
      (second.1, first.2 ++ second.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      simp only [List.cons_append, runExecution]
      rw [ih]

instance : Category A.State where
  Hom s t := {xs : List A.Input // runInputs A s xs = t}
  id s := ⟨[], rfl⟩
  comp f g := ⟨f.1 ++ g.1, by
    rw [runInputs_append, f.2, g.2]
  ⟩
  id_comp f := by
    apply Subtype.ext
    exact List.nil_append f.1
  comp_id f := by
    apply Subtype.ext
    exact List.append_nil f.1
  assoc f g h := by
    apply Subtype.ext
    exact List.append_assoc f.1 g.1 h.1

/-- An equivariant monoid action induces an endofunctor on the execution
category: states are acted on, while each trace input is acted on pointwise.
The transition-equivariance hypothesis is precisely what makes the mapped
trace land at the acted-on target. -/
def symmetryFunctor {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ s i,
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    A.State ⥤ A.State where
  obj s := g • s
  map {s t} f := ⟨f.1.map (fun i => g • i), by
    calc
      runInputs A (g • s) (f.1.map (fun i => g • i))
          = g • runInputs A s f.1 :=
              runInputs_equivariant A g s f.1 step_equivariant
      _ = g • t := congrArg (fun x => g • x) f.2
  ⟩
  map_id s := by
    apply Subtype.ext
    rfl
  map_comp f h := by
    apply Subtype.ext
    change List.map (fun i => g • i) (f.1 ++ h.1) =
      List.map (fun i => g • i) f.1 ++ List.map (fun i => g • i) h.1
    rw [List.map_append]

/-- Composing two equivariant one-step symmetries gives the equivariance law
for the product action, with the outer symmetry acting last. -/
theorem step_equivariant_mul {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input]
    (g h : G)
    (step_g : ∀ s i, (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (step_h : ∀ s i, (A.step (h • s) (h • i)).1 = h • (A.step s i).1) :
    ∀ s i, (A.step ((h * g) • s) ((h * g) • i)).1 =
      (h * g) • (A.step s i).1 := by
  intro s i
  calc
    (A.step ((h * g) • s) ((h * g) • i)).1 =
        h • (A.step (g • s) (g • i)).1 := by
          rw [mul_smul, mul_smul]
          exact step_h (g • s) (g • i)
    _ = h • (g • (A.step s i).1) := by rw [step_g]
    _ = (h * g) • (A.step s i).1 := by rw [mul_smul]

/-- Pointwise action on a finite trace respects multiplication in the acting
monoid. -/
theorem mapInputs_mul {G : Type v} [Monoid G]
    [MulAction G A.Input] (g h : G) (xs : List A.Input) :
    List.map (fun i => h • i) (List.map (fun i => g • i) xs) =
      List.map (fun i => (h * g) • i) xs := by
  rw [List.map_map]
  congr 1
  funext i
  exact (mul_smul h g i).symm

/-- Composing symmetry endofunctors agrees with the product action.  The
rightmost functor acts first, matching the convention `(h * g) • x`. -/
theorem symmetryFunctor_mul {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input]
    (g h : G)
    (step_g : ∀ s i, (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (step_h : ∀ s i, (A.step (h • s) (h • i)).1 = h • (A.step s i).1) :
    symmetryFunctor A (h * g) (step_equivariant_mul A g h step_g step_h) =
      symmetryFunctor A g step_g ⋙ symmetryFunctor A h step_h := by
  fapply Functor.hext
  · intro s
    simp [symmetryFunctor, mul_smul]
  · intro s t f
    have hs : (h * g) • s = h • (g • s) := mul_smul h g s
    have ht : (h * g) • t = h • (g • t) := mul_smul h g t
    simp only [Functor.comp_map, symmetryFunctor]
    apply (Subtype.heq_iff_coe_eq (fun xs => by
      rw [hs, ht])).2
    dsimp [CategoryTheory.Functor.comp, symmetryFunctor]
    exact (mapInputs_mul A g h f.1).symm

/-- The identity group action induces the identity endofunctor. -/
theorem symmetryFunctor_one {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input] :
    symmetryFunctor A (1 : G) (by intro s i; simp) = 𝟭 A.State := by
  fapply Functor.hext
  · intro s
    simp [symmetryFunctor]
  · intro s t f
    apply (Subtype.heq_iff_coe_eq (fun xs => by
      change (runInputs A ((1 : G) • s) xs = (1 : G) • t) ↔
        (runInputs A s xs = t)
      simp)).2
    dsimp [CategoryTheory.Functor.comp, symmetryFunctor]
    simp

/-- The product symmetry commutes with execution of every finite input trace;
this follows by lifting the composed one-step law to traces. -/
theorem runInputs_equivariant_mul {G : Type v} [Monoid G]
    [MulAction G A.State] [MulAction G A.Input]
    (g h : G) (s : A.State) (xs : List A.Input)
    (step_g : ∀ s i, (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (step_h : ∀ s i, (A.step (h • s) (h • i)).1 = h • (A.step s i).1) :
    runInputs A ((h * g) • s) (xs.map (fun i => (h * g) • i)) =
      (h * g) • runInputs A s xs :=
  runInputs_equivariant A (h * g) s xs
    (step_equivariant_mul A g h step_g step_h)

/-- A transition-compatible map of agents induces a functor between their
execution-trace categories. This is the general map-of-systems form of the
symmetry endofunctor above. -/
def traceMapFunctor {B : Agent.{v}} (stateMap : A.State → B.State)
    (inputMap : A.Input → B.Input)
    (step_compatible : ∀ s i,
      (B.step (stateMap s) (inputMap i)).1 = stateMap (A.step s i).1) :
    A.State ⥤ B.State where
  obj := stateMap
  map {s t} f := ⟨f.1.map inputMap, by
    calc
      runInputs B (stateMap s) (f.1.map inputMap)
          = stateMap (runInputs A s f.1) :=
              runInputs_map A stateMap inputMap s f.1 step_compatible
      _ = stateMap t := congrArg stateMap f.2
  ⟩
  map_id s := by
    apply Subtype.ext
    rfl
  map_comp f h := by
    apply Subtype.ext
    change List.map inputMap (f.1 ++ h.1) =
      List.map inputMap f.1 ++ List.map inputMap h.1
    rw [List.map_append]

/-- The morphism corresponding to one actual agent transition. -/
def inputStep (s : A.State) (i : A.Input) : A.State :=
  (A.step s i).1

def inputStepHom (s : A.State) (i : A.Input) :
    s ⟶ inputStep A s i := ⟨[i], by simp [inputStep, runInputs]⟩

/-- The arrow realized by a finite input list, constructed as the ordered
composite of its one-step arrows. -/
def traceHomOfInputs (s : A.State) :
    (xs : List A.Input) → s ⟶ runInputs A s xs
  | [] => 𝟙 s
  | i :: xs => inputStepHom A s i ≫
      traceHomOfInputs (inputStep A s i) xs

/-- The recursive categorical composite records exactly the input list from
which it was built. -/
theorem traceHomOfInputs_inputs (s : A.State) (xs : List A.Input) :
    (traceHomOfInputs A s xs).1 = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      change [i] ++
        (traceHomOfInputs A (inputStep A s i) xs).1 = i :: xs
      rw [ih]
      rfl

/-- Every input step preserves `Task` if the corresponding transition law does. -/
theorem task_preserved_by_trace
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1) :
    ∀ (s : A.State) (xs : List A.Input), Task s → Task (runInputs A s xs) := by
  intro s xs
  induction xs generalizing s with
  | nil => intro hs; exact hs
  | cons i xs ih =>
      intro hs
      apply ih
      exact preservesStep s i hs

/-- The Curry–Howard action of a trace: a proof of the source invariant is
transported to a proof of the target invariant. -/
theorem mapTaskProof
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1)
    {s t : A.State} (f : s ⟶ t) : Task s → Task t := by
  intro hs
  exact f.2 ▸ task_preserved_by_trace A Task preservesStep s f.1 hs

/-- A transition-preserved proposition defines a functor from agent traces to
types of proofs. The functor laws are actual equalities of Lean morphisms. -/
def taskFunctor
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1) :
    A.State ⥤ Type where
  obj s := PLift (Task s)
  map f := TypeCat.ofHom (fun hs => ⟨mapTaskProof A Task preservesStep f hs.down⟩)
  map_id s := by
    ext hs
    exact Subsingleton.elim _ _
  map_comp f g := by
    ext hs
    exact Subsingleton.elim _ _

/-- On a one-step trace, the functor acts by the given transition-preservation
law. Thus the proof-level semantics agrees with the agent's primitive step. -/
theorem taskFunctor_maps_single_step
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1)
    (s : A.State) (i : A.Input) (hs : Task s) :
    ((taskFunctor A Task preservesStep).map (inputStepHom A s i)) (PLift.up hs) =
      PLift.up (preservesStep s i hs) := by
  apply congrArg PLift.up
  exact Subsingleton.elim _ _

/-- A pointwise implication between two step-preserved invariants induces a
natural transformation between their Curry–Howard proof functors. -/
def taskNaturalTransformation
    (Task₁ Task₂ : A.State → Prop)
    (preserves₁ : ∀ s i, Task₁ s → Task₁ (A.step s i).1)
    (preserves₂ : ∀ s i, Task₂ s → Task₂ (A.step s i).1)
    (entails : ∀ s, Task₁ s → Task₂ s) :
    taskFunctor A Task₁ preserves₁ ⟶ taskFunctor A Task₂ preserves₂ where
  app s := TypeCat.ofHom (fun hs => ⟨entails s hs.down⟩)
  naturality := by
    intro X Y f
    ext hs
    apply congrArg PLift.up
    exact Subsingleton.elim _ _

end SelfReference.AgentTraceCategory
