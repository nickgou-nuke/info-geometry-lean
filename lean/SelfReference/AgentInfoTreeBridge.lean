/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.TacticMorphism
import DAG.LambdaReductionPreorder
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# InfoTree tactic morphisms as agent executions

`DAG.extractMorphisms` emits `DAG.TacticMorphism` records containing the
pretty-printed goals before and after a tactic. This owner gives those records
an explicit transition-system interpretation. A record advances exactly
when its stored pre-state matches the current goal state; otherwise the state
is retained. A valid path therefore carries the state-matching evidence that
the serialized records alone do not provide.
-/

namespace SelfReference.AgentInfoTreeBridge

open SelfReference.AgentTraceCategory
open InfoGeometry.Canonical.LambdaCausalNetNegativeGrammarBridge

/-- The deterministic agent whose events are extracted tactic morphisms. -/
def tacticMorphismAgent : Agent where
  State := Array String
  Input := DAG.TacticMorphism
  Output := DAG.TacticMorphism
  step := fun state event =>
    if event.beforeState = state then (event.afterState, event)
    else (state, event)

/-- A proof-relevant path through extracted tactic records. Each event must
start at the state reached by its predecessor. -/
def TacticMorphismPath (state : Array String) :
    List DAG.TacticMorphism → Array String → Prop
  | [], target => target = state
  | event :: events, target =>
      event.beforeState = state ∧ TacticMorphismPath event.afterState events target

/-- Executable coherence check for a list of serialized InfoTree events. -/
def validatesPathFrom (state : Array String) :
    List DAG.TacticMorphism → Bool
  | [] => true
  | event :: events =>
      decide (event.beforeState = state) &&
        validatesPathFrom event.afterState events

/-- The proof-relevant path criterion is decidable by the executable
pre-state validator. -/
theorem validatesPathFrom_iff {state : Array String}
    {events : List DAG.TacticMorphism} :
    validatesPathFrom state events = true ↔
      ∃ target, TacticMorphismPath state events target := by
  constructor
  · intro h
    induction events generalizing state with
    | nil => exact ⟨state, rfl⟩
    | cons event events ih =>
        simp only [validatesPathFrom, Bool.and_eq_true] at h
        have hbefore : event.beforeState = state := of_decide_eq_true h.1
        obtain ⟨target, htail⟩ := ih (state := event.afterState) h.2
        exact ⟨target, hbefore, htail⟩
  · intro path
    obtain ⟨target, path⟩ := path
    induction events generalizing state with
    | nil =>
        cases path
        rfl
    | cons event events ih =>
        rcases path with ⟨startsHere, tail⟩
        simp [validatesPathFrom, startsHere, ih tail]

/-- Validate the array representation returned by `DAG.extractMorphisms`. -/
def validatesExtracted (state : Array String)
    (events : Array DAG.TacticMorphism) : Bool :=
  validatesPathFrom state events.toList

/-- A successful check on extracted InfoTree data yields a path object with
the exact terminal state inferred from the final event. -/
theorem extractedPath_of_validates (state : Array String)
    (events : Array DAG.TacticMorphism)
    (h : validatesExtracted state events = true) :
    ∃ target, TacticMorphismPath state events.toList target := by
  apply validatesPathFrom_iff.mp
  simpa [validatesExtracted] using h

/-- A consistent extracted record produces its recorded post-tactic goals. -/
theorem step_state_eq_after (event : DAG.TacticMorphism) :
    (tacticMorphismAgent.step event.beforeState event).1 = event.afterState := by
  simp [tacticMorphismAgent]

/-- The event itself is retained as output, so the state transition does not
discard tactic syntax or either serialized goal snapshot. -/
theorem step_output_eq_event (state : Array String)
    (event : DAG.TacticMorphism) :
    (tacticMorphismAgent.step state event).2 = event := by
  by_cases h : event.beforeState = state <;>
    simp [tacticMorphismAgent, h]

/-- Every state-consistent InfoTree path is exactly an execution trace of the
agent, with final state equal to the last recorded post-tactic goals. -/
theorem path_runInputs {state target : Array String}
    {events : List DAG.TacticMorphism}
    (path : TacticMorphismPath state events target) :
    runInputs tacticMorphismAgent state events = target := by
  induction events generalizing state with
  | nil => exact path.symm
  | cons event events ih =>
      rcases path with ⟨startsHere, tail⟩
      change runInputs tacticMorphismAgent
        (tacticMorphismAgent.step state event).1 events = target
      rw [show (tacticMorphismAgent.step state event).1 = event.afterState by
        simp [tacticMorphismAgent, startsHere]]
      exact ih tail

/-- Concatenation of valid InfoTree paths agrees with composition in the
agent trace category. -/
theorem path_append {state middle target : Array String}
    {first second : List DAG.TacticMorphism}
    (hfirst : TacticMorphismPath state first middle)
    (hsecond : TacticMorphismPath middle second target) :
    TacticMorphismPath state (first ++ second) target := by
  induction first generalizing state with
  | nil =>
      cases hfirst
      exact hsecond
  | cons event rest ih =>
      rcases hfirst with ⟨startsHere, tail⟩
      exact ⟨startsHere, ih tail⟩

/-- Execution returns both the final goal state and the original ordered
event log, matching `DAG.extractMorphisms`' proof-state payload. -/
theorem path_runExecution {state target : Array String}
    {events : List DAG.TacticMorphism}
    (path : TacticMorphismPath state events target) :
    runExecution tacticMorphismAgent state events = (target, events) := by
  induction events generalizing state with
  | nil =>
      cases path
      rfl
  | cons event rest ih =>
      rcases path with ⟨startsHere, tail⟩
      have hstep : tacticMorphismAgent.step state event =
          (event.afterState, event) := by
        simp [tacticMorphismAgent, startsHere]
      simp only [runExecution, hstep, ih tail]
      rfl

/-- If an interpretation of goal snapshots maps each state-consistent
InfoTree event to beta reachability, then every valid extracted tactic path
maps to beta reachability between its endpoint terms. This is conditional on
the interpretation law; pretty-printed snapshots alone are not lambda terms. -/
theorem path_encodes_to_betaStar {state target : Array String}
    {events : List DAG.TacticMorphism}
    (encode : Array String → LambdaTerm)
    (mapsEvent : ∀ (source : Array String) (event : DAG.TacticMorphism),
      event.beforeState = source →
      LambdaTerm.BetaStar (encode source) (encode event.afterState))
    (path : TacticMorphismPath state events target) :
    LambdaTerm.BetaStar (encode state) (encode target) := by
  induction events generalizing state with
  | nil =>
      cases path
      exact LambdaTerm.betaStar_refl _
  | cons event rest ih =>
      rcases path with ⟨startsHere, tail⟩
      exact LambdaTerm.betaStar_trans (mapsEvent state event startsHere) (ih tail)

end SelfReference.AgentInfoTreeBridge
