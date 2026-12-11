/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentTraceCategory
import SelfReference.AgentMemoryTopology
import DAG.LambdaReduction
import DAG.LambdaReductionPreorder

set_option autoImplicit false

/-!
# Proof-carrying beta reduction as an agent

This owner instantiates the agent/trace/Curry–Howard interfaces with the
repository's de Bruijn beta-reduction relation. Inputs carry an actual
one-step reduction witness. Consequently, the transition-to-reduction map is
proved directly; no external state encoding or preservation hypothesis is
needed. Inputs whose recorded source differs from the current state are
defined to leave the state unchanged, so the transition remains total.
The Curry–Howard component is a Lean proof that a term is reachable from a
fixed root; this does not identify untyped lambda terms with propositions or
assert a typing judgment or normalization theorem.
-/

namespace SelfReference.AgentLambdaReduction

open SelfReference.AgentTraceCategory
open CategoryTheory
open InfoGeometry.Canonical.LambdaCausalNetNegativeGrammarBridge
open InfoGeometry.Canonical.LambdaCausalNetNegativeGrammarBridge.LambdaTerm
open SelfReference.AgentMemoryTopology

namespace BetaAgent

noncomputable instance : DecidableEq LambdaTerm := Classical.decEq _

/-- Dedicated state wrapper prevents the beta preorder's category instance on
lambda terms from competing with the agent trace category instance. -/
abbrev BetaState := Unit × LambdaTerm

/-- A beta edge stores its two endpoints and a proof that it is one
computational beta step. -/
abbrev BetaEdge := {p : LambdaTerm × LambdaTerm // BetaStepExists p.1 p.2}

/-- Package a primitive beta-reduction proof as an agent input. -/
def inputOfBetaStep {source target : LambdaTerm}
    (step : BetaStep source target) : BetaEdge :=
  ⟨(source, target), ⟨step⟩⟩

/-- The deterministic agent whose inputs are proof-carrying beta edges.
An edge is applied exactly when its source is the current state. -/
noncomputable def betaReductionAgent : SelfReference.Agent where
  State := BetaState
  Input := BetaEdge
  Output := Unit
  step state edge :=
    (if state.2 = edge.1.1 then ((), edge.1.2) else state, ())

noncomputable local instance : Category BetaState :=
  SelfReference.AgentTraceCategory.instCategoryState betaReductionAgent

/-- Every beta-step input realizes its specified target when run at its source. -/
theorem step_inputOfBetaStep {source target : LambdaTerm}
    (step : BetaStep source target) :
    (betaReductionAgent.step (((), source) : BetaState) (inputOfBetaStep step)).1 =
      ((), target) := by
  simp [betaReductionAgent, inputOfBetaStep]

/-- Each primitive beta reduction is represented by a one-input arrow in the
agent execution category. -/
noncomputable def traceOfBetaStep {source target : LambdaTerm}
    (step : BetaStep source target) : (((), source) : BetaState) ⟶ ((), target) :=
  ⟨[inputOfBetaStep step], by
    simp [runInputs, betaReductionAgent, inputOfBetaStep]⟩

/-- Every primitive transition of the beta-reduction agent is a beta-star
arrow, including the identity transition on a mismatched input. -/
theorem step_is_betaStar (state : BetaState) (edge : BetaEdge) :
    BetaStar state.2 (betaReductionAgent.step state edge).1.2 := by
  dsimp [betaReductionAgent]
  by_cases h : state.2 = edge.1.1
  · simp only [h, ↓reduceIte]
    rcases edge.2 with ⟨hstep⟩
    exact betaStep_to_betaStar hstep
  · simp only [h, ↓reduceIte]
    exact betaStar_refl state.2

/-- Running any finite input list in the beta agent gives a beta-reduction
path from the initial term to the final term. -/
theorem runInputs_is_betaStar (state : BetaState)
    (inputs : List BetaEdge) :
    BetaStar state.2 (runInputs betaReductionAgent state inputs).2 := by
  induction inputs generalizing state with
  | nil => exact betaStar_refl state.2
  | cons edge rest ih =>
      exact betaStar_trans (step_is_betaStar state edge)
        (ih (betaReductionAgent.step state edge).1)

/-- The execution category of the beta agent maps to the beta-reduction
preorder by forgetting the dedicated state wrapper. Trace arrows are sent to the
beta-star proof obtained from their execution trace. -/
noncomputable def traceFunctor : betaReductionAgent.State ⥤ LambdaTerm :=
  { obj := fun (state : BetaState) => state.2
    map := fun {s t : BetaState} f => homOfLE (by
      change BetaStar s.2 t.2
      rw [← f.2]
      exact runInputs_is_betaStar s f.1)
    map_id := by intro state; exact Subsingleton.elim _ _
    map_comp := by intro a b c f g; exact Subsingleton.elim _ _ }

/-- The trace functor sends the canonical one-input trace back to the beta
arrow that generated it. -/
theorem traceFunctor_maps_betaStep {source target : LambdaTerm}
    (step : BetaStep source target) :
    traceFunctor.map (traceOfBetaStep step) =
      homOfLE (betaStep_to_betaStar step) :=
  Subsingleton.elim _ _

/-- Beta-star reachability agrees exactly with existence of an execution arrow
in the proof-carrying beta agent. -/
theorem betaStar_iff_trace_nonempty (source target : LambdaTerm) :
    BetaStar source target ↔
      ∃ inputs : List BetaEdge,
        runInputs betaReductionAgent ((), source) inputs = ((), target) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail hpath hstep ih =>
        rcases ih with ⟨inputs, hinputs⟩
        rcases hstep with ⟨step⟩
        refine ⟨inputs ++ [inputOfBetaStep step], ?_⟩
        have happ :
            runInputs betaReductionAgent ((), source) (inputs ++ [inputOfBetaStep step]) =
              runInputs betaReductionAgent (runInputs betaReductionAgent ((), source) inputs)
                [inputOfBetaStep step] :=
          runInputs_append (A := betaReductionAgent)
            (s := (((), source) : betaReductionAgent.State))
            (xs := inputs) (ys := [inputOfBetaStep step])
        rw [happ, hinputs]
        simp [runInputs, betaReductionAgent, inputOfBetaStep]
  · rintro ⟨inputs, hinputs⟩
    have h := runInputs_is_betaStar (((), source) : BetaState) inputs
    rw [hinputs] at h
    simpa using h

/-- Forgetting the beta-state wrapper is continuous from beta-agent execution
reachability to the Alexandrov topology of beta reduction. -/
theorem continuous_forgetState :
    @Continuous BetaState LambdaTerm
      (reachabilityTopology betaReductionAgent)
      LambdaTerm.betaAlexandrovTopology (fun state => state.2) :=
  continuous_traceEncoding betaReductionAgent (fun (state : BetaState) => state.2)
    (fun s e => step_is_betaStar s e)

/-- The same continuous map as a morphism in `TopCat`. -/
noncomputable def topologicalForgetMap :
    stateSpace betaReductionAgent ⟶ betaReductionSpace :=
  traceEncodingTopologicalMap betaReductionAgent (fun (state : BetaState) => state.2)
    (fun s e => step_is_betaStar s e)

/-- The Curry–Howard invariant `BetaStar root` is preserved by each
proof-carrying transition. -/
theorem reachableFromRoot_preserved (root : LambdaTerm)
    (state : BetaState)
    (edge : BetaEdge) (h : BetaStar root state.2) :
    BetaStar root (betaReductionAgent.step state edge).1.2 :=
  betaStar_trans h (step_is_betaStar state edge)

/-- A single functor carries both the proof object that the current state is
reachable from `root` and the state's concrete beta-reduction semantics. -/
noncomputable def proofAndReductionFunctor (root : LambdaTerm) :
    betaReductionAgent.State ⥤ Type × LambdaTerm where
  obj (state : BetaState) := ((taskFunctor (A := betaReductionAgent)
    (fun (state : BetaState) => BetaStar root state.2)
    (fun s e h => reachableFromRoot_preserved root s e h)).obj state, state.2)
  map f := ((taskFunctor (A := betaReductionAgent)
    (fun (state : BetaState) => BetaStar root state.2)
    (fun s e h => reachableFromRoot_preserved root s e h)).map f, traceFunctor.map f)
  map_id state := by
    apply Prod.ext
    · exact (taskFunctor (A := betaReductionAgent)
        (fun (state : BetaState) => BetaStar root state.2)
        (fun s e h => reachableFromRoot_preserved root s e h)).map_id state
    · exact traceFunctor.map_id state
  map_comp f g := by
    apply Prod.ext
    · exact (taskFunctor (A := betaReductionAgent)
        (fun (state : BetaState) => BetaStar root state.2)
        (fun s e h => reachableFromRoot_preserved root s e h)).map_comp f g
    · exact traceFunctor.map_comp f g

end BetaAgent

end SelfReference.AgentLambdaReduction
