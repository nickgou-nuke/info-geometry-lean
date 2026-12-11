/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.W.Basic
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# Intrinsically typed lambda reduction for proof-carrying agents

The untyped de Bruijn reduction agent is useful for execution traces, but its
reachability proofs are not typing judgments. This owner gives the simply typed
lambda calculus its own context-indexed syntax. Variables carry membership in a
type context, abstraction extends that context, application checks an arrow
domain, and substitution is a typed operation. Consequently beta reduction
preserves context and result type by construction rather than by an assumed
preservation field.
-/

namespace SelfReference.AgentTypedLambdaReduction

open Classical

/-- Simple types encoded over `WType`: `true` is `ground`, `false` has two `Ty`
children representing `arrow a b`. -/
private abbrev Ty := WType (fun b : Bool => cond b Empty Bool)

private def tyGround : Ty := WType.mk true Empty.elim
private def tyArrow (a b : Ty) : Ty := WType.mk false (fun c : Bool => cond c a b)

/-- A de Bruijn variable whose type occurs in its typing context. -/
private abbrev Var (Γ : List Ty) (α : Ty) := { n : ℕ // Γ[n]? = some α }

private def varHere {α : Ty} {Γ : List Ty} : Var (α :: Γ) α := ⟨0, rfl⟩
private def varThere {α β : Ty} {Γ : List Ty} (x : Var Γ α) : Var (β :: Γ) α :=
  ⟨x.1 + 1, x.2⟩

/-- Raw untyped lambda terms encoded over `WType`:
- `.inl n` (`Empty` children): de Bruijn variable `n`,
- `.inr (.inl α)` (`Unit` child): `lam` binding `α`,
- `.inr (.inr ())` (`Bool` children): `app` of `true` (fn) to `false` (arg). -/
private abbrev RawTerm :=
  WType (fun tag : ℕ ⊕ Ty ⊕ Unit =>
    match tag with
    | .inl _ => Empty
    | .inr (.inl _) => Unit
    | .inr (.inr _) => Bool)

private def rawVar (n : ℕ) : RawTerm := WType.mk (.inl n) Empty.elim
private def rawLam (α : Ty) (body : RawTerm) : RawTerm :=
  WType.mk (.inr (.inl α)) (fun _ => body)
private def rawApp (f a : RawTerm) : RawTerm :=
  WType.mk (.inr (.inr ())) (fun c : Bool => cond c f a)

private noncomputable def rawInfer (Γ : List Ty) : RawTerm → Option Ty
  | WType.mk tag children =>
      match tag with
      | .inl n => Γ[n]?
      | .inr (.inl α) => (rawInfer (α :: Γ) (children ())).map (tyArrow α)
      | .inr (.inr ()) =>
          match rawInfer Γ (children true), rawInfer Γ (children false) with
          | some (WType.mk false ab), some a =>
              if ab true = a then some (ab false) else none
          | _, _ => none

/-- Intrinsically typed simply typed lambda terms (represented via `RawTerm` and
certified typing derivation `rawInfer`). -/
abbrev Term (Γ : List Ty) (α : Ty) := { t : RawTerm // rawInfer Γ t = some α }

private def liftRenaming (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

private def rawRename (ρ : ℕ → ℕ) : RawTerm → RawTerm
  | WType.mk (.inl n) _ => rawVar (ρ n)
  | WType.mk (.inr (.inl α)) children => rawLam α (rawRename (liftRenaming ρ) (children ()))
  | WType.mk (.inr (.inr ())) children =>
      rawApp (rawRename ρ (children true)) (rawRename ρ (children false))

private def rawWeaken : RawTerm → RawTerm := rawRename (· + 1)

private def rawLiftSubst (σ : ℕ → RawTerm) : ℕ → RawTerm
  | 0 => rawVar 0
  | n + 1 => rawWeaken (σ n)

private def rawSubstitute (σ : ℕ → RawTerm) : RawTerm → RawTerm
  | WType.mk (.inl n) _ => σ n
  | WType.mk (.inr (.inl α)) children =>
      rawLam α (rawSubstitute (rawLiftSubst σ) (children ()))
  | WType.mk (.inr (.inr ())) children =>
      rawApp (rawSubstitute σ (children true)) (rawSubstitute σ (children false))

private def rawBetaSubstitution (argument : RawTerm) : ℕ → RawTerm
  | 0 => argument
  | n + 1 => rawVar n

private def rawStep : RawTerm → RawTerm → Prop
  | WType.mk (.inl _) _, _ => False
  | WType.mk (.inr (.inl α)) children, u =>
      ∃ body', u = rawLam α body' ∧ rawStep (children ()) body'
  | WType.mk (.inr (.inr ())) children, u =>
      (∃ α body, children true = rawLam α body ∧
          u = rawSubstitute (rawBetaSubstitution (children false)) body) ∨
      (∃ f', u = rawApp f' (children false) ∧ rawStep (children true) f') ∨
      (∃ a', u = rawApp (children true) a' ∧ rawStep (children false) a')

/-- One full-context beta step at a fixed context and result type. -/
def BetaStep {Γ : List Ty} {α : Ty} (t u : Term Γ α) : Prop :=
  rawStep t.1 u.1

/-- Reflexive-transitive beta reduction within one context and result type. -/
abbrev BetaStar {Γ : List Ty} {α : Ty} (t u : Term Γ α) : Prop :=
  Relation.ReflTransGen (fun x y : Term Γ α => Nonempty (BetaStep x y)) t u

/-- The typed identity function. -/
noncomputable def identity (Γ : List Ty) (α : Ty) : Term Γ (tyArrow α α) :=
  ⟨rawLam α (rawVar 0), by simp [rawInfer, rawLam, rawVar]⟩

private noncomputable def termApp {Γ : List Ty} {α β : Ty}
    (f : Term Γ (tyArrow α β)) (a : Term Γ α) : Term Γ β :=
  ⟨rawApp f.1 a.1, by
    simp [rawInfer, rawApp, f.2, a.2, tyArrow]⟩

/-- A beta-redex for the typed identity contracts to its argument. -/
theorem identity_beta {Γ : List Ty} {α : Ty} (argument : Term Γ α) :
    BetaStep (termApp (identity Γ α) argument) argument := by
  refine Or.inl ⟨α, rawVar 0, rfl, ?_⟩
  rfl

/-!
## Typed reductions as agent traces and Curry–Howard reachability

The result type `α` is an intuitionistic proposition and a closed term of type
`α` is a proof of it in the implication fragment. The agent below fixes both
the assumption context and result type, so every accepted input is a typed beta
step.
-/

namespace TypedAgent

open CategoryTheory
open SelfReference.AgentTraceCategory

variable (Γ : List Ty) (α : Ty)

/-- A typed beta edge stores its endpoints and the actual reduction proof. -/
abbrev BetaEdge (Γ : List Ty) (α : Ty) :=
  {p : Term Γ α × Term Γ α // Nonempty (BetaStep p.1 p.2)}

/-- Package a primitive typed beta reduction as an agent input. -/
def inputOfBetaStep {source target : Term Γ α}
    (step : BetaStep source target) : BetaEdge Γ α :=
  ⟨(source, target), ⟨step⟩⟩

noncomputable instance : DecidableEq (Term Γ α) := Classical.decEq _

/-- The typed beta agent advances exactly when the edge source matches its
current term; a stale edge leaves the term unchanged. -/
noncomputable def betaAgent : SelfReference.Agent where
  State := Term Γ α
  Input := BetaEdge Γ α
  Output := Unit
  step state edge :=
    (if state = edge.1.1 then edge.1.2 else state, ())

/-- At an edge's source, one agent transition reaches its certified target. -/
theorem step_inputOfBetaStep {source target : Term Γ α}
    (step : BetaStep source target) :
    ((betaAgent Γ α).step source (inputOfBetaStep Γ α step)).1 = target := by
  simp [betaAgent, inputOfBetaStep]

/-- Every typed agent step preserves beta-star reachability in the fixed type
index, including the identity transition on a stale input. -/
theorem step_is_betaStar (state : Term Γ α) (edge : BetaEdge Γ α) :
    BetaStar state ((betaAgent Γ α).step state edge).1 := by
  dsimp [betaAgent]
  by_cases h : state = edge.1.1
  · simp only [h, ↓reduceIte]
    exact Relation.ReflTransGen.single edge.2
  · simp only [h, ↓reduceIte]
    exact Relation.ReflTransGen.refl

/-- Every finite input trace of the typed beta agent is a typed beta-star
derivation. -/
theorem runInputs_is_betaStar (state : Term Γ α)
    (inputs : List (BetaEdge Γ α)) :
    BetaStar state (runInputs (betaAgent Γ α) state inputs) := by
  induction inputs generalizing state with
  | nil => exact Relation.ReflTransGen.refl
  | cons edge rest ih =>
      exact Relation.ReflTransGen.trans (step_is_betaStar Γ α state edge)
        (ih ((betaAgent Γ α).step state edge).1)

/-- Typed beta-star reachability is exactly existence of an executable trace
whose input edges each carry their beta-step proofs. -/
theorem betaStar_iff_executable (source target : Term Γ α) :
    BetaStar source target ↔
      ∃ inputs : List (BetaEdge Γ α),
        runInputs (betaAgent Γ α) source inputs = target := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail hpath hstep ih =>
        rcases ih with ⟨inputs, hinputs⟩
        rcases hstep with ⟨step⟩
        refine ⟨inputs ++ [inputOfBetaStep Γ α step], ?_⟩
        have appendRun (state : Term Γ α) (xs ys : List (BetaEdge Γ α)) :
            runInputs (betaAgent Γ α) state (xs ++ ys) =
              runInputs (betaAgent Γ α)
                (runInputs (betaAgent Γ α) state xs) ys := by
          induction xs generalizing state with
          | nil => rfl
          | cons edge rest ih =>
              simp only [List.cons_append, runInputs]
              exact ih ((betaAgent Γ α).step state edge).1
        rw [appendRun, hinputs]
        simp [runInputs, betaAgent, inputOfBetaStep]
  · rintro ⟨inputs, hinputs⟩
    have h := runInputs_is_betaStar Γ α source inputs
    rw [hinputs] at h
    exact h

/-- Reachability objects retain their typed term while their homs forget the
particular execution trace and retain only beta-star reachability. -/
abbrev ReachabilityState (Γ : List Ty) (α : Ty) := Unit × Term Γ α

/-- The identity type gives a concrete inhabited instance of the reachability
carrier, even though arbitrary result types need not contain closed terms. -/
noncomputable instance : Inhabited (ReachabilityState Γ (tyArrow α α)) :=
  ⟨((), identity Γ α)⟩

instance : Category (ReachabilityState Γ α) where
  -- Mathlib categories use Type-valued homs; `PLift` raises the proposition-
  -- valued reachability relation without changing its mathematical content.
  Hom s t := PLift (BetaStar s.2 t.2)
  id _ := PLift.up Relation.ReflTransGen.refl
  comp f g := PLift.up (Relation.ReflTransGen.trans f.down g.down)
  id_comp f := by
    cases f with
    | up hf =>
      apply congrArg PLift.up
      exact Subsingleton.elim _ _
  comp_id f := by
    cases f with
    | up hf =>
      apply congrArg PLift.up
      exact Subsingleton.elim _ _
  assoc f g h := by
    cases f with
    | up hf =>
      cases g with
      | up hg =>
        cases h with
        | up hh =>
          apply congrArg PLift.up
          exact Subsingleton.elim _ _

noncomputable local instance : Category (Term Γ α) :=
  SelfReference.AgentTraceCategory.instCategoryState (betaAgent Γ α)

/-- The trace category maps to the typed beta-reachability category by
forgetting the input list and retaining its derived reduction proof. -/
noncomputable def traceFunctor :
    Term Γ α ⥤ ReachabilityState Γ α where
  obj := fun term => ((), term)
  map := fun {s t} f => PLift.up (by
    change BetaStar s t
    rw [← f.2]
    exact runInputs_is_betaStar Γ α s f.1)
  map_id := by
    intro X
    apply congrArg PLift.up
    exact Subsingleton.elim _ _
  map_comp := by
    intro X Y Z f g
    apply congrArg PLift.up
    exact Subsingleton.elim _ _

/-- Every beta-reachability arrow is induced by at least one typed execution
trace. This is fullness on homs; the map intentionally forgets the trace's
input history. -/
theorem traceFunctor_hom_surjective (s t : Term Γ α)
    (h : BetaStar s t) :
    ∃ f : s ⟶ t, (traceFunctor Γ α).map f = PLift.up h := by
  rcases (betaStar_iff_executable Γ α s t).mp h with ⟨inputs, hinputs⟩
  refine ⟨⟨inputs, hinputs⟩, ?_⟩
  apply congrArg PLift.up
  exact Subsingleton.elim _ _

end TypedAgent

end SelfReference.AgentTypedLambdaReduction
