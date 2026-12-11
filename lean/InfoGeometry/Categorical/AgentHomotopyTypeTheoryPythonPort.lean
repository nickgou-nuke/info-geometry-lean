/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Labelled-path algebra

This owner defines endpoint-labelled paths over an arbitrary carrier,
direct-edge lookup, endpoint-checked composition, inverse labels,
count-based equivalence, and a path-induction routine. Its theorems establish
composition associativity, distinguish direct edges from chains, and give a
finite counterexample to count-only equivalence.
-/

namespace InfoGeometry.Categorical.AgentHomotopyTypeTheory.PythonPort

/-- A path with source, target, and a string label. -/
def pythonPath {α : Type} (source target : α) (label : String) :
    α × (α × String) :=
  (source, (target, label))

/-- Guarded path composition. Matching endpoints concatenate labels in
execution order; mismatched endpoints return the unit error. -/
def pythonComposePath {α : Type} [DecidableEq α]
    (p q : α × (α × String)) : Except Unit (α × (α × String)) :=
  if p.2.1 = q.1 then
    .ok (p.1, (q.2.1, p.2.2 ++ " then " ++ q.2.2))
  else .error ()

/-- Reverse endpoints and mark the label as an inverse. -/
def pythonInversePath {α : Type} (p : α × (α × String)) :
    α × (α × String) :=
  (p.2.1, (p.1, "inverse(" ++ p.2.2 ++ ")"))

/-- Direct path lookup among stored paths with exactly matching endpoints. -/
def pythonDirectPathExists {α : Type} [DecidableEq α]
    (paths : List (α × (α × String))) (source target : α) : Bool :=
  paths.any fun p => decide (p.1 = source ∧ p.2.1 = target)

def threeStateTransitions : List (Fin 3 × (Fin 3 × String)) :=
  [pythonPath 0 1 "receive_query", pythonPath 1 2 "decide"]

/-- The two stored edges form a chain, while direct lookup still checks only
the supplied edge list. -/
theorem chained_transitions_not_recognized_as_path_closure :
    pythonDirectPathExists threeStateTransitions 0 2 = false ∧
    pythonDirectPathExists threeStateTransitions 0 1 = true ∧
    pythonDirectPathExists threeStateTransitions 1 2 = true := by
  decide

theorem pythonComposePath_success_example :
    pythonComposePath (pythonPath 0 1 "receive_query")
      (pythonPath 1 2 "decide") =
      .ok (pythonPath 0 2 "receive_query then decide") := by
  decide

theorem pythonComposePath_rejects_mismatched_endpoints :
    pythonComposePath (pythonPath 0 1 "left") (pythonPath 2 3 "right") =
      .error () := by
  decide

/-- Guarded path composition is associative, including its error branches. -/
theorem pythonComposePath_associative {α : Type} [DecidableEq α]
    (p q r : α × (α × String)) :
    (pythonComposePath p q).bind (fun pq => pythonComposePath pq r) =
      (pythonComposePath q r).bind (fun qr => pythonComposePath p qr) := by
  rcases p with ⟨p₀, p₁, p₂⟩
  rcases q with ⟨q₀, q₁, q₂⟩
  rcases r with ⟨r₀, r₁, r₂⟩
  by_cases hpq : p₁ = q₀ <;> by_cases hqr : q₁ = r₀ <;>
    simp [pythonComposePath, Except.bind, hpq, hqr, String.append_assoc]

theorem pythonInversePath_not_involutive_on_label :
    pythonInversePath (pythonInversePath (pythonPath 0 1 "step")) ≠
      pythonPath 0 1 "step" := by
  decide

/-- Count-based comparison of point and path cardinalities. -/
def pythonCountEquivalence (pointsA pathsA pointsB pathsB : ℕ) : Bool :=
  decide (pointsA = pointsB ∧ pathsA = pathsB)

def chainEdges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]

def forkEdges : List (Fin 3 × Fin 3) := [(0, 1), (0, 2)]

def edgePresent (edges : List (Fin 3 × Fin 3)) (source target : Fin 3) : Bool :=
  edges.contains (source, target)

/-- The two finite directed graphs have equal point and edge counts. -/
theorem count_equivalence_accepts_chain_and_fork :
    pythonCountEquivalence 3 chainEdges.length 3 forkEdges.length = true := by
  decide

/-- The fork and chain are not isomorphic as directed graphs: the fork's
source has two distinct outgoing targets, whereas every chain source has at
most one. -/
theorem chain_and_fork_not_isomorphic :
    ¬ ∃ e : Fin 3 ≃ Fin 3,
      ∀ x y : Fin 3,
        (edgePresent forkEdges x y = true) ↔
          (edgePresent chainEdges (e x) (e y) = true) := by
  decide

/-- Equal point and edge counts fail to characterize directed-graph
isomorphism for this chain and fork. -/
theorem count_equivalence_false_positive :
    pythonCountEquivalence 3 chainEdges.length 3 forkEdges.length = true ∧
    (¬ ∃ e : Fin 3 ≃ Fin 3,
      ∀ x y : Fin 3,
        (edgePresent forkEdges x y = true) ↔
          (edgePresent chainEdges (e x) (e y) = true)) := by
  exact ⟨count_equivalence_accepts_chain_and_fork,
    chain_and_fork_not_isomorphic⟩

/-- This path-induction routine returns the conjunction of base checks on the
stored points. -/
def pythonPathInductionResult {α : Type}
    (points : List α) (baseCase : α → Bool)
    (_propertyP : α → α → String → Bool) : Bool :=
  points.all baseCase

def inductionExamplePoints : List (Fin 2) := [0, 1]

def inductionExamplePaths : List (Fin 2 × (Fin 2 × String)) :=
  [pythonPath 0 1 "step"]

def falseOnNonReflexivePath (source target : Fin 2) (_label : String) : Bool :=
  decide (source = target)

/-- Base checks can pass while the supplied property fails on a stored path. -/
theorem pythonPathInduction_ignores_path_property :
    pythonDirectPathExists inductionExamplePaths 0 1 = true ∧
    pythonPathInductionResult inductionExamplePoints (fun _ => true)
      falseOnNonReflexivePath = true ∧
    falseOnNonReflexivePath 0 1 "step" = false := by
  decide

end InfoGeometry.Categorical.AgentHomotopyTypeTheory.PythonPort
