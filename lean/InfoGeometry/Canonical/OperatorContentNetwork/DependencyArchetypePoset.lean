/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OperatorContentNetwork.DependencyPoset
import Mathlib.Order.Antisymmetrization

/-!
# Dependency archetypes as a native quotient partial order

`Dependency.Reachable` supplies the existing reflexive-transitive closure of
immediate dependencies. Mathlib's `Antisymmetrization` identifies exactly
mutually reachable keys and supplies a partial order, including for cyclic
input graphs. A strict natural-number rank certifies that this quotient loses
no keys, using the existing `reachable_antisymm` theorem.

When instantiated with declarations, `deps` must be populated from their
checked dependencies. This generic construction supplies neither those data
nor an identification between mathematical or physical theories. No proposed
archetype chain is inserted as an edge merely because of a verbal analogy.
-/

namespace InfoGeometry.Canonical.OperatorContentNetwork.DependencyArchetype

open Dependency

variable {κ : Type*}

/-- A dependency-indexed type synonym keeps the reachability order off the raw key type. -/
def Key (_deps : κ → Set κ) : Type _ := κ

instance keyPreorder (deps : κ → Set κ) : Preorder (Key deps) where
  le := Reachable deps
  le_refl := reachable_refl deps
  le_trans _ _ _ := reachable_trans

/-- The native partial order of strongly connected dependency classes. -/
abbrev Archetype (deps : κ → Set κ) :=
  Antisymmetrization (Key deps) (· ≤ ·)

/-- Project a declaration key to its mutually reachable dependency class. -/
def project (deps : κ → Set κ) (k : κ) : Archetype deps :=
  toAntisymmetrization (α := Key deps) (· ≤ ·) k

/-- Quotient order is exactly actual finite dependency reachability. -/
theorem project_le_iff (deps : κ → Set κ) (d k : κ) :
    project deps d ≤ project deps k ↔ Reachable deps d k := Iff.rfl

/-- Two keys collapse precisely when each is reachable from the other. -/
theorem project_eq_iff (deps : κ → Set κ) (d k : κ) :
    project deps d = project deps k ↔ Reachable deps d k ∧ Reachable deps k d :=
  toAntisymmetrization_eq (α := Key deps) (· ≤ ·) d k

theorem project_surjective (deps : κ → Set κ) : Function.Surjective (project deps) := by
  intro q
  induction q using Quotient.ind with
  | _ k => exact ⟨k, rfl⟩

/-- Every supplied immediate dependency determines an order relation in the quotient. -/
theorem dependency_project_le {deps : κ → Set κ} {d k : κ} (h : d ∈ deps k) :
    project deps d ≤ project deps k :=
  (project_le_iff deps d k).2 (dependency_reachable h)

/-- A strict rank certificate excludes all nontrivial strongly connected classes. -/
theorem project_injective_of_rank (deps : κ → Set κ) (rank : κ → ℕ)
    (hrank : ∀ ⦃d k : κ⦄, d ∈ deps k → rank d < rank k) :
    Function.Injective (project deps) := by
  intro d k heq
  have h := (project_eq_iff deps d k).1 heq
  exact reachable_antisymm rank hrank h.1 h.2

/-- Under that certificate, class equality is literal key equality. -/
theorem project_eq_iff_of_rank (deps : κ → Set κ) (rank : κ → ℕ)
    (hrank : ∀ ⦃d k : κ⦄, d ∈ deps k → rank d < rank k) (d k : κ) :
    project deps d = project deps k ↔ d = k :=
  (project_injective_of_rank deps rank hrank).eq_iff

end InfoGeometry.Canonical.OperatorContentNetwork.DependencyArchetype
