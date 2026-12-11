/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryMapper

set_option autoImplicit false

/-!
# Cover-local connected components for finite Mapper inputs

The Python Mapper implementation first takes the preimage of each cover
interval, then computes single-linkage components inside that preimage. This
owner formalizes that deterministic mathematical carrier over a finite
point-index type and an arbitrary indexed family of cover sets. A component
remembers its cover index and is a quotient of actual points in that cover
preimage. Construction of equal-width intervals from NumPy filter values,
SciPy distance evaluation, union-find execution, and float refinement remain
separate obligations.
-/

namespace SelfReference.AgentMemoryPythonPort

open scoped NNReal

/-- The finite sample indices lying in a chosen cover element. -/
local notation "MapperCoverSample" cover:arg encode:arg j:arg =>
  {i : Fin _ // encode i ∈ cover j}

/-- Threshold adjacency between samples in one cover preimage. -/
def mapperCoverNear {c n : Nat} {X : Type*} [PseudoMetricSpace X]
    (cover : Fin c → Set X) (encode : Fin n → X) (radius : ℝ≥0)
    (j : Fin c)
    (left right : MapperCoverSample cover encode j) : Prop :=
  dist (encode left.1) (encode right.1) ≤ (radius : ℝ)

/-- A Mapper node in one cover is a single-linkage component of its
cover-preimage samples. -/
local notation "MapperCoverComponent" cover:arg encode:arg radius:arg j:arg =>
  Quotient (Relation.EqvGen.setoid (mapperCoverNear cover encode radius j))

/-- Mathematical node carrier for the finite Mapper construction. The sigma
index ensures nodes from distinct cover elements remain distinct even when
their underlying memory indices overlap. -/
local notation "MapperCoverNode" cover:arg encode:arg radius:arg =>
  Σ j : Fin _, MapperCoverComponent cover encode radius j

/-- Two representatives define the same local component precisely when
they are connected by a finite chain of threshold-near samples in that cover.
-/
theorem mapperCoverComponent_eq_iff {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    (radius : ℝ≥0) (j : Fin c)
    (left right : MapperCoverSample cover encode j) :
    (Quotient.mk (Relation.EqvGen.setoid (mapperCoverNear cover encode radius j)) left :
      MapperCoverComponent cover encode radius j) =
    Quotient.mk (Relation.EqvGen.setoid (mapperCoverNear cover encode radius j)) right ↔
      Relation.EqvGen (mapperCoverNear cover encode radius j) left right := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound
      (show (Relation.EqvGen.setoid (mapperCoverNear cover encode radius j)).r
        left right from h)

/-- Increasing the single-linkage radius preserves every local adjacency. -/
theorem mapperCoverNear_mono {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    {radius₁ radius₂ : ℝ≥0} (hradius : radius₁ ≤ radius₂) (j : Fin c)
    (left right : MapperCoverSample cover encode j)
    (hnear : mapperCoverNear cover encode radius₁ j left right) :
    mapperCoverNear cover encode radius₂ j left right :=
  hnear.trans (NNReal.coe_le_coe.mpr hradius)

/-- A chain of radius-`r` links is also a chain at every larger radius. -/
theorem mapperCoverConnected_mono {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    {radius₁ radius₂ : ℝ≥0} (hradius : radius₁ ≤ radius₂) (j : Fin c)
    (left right : MapperCoverSample cover encode j)
    (hconnected : Relation.EqvGen (mapperCoverNear cover encode radius₁ j)
      left right) :
    Relation.EqvGen (mapperCoverNear cover encode radius₂ j) left right := by
  induction hconnected with
  | rel left right h =>
      exact Relation.EqvGen.rel left right
        (mapperCoverNear_mono cover encode hradius j left right h)
  | refl left => exact Relation.EqvGen.refl left
  | symm left right _ ih => exact Relation.EqvGen.symm left right ih
  | trans left middle right _ _ hleft hright =>
      exact Relation.EqvGen.trans left middle right hleft hright

/-- Quotient-level map from components at radius `r` to components at a
larger radius, induced by the identity on samples. This is the scale-map
contract for the per-cover clustering stage. -/
noncomputable def mapperCoverComponentScaleMap {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    {radius₁ radius₂ : ℝ≥0} (hradius : radius₁ ≤ radius₂) (j : Fin c) :
    MapperCoverComponent cover encode radius₁ j →
      MapperCoverComponent cover encode radius₂ j :=
  Quotient.map id (mapperCoverConnected_mono cover encode hradius j)

/-- The scale map sends each class to the class of the same memory sample. -/
theorem mapperCoverComponentScaleMap_mk {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    {radius₁ radius₂ : ℝ≥0} (hradius : radius₁ ≤ radius₂) (j : Fin c)
    (sample : MapperCoverSample cover encode j) :
    mapperCoverComponentScaleMap cover encode hradius j
      (Quotient.mk _ sample) = Quotient.mk _ sample := rfl

/-- Every representative of a Mapper node is drawn from the preimage of its
cover element. -/
theorem mapperCoverNode_rep_mem {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    (radius : ℝ≥0) (node : MapperCoverNode cover encode radius)
    (sample : MapperCoverSample cover encode node.1) :
    encode sample.1 ∈ cover node.1 :=
  sample.2

/-- A node's cover label is part of the node identity. -/
theorem mapperCoverNode_eq_cover {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    (radius : ℝ≥0) (left right : MapperCoverNode cover encode radius)
    (heq : left = right) : left.1 = right.1 := by
  exact congrArg Sigma.fst heq

/-- Components constructed in different cover preimages cannot be the same
Mapper node, regardless of whether their memory samples overlap. -/
theorem mapperCoverNode_ne_of_cover_ne {c n : Nat} {X : Type*}
    [PseudoMetricSpace X] (cover : Fin c → Set X) (encode : Fin n → X)
    (radius : ℝ≥0) (left right : MapperCoverNode cover encode radius)
    (hcover : left.1 ≠ right.1) : left ≠ right := by
  intro heq
  exact hcover (congrArg Sigma.fst heq)

end SelfReference.AgentMemoryPythonPort
