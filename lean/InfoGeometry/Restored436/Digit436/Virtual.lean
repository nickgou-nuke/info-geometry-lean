/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.PointCount
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

/-!
# The additive universal property of virtual finite sets

The class of a singleton generates the completion freely. Counting identifies
the resulting additive group with ℤ, and decomposition into fibers holds in
the group itself.
-/

namespace InfoGeometry.Arithmetic.PointCount

open Algebra

noncomputable section

/-- Assigning a value to a point specifies a unique additive invariant. -/
theorem unique_additive_map {A : Type*} [AddCommGroup A] (a : A) :
    ∃! f : Virtual →+ A, f (finiteClass Unit) = a := by
  let e : A ≃ (Virtual →+ A) := (multiplesHom A).trans GrothendieckAddGroup.lift
  have eval (f : Virtual →+ A) : f (finiteClass Unit) = e.symm f := by
    change f (GrothendieckAddGroup.of (Fintype.card Unit)) = f (GrothendieckAddGroup.of 1)
    rw [Fintype.card_unit]
  refine ⟨e a, (eval _).trans (e.symm_apply_apply a), ?_⟩
  intro f hf
  apply e.symm.injective
  rw [e.symm_apply_apply, ← eval f, hf]

/-- Counting is an additive equivalence. Its inverse sends n to n times the point class. -/
def countEquiv : Virtual ≃+ ℤ where
  toFun := count
  invFun := zmultiplesHom Virtual (finiteClass Unit)
  left_inv x := by
    have h : (zmultiplesHom Virtual (finiteClass Unit)).comp count =
        AddMonoidHom.id Virtual := by
      apply (unique_additive_map (finiteClass Unit)).unique
      · simp [count_finiteClass]
      · rfl
    exact DFunLike.congr_fun h x
  right_inv n := by
    simp [map_zsmul, count_finiteClass]
  map_add' := map_add count

/-- Additivity for a finite family, including families with empty members. -/
theorem finiteClass_sigma {I : Type*} [Fintype I] (X : I → Type*) [∀ i, Fintype (X i)] :
    finiteClass (Σ i, X i) = ∑ i, finiteClass (X i) := by
  unfold finiteClass
  rw [Fintype.card_sigma, map_sum]

/-- Partitioning the domain of a finite map into its actual fibers. -/
theorem finiteClass_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) :
    finiteClass X = ∑ y, finiteClass {x // f x = y} :=
  (finiteClass_congr (Equiv.sigmaFiberEquiv f)).symm.trans
    (finiteClass_sigma fun y => {x // f x = y})

end

end InfoGeometry.Arithmetic.PointCount
