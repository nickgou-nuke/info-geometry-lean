/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite pointed fiber sums

Connes--Consani, arXiv:1502.05585v2, §2.2, associates to an additive
commutative monoid `A` the functor sending `n₊` to `Fin n → A`, with
pointed maps acting by finite fiber sums. A non-basepoint may be sent to
the basepoint; its coefficient is then discarded.

Here `FinPointed` is the native category induced from `Pointed` on the
objects `Option (Fin n)`, with `none` as basepoint. This is the paper's
covariant finite-pointed convention. The generic `push` operation uses
partial maps `α → Option β`, so it also applies directly to product
indices without encoding those products as a chosen `Fin` type.

This file constructs an actual `CategoryTheory.Functor` and coefficient
natural transformations. It does not construct the pointed smash
monoidal structure, Day convolution, or an `S`-algebra.

The formula `push_eq_sum_fiber` identifies the operation with the usual
finite sum over a fiber. The repository's `Canonical.CoarseGraining`
uses that same fiber formula for total maps; its analytic encoder imports
are intentionally not required by this algebraic owner.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace InfoGeometry.Categorical.FinitePointedGamma

section Push

variable {α β γ A B : Type*} [AddCommMonoid A]

/-- Sum a finite coefficient family over each surviving fiber of a partial
map. The `none` fiber is the basepoint and is not retained. -/
def push [Fintype α] [DecidableEq β] (f : α → Option β) (w : α → A) : β → A :=
  fun j => ∑ i, if f i = some j then w i else 0

/-- The conditional-sum presentation is the intrinsic sum over a fiber. -/
theorem push_eq_sum_fiber [Fintype α] [DecidableEq β]
    (f : α → Option β) (w : α → A) (j : β) :
    push f w j = ∑ i : {i // f i = some j}, w i := by
  classical
  rw [push, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) w

@[simp] theorem push_zero [Fintype α] [DecidableEq β] (f : α → Option β) :
    push f (0 : α → A) = 0 := by
  funext j
  simp [push]

/-- Pushforward preserves additive coefficients, including overlapping fibers. -/
theorem push_add [Fintype α] [DecidableEq β]
    (f : α → Option β) (v w : α → A) :
    push f (v + w) = push f v + push f w := by
  funext j
  simp only [push, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = some j <;> simp [h]

/-- Erasing every source point sends every family to the zero family. -/
@[simp] theorem push_none [Fintype α] [DecidableEq β] (w : α → A) :
    push (fun _ : α => (none : Option β)) w = 0 := by
  funext j
  simp [push]

@[simp] theorem push_id [Fintype α] [DecidableEq α] (w : α → A) :
    push (fun i : α => some i) w = w := by
  funext j
  simp [push]

/-- Finite fiber sums compose with the actual partial-map composition.
In particular, deleting a point at either stage discards its coefficient. -/
theorem push_comp [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → Option β) (g : β → Option γ) (w : α → A) :
    push (fun i => (f i).bind g) w = push g (push f w) := by
  funext k
  simp only [push]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rcases Option.eq_none_or_eq_some (f i) with hfi | ⟨j, hfi⟩
  · simp [hfi]
  ·
    simp only [hfi, Option.bind_some, Option.some.injEq]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      simp [Ne.symm hne]
    · simp

/-- Coefficient homomorphisms commute with every partial finite pushforward. -/
theorem push_map [Fintype α] [DecidableEq β] [AddCommMonoid B]
    (φ : A →+ B) (f : α → Option β) (w : α → A) :
    push f (fun i => φ (w i)) = fun j => φ (push f w j) := by
  funext j
  simp only [push, map_sum, apply_ite, map_zero]

/-- A single coefficient follows its source point, or vanishes if that point
is sent to the basepoint. -/
theorem push_single [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → Option β) (i : α) (a : A) (j : β) :
    push f (Pi.single i a) j = if f i = some j then a else 0 := by
  rw [push, Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

end Push

/-- The finite pointed object with `n` non-basepoints. -/
def pointedFin (n : ℕ) : Pointed := Pointed.of (none : Option (Fin n))

/-- A small skeleton of finite pointed sets, using the native induced category. -/
abbrev FinPointed := InducedCategory Pointed pointedFin

instance (n : ℕ) : OfNat FinPointed n := ⟨(n : ℕ)⟩

/-- A native pointed morphism, restricted to its non-basepoint inputs. -/
def toPartial {m n : FinPointed} (f : m ⟶ n) : Fin m → Option (Fin n) :=
  fun i => f.hom.toFun (some i)

/-- Extend a partial map by sending the distinguished point to itself. -/
def homOfPartial {m n : FinPointed} (f : Fin m → Option (Fin n)) : m ⟶ n :=
  InducedCategory.homMk
    { toFun := fun x => x.bind f
      map_point := rfl }

@[simp] theorem toPartial_homOfPartial {m n : FinPointed}
    (f : Fin m → Option (Fin n)) : toPartial (homOfPartial f) = f := rfl

@[simp] theorem homOfPartial_toPartial {m n : FinPointed} (f : m ⟶ n) :
    homOfPartial (toPartial f) = f := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.hom.map_point.symm
  | some i => rfl

@[simp] theorem toPartial_id (n : FinPointed) :
    toPartial (𝟙 n) = fun i => some i := rfl

theorem toPartial_comp {l m n : FinPointed} (f : l ⟶ m) (g : m ⟶ n) :
    toPartial (f ≫ g) = fun i => (toPartial f i).bind (toPartial g) := by
  funext i
  change g.hom.toFun (toPartial f i) = (toPartial f i).bind (toPartial g)
  cases toPartial f i with
  | none => exact g.hom.map_point
  | some j => rfl

universe u

/-- The finite-pointed coefficient functor `HA`, with an actual native
functoriality proof for maps that may delete non-basepoints. -/
def H (A : Type u) [AddCommMonoid A] : FinPointed ⥤ Pointed.{u} where
  obj n := Pointed.of (0 : Fin n → A)
  map f :=
    { toFun := push (toPartial f)
      map_point := push_zero _ }
  map_id n := by
    apply Pointed.Hom.ext
    funext w
    change push (fun i : Fin n => some i) w = w
    exact push_id w
  map_comp f g := by
    apply Pointed.Hom.ext
    funext w
    change push (toPartial (f ≫ g)) w = push (toPartial g) (push (toPartial f) w)
    rw [toPartial_comp, push_comp]

/-- Additive coefficient maps give actual natural transformations of the
finite-pointed functors. -/
def coefficientMap {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) : H A ⟶ H B where
  app n :=
    { toFun := fun w i => φ (w i)
      map_point := by
        funext i
        exact φ.map_zero }
  naturality {m n} f := by
    apply Pointed.Hom.ext
    funext w
    exact (push_map φ (toPartial f) w).symm

/-- Retain exactly one named coordinate and delete the others. -/
def coordinate {n : FinPointed} (i : Fin n) : n ⟶ (1 : FinPointed) :=
  homOfPartial (fun j => if j = i then some 0 else none)

/-- Merge every non-basepoint into the unique non-basepoint. -/
def fold (n : FinPointed) : n ⟶ (1 : FinPointed) :=
  homOfPartial (fun _ => some 0)

/-- Coordinate maps really recover the selected coefficient. -/
theorem push_coordinate {A : Type*} [AddCommMonoid A] {n : FinPointed}
    (i : Fin n) (w : Fin n → A) :
    push (toPartial (coordinate i)) w = fun _ : Fin 1 => w i := by
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change (∑ k, if (if k = i then some (0 : Fin 1) else none) = some 0
    then w k else 0) = w i
  calc
    _ = ∑ k, if k = i then w k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i <;> simp [hk]
    _ = w i := by simp

/-- The folding map computes the finite sum, rather than assuming an
independent addition operation on the functor's first level. -/
theorem push_fold {A : Type*} [AddCommMonoid A] (n : FinPointed) (w : Fin n → A) :
    push (toPartial (fold n)) w = fun _ : Fin 1 => ∑ i, w i := by
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [fold, toPartial_homOfPartial, push]

end InfoGeometry.Categorical.FinitePointedGamma

end
