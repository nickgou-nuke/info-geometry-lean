/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FinitePointedGammaProduct
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite Gamma budgets for native ring seminorms

For a native `RingSeminorm A`, summing the seminorm of the active coefficients
gives a budget contracted by finite pointed pushforward. The ordered external
product is submultiplicative for this budget. Hence the unit-budget families
form an actual pointed functor with a natural inclusion into the coefficient
functor `HA`.

The multiplicative unit belongs to the unit budget under the explicit
normalization `p 1 ≤ 1`. The seminorm may have a nontrivial kernel. No normed
ring instance, faithful representation, quotient, or completion is imposed.
In particular, the repository's `representedOperatorRingSeminorm` may be
supplied directly as `p` before quotienting its representation kernel.

This finite construction supplies a ring specialization of the coefficient
estimates in Proposition 6.1(i) of Connes--Consani, arXiv:1502.05585v2.
It does not construct Day
convolution or a bundled `S`-algebra.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace InfoGeometry.Categorical.SeminormGammaBudget

open InfoGeometry.Categorical.FinitePointedGamma
open InfoGeometry.Categorical.FinitePointedGammaProduct

variable {A α β γ δ : Type*} [Ring A]

/-- Total seminorm of a finite family of active coefficients. -/
def mass [Fintype α] (p : RingSeminorm A) (u : α → A) : ℝ :=
  ∑ i, p (u i)

theorem mass_nonneg [Fintype α] (p : RingSeminorm A) (u : α → A) :
    0 ≤ mass p u :=
  Finset.sum_nonneg fun i _ => apply_nonneg p (u i)

@[simp] theorem mass_zero [Fintype α] (p : RingSeminorm A) :
    mass p (0 : α → A) = 0 := by
  simp [mass]

/-- Cancellation inside surviving fibers and deletion of the basepoint
fiber can only reduce the total seminorm. -/
theorem mass_push_le [Fintype α] [Fintype β] [DecidableEq β]
    (p : RingSeminorm A) (f : α → Option β) (u : α → A) :
    mass p (push f u) ≤ mass p u := by
  classical
  unfold mass push
  calc
    (∑ j, p (∑ i, if f i = some j then u i else 0)) ≤
        ∑ j, ∑ i, if f i = some j then p (u i) else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [apply_ite, map_zero] using
        (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p)
          Finset.univ (fun i => if f i = some j then u i else 0))
    _ = ∑ i, ∑ j, if f i = some j then p (u i) else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ i, p (u i) := by
      apply Finset.sum_le_sum
      intro i hi
      cases hf : f i with
      | none => simp
      | some j => simp

/-- Submultiplicativity holds for the full ordered product in the ring;
no commutation between the two coefficient families is needed. -/
theorem mass_external_le [Fintype α] [Fintype β]
    (p : RingSeminorm A) (u : α → A) (v : β → A) :
    mass p (external u v) ≤ mass p u * mass p v := by
  classical
  unfold mass external
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact map_mul_le_mul p (u i) (v j)

/-- The unit budget is closed under the ordered external product. -/
theorem mass_external_le_one [Fintype α] [Fintype β]
    (p : RingSeminorm A) (u : α → A) (v : β → A)
    (hu : mass p u ≤ 1) (hv : mass p v ≤ 1) :
    mass p (external u v) ≤ 1 := by
  calc
    mass p (external u v) ≤ mass p u * mass p v := mass_external_le p u v
    _ ≤ 1 * 1 := mul_le_mul hu hv (mass_nonneg p v) (by exact zero_le_one)
    _ = 1 := one_mul 1

/-- A zero budget records membership in the seminorm kernel coordinate by
coordinate; it does not assert that the coefficients themselves vanish. -/
theorem mass_eq_zero_iff [Fintype α] (p : RingSeminorm A) (u : α → A) :
    mass p u = 0 ↔ ∀ i, p (u i) = 0 := by
  simpa only [mass, funext_iff, Pi.zero_apply] using
    (Fintype.sum_eq_zero_iff_of_nonneg fun i => apply_nonneg p (u i))

/-- The scalar unit map has budget at most one when the supplied seminorm
satisfies the stated unit normalization. -/
theorem mass_dirac_one_le [Fintype α] [DecidableEq α]
    (p : RingSeminorm A) (hp : p 1 ≤ 1) (i : α) :
    mass p (fun j => if j = i then (1 : A) else 0) ≤ 1 := by
  simpa [mass, apply_ite] using hp

/-- Finite coefficient families satisfying the unit seminorm budget. -/
abbrev Budget (p : RingSeminorm A) (α : Type*) [Fintype α] :=
  {u : α → A // mass p u ≤ 1}

/-- The distinguished zero family belongs to every unit budget. -/
def zeroBudget [Fintype α] (p : RingSeminorm A) : Budget p α :=
  ⟨0, by simp⟩

/-- Pushforward restricts to the constructed budget subtype. -/
def budgetPush [Fintype α] [Fintype β] [DecidableEq β]
    (p : RingSeminorm A) (f : α → Option β) (u : Budget p α) : Budget p β :=
  ⟨push f u.val, (mass_push_le p f u.val).trans u.property⟩

/-- Ordered external multiplication also restricts to the budget subtype. -/
def budgetExternal [Fintype α] [Fintype β]
    (p : RingSeminorm A) (u : Budget p α) (v : Budget p β) : Budget p (α × β) :=
  ⟨external u.val v.val, mass_external_le_one p u.val v.val u.property v.property⟩

/-- Naturality survives restriction because the budget estimates are proved
for the same pushforward and ordered product, not for surrogate operations. -/
theorem budgetPush_external
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ]
    (p : RingSeminorm A) (f : α → Option β) (g : γ → Option δ)
    (u : Budget p α) (v : Budget p γ) :
    budgetPush p (pairPartial f g) (budgetExternal p u v) =
      budgetExternal p (budgetPush p f u) (budgetPush p g v) := by
  apply Subtype.ext
  exact push_external f g u.val v.val

/-- The budget is an actual native pointed functor on the finite pointed
category, with zero family as its distinguished point. -/
def budgetH (p : RingSeminorm A) : FinPointed ⥤ Pointed where
  obj n := Pointed.of (zeroBudget p : Budget p (Fin n))
  map f :=
    { toFun := budgetPush p (toPartial f)
      map_point := by
        apply Subtype.ext
        exact push_zero (toPartial f) }
  map_id n := by
    apply Pointed.Hom.ext
    funext u
    apply Subtype.ext
    change push (fun i : Fin n => some i) u.val = u.val
    exact push_id u.val
  map_comp f g := by
    apply Pointed.Hom.ext
    funext u
    apply Subtype.ext
    change push (toPartial (f ≫ g)) u.val =
      push (toPartial g) (push (toPartial f) u.val)
    rw [toPartial_comp, push_comp]

/-- Forgetting the proved budget gives a natural inclusion into `HA`. -/
def budgetInclusion (p : RingSeminorm A) : budgetH p ⟶ H A where
  app n :=
    { toFun := Subtype.val
      map_point := rfl }
  naturality {m n} f := by
    apply Pointed.Hom.ext
    rfl

end InfoGeometry.Categorical.SeminormGammaBudget

end
