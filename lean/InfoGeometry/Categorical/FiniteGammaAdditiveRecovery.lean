/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FinitePointedGamma
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recovering additive maps from finite-pointed natural transformations

For the concrete coefficient functors `HA` and `HB`, a natural
transformation is determined by its component at `1₊`. Coordinate
deletion maps recover every coefficient, and the folding map derives
additivity of the component at `1₊`. Thus natural transformations
between these functors correspond to native `AddMonoidHom`s.

This is the additive reconstruction underlying the semiring argument in
Connes--Consani, arXiv:1502.05585v2, Proposition 3.5. No preservation of
addition is assumed as a field of the input natural transformation.
The result concerns the concrete coefficient functors; arbitrary
Gamma-sets need not be of this form. Multiplication and the Day smash
product are separate constructions.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators
open InfoGeometry.Categorical.FinitePointedGamma

namespace InfoGeometry.Categorical.FiniteGammaAdditiveRecovery

universe u

variable {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]

/-- Read the single non-basepoint coordinate after a natural transformation. -/
def oneReadout (τ : H A ⟶ H B) (a : A) : B :=
  (τ.app (1 : FinPointed)).toFun (fun _ : Fin 1 => a) 0

/-- Pointedness at `1₊` forces the reconstructed map to preserve zero. -/
theorem oneReadout_zero (τ : H A ⟶ H B) : oneReadout τ 0 = 0 := by
  exact congrFun (τ.app (1 : FinPointed)).map_point (0 : Fin 1)

/-- Naturality under coordinate deletion determines every component from
the component at `1₊`. -/
theorem component_eq_oneReadout (τ : H A ⟶ H B) {n : FinPointed}
    (w : Fin n → A) (i : Fin n) :
    (τ.app n).toFun w i = oneReadout τ (w i) := by
  have h := congrArg
    (fun k : (H A).obj n ⟶ (H B).obj (1 : FinPointed) => k.toFun w (0 : Fin 1))
    (τ.naturality (coordinate i))
  change (τ.app (1 : FinPointed)).toFun (push (toPartial (coordinate i)) w) 0 =
    push (toPartial (coordinate i)) ((τ.app n).toFun w) 0 at h
  have hout := congrFun (push_coordinate (A := B) i ((τ.app n).toFun w)) (0 : Fin 1)
  simpa only [push_coordinate, oneReadout] using (h.trans hout).symm

/-- Naturality under the folding map derives preservation of every finite
sum from the native naturality equation. -/
theorem oneReadout_sum (τ : H A ⟶ H B) (n : FinPointed) (w : Fin n → A) :
    oneReadout τ (∑ i, w i) = ∑ i, oneReadout τ (w i) := by
  have h := congrArg
    (fun k : (H A).obj n ⟶ (H B).obj (1 : FinPointed) => k.toFun w (0 : Fin 1))
    (τ.naturality (fold n))
  change (τ.app (1 : FinPointed)).toFun (push (toPartial (fold n)) w) 0 =
    push (toPartial (fold n)) ((τ.app n).toFun w) 0 at h
  calc
    oneReadout τ (∑ i, w i) = ∑ i, (τ.app n).toFun w i := by
      have hout := congrFun (push_fold (A := B) n ((τ.app n).toFun w)) (0 : Fin 1)
      simpa only [push_fold, oneReadout] using h.trans hout
    _ = ∑ i, oneReadout τ (w i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact component_eq_oneReadout τ w i

/-- The first-level map is an additive homomorphism, with additivity
derived from the two-input folding map. -/
def fromNatural (τ : H A ⟶ H B) : A →+ B where
  toFun := oneReadout τ
  map_zero' := oneReadout_zero τ
  map_add' a b := by
    simpa [Fin.sum_univ_two] using
      oneReadout_sum τ (2 : FinPointed) (fun i : Fin 2 => if i = 0 then a else b)

/-- Reconstruction followed by coefficientwise action recovers the whole
natural transformation, not just its first level. -/
theorem coefficientMap_fromNatural (τ : H A ⟶ H B) :
    coefficientMap (fromNatural τ) = τ := by
  apply NatTrans.ext
  funext n
  apply Pointed.Hom.ext
  funext w i
  exact (component_eq_oneReadout τ w i).symm

/-- Coefficientwise action followed by reconstruction recovers the original
native additive homomorphism. -/
theorem fromNatural_coefficientMap (φ : A →+ B) :
    fromNatural (coefficientMap φ) = φ := by
  apply AddMonoidHom.ext
  intro a
  rfl

/-- Exact reconstruction of natural transformations as additive homomorphisms. -/
def naturalEquivAddHom : (H A ⟶ H B) ≃ (A →+ B) where
  toFun := fromNatural
  invFun := coefficientMap
  left_inv := coefficientMap_fromNatural
  right_inv := fromNatural_coefficientMap

end InfoGeometry.Categorical.FiniteGammaAdditiveRecovery

end
