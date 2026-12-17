/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FinitePointedGamma
import InfoGeometry.Canonical.CoarseGraining

/-!
# Finite pointed maps and the existing coarse-graining owner

The generic Gamma pushforward is the existing coarse fiber sum at each
non-basepoint target. The usual total-weight identity therefore splits
into a retained sum and the discarded basepoint fiber. This adapter keeps
the measure-level imports of `CoarseGraining` outside the algebraic
finite-pointed functor owner.
-/

noncomputable section

open scoped BigOperators
open InfoGeometry.Categorical.FinitePointedGamma

namespace InfoGeometry.Canonical.FiniteGammaCoarseGraining

variable {X Y A : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommMonoid A]

omit [Fintype Y] in
/-- A surviving Gamma coefficient is exactly the existing coarse fiber
weight, with the basepoint retained as an explicit additional target. -/
theorem push_eq_fiberWeight (f : X → Option Y) (w : X → A) (y : Y) :
    push f w y = FiniteCoarseGraining.fiberWeight f w (some y) :=
  push_eq_sum_fiber f w y

/-- The discarded basepoint fiber is exactly the missing term in the
ordinary coarse-graining conservation law. -/
theorem totalWeight_eq_lost_add_push (f : X → Option Y) (w : X → A) :
    FiniteCoarseGraining.totalWeight w =
      FiniteCoarseGraining.fiberWeight f w none + ∑ y, push f w y := by
  rw [FiniteCoarseGraining.totalWeight_eq_sum_fiberWeight (G := f) w,
    Fintype.sum_option]
  simp only [← push_eq_fiberWeight]

/-- If no non-basepoint is deleted, the Gamma pushforward conserves the
same total weight as ordinary coarse graining. -/
theorem totalWeight_push_of_no_deletion (f : X → Option Y) (w : X → A)
    (hf : ∀ x, f x ≠ none) :
    FiniteCoarseGraining.totalWeight (push f w) =
      FiniteCoarseGraining.totalWeight w := by
  have hz : FiniteCoarseGraining.fiberWeight f w none = 0 := by
    have : IsEmpty {x // f x = none} := ⟨fun x => hf x.val x.property⟩
    simp [FiniteCoarseGraining.fiberWeight, FiniteCoarseGraining.project]
  simpa only [hz, zero_add, FiniteCoarseGraining.totalWeight] using
    (totalWeight_eq_lost_add_push f w).symm

end InfoGeometry.Canonical.FiniteGammaCoarseGraining

end
