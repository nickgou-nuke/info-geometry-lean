/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Topology.DelaunayPureBraidInvariant
set_option autoImplicit false

/-!
# Composition of Delaunay word classes

The quotient of witnessed flip words already carries a well-defined matrix
readout.  This file proves that the equivalence relation is compatible with
concatenation and equips its quotient with the resulting monoid structure.
This is an algebraic completion of the presentation quotient; it does not
identify that quotient with a geometric configuration-space fundamental group.
-/

namespace InfoGeometry.Topology.Delaunay

variable {n : ℕ}

/-- Concatenation of two finite Delaunay flip words. -/
def DelaunayFlipWord.append (W V : DelaunayFlipWord n) : DelaunayFlipWord n :=
  ⟨W.flips ++ V.flips⟩

@[simp] theorem DelaunayFlipWord.append_flips (W V : DelaunayFlipWord n) :
    (DelaunayFlipWord.append W V).flips = W.flips ++ V.flips := rfl

/-- A witnessed move on flip lists remains witnessed after appending a common
suffix (proved at the list level, where induction on the move is not blocked by
a structure projection). -/
theorem DelaunayMoveList.append_right {kind : DelaunayMoveKind}
    {b a : List (DelaunayFlipContext n)} (h : DelaunayMoveList kind b a)
    (u : List (DelaunayFlipContext n)) :
    DelaunayMoveList kind (b ++ u) (a ++ u) := by
  induction h with
  | inverse w₁ w₂ A B hab =>
      simpa [List.append_assoc] using DelaunayMoveList.inverse w₁ (w₂ ++ u) A B hab
  | farCommute w₁ w₂ A B hab =>
      simpa [List.append_assoc] using DelaunayMoveList.farCommute w₁ (w₂ ++ u) A B hab
  | pentagon w₁ w₂ A B C D E hab =>
      simpa [List.append_assoc] using
        DelaunayMoveList.pentagon w₁ (w₂ ++ u) A B C D E hab

/-- A witnessed move on flip lists remains witnessed after prepending a common
prefix. -/
theorem DelaunayMoveList.append_left {kind : DelaunayMoveKind}
    {b a : List (DelaunayFlipContext n)} (h : DelaunayMoveList kind b a)
    (u : List (DelaunayFlipContext n)) :
    DelaunayMoveList kind (u ++ b) (u ++ a) := by
  induction h with
  | inverse w₁ w₂ A B hab =>
      simpa [List.append_assoc] using DelaunayMoveList.inverse (u ++ w₁) w₂ A B hab
  | farCommute w₁ w₂ A B hab =>
      simpa [List.append_assoc] using DelaunayMoveList.farCommute (u ++ w₁) w₂ A B hab
  | pentagon w₁ w₂ A B C D E hab =>
      simpa [List.append_assoc] using
        DelaunayMoveList.pentagon (u ++ w₁) w₂ A B C D E hab

/-- A witnessed move remains witnessed after appending a common suffix. -/
theorem DelaunayEquiv.append_right {W V : DelaunayFlipWord n}
    (h : DelaunayEquiv W V) (U : DelaunayFlipWord n) :
    DelaunayEquiv (DelaunayFlipWord.append W U)
      (DelaunayFlipWord.append V U) := by
  induction h with
  | refl W => exact DelaunayEquiv.refl _
  | symm W V h ih => exact DelaunayEquiv.symm _ _ ih
  | trans W V Z h₁ h₂ ih₁ ih₂ => exact DelaunayEquiv.trans _ _ _ ih₁ ih₂
  | step kind W V hmove =>
      exact DelaunayEquiv.step kind _ _
        (DelaunayMoveList.append_right hmove U.flips)

/-- A witnessed move remains witnessed after prepending a common prefix. -/
theorem DelaunayEquiv.append_left {W V : DelaunayFlipWord n}
    (h : DelaunayEquiv W V) (U : DelaunayFlipWord n) :
    DelaunayEquiv (DelaunayFlipWord.append U W)
      (DelaunayFlipWord.append U V) := by
  induction h with
  | refl W => exact DelaunayEquiv.refl _
  | symm W V h ih => exact DelaunayEquiv.symm _ _ ih
  | trans W V Z h₁ h₂ ih₁ ih₂ => exact DelaunayEquiv.trans _ _ _ ih₁ ih₂
  | step kind W V hmove =>
      exact DelaunayEquiv.step kind _ _
        (DelaunayMoveList.append_left hmove U.flips)

/-- Concatenating equivalent words on either side preserves equivalence. -/
theorem DelaunayEquiv.append {W₁ W₂ V₁ V₂ : DelaunayFlipWord n}
    (hW : DelaunayEquiv W₁ W₂) (hV : DelaunayEquiv V₁ V₂) :
    DelaunayEquiv (DelaunayFlipWord.append W₁ V₁)
      (DelaunayFlipWord.append W₂ V₂) :=
  DelaunayEquiv.trans _ _ _
    (DelaunayEquiv.append_right hW V₁)
    (DelaunayEquiv.append_left hV W₂)

/-- Concatenation descends to equivalence classes of Delaunay flip words. -/
def delaunayQuotientMul {n : ℕ} :
    DelaunayQuotient n → DelaunayQuotient n → DelaunayQuotient n :=
  Quot.lift₂ (fun W V => Quot.mk _ (DelaunayFlipWord.append W V))
    (by
      intro W V₁ V₂ hV
      exact Quot.sound (DelaunayEquiv.append_left hV W))
    (by
      intro W₁ W₂ V hW
      exact Quot.sound (DelaunayEquiv.append_right hW V))

/-- The class of the empty flip word is the identity for quotient composition. -/
def delaunayQuotientOne {n : ℕ} : DelaunayQuotient n :=
  Quot.mk _ (⟨[]⟩ : DelaunayFlipWord n)

@[simp] theorem delaunayQuotientMul_mk {n : ℕ} (W V : DelaunayFlipWord n) :
    delaunayQuotientMul (Quot.mk _ W : DelaunayQuotient n) (Quot.mk _ V : DelaunayQuotient n)
      = (Quot.mk _ (DelaunayFlipWord.append W V) : DelaunayQuotient n) := rfl

instance : Monoid (DelaunayQuotient n) where
  one := delaunayQuotientOne
  mul := delaunayQuotientMul
  one_mul := by
    intro x
    induction x using Quot.inductionOn with
    | _ W => rfl
  mul_one := by
    intro x
    induction x using Quot.inductionOn with
    | _ W =>
      show delaunayQuotientMul (Quot.mk _ W : DelaunayQuotient n)
          (delaunayQuotientOne : DelaunayQuotient n) = (Quot.mk _ W : DelaunayQuotient n)
      have h1 : (delaunayQuotientOne : DelaunayQuotient n)
          = (Quot.mk _ (⟨[]⟩ : DelaunayFlipWord n) : DelaunayQuotient n) := rfl
      rw [h1, delaunayQuotientMul_mk]
      simp only [DelaunayFlipWord.append, List.append_nil]
      rfl
  mul_assoc := by
    intro x y z
    induction x using Quot.inductionOn with
    | _ W =>
      induction y using Quot.inductionOn with
      | _ V =>
        induction z using Quot.inductionOn with
        | _ U =>
          apply Quot.sound
          simp only [DelaunayFlipWord.append, List.append_assoc]
          exact DelaunayEquiv.refl _

@[simp] theorem rohozhkinQuotientMatrix_mk {n : ℕ}
    (W : DelaunayFlipWord n) :
    rohozhkinQuotientMatrix (Quot.mk _ W) = rohozhkinMatrix W := rfl

/-- The descended matrix readout respects quotient composition. -/
theorem rohozhkinQuotientMatrix_mul {n : ℕ}
    (x y : DelaunayQuotient n) :
    rohozhkinQuotientMatrix (x * y) =
      rohozhkinQuotientMatrix x * rohozhkinQuotientMatrix y := by
  induction x using Quot.inductionOn with
  | _ W =>
    induction y using Quot.inductionOn with
    | _ V =>
      show rohozhkinQuotientMatrix (delaunayQuotientMul (Quot.mk _ W : DelaunayQuotient n)
          (Quot.mk _ V : DelaunayQuotient n))
        = rohozhkinQuotientMatrix (Quot.mk _ W : DelaunayQuotient n) *
          rohozhkinQuotientMatrix (Quot.mk _ V : DelaunayQuotient n)
      rw [delaunayQuotientMul_mk, rohozhkinQuotientMatrix_mk, rohozhkinQuotientMatrix_mk]
      exact rohozhkinMatrix_append W V
/-- The descended matrix readout sends the empty word class to the identity. -/
@[simp] theorem rohozhkinQuotientMatrix_one {n : ℕ} :
    rohozhkinQuotientMatrix (1 : DelaunayQuotient n) = 1 := rfl

end InfoGeometry.Topology.Delaunay
