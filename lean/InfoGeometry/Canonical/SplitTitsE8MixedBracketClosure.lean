/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.MagicSquareTitsBracket
import InfoGeometry.Canonical.NativeTitsE8Carrier
import Mathlib.Algebra.Lie.Basic

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure

open InfoGeometry.Algebra.MagicSquareTitsBracket
open InfoGeometry.Canonical.NativeTitsE8Carrier
open InfoGeometry.Canonical.SplitFreudenthalTitsE8Carrier

/-- Composite linear equivalence `SplitE8Lie ≃ₗ[ℝ] SplitTitsE8Carrier`. -/
def splitE8ToSplitTitsE8Equiv :
    SplitE8Lie ≃ₗ[ℝ] SplitTitsE8Carrier :=
  splitE8LinearEquiv.trans nativeToSplitTitsE8Equiv

/-- The transported Tits mixed bracket on `SplitTitsE8Carrier`. -/
def mixedBracket : SplitTitsE8Carrier → SplitTitsE8Carrier → SplitTitsE8Carrier :=
  fun x y => splitE8ToSplitTitsE8Equiv (magicBracketLM (splitE8ToSplitTitsE8Equiv.symm x) (splitE8ToSplitTitsE8Equiv.symm y))

/-- Antisymmetry of the transported bracket. -/
theorem mixedBracket_antisymm (x y : SplitTitsE8Carrier) :
    mixedBracket x y = -mixedBracket y x := by
  rw [mixedBracket, mixedBracket]
  rw [magicBracketLM_antisymm]
  simp [LinearMap.neg_apply]

/-- Source-side Jacobi identity on `SplitE8Lie`. -/
theorem source_jacobi (X Y Z : SplitE8Lie) :
    magicBracketLM X (magicBracketLM Y Z) +
      magicBracketLM Y (magicBracketLM Z X) +
      magicBracketLM Z (magicBracketLM X Y) = 0 := by
  have h := lie_jacobi X Y Z
  change magicBracketLM X (magicBracketLM Y Z) +
    magicBracketLM Y (magicBracketLM Z X) +
    magicBracketLM Z (magicBracketLM X Y) = 0 at h
  exact h

/-- Jacobi identity for the transported bracket. -/
theorem mixedBracket_jacobi (x y z : SplitTitsE8Carrier) :
    mixedBracket x (mixedBracket y z) + mixedBracket y (mixedBracket z x) +
      mixedBracket z (mixedBracket x y) = 0 := by
  let X := splitE8ToSplitTitsE8Equiv.symm x
  let Y := splitE8ToSplitTitsE8Equiv.symm y
  let Z := splitE8ToSplitTitsE8Equiv.symm z
  have hsrc := source_jacobi X Y Z
  calc
    mixedBracket x (mixedBracket y z) + mixedBracket y (mixedBracket z x) +
      mixedBracket z (mixedBracket x y)
        = splitE8ToSplitTitsE8Equiv (
            magicBracketLM X (magicBracketLM Y Z) +
            magicBracketLM Y (magicBracketLM Z X) +
            magicBracketLM Z (magicBracketLM X Y)) := by
          simp [mixedBracket, X, Y, Z, ← LinearMap.map_add]
        _ = splitE8ToSplitTitsE8Equiv 0 := by rw [hsrc]
        _ = 0 := by simp [LinearMap.map_zero]

/-- The `MixedTitsBracketData` instance discharging the debt. -/
def mixedTitsBracketData : MixedTitsBracketData :=
  ⟨mixedBracket, mixedBracket_antisymm, mixedBracket_jacobi⟩

end InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure