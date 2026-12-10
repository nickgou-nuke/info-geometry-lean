/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.Cl44LeftIdealSplitSedenionSynthesis
set_option autoImplicit false

/-!
# A concrete cross-sector product counterexample in the split-sedenion pair model

This file reuses the repository's `SplitSedenion ℝ` carrier and its
`sedenionMul`. The factor `(zornOne, zornZero)` lies in the first Cayley–Dickson
summand and `sedenionEll` in the second. Their product is the nonzero second
summand unit. This refutes universal cross-summand annihilation in this model;
it makes no claim about electromagnetic observables or dark matter.
-/

namespace InfoGeometry.Synthesis.GeometricDarkSectorCounterexample

open InfoGeometry.Canonical.SplitOctonionParaKahlerNullCone
open InfoGeometry.Canonical.ZornSplitOctonionFin8Bridge
open InfoGeometry.Synthesis.Cl44LeftIdealSplitSedenionSynthesis

/-- The first-summand unit acts nontrivially on the second-summand unit. -/
theorem visibleUnit_times_shadowUnit_eq_shadow :
    sedenionMul ((zornOne : ZornSplitOctonion ℝ), (zornZero : ZornSplitOctonion ℝ))
        (sedenionEll : SplitSedenion ℝ) = sedenionEll := by
  exact (splitSedenion_chiral_sheet_shift_laws
    (zornOne : ZornSplitOctonion ℝ) (zornZero : ZornSplitOctonion ℝ)).2.1

/-- In this concrete carrier the cross-summand product is not zero. -/
theorem visibleUnit_times_shadowUnit_ne_zero :
    sedenionMul ((zornOne : ZornSplitOctonion ℝ), (zornZero : ZornSplitOctonion ℝ))
        (sedenionEll : SplitSedenion ℝ) ≠ sedenionZero := by
  rw [visibleUnit_times_shadowUnit_eq_shadow]
  intro h
  have hcoord : (zornOne : ZornSplitOctonion ℝ).a = (zornZero : ZornSplitOctonion ℝ).a :=
    congrArg (fun p : SplitSedenion ℝ => p.2.a) h
  norm_num [sedenionEll, sedenionZero, zornOne, zornZero] at hcoord

/-- Universal annihilation between the two displayed pair summands fails. -/
theorem first_summand_not_annihilating_second_summand :
    ¬ ∀ a b : ZornSplitOctonion ℝ,
      sedenionMul (a, zornZero) (zornZero, b) = sedenionZero := by
  intro h
  have hzero := h zornOne zornOne
  have hcross : sedenionMul
      ((zornOne : ZornSplitOctonion ℝ), (zornZero : ZornSplitOctonion ℝ))
      ((zornZero : ZornSplitOctonion ℝ), (zornOne : ZornSplitOctonion ℝ)) = sedenionEll := by
    exact (splitSedenion_chiral_sheet_shift_laws
      (zornOne : ZornSplitOctonion ℝ) (zornZero : ZornSplitOctonion ℝ)).2.1
  have hEllZero : (sedenionEll : SplitSedenion ℝ) = sedenionZero := hcross.symm.trans hzero
  have hcoord : (zornOne : ZornSplitOctonion ℝ).a = (zornZero : ZornSplitOctonion ℝ).a :=
    congrArg (fun p : SplitSedenion ℝ => p.2.a) hEllZero
  norm_num [zornOne, zornZero] at hcoord

end InfoGeometry.Synthesis.GeometricDarkSectorCounterexample
