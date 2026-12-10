/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.Cl44LeftIdealSplitSedenionSynthesis
set_option autoImplicit false

/-!
# Null-half annihilation in the repository's split-sedenion pair algebra

This file uses the canonical Zorn split-octonion carrier and the existing
`sedenionMul` on its pair carrier. It gives one explicit nonzero null-half
annihilator. It does not duplicate a second Cayley–Dickson or Zorn model.
-/

namespace InfoGeometry.Synthesis.SplitOctonionPairCounterexample

open InfoGeometry.Canonical.SplitOctonionParaKahlerNullCone
open InfoGeometry.Canonical.ZornSplitOctonionFin8Bridge
open InfoGeometry.Synthesis.Cl44LeftIdealSplitSedenionSynthesis

/-- `zornE0` is a nonzero null element for the split-octonion quadratic form. -/
theorem zornE0_has_zero_norm : zornNorm (zornE0 : ZornSplitOctonion ℝ) = 0 := by
  norm_num [zornNorm, zornE0, vec3Dot]

/-- The conjugate of the upper Peirce idempotent is the lower one. -/
theorem zornConj_zornE0_eq_zornE1 :
    zornConj (zornE0 : ZornSplitOctonion ℝ) = zornE1 := by
  ext <;> simp [zornConj, zornE0, zornE1]

/-- In the actual owner pair product, the null first-half idempotent
annihilates its conjugate placed in the second half. -/
theorem null_half_annihilates_conjugate_opposite_half :
    zornNorm (zornE0 : ZornSplitOctonion ℝ) = 0 ∧
    ((zornE0 : ZornSplitOctonion ℝ), (zornZero : ZornSplitOctonion ℝ)) ≠ sedenionZero ∧
    ((zornZero : ZornSplitOctonion ℝ), zornConj (zornE0 : ZornSplitOctonion ℝ)) ≠
      sedenionZero ∧
    sedenionMul ((zornE0 : ZornSplitOctonion ℝ), (zornZero : ZornSplitOctonion ℝ))
      ((zornZero : ZornSplitOctonion ℝ), zornConj (zornE0 : ZornSplitOctonion ℝ)) =
        sedenionZero := by
  refine ⟨zornE0_has_zero_norm, ?_, ?_, ?_⟩
  · intro h
    have h1 : (zornE0 : ZornSplitOctonion ℝ).a = (zornZero : ZornSplitOctonion ℝ).a :=
      congrArg (fun p : SplitSedenion ℝ => p.1.a) h
    norm_num [zornE0, zornZero] at h1
  · rw [zornConj_zornE0_eq_zornE1]
    intro h
    have h1 : (zornE1 : ZornSplitOctonion ℝ).b = (zornZero : ZornSplitOctonion ℝ).b :=
      congrArg (fun p : SplitSedenion ℝ => p.2.b) h
    norm_num [zornE1, zornZero] at h1
  rw [zornConj_zornE0_eq_zornE1]
  simp [sedenionMul, sedenionZero, zornAdd, zornE0, zornE1, zornZero,
    zornMul, zornConj, vec3Dot, vec3Cross]
  constructor <;> funext k <;> fin_cases k <;> norm_num [vec3Cross, vec3Dot]

end InfoGeometry.Synthesis.SplitOctonionPairCounterexample
