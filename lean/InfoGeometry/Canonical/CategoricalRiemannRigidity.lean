/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.ColimitRigidityFixedLocusBridge

namespace InfoGeometry.Canonical.CategoricalRiemannRigidity

open InfoGeometry.Canonical.ColimitRigidityFixedLocusBridge

/-- A zero of `f` whose real part lies in the open critical strip. -/
def IsCriticalStripZero (f : ℂ → ℂ) (s : ℂ) : Prop :=
  f s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- Every selected zero lies on the critical line exactly when every selected
zero is fixed by `s ↦ 1 - star s`. -/
theorem criticalStripZeros_on_line_iff_fixed_by_reflection (f : ℂ → ℂ) :
    (∀ s, IsCriticalStripZero f s → s.re = 1 / 2) ↔
      (∀ s, IsCriticalStripZero f s → s = 1 - star s) := by
  constructor
  · intro h s hs
    exact (critical_line_fixed_locus_iff s).2 (h s hs)
  · intro h s hs
    exact (critical_line_fixed_locus_iff s).1 (h s hs)

/-- The usual critical-strip formulation of the Riemann hypothesis. This is a
definition, not a proof of the hypothesis. -/
def RiemannHypothesisCriticalStrip : Prop :=
  ∀ s, IsCriticalStripZero riemannZeta s → s.re = 1 / 2

/-- Reflection-fixed formulation of the same zero-location assertion. This
does not provide a categorical or spectral realization of zeta zeros. -/
def RiemannZeroReflectionRigidity : Prop :=
  ∀ s, IsCriticalStripZero riemannZeta s → s = 1 - star s

theorem riemannHypothesisCriticalStrip_iff_zeroReflectionRigidity :
    RiemannHypothesisCriticalStrip ↔ RiemannZeroReflectionRigidity :=
  criticalStripZeros_on_line_iff_fixed_by_reflection riemannZeta

/-- Invariance under the anti-linear critical-line reflection does not imply
that every point is fixed by it. The two-point set below is reflection
invariant while lying off the critical line. -/
theorem reflection_invariant_set_does_not_force_critical_line :
    ∃ S : Set ℂ, (∀ s ∈ S, 1 - star s ∈ S) ∧
      ∃ s ∈ S, s.re ≠ 1 / 2 := by
  let z₀ : ℂ := 2 + 3 * Complex.I
  let S : Set ℂ := insert z₀ {1 - star z₀}
  refine ⟨S, ?_, z₀, ?_, ?_⟩
  · intro s hs
    rcases Set.mem_insert_iff.mp hs with h | h
    · subst s
      simp [S]
    · subst s
      simp [S]
  · simp [S]
  · simp [z₀]
    norm_num

end InfoGeometry.Canonical.CategoricalRiemannRigidity
