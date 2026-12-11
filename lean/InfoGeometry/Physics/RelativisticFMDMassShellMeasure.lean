/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.RealDiracHamiltonian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false

/-!
# Invariant mass-shell measure for relativistic FMD

This module defines the standard Lorentz-invariant measure on the positive
energy sheet of the mass shell for a given mass `m` and speed of light `c`.
The measure is defined on the three-dimensional momentum space `Fin 3 → ℝ`
with density `1 / (2 * E(p))` with respect to Lebesgue volume.

This provides the "mass-shell measure" requested by the forward-tube
contract. It does not yet derive the Bessel-function closed form for the
overlap integral or the covariant Dirac spinor action.
-/

noncomputable section

namespace InfoGeometry.Physics

open MeasureTheory
open scoped BigOperators
open RealDiracHamiltonian

/-- The standard relativistic mass-shell measure on three-momentum space.
For a measurable function `f`, `∫ p, f p ∂(massShellMeasure m c)` is
`∫ p, f p / (2 * energy p m c) dp`. -/
def massShellMeasure (m c : ℝ) : Measure (Fin 3 → ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (1 / (2 * energy p m c)))

/-- The energy function is strictly positive for massive particles (m > 0)
provided the speed of light is nonzero. -/
theorem energy_pos_of_massive {m c : ℝ} (hm : 0 < m) (hc : c ≠ 0) (p : Fin 3 → ℝ) :
    0 < energy p m c := by
  apply energy_pos
  unfold dispersion
  have h1 : 0 ≤ c ^ 2 * ∑ i, p i ^ 2 := by
    positivity
  have hc4 : 0 < c ^ 4 := by
    convert pow_pos (sq_pos_of_ne_zero hc) 2 using 1 <;> ring
  have h2 : 0 < m ^ 2 * c ^ 4 :=
    mul_pos (sq_pos_of_ne_zero hm.ne') hc4
  linarith

/-- The mass-shell density is measurable. -/
theorem measurable_massShell_density (m c : ℝ) :
    Measurable (fun p : Fin 3 → ℝ => ENNReal.ofReal (1 / (2 * energy p m c))) := by
  apply Measurable.ennreal_ofReal
  apply Measurable.div
  · exact measurable_const
  · apply Measurable.const_mul
    apply Measurable.sqrt
    unfold dispersion
    fun_prop

/-- For massive particles, the mass-shell measure is a finite measure on any
compact set of momenta. -/
theorem massShellMeasure_isLocallyFinite {m c : ℝ} (hm : 0 < m) (hc : c ≠ 0) :
    IsLocallyFiniteMeasure (massShellMeasure m c) := by
  rw [massShellMeasure]
  apply IsLocallyFiniteMeasure.withDensity_ofReal
  have hdisp : Continuous (fun p : Fin 3 → ℝ => dispersion p m c) := by
    unfold dispersion
    fun_prop
  have henergy : Continuous (fun p : Fin 3 → ℝ => energy p m c) :=
    Real.continuous_sqrt.comp hdisp
  have hden : ∀ p : Fin 3 → ℝ, 2 * energy p m c ≠ 0 := by
    intro p
    exact (mul_pos (by norm_num) (energy_pos_of_massive hm hc p)).ne'
  exact continuous_const.div (continuous_const.mul henergy) hden

end InfoGeometry.Physics
