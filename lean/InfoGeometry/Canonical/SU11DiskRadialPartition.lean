/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Radial integral on a truncated unit disk

This file proves the finite-radius radial integral associated with the real first
coordinate of the SU(1,1) moment map and its invariant area density. The theorem
uses the actual radial density 8 pi rho r / (1-r²)²; it is not an assertion about
the full disk integral or a change-of-variables theorem for the disk measure.
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace InfoGeometry.Canonical.SU11DiskRadialPartition

/-- The real radial component rho (1+r²)/(1-r²) of the disk moment map. -/
def momentRadius (rho r : ℝ) : ℝ := rho * (1 + r ^ 2) / (1 - r ^ 2)

/-- The radial integrand obtained from the disk area density
4 rho / (1-|z|²)² after angular integration. -/
def radialIntegrand (rho t r : ℝ) : ℝ :=
  8 * Real.pi * rho * r / (1 - r ^ 2) ^ 2 * Real.exp (-t * momentRadius rho r)

/-- A primitive for the truncated radial partition integrand. -/
def radialPrimitive (rho t r : ℝ) : ℝ :=
  -(2 * Real.pi / t) * Real.exp (-t * momentRadius rho r)

theorem momentRadius_hasDerivAt (rho r : ℝ) (hr : 1 - r ^ 2 ≠ 0) :
    HasDerivAt (momentRadius rho) (4 * rho * r / (1 - r ^ 2) ^ 2) r := by
  have hnum : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    convert (((hasDerivAt_id r).pow 2).add_const 1) using 1
    · funext x
      simp [id_eq, add_comm]
    · simp [id_eq]
  have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2) using 1
    · funext x
      simp [id_eq]
    · simp [id_eq]
  have hnum' : HasDerivAt (fun x : ℝ => rho * (1 + x ^ 2)) (rho * (2 * r)) r := by
    simpa [mul_comm] using hnum.const_mul rho
  have hquot := hnum'.div hden hr
  change HasDerivAt (fun x : ℝ => rho * (1 + x ^ 2) / (1 - x ^ 2)) _ r
  convert hquot using 1
  field_simp [hr]
  ring

theorem radialPrimitive_hasDerivAt (rho t r : ℝ) (ht : t ≠ 0)
    (hr : 1 - r ^ 2 ≠ 0) :
    HasDerivAt (radialPrimitive rho t) (radialIntegrand rho t r) r := by
  have hJ := momentRadius_hasDerivAt rho r hr
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (-t * momentRadius rho x))
      (Real.exp (-t * momentRadius rho r) * (-t * (4 * rho * r / (1 - r ^ 2) ^ 2))) r := by
    simpa [mul_comm] using (hJ.const_mul (-t)).exp
  change HasDerivAt (fun x : ℝ => -(2 * Real.pi / t) *
    Real.exp (-t * momentRadius rho x)) _ r
  convert hExp.const_mul (-(2 * Real.pi / t)) using 1
  dsimp [radialIntegrand]
  field_simp [ht]
  ring

/-- Exact radial partition integral through any radius strictly inside the unit disk. -/
theorem radial_partition_integral (rho t R : ℝ) (ht : 0 < t)
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    (∫ r in (0 : ℝ)..R, radialIntegrand rho t r) =
      (2 * Real.pi / t) *
        (Real.exp (-t * rho) - Real.exp (-t * momentRadius rho R)) := by
  have hden (r : ℝ) (hr : r ∈ Set.Icc 0 R) : 1 - r ^ 2 ≠ 0 := by
    have hrle : r ≤ R := hr.2
    have hr_lt_one : r < 1 := lt_of_le_of_lt hrle hR1
    have hsq : r ^ 2 < 1 := by nlinarith [hr.1]
    linarith
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (radialPrimitive rho t) (radialIntegrand rho t r) r := by
    intro r hr
    exact radialPrimitive_hasDerivAt rho t r ht.ne' (hden r ⟨hr.1.le, hr.2.le⟩)
  have hcont : ContinuousOn (radialPrimitive rho t) (Set.Icc 0 R) := by
    intro r hr
    exact (radialPrimitive_hasDerivAt rho t r ht.ne' (hden r hr)).continuousAt.continuousWithinAt
  have hJcont : ContinuousOn (momentRadius rho) (Set.Icc 0 R) := by
    change ContinuousOn (fun r : ℝ => rho * (1 + r ^ 2) / (1 - r ^ 2)) _
    exact (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_id.pow 2))).div
        (continuousOn_const.sub (continuousOn_id.pow 2)) hden
  have hradcont : ContinuousOn (radialIntegrand rho t) (Set.Icc 0 R) := by
    change ContinuousOn (fun r : ℝ =>
      8 * Real.pi * rho * r / (1 - r ^ 2) ^ 2 *
        Real.exp (-t * momentRadius rho r)) _
    have hnum : ContinuousOn (fun r : ℝ => 8 * Real.pi * rho * r) (Set.Icc 0 R) := by
      exact continuousOn_const.mul continuousOn_id
    have hden' : ContinuousOn (fun r : ℝ => (1 - r ^ 2) ^ 2) (Set.Icc 0 R) := by
      exact (continuousOn_const.sub (continuousOn_id.pow 2)).pow 2
    apply (hnum.div hden' (fun r hr => pow_ne_zero 2 (hden r hr))).mul
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hJcont)
  have hint : IntervalIntegrable (radialIntegrand rho t) volume 0 R := by
    exact hradcont.intervalIntegrable_of_Icc hR0
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0 hcont hderiv hint
  rw [hFTC]
  simp only [radialPrimitive]
  have hzero : momentRadius rho 0 = rho := by simp [momentRadius]
  rw [hzero]
  ring

end InfoGeometry.Canonical.SU11DiskRadialPartition
