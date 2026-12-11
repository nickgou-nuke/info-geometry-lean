/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import InfoGeometry.Analysis.LogVolumePathIntegral
import InfoGeometry.Projective.Bridge
set_option autoImplicit false

/-!
# Calculus of the finite positive-orthant logarithmic potential

This owner works on the concrete open cone chart, not on the projective
quotient.  The quotient-valued `PositiveRay` is therefore not silently given
a manifold structure.  The coordinate logarithm is a genuine smooth scalar
potential on the finite-dimensional positive orthant, with its native
Fréchet derivative exposed for later pullback constructions.
-/

noncomputable section

namespace InfoGeometry.Analysis.PositiveOrthantLogPotentialCalculus

open InfoGeometry.Projective
open InfoGeometry.Analysis.LogVolumePathIntegral
open InfoGeometry.Analysis.LogVolumeExactDifferential
open MeasureTheory
open scoped Interval

variable {α : Type*} [Fintype α]

abbrev Chart (α : Type*) := EuclideanSpace ℝ α

noncomputable def coordinateCLM (i : α) : Chart α →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv α ℝ).toContinuousLinearMap

def coordinateLogPotential (i : α) : Chart α → ℝ :=
  fun x => Real.log (x i)

/-- The actual second derivative of the negative logarithmic potential on the
positive half-line.  This is the scalar Burg Hessian, stated for the
derivative operator itself rather than as a numerical comparison. -/
theorem deriv2_neg_log (y : ℝ) :
    deriv^[2] (fun x : ℝ => -Real.log x) y = y⁻¹ ^ 2 := by
  have hfirst : deriv (fun x : ℝ => -Real.log x) = fun x => -x⁻¹ := by
    funext x
    change deriv (-Real.log) x = _
    rw [deriv.neg, Real.deriv_log]
  change deriv (deriv (fun x : ℝ => -Real.log x)) y = _
  rw [hfirst]
  change deriv (-(fun x : ℝ => x⁻¹)) y = _
  rw [deriv.neg, deriv_inv]
  rw [neg_neg, inv_pow]

/-- The actual second derivative of the entropy potential `y log y` on the
positive half-line. -/
theorem deriv2_mul_log_eq_inv (y : ℝ) :
    deriv^[2] (fun x : ℝ => x * Real.log x) y = y⁻¹ := by
  simpa using Real.deriv2_mul_log y

/-- The two scalar Hessians differ at every positive point other than one. -/
theorem neg_log_hessian_ne_entropy_hessian {y : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) :
    deriv^[2] (fun x : ℝ => -Real.log x) y ≠
      deriv^[2] (fun x : ℝ => x * Real.log x) y := by
  rw [deriv2_neg_log y, deriv2_mul_log_eq_inv]
  intro h
  have hsq : y⁻¹ ^ 2 = y⁻¹ := h
  have hfactor : y⁻¹ * (y⁻¹ - 1) = 0 := by nlinarith [hsq]
  have hy0 : y⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hy)
  have hone : y⁻¹ = 1 := by
    rcases mul_eq_zero.mp hfactor with hz | hone
    · exact (hy0 hz).elim
    · linarith
  have : y = 1 := by
    apply (inv_eq_one).mp hone
  exact hy1 this

theorem coordinateCLM_apply (i : α) (x : Chart α) :
    coordinateCLM i x = x i := by
  simp [coordinateCLM]

theorem hasFDerivAt_coordinateLogPotential
    (i : α) {x : Chart α} (hx : x i ≠ 0) :
    HasFDerivAt (coordinateLogPotential i)
      ((1 / x i) • coordinateCLM i) x := by
  have hcoord : HasFDerivAt (coordinateCLM i) (coordinateCLM i) x :=
    (coordinateCLM i).hasFDerivAt
  have hlog : HasDerivAt Real.log (1 / (x i)) (x i) :=
    by simpa [one_div] using Real.hasDerivAt_log hx
  convert hlog.comp_hasFDerivAt x hcoord using 1
  · ext y
    simp [coordinateLogPotential, coordinateCLM_apply]

theorem differentiableOn_coordinateLogPotential
    (i : α) :
    DifferentiableOn ℝ (coordinateLogPotential i)
      (interior (positiveOrthantCone (α := α) : Set (Chart α))) := by
  intro x hx
  have hxi : 0 < x i :=
    (mem_interior_positiveOrthantCone_iff (α := α) x).mp hx i
  exact (hasFDerivAt_coordinateLogPotential i (ne_of_gt hxi)).differentiableAt.differentiableWithinAt

theorem coordinateLogPotential_contDiffOn
    (i : α) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (coordinateLogPotential i)
      (interior (positiveOrthantCone (α := α) : Set (Chart α))) := by
  intro x hx
  have hxi : 0 < x i :=
    (mem_interior_positiveOrthantCone_iff (α := α) x).mp hx i
  have hlog : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Real.log (x i) :=
    (Real.contDiffAt_log).2 (ne_of_gt hxi)
  exact (hlog.comp x ((coordinateCLM i).contDiff.contDiffAt)).contDiffWithinAt

theorem integral_coordinateLogRate_eq_potential_sub
    (i : α) {γ : ℝ → Chart α} {a b : ℝ}
    (hγ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ γ t)
    (hpos : ∀ t ∈ Set.uIcc a b, 0 < γ t i)
    (hint : IntervalIntegrable
      (logVolumeDifferential (fun t => γ t i)) volume a b) :
    ∫ t in a..b, logVolumeDifferential (fun t => γ t i) t =
      coordinateLogPotential i (γ b) - coordinateLogPotential i (γ a) := by
  rw [InfoGeometry.Analysis.LogVolumePathIntegral.integral_logVolumeDifferential_eq_sub
    (Q := fun t => γ t i) (a := a) (b := b)
    (fun t ht => (coordinateCLM i).differentiableAt.comp t (hγ t ht))
    (fun t ht => ne_of_gt (hpos t ht)) hint]
  rfl

end InfoGeometry.Analysis.PositiveOrthantLogPotentialCalculus

end noncomputable section
