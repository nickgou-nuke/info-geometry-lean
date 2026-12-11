/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55GlobalSheetParaMetricBridge
import InfoGeometry.Clifford.Cl55MetriplecticReduction
set_option autoImplicit false

/-!
# Pin and para factorizations of the native metriplectic maps

The inverse positive duality is the negative-volume Pin sheet action after
the inverse neutral polar duality. The inverse skew duality is the existing
para involution after that same neutral duality. These are equalities of
native linear maps, so they factor the existing reduced GENERIC operators
without changing their carriers or their Casimir hypotheses.

The neutral polar remains indefinite. Positivity belongs to the existing
positive metric and its reduced dissipative map, not to the neutral sharp.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl55PinMetriplecticFactorization

open Clifford55 Cl55ParaKahlerMetric ParaKahler55SUSYClosure
open Cl55GlobalSheetParaMetricBridge Cl55MetriplecticReduction
open InfoGeometry.Thermo InfoGeometry.Thermo.GenericMetriplecticFlow

/-- Symmetry moves the selected Pin sign operator to the first polar slot. -/
theorem polar_globalSheet_left (u v : V55) :
    Q55.polarBilin (pinTwistedAction globalSheetPin u) v = positiveMetric u v := by
  calc
    Q55.polarBilin (pinTwistedAction globalSheetPin u) v =
        Q55.polarBilin v (pinTwistedAction globalSheetPin u) :=
      QuadraticMap.polar_comm Q55 _ _
    _ = positiveMetric v u := (positiveMetric_eq_polar_globalSheet v u).symm
    _ = positiveMetric u v := positiveMetric_symm v u

/-- Both separating directions of the native neutral polar follow from the
already certified nondegenerate positive metric and its actual Pin factor. -/
theorem q55Polar_nondegenerate : Q55.polarBilin.Nondegenerate := by
  constructor
  · intro u hu
    apply positiveMetric_nondegenerate.1 u
    intro v
    rw [positiveMetric_eq_polar_globalSheet]
    exact hu _
  · intro v hv
    apply positiveMetric_nondegenerate.2 v
    intro u
    rw [← polar_globalSheet_left]
    exact hv _

private theorem para_twice (v : V55) : paraKahlerK (paraKahlerK v) = v :=
  congrArg (fun f : Module.End ℝ V55 => f v) paraKahlerK_sq

/-- The native quadratic anti-isometry polarizes with the same minus sign. -/
theorem polar_para_anti_isometry (u v : V55) :
    Q55.polarBilin (paraKahlerK u) (paraKahlerK v) = -Q55.polarBilin u v := by
  change Q55 (paraKahlerK u + paraKahlerK v) -
    Q55 (paraKahlerK u) - Q55 (paraKahlerK v) = -(Q55 (u + v) - Q55 u - Q55 v)
  rw [← map_add, paraKahlerK_anti_isometry, paraKahlerK_anti_isometry,
    paraKahlerK_anti_isometry]
  ring

/-- The existing skew form uses the para operator in the first polar slot. -/
theorem diagonalOmega_eq_polar_para_left (u v : V55) :
    diagonalOmega u v = Q55.polarBilin (paraKahlerK u) v := by
  rw [diagonalOmega_eq_neg_polar_para]
  simpa only [para_twice] using (polar_para_anti_isometry u (paraKahlerK v)).symm

/-- Exact positive sharp factorization: H-sharp = sheet-Pin action after B-sharp. -/
theorem positiveSharp_eq_globalSheet_polarSharp :
    (positiveMetric.toDual positiveMetric_nondegenerate).symm.toLinearMap =
      (pinTwistedAction globalSheetPin).comp
        (LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap := by
  apply LinearMap.ext
  intro α
  apply (positiveMetric.toDual positiveMetric_nondegenerate).injective
  change (positiveMetric.toDual positiveMetric_nondegenerate)
      ((positiveMetric.toDual positiveMetric_nondegenerate).symm α) =
    (positiveMetric.toDual positiveMetric_nondegenerate)
      ((pinTwistedAction globalSheetPin).comp
        ((LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap) α)
  rw [(positiveMetric.toDual positiveMetric_nondegenerate).apply_symm_apply α]
  apply LinearMap.ext
  intro v
  change α v = positiveMetric
    (pinTwistedAction globalSheetPin
      ((LinearMap.BilinForm.toDual
        (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
        q55Polar_nondegenerate).symm α)) v
  rw [← polar_globalSheet_left, pinTwistedAction_globalSheetPin_involutive]
  exact (LinearMap.BilinForm.apply_toDual_symm_apply α v).symm

/-- Exact skew sharp factorization: Omega-sharp = para involution after B-sharp. -/
theorem diagonalSharp_eq_para_polarSharp :
    (diagonalOmega.toDual diagonalOmega_nondegenerate).symm.toLinearMap =
      paraKahlerK.comp
        (LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap := by
  apply LinearMap.ext
  intro α
  apply (diagonalOmega.toDual diagonalOmega_nondegenerate).injective
  change (diagonalOmega.toDual diagonalOmega_nondegenerate)
      ((diagonalOmega.toDual diagonalOmega_nondegenerate).symm α) =
    (diagonalOmega.toDual diagonalOmega_nondegenerate)
      (paraKahlerK.comp ((LinearMap.BilinForm.toDual
        (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
        q55Polar_nondegenerate).symm.toLinearMap) α)
  rw [(diagonalOmega.toDual diagonalOmega_nondegenerate).apply_symm_apply α]
  apply LinearMap.ext
  intro v
  change α v = diagonalOmega
    (paraKahlerK ((LinearMap.BilinForm.toDual
      (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
      q55Polar_nondegenerate).symm α)) v
  rw [diagonalOmega_eq_polar_para_left, para_twice]
  exact (LinearMap.BilinForm.apply_toDual_symm_apply α v).symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The owned congruence reduction factors through the actual sheet Pin action. -/
theorem reducedSharp_positive_factorization (C : V55 →ₗ[ℝ] V) :
    BilinearMetriplecticReduction.reducedSharp positiveMetric
      positiveMetric_nondegenerate C =
      C.comp ((pinTwistedAction globalSheetPin).comp
        ((LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap.comp
          C.dualMap)) := by
  simp only [BilinearMetriplecticReduction.reducedSharp,
    positiveSharp_eq_globalSheet_polarSharp, LinearMap.comp_assoc]

/-- The reversible reduction factors through the actual para involution. -/
theorem reducedSharp_skew_factorization (P : V55 →ₗ[ℝ] V) :
    BilinearMetriplecticReduction.reducedSharp diagonalOmega
      diagonalOmega_nondegenerate P =
      P.comp (paraKahlerK.comp
        ((LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap.comp
          P.dualMap)) := by
  simp only [BilinearMetriplecticReduction.reducedSharp,
    diagonalSharp_eq_para_polarSharp, LinearMap.comp_assoc]

/-- The existing GENERIC reversible map is P K B-sharp P-star, with exactly
the existing entropy and energy Casimir hypotheses. -/
theorem reducedSystem_L_factorization (P C : Module.End ℝ V55) (dH dS : Covector V55)
    (hS : P.dualMap dS = 0) (hE : C.dualMap dH = 0) :
    (reducedSystem P C dH dS hS hE).L =
      P.comp (paraKahlerK.comp
        ((LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap.comp
          P.dualMap)) :=
  reducedSharp_skew_factorization P

/-- The existing GENERIC dissipative map is C S B-sharp C-star; S is the
twisted action of the concrete negative-volume Pin element. -/
theorem reducedSystem_M_factorization (P C : Module.End ℝ V55) (dH dS : Covector V55)
    (hS : P.dualMap dS = 0) (hE : C.dualMap dH = 0) :
    (reducedSystem P C dH dS hS hE).M =
      C.comp ((pinTwistedAction globalSheetPin).comp
        ((LinearMap.BilinForm.toDual
          (Q55.polarBilin : LinearMap.BilinForm ℝ V55)
          q55Polar_nondegenerate).symm.toLinearMap.comp
          C.dualMap)) :=
  reducedSharp_positive_factorization C

end InfoGeometry.Clifford.Cl55PinMetriplecticFactorization
