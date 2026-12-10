/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Epistemology.WheelerDeWittModularZeroMode

set_option autoImplicit false

/-!
# Counterexample audit for the thermal-time bridge

The owner theorem `thermal_time_wdw_equivalence` is conditional on a structure
field identifying the scalar WDW constraint with the modular generator. This
file gives distinct real-linear operators for which their kernels differ, so
the equivalence does not follow from the WDW and modular-system carriers alone.
-/

namespace InfoGeometry.Epistemology.WheelerDeWittBridgeCounterexampleAudit

open InfoGeometry.Epistemology.WheelerDeWittModularZeroMode

def zeroScalarConstraint : WDWConstraintSystem ℝ where
  H_diff := 0
  H_scalar := 0

def identityModularGenerator : ModularHamiltonianSystem ℝ where
  K_mod := LinearMap.id

theorem scalar_and_modular_kernels_can_differ :
    zeroScalarConstraint.H_scalar 1 = 0 ∧
      identityModularGenerator.K_mod 1 ≠ 0 := by
  constructor <;> simp [zeroScalarConstraint, identityModularGenerator]

theorem no_thermal_bridge_for_countermodel :
    ¬ ∃ bridge : ThermalTimeWDWBridge ℝ,
      bridge.wdw = zeroScalarConstraint ∧
      bridge.modSys = identityModularGenerator := by
  rintro ⟨bridge, hwdw, hmod⟩
  have heq := bridge.scalar_ident_modular
  rw [hwdw, hmod] at heq
  have h1 := congrArg (fun f : ℝ →ₗ[ℝ] ℝ => f 1) heq
  change (0 : ℝ) = 1 at h1
  norm_num at h1

end InfoGeometry.Epistemology.WheelerDeWittBridgeCounterexampleAudit
