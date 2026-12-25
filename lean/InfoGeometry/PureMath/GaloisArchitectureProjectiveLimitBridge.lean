/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.GaloisArchitectureBridge
import InfoGeometry.PureMath.GaloisCyclotomicCRTUnits

/-!
# Galois Architecture to Cyclotomic Projective Limit

Connects the compatible-subgroup presentation in `GaloisArchitectureBridge`
to the repository's canonical categorical cyclotomic-unit limit. The theorem
below records the induced map on every finite divisibility stage.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.GaloisArchitectureProjectiveLimitBridge

open CategoryTheory CategoryTheory.Limits

noncomputable def subgroupToCyclotomicUnitLimit :
    InfoGeometry.PureMath.GaloisArchitectureBridge.ZHatUnits →
      InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.cyclotomicUnitLimit :=
  fun u => InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zHatUnitsEquivCyclotomicUnitLimit
    (InfoGeometry.PureMath.GaloisArchitectureBridge.zHatUnitsEquivCyclotomicProjectiveLimit u)

theorem subgroupToCyclotomicUnitLimit_stage
    (i : InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.DivisibilityIndex)
    (u : InfoGeometry.PureMath.GaloisArchitectureBridge.ZHatUnits) :
    (CategoryTheory.Limits.limit.π
      InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.cyclotomicUnitDiagram
      (Opposite.op i)) (subgroupToCyclotomicUnitLimit u) = u.1 i.value := by
  simpa [subgroupToCyclotomicUnitLimit] using
    InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zhat_units_equiv_cyclotomic_unit_limit_proj
      i (InfoGeometry.PureMath.GaloisArchitectureBridge.zHatUnitsEquivCyclotomicProjectiveLimit u)

end InfoGeometry.PureMath.GaloisArchitectureProjectiveLimitBridge

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.GaloisArchitectureProjectiveLimitBridge.subgroupToCyclotomicUnitLimit
#print axioms InfoGeometry.PureMath.GaloisArchitectureProjectiveLimitBridge.subgroupToCyclotomicUnitLimit_stage
