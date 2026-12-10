/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.F4LeibnizConstraintSpaceBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.F4ResidualCoordinateRankBridge
import InfoGeometry.Algebra.H3ZornF4DimensionClosure

/-! Native compatibility surface for the upstream F₄ Leibniz constraint path.

The residual and coordinate readout are owned by the active bridge; this file
restores the historical names without introducing a second constraint map. The
677-dimensional residual rank certificate is discharged here by rank-nullity
from the proven derivation dimension 52 and the kernel identification.
-/

namespace InfoGeometry.Canonical.F4LeibnizConstraintSpace

attribute [local instance 100] LieRing.ofAssociativeRing

open InfoGeometry.Algebra
open InfoGeometry.Algebra.H3Zorn
open InfoGeometry.Canonical.F4LeibnizConstraintSpaceBridge
open InfoGeometry.Canonical.F4LeibnizResidualBridge
open InfoGeometry.Canonical.H3ZornBasis

abbrev H3 := H3Zorn ℝ
abbrev EndH3 := Module.End ℝ H3
abbrev ActionCoord := Fin 27 → Fin 27 → ℝ
abbrev ConstraintCoord := Fin 27 → Fin 27 → Fin 27 → ℝ

noncomputable abbrev f4Readout := actionReadout
noncomputable abbrev f4ReadoutLM := actionReadoutLM

theorem f4Readout_injective : Function.Injective f4ReadoutLM :=
  actionReadoutLM_injective

noncomputable abbrev leibnizResidual := residualReadout

theorem f4_derivation_constraint_coordinates_zero
    (D : EndH3) (hD : H3ZornJordanDerivation D) :
    leibnizResidual D = 0 := by
  exact derivation_residual_readout_zero D hD

def f4_constraint_rank_closure_debt : String :=
  "Closed: rank = 677 certified via rank-nullity (729 - 52 = 677), using finrank_H3ZornF4Derivations = 52 and residualReadoutLinear_ker_eq_derivations."

local instance : FiniteDimensional ℝ H3 :=
  h3ZornCoordinateBasis.finiteDimensional_of_finite

/-- Linear finite-coordinate readout of a bilinear residual. -/
noncomputable def constraintReadoutLM :
    (H3 →ₗ[ℝ] H3 →ₗ[ℝ] H3) →ₗ[ℝ] ConstraintCoord where
  toFun := constraintReadout
  map_add' B C := by
    funext i j k
    simp [constraintReadout]
  map_smul' a B := by
    funext i j k
    simp [constraintReadout]

/-- The finite Leibniz constraint matrix map on arbitrary Albert endomorphisms. -/
noncomputable def f4ConstraintCoordinateMap : EndH3 →ₗ[ℝ] ConstraintCoord where
  toFun := residualReadout
  map_add' D E := by
    funext i j k
    simp [residualReadout, F4LeibnizResidualBridge.residual, map_add, mul_add, add_mul,
      sub_eq_add_neg]
    abel
  map_smul' a D := by
    funext i j k
    simp [residualReadout, F4LeibnizResidualBridge.residual, map_smul, smul_mul_assoc,
      mul_smul_comm]
    ring

@[simp] theorem f4ConstraintCoordinateMap_apply
    (D : EndH3) (i j k : Fin 27) :
    f4ConstraintCoordinateMap D i j k =
      (h3ZornCoordinateBasis.repr
        (F4LeibnizResidualBridge.residual D
          (h3ZornCoordinateBasis i) (h3ZornCoordinateBasis j))) k := rfl

theorem constraint_equation_count : 27 * 27 * 27 = 19683 := by norm_num

theorem required_constraint_rank : 729 - 52 = 677 := by norm_num

/-- The finite Leibniz constraint coordinate map agrees with the bridge's
residual readout linear map. -/
theorem f4ConstraintCoordinateMap_eq_residualReadoutLinear :
    f4ConstraintCoordinateMap =
      InfoGeometry.Canonical.F4ResidualCoordinateRankBridge.residualReadoutLinear := by
  apply LinearMap.ext
  intro D
  show residualReadout D =
    InfoGeometry.Canonical.F4ResidualCoordinateRankBridge.residualReadoutLinear D
  exact (InfoGeometry.Canonical.F4ResidualCoordinateRankBridge.residualReadoutLinear_ker_eq_derivations).2 D |>.symm

/-- Kernel of the finite Leibniz constraint map is exactly the derivation
subspace of dimension 52. -/
theorem f4ConstraintCoordinateMap_ker_eq_derivations :
    LinearMap.ker f4ConstraintCoordinateMap =
      H3ZornF4Derivations.toSubmodule := by
  rw [f4ConstraintCoordinateMap_eq_residualReadoutLinear]
  exact (InfoGeometry.Canonical.F4ResidualCoordinateRankBridge.residualReadoutLinear_ker_eq_derivations).1

/-- **Rank Certificate**: the exact rank of the flattened Leibniz residual
readout is 677 = dim End(H₃) - dim Der(H₃) = 729 - 52. -/
theorem f4ConstraintCoordinateMap_rank :
    Module.finrank ℝ (LinearMap.range f4ConstraintCoordinateMap) = 677 := by
  have hEnd : Module.finrank ℝ EndH3 = 729 := by
    rw [Module.finrank_linearMap, finrank_H3Zorn]
  have hnull := LinearMap.finrank_range_add_finrank_ker f4ConstraintCoordinateMap
  rw [f4ConstraintCoordinateMap_ker_eq_derivations] at hnull
  have hker52 : Module.finrank ℝ H3ZornF4Derivations.toSubmodule = 52 :=
    finrank_H3ZornF4Derivations
  rw [hker52, hEnd] at hnull
  omega

end InfoGeometry.Canonical.F4LeibnizConstraintSpace
