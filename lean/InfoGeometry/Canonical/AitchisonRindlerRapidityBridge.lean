/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.AitchisonRapidityApollonian
import InfoGeometry.Canonical.ConformalRapidityRosetta
set_option autoImplicit false

/-!
# Binary Aitchison perturbation as composition of Rindler boosts

This bridge composes two existing finite owners: Aitchison perturbation adds
their binary-simplex rapidities, and the Rindler representation composes
boosts by adding rapidities. It proves equality of the resulting actions on
the existing Rindler light-cone carrier. It does not assert an information-
geometric metric on spacetime or an analytic/continuum QFT realization.
-/

noncomputable section

namespace InfoGeometry.Canonical.AitchisonRindlerRapidityBridge

open InfoGeometry.Physics.AitchisonRapidityApollonian
open InfoGeometry.Canonical.ConformalRapidityRosetta
open InfoGeometry.Dynamics.RapiditySpace
open InfoGeometry.Dynamics.HyperbolicComponent
open InfoGeometry.Dynamics.RindlerWedge

/-- The boost from the Aitchison perturbation is exactly the composition of
the two boosts associated to its factors. -/
theorem perturbation_rindler_boost_composition
    (P Q : BinarySimplexPoint) (coords : RindlerCoordinates) :
    componentAReal P.rapidity *
        (componentAReal Q.rapidity * rindlerToMinkowski coords) =
      componentAReal (perturb P Q).rapidity * rindlerToMinkowski coords := by
  rw [perturb_rapidity_additive P Q]
  exact rindler_boost_composition coords P.rapidity Q.rapidity

end InfoGeometry.Canonical.AitchisonRindlerRapidityBridge
