/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LeechCantorCliffordBridge
set_option autoImplicit false

/-!
# Finite Peirce sectors for Construction-B addresses

For a fixed Golay word, the two Construction-B branch bits select distinct
diagonal matrix units in the length-25 real Clifford stage. This proves their
finite-stage Peirce orthogonality and the parent-cylinder refinement law.
These are address-space projections: they do not represent lattice vectors
as Clifford operators, and do not give a split-signature form on the Leech
lattice.
-/

noncomputable section

namespace InfoGeometry.Canonical.Candidates.LeechConstructionBPeirceSectors

open InfoGeometry.Canonical.LeechCantorCliffordBridge
open InfoGeometry.Canonical.CantorWordCliffordTowerBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix

/-- The length-25 cylinder projection selected by a Golay word and the
Construction-B branch bit. -/
def branchProjection (c : Word24) (branch : Bool) : MatStage 25 :=
  constructionBAddressProjection branch c

private theorem constructionBAddress_branch_ne (c : Word24) :
    constructionBAddress false c ≠ constructionBAddress true c := by
  intro h
  have hlast := congrArg (fun w : BitWord 25 => w (Fin.last 24)) h
  simp [constructionBAddress, extendSucc] at hlast

/-- The two branch projections are orthogonal matrix projections. -/
theorem branchProjection_mul_opposite (c : Word24) :
    branchProjection c false * branchProjection c true = 0 := by
  have hidx : bitWordIndexEquiv 25 (constructionBAddress false c) ≠
      bitWordIndexEquiv 25 (constructionBAddress true c) := by
    intro h
    apply constructionBAddress_branch_ne c
    exact (bitWordIndexEquiv 25).injective h
  unfold branchProjection constructionBAddressProjection towerCylinderProjection
  exact Matrix.single_mul_single_of_ne 1 _ _ _ hidx 1

/-- Each branch address projection is idempotent. -/
theorem branchProjection_idempotent (c : Word24) (branch : Bool) :
    branchProjection c branch * branchProjection c branch =
      branchProjection c branch := by
  simp [branchProjection, constructionBAddressProjection,
    towerCylinderProjection, Matrix.single_mul_single_same]

/-- The two opposite Construction-B branch cylinders are precisely the two
children of the common 24-bit Golay cylinder in the next Clifford stage. -/
theorem branchProjection_refines_parent (c : Word24) :
    stageEmbed 24 (towerCylinderProjection 24 (golayCantorPrefix c)) =
      towerCylinderProjection 25 (constructionBAddress false c) +
      towerCylinderProjection 25 (constructionBAddress true c) := by
  simpa [constructionBAddress] using
    stageEmbed_wordCylinderProjection 24 (golayCantorPrefix c)

end InfoGeometry.Canonical.Candidates.LeechConstructionBPeirceSectors
