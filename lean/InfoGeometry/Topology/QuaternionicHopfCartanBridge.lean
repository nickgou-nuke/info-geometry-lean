/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornQuaternionHopfGeometry
import InfoGeometry.Topology.QuaternionicHopfFiberExactness

/-!
# Quaternionic Hopf fibers in Cartan coordinates

The native Hopf map used by the compact Cartan development and the spherical
coordinate map used by the exact-fiber development differ by the coordinate
sign fixed by `CompactZornQuaternion`. This file proves that relation and
transfers the exact `S¹`-fiber classification to the Cartan-coordinate map.
It makes no claim about smooth connection forms or their integrated invariant.
-/

namespace InfoGeometry.Topology.QuaternionicHopfCartanBridge

open InfoGeometry.Lie.CompactZorn
open InfoGeometry.Topology.QuaternionicHopfFiberExactness

/-- Compact Cartan coordinates are the negatives of the exactness module's
imaginary-quaternion readout. The sign is induced by the repository's
`(a,x) ↦ (a,-x)` quaternion coordinate convention. -/
theorem hopfCoordinates_eq_coordinate_neg_hopfMap (q : Quaternion ℝ) :
    InfoGeometry.Canonical.ZornCompact.hopfCoordinates q =
      coordinates.symm (-hopfMap q) := by
  rw [InfoGeometry.Canonical.ZornCompact.hopfCoordinates_explicit,
    hopfMap_explicit]
  apply congrArg coordinates.symm
  funext i
  fin_cases i <;> simp <;> ring

/-- Equality of the Cartan-coordinate Hopf values is equivalent to equality of
the spherical readouts. -/
theorem hopfCoordinates_eq_iff_hopfMap_eq (q₁ q₂ : Quaternion ℝ) :
    InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₁ =
      InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₂ ↔
      hopfMap q₁ = hopfMap q₂ := by
  rw [hopfCoordinates_eq_coordinate_neg_hopfMap,
    hopfCoordinates_eq_coordinate_neg_hopfMap]
  constructor
  · intro h
    exact neg_injective (coordinates.symm.injective h)
  · intro h
    rw [h]

/-- The Cartan-coordinate Hopf map has the same exact circle fibers as the
quaternionic sphere map, for unit quaternions. -/
theorem hopfCoordinates_eq_iff_exists_circle {q₁ q₂ : Quaternion ℝ}
    (hq₁ : q₁.normSq = 1) (hq₂ : q₂.normSq = 1) :
    InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₁ =
      InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₂ ↔
      ∃ θ : ℝ, q₂ = q₁ * circleElem θ := by
  rw [hopfCoordinates_eq_iff_hopfMap_eq]
  exact hopfMap_eq_iff_exists_circle hq₁ hq₂

/-- The same fiber theorem written with the phase coordinates owned by the
compact Cartan module. -/
theorem hopfCoordinates_eq_iff_exists_fiberPhase {q₁ q₂ : Quaternion ℝ}
    (hq₁ : q₁.normSq = 1) (hq₂ : q₂.normSq = 1) :
    InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₁ =
      InfoGeometry.Canonical.ZornCompact.hopfCoordinates q₂ ↔
      ∃ θ : ℝ, q₂ = q₁ *
        InfoGeometry.Canonical.ZornCompact.fiberPhase (Real.cos θ) (Real.sin θ) := by
  rw [hopfCoordinates_eq_iff_exists_circle hq₁ hq₂]
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, by simpa [circleElem,
      InfoGeometry.Canonical.ZornCompact.fiberPhase] using hθ⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, by simpa [circleElem,
      InfoGeometry.Canonical.ZornCompact.fiberPhase] using hθ⟩

end InfoGeometry.Topology.QuaternionicHopfCartanBridge
