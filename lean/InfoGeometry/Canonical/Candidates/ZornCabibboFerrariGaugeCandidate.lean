/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornMaxwellGaugeBridge
import InfoGeometry.Canonical.ZornFiniteVectorCalculus
import InfoGeometry.Canonical.ZornPotentialDifferentialReadout
set_option autoImplicit false

/-!
# Candidate: Cabibbo–Ferrari field readouts and independent gauge invariance

This candidate uses the repository's existing real `DifferentialCarrier` and
its gauge convention `φ ↦ φ + ∂ₜg`, `A ↦ A - ∇g`. It proves only gauge
invariance of the two vector readouts. It does not construct a spacetime
manifold, a Hodge star, a full Zorn-valued differential operator, Maxwell
source equations, or an action.
-/

namespace InfoGeometry.Canonical.Candidates.ZornCabibboFerrariGauge

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVec3
open InfoGeometry.Canonical.ZornFiniteVectorCalculus
open InfoGeometry.Canonical.ZornPotentialDifferentialReadout
open InfoGeometry.Canonical.ZornMaxwellDifferentialBridge
open InfoGeometry.Canonical.ZornMaxwellGaugeBridge

local notation "Vec3" => ZornVec3 ℝ

/-- Electric field readout for vector and axial four-potentials. -/
def electricField (D : DifferentialCarrier (R := ℝ))
    (phiV : ℝ) (AV AA : Vec3) : Vec3 :=
  electricReadout (potentialData D phiV AV) -
    magneticReadout (potentialData D 0 AA)

/-- Magnetic field readout, using the dual potential's electric readout. -/
def magneticField (D : DifferentialCarrier (R := ℝ))
    (phiA : ℝ) (AV AA : Vec3) : Vec3 :=
  magneticReadout (potentialData D 0 AV) +
    electricReadout (potentialData D phiA AA)

/-- Independent gauge shifts preserve both Cabibbo–Ferrari vector readouts.
The scalar/vector shift convention is the repository-owned
`gaugeScalar`/`gaugeVector`; equivalently, the usual shifts
`φ ↦ φ - ∂ₜΛ`, `A ↦ A + ∇Λ` use `g = -Λ`. -/
theorem fields_gauge_invariant
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (phiV phiA : ℝ) (AV AA : Vec3) (gV gA : ℝ) :
    electricField D (gaugeScalar D phiV gV)
      (gaugeVector D AV gV) (gaugeVector D AA gA) =
        electricField D phiV AV AA ∧
    magneticField D (gaugeScalar D phiA gA)
      (gaugeVector D AV gV) (gaugeVector D AA gA) =
        magneticField D phiA AV AA := by
  have hEV := gauge_electric_invariant D hneg hcomm phiV AV gV
  have hMA0 := gauge_magnetic_invariant D 0 AA gA
  have hMV0 := gauge_magnetic_invariant D 0 AV gV
  have hMA : magneticReadout (potentialData D 0 (gaugeVector D AA gA)) =
      magneticReadout (potentialData D 0 AA) := by
    simpa [magneticReadout, potentialData] using hMA0
  have hMV : magneticReadout (potentialData D 0 (gaugeVector D AV gV)) =
      magneticReadout (potentialData D 0 AV) := by
    simpa [magneticReadout, potentialData] using hMV0
  have hEA := gauge_electric_invariant D hneg hcomm phiA AA gA
  constructor
  · simp [electricField, hEV, hMA]
  · simp [magneticField, hMV, hEA]

end InfoGeometry.Canonical.Candidates.ZornCabibboFerrariGauge
