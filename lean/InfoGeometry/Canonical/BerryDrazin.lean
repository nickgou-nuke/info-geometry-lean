/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.VarlamovClifford
import InfoGeometry.Meta.Architecture

/-!
# InfoGeometry.Canonical.BerryDrazin

Berry connection and curvature on a Drazin horizon.

This module builds on the theorem-safe idempotent differential law from
`VarlamovClifford`:

`p * d p * p = 0`.

It defines the Berry connection `p_A * d p_A`, a curvature readout
`p_A * d p_A * d p_A * p_A`, and a thermodynamic entropy packet
for Hodge-Drazin Laplacian geometry.  It does not assert analytic trace, log,
exponential, positivity, or Chern integration theorems beyond the concrete laws
stored in each packet.
-/

noncomputable section

namespace InfoGeometry.Canonical.BerryDrazin

open InfoGeometry.Canonical.VarlamovClifford

/--
Lean-safe Drazin Berry carrier.

`p_A` is the Drazin horizon projector and `H_L` is the harmonic/generalized-zero
projector.  The `J/JD` commutation laws are available for downstream Varlamov
covariance, but the Berry projector law only needs idempotence of `p_A`.
-/
@[rep_depth operator]
structure LeanSafeCarrier
    (Op : Type*) [Ring Op] where
  p_A : Op
  H_L : Op
  J : Op
  JD : Op

  p_A_idempotent : p_A * p_A = p_A
  H_L_idempotent : H_L * H_L = H_L

  J_comm_pA : J * p_A = p_A * J
  JD_comm_pA : JD * p_A = p_A * JD
  J_comm_HL : J * H_L = H_L * J
  JD_comm_HL : JD * H_L = H_L * JD
  J_JD_comm : J * JD = JD * J

/-- Exterior derivative on an operator ring. -/
abbrev ExteriorDerivative
    (Op : Type*) [Ring Op] :=
  InfoGeometry.Canonical.VarlamovClifford.ExteriorDerivative Op

namespace LeanSafeCarrier

variable {Op : Type*} [Ring Op]
variable (C : LeanSafeCarrier Op)
variable (D : ExteriorDerivative Op)

/-- Differential off-diagonality of the Drazin horizon projector. -/
@[rep_depth operator]
theorem d_pA_off_diagonal :
    C.p_A * D.d C.p_A * C.p_A = 0 :=
  D.idempotent_d_off_diagonal C.p_A_idempotent

/-- Differential off-diagonality of the harmonic/generalized-zero projector. -/
@[rep_depth operator]
theorem d_HL_off_diagonal :
    C.H_L * D.d C.H_L * C.H_L = 0 :=
  D.idempotent_d_off_diagonal C.H_L_idempotent

/-- Berry connection one-form on the Drazin horizon: `Ω_B = p_A * d p_A`. -/
@[rep_depth operator]
def berryConnection : Op :=
  C.p_A * D.d C.p_A

/-- Berry curvature readout on the Drazin horizon: `F_B = p_A * d p_A * d p_A * p_A`. -/
@[rep_depth operator]
def berryCurvature : Op :=
  C.p_A * D.d C.p_A * D.d C.p_A * C.p_A

/-- The Berry connection has no right-supported horizon component. -/
@[rep_depth operator]
theorem berryConnection_mul_pA_eq_zero :
    C.berryConnection D * C.p_A = 0 := by
  unfold berryConnection
  simpa [mul_assoc] using C.d_pA_off_diagonal D

/-- The adjoint-side Berry connection `d p_A * p_A` has no left-supported component. -/
@[rep_depth operator]
theorem pA_mul_rightBerryConnection_eq_zero :
    C.p_A * (D.d C.p_A * C.p_A) = 0 := by
  simpa [mul_assoc] using C.d_pA_off_diagonal D

/-- Harmonic Berry connection one-form: `H_L * d H_L`. -/
@[rep_depth operator]
def harmonicBerryConnection : Op :=
  C.H_L * D.d C.H_L

/-- Harmonic Berry curvature readout: `H_L * d H_L * d H_L * H_L`. -/
@[rep_depth operator]
def harmonicBerryCurvature : Op :=
  C.H_L * D.d C.H_L * D.d C.H_L * C.H_L

/-- The harmonic Berry connection has no right-supported harmonic component. -/
@[rep_depth operator]
theorem harmonicBerryConnection_mul_HL_eq_zero :
    C.harmonicBerryConnection D * C.H_L = 0 := by
  unfold harmonicBerryConnection
  simpa [mul_assoc] using C.d_HL_off_diagonal D

/-- The Berry curvature is left-supported on the Drazin horizon projector. -/
@[rep_depth operator]
theorem berryCurvature_left_supported :
    C.p_A * C.berryCurvature D = C.berryCurvature D := by
  unfold berryCurvature
  simp only [← mul_assoc]
  rw [C.p_A_idempotent]

/-- The Berry curvature is right-supported on the Drazin horizon projector. -/
@[rep_depth operator]
theorem berryCurvature_right_supported :
    C.berryCurvature D * C.p_A = C.berryCurvature D := by
  unfold berryCurvature
  simp only [mul_assoc, C.p_A_idempotent]

/-- The Berry curvature factors as the left Berry connection times the right Berry connection. -/
@[rep_depth operator]
theorem berryCurvature_eq_connection_mul_right :
    C.berryCurvature D = C.berryConnection D * (D.d C.p_A * C.p_A) := by
  unfold berryCurvature berryConnection
  simp only [mul_assoc]

end LeanSafeCarrier

/--
Chern readout for a Drazin Berry curvature.

Integration, trace, normalization constants, and cohomology classes are analytic
or geometric model data, so the readout map is an explicit field and
`chernValue` is computed directly from `chernReadout` on `berryCurvature`.
-/
@[rep_depth operator]
structure DrazinBerryChernPacket
    (Op : Type*) [Ring Op] where
  carrier : LeanSafeCarrier Op
  derivative : ExteriorDerivative Op
  chernReadout : Op → ℝ

namespace DrazinBerryChernPacket

variable {Op : Type*} [Ring Op]
variable (P : DrazinBerryChernPacket Op)

/-- Computed Chern readout value of the Drazin Berry curvature. -/
@[rep_depth operator]
def chernValue : ℝ :=
  P.chernReadout (P.carrier.berryCurvature P.derivative)

/-- The computed Chern value equals the readout of the horizon-projected Berry curvature. -/
@[rep_depth operator]
theorem chernValue_eq_projected :
    P.chernValue =
      P.chernReadout (P.carrier.p_A * P.carrier.berryCurvature P.derivative * P.carrier.p_A) := by
  rw [chernValue, P.carrier.berryCurvature_left_supported, P.carrier.berryCurvature_right_supported]

end DrazinBerryChernPacket

/--
Hodge-Drazin thermodynamic entropy packet.

This records the algebraic support law for the density and the horizon and
harmonic entropy components. Since trace, exponential, logarithm, and positivity
theory are not available in an arbitrary operator ring, no von Neumann entropy
formula is asserted in this file.
-/
@[rep_depth operator]
structure HodgeDrazinThermodynamicEntropyPacket
    (Op : Type*) [Ring Op] where
  carrier : LeanSafeCarrier Op
  beta : ℝ
  density : Op
  partitionFunction : ℝ
  horizonEntropy : ℝ
  harmonicEntropy : ℝ

  /-- The density is supported in the Drazin horizon sector on the left. -/
  density_left_supported : carrier.p_A * density = density

  /-- The density is supported in the Drazin horizon sector on the right. -/
  density_right_supported : density * carrier.p_A = density

namespace HodgeDrazinThermodynamicEntropyPacket

variable {Op : Type*} [Ring Op]
variable (P : HodgeDrazinThermodynamicEntropyPacket Op)

/-- Computed total Hodge-Drazin thermodynamic entropy. -/
@[rep_depth operator]
def totalEntropy : ℝ :=
  P.horizonEntropy + P.harmonicEntropy

/-- The density is invariant under conjugation by the Drazin horizon projector. -/
@[rep_depth operator]
theorem density_conj_pA :
    P.carrier.p_A * P.density * P.carrier.p_A = P.density := by
  rw [P.density_left_supported, P.density_right_supported]

/-- The complementary Drazin sector annihilates the density on the left. -/
@[rep_depth operator]
theorem one_sub_pA_mul_density :
    (1 - P.carrier.p_A) * P.density = 0 := by
  rw [sub_mul, one_mul, P.density_left_supported, sub_self]

/-- The complementary Drazin sector annihilates the density on the right. -/
@[rep_depth operator]
theorem density_mul_one_sub_pA :
    P.density * (1 - P.carrier.p_A) = 0 := by
  rw [mul_sub, mul_one, P.density_right_supported, sub_self]

end HodgeDrazinThermodynamicEntropyPacket

structure BerryDrazinData
    (Op : Type*) [Ring Op] where
  p_A : Op
  H_L : Op
  J : Op
  JD : Op

  p_A_idempotent : p_A * p_A = p_A
  H_L_idempotent : H_L * H_L = H_L

  J_comm_pA : J * p_A = p_A * J
  JD_comm_pA : JD * p_A = p_A * JD
  J_comm_HL : J * H_L = H_L * J
  JD_comm_HL : JD * H_L = H_L * JD
  J_JD_comm : J * JD = JD * J

/-! ## Constructive `Matrix (Fin 2) (Fin 2) ℝ` witnesses -/

private def matE12 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def matE21 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm : matE12 * matE21 ≠ matE21 * matE12 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [matE12, matE21, Matrix.mul_apply] at h00

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `LeanSafeCarrier`. -/
def leanSafeCarrierWitness : LeanSafeCarrier (Matrix (Fin 2) (Fin 2) ℝ) where
  p_A := !![1, 0; 0, 0]
  H_L := !![0, 0; 0, 1]
  J := !![1, 0; 0, -1]
  JD := !![1, 0; 0, -1]
  p_A_idempotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  H_L_idempotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  J_comm_pA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  JD_comm_pA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  J_comm_HL := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  JD_comm_HL := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  J_JD_comm := rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `DrazinBerryChernPacket`. -/
def drazinBerryChernPacketWitness : DrazinBerryChernPacket (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := leanSafeCarrierWitness
  derivative :=
    { d := fun X => matE12 * X - X * matE12
      d_add := fun X Y => by noncomm_ring
      d_mul := fun X Y => by noncomm_ring }
  chernReadout := fun M => M 0 0 + M 1 1

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `HodgeDrazinThermodynamicEntropyPacket`. -/
def hodgeDrazinThermodynamicEntropyWitness :
    HodgeDrazinThermodynamicEntropyPacket (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := leanSafeCarrierWitness
  beta := 1
  density := !![1, 0; 0, 0]
  partitionFunction := 1
  horizonEntropy := 0
  harmonicEntropy := 0
  density_left_supported := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leanSafeCarrierWitness, Matrix.mul_apply]
  density_right_supported := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leanSafeCarrierWitness, Matrix.mul_apply]

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `BerryDrazinData`. -/
def berryDrazinDataWitness : BerryDrazinData (Matrix (Fin 2) (Fin 2) ℝ) where
  p_A := !![1, 0; 0, 0]
  H_L := !![0, 0; 0, 1]
  J := !![1, 0; 0, -1]
  JD := !![1, 0; 0, -1]
  p_A_idempotent := leanSafeCarrierWitness.p_A_idempotent
  H_L_idempotent := leanSafeCarrierWitness.H_L_idempotent
  J_comm_pA := leanSafeCarrierWitness.J_comm_pA
  JD_comm_pA := leanSafeCarrierWitness.JD_comm_pA
  J_comm_HL := leanSafeCarrierWitness.J_comm_HL
  JD_comm_HL := leanSafeCarrierWitness.JD_comm_HL
  J_JD_comm := leanSafeCarrierWitness.J_JD_comm

end InfoGeometry.Canonical.BerryDrazin
