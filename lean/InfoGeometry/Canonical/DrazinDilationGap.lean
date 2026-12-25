/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/Canonical/DrazinDilationGap.lean

Drazin Dilation Gap:
  Drazin support      P_D = A Aᴰ
  Drazin defect       Q₀  = 1 - P_D
  MP range support    P_R = A A†
  MP domain support   P_I = A† A
  Dilation gap        G   = 1/2 (P_R - P_I)
  Drazin supercharge  Q   = 2 [P_D, G]    -- algebraic odd generator
                    or 2 i [P_D, G]       -- Hilbert self-adjoint version
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import InfoGeometry.OperatorAlgebra.OperatorThermodynamics

noncomputable section

namespace InfoGeometry.Canonical.DrazinDilationGap

/--
Drazin data for an operator A.
-/
structure DrazinData
    (Op : Type*)
    [Ring Op]
    [Star Op] where

  A : Op
  AD : Op
  P_D : Op
  Q₀ : Op

  P_D_def :
    P_D = A * AD

  commute :
    A * AD = AD * A

  P_D_idempotent :
    P_D * P_D = P_D

  P_D_self_adjoint :
    star P_D = P_D

  Q₀_def :
    Q₀ = 1 - P_D

namespace DrazinData

variable {Op : Type*} [Ring Op] [Star Op] (D : DrazinData Op)

/-- The Drazin defect support `Q₀ = 1 - P_D` is idempotent. -/
theorem Q₀_idempotent :
    D.Q₀ * D.Q₀ = D.Q₀ := by
  rw [D.Q₀_def]
  calc
    (1 - D.P_D) * (1 - D.P_D) = 1 - D.P_D - D.P_D + D.P_D * D.P_D := by noncomm_ring
    _ = 1 - D.P_D := by rw [D.P_D_idempotent]; noncomm_ring

/-- The Drazin regular and defect supports are right-orthogonal. -/
theorem P_D_mul_Q₀ :
    D.P_D * D.Q₀ = 0 := by
  rw [D.Q₀_def, mul_sub, mul_one, D.P_D_idempotent, sub_self]

/-- The Drazin defect and regular supports are left-orthogonal. -/
theorem Q₀_mul_P_D :
    D.Q₀ * D.P_D = 0 := by
  rw [D.Q₀_def, sub_mul, one_mul, D.P_D_idempotent, sub_self]

/-- The regular and defect supports sum to the identity. -/
theorem P_D_add_Q₀ :
    D.P_D + D.Q₀ = 1 := by
  rw [D.Q₀_def]
  noncomm_ring

/-- Readback name retained for the defect-support complement identity. -/
theorem defectSupport_eq_one_sub_regularSupport :
    D.Q₀ = 1 - D.P_D :=
  D.Q₀_def

end DrazinData

/--
Moore--Penrose support data.
-/
structure MoorePenroseSupportData
    (Op : Type*)
    [Ring Op]
    [Star Op] where

  A : Op
  A_MP : Op

  P_range : Op
  P_domain : Op

  P_range_def :
    P_range = A * A_MP

  P_domain_def :
    P_domain = A_MP * A

  P_range_idempotent :
    P_range * P_range = P_range

  P_domain_idempotent :
    P_domain * P_domain = P_domain

  P_range_self_adjoint :
    star P_range = P_range

  P_domain_self_adjoint :
    star P_domain = P_domain

/--
Dilation gap:

  G = c • (P_range - P_domain)

Usually c = 1/2.  We keep `halfScalar` as a field because
abstract rings may not have a literal inverse of 2.
-/
structure DilationGapData
    (Op : Type*)
    [Ring Op]
    [Star Op]
    [SMul ℝ Op] where

  mp :
    MoorePenroseSupportData Op

  halfScalar :
    ℝ

  G :
    Op

  G_def :
    G = halfScalar • (mp.P_range - mp.P_domain)

namespace DilationGapData

variable {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (G : DilationGapData Op)

/-- Readback name retained for the Moore--Penrose range/domain formula. -/
theorem eq_scaled_range_sub_domain :
    G.G = G.halfScalar • (G.mp.P_range - G.mp.P_domain) :=
  G.G_def

end DilationGapData

def commutator
    {Op : Type*}
    [Mul Op] [Sub Op]
    (X Y : Op) : Op :=
  X * Y - Y * X

/--
Algebraic Drazin supercharge:

  Q_alg = 2 [P_D, G].
-/
structure DrazinSuperchargeData
    (Op : Type*)
    [Ring Op]
    [Star Op]
    [SMul ℝ Op] where

  drazin :
    DrazinData Op

  gap :
    DilationGapData Op

  Q_alg :
    Op

  Q_alg_def :
    Q_alg = (2 : ℝ) • commutator drazin.P_D gap.G

namespace DrazinSuperchargeData

variable {Op : Type*} [Ring Op] [Star Op] [Module ℝ Op]
  [IsScalarTower ℝ Op Op] [SMulCommClass ℝ Op Op] (Q : DrazinSuperchargeData Op)

/-- The Drazin supercharge vanishes on the regular diagonal corner `P_D * Q_alg * P_D`. -/
theorem P_D_mul_Q_alg_mul_P_D :
    Q.drazin.P_D * Q.Q_alg * Q.drazin.P_D = 0 := by
  rw [Q.Q_alg_def, mul_smul_comm, smul_mul_assoc]
  have h : Q.drazin.P_D * commutator Q.drazin.P_D Q.gap.G * Q.drazin.P_D = 0 := by
    unfold commutator
    calc
      Q.drazin.P_D * (Q.drazin.P_D * Q.gap.G - Q.gap.G * Q.drazin.P_D) * Q.drazin.P_D
          = (Q.drazin.P_D * Q.drazin.P_D) * Q.gap.G * Q.drazin.P_D -
              Q.drazin.P_D * Q.gap.G * (Q.drazin.P_D * Q.drazin.P_D) := by noncomm_ring
      _ = Q.drazin.P_D * Q.gap.G * Q.drazin.P_D -
            Q.drazin.P_D * Q.gap.G * Q.drazin.P_D := by rw [Q.drazin.P_D_idempotent]
      _ = 0 := sub_self _
  rw [h, smul_zero]

/-- The Drazin supercharge vanishes on the defect diagonal corner `Q₀ * Q_alg * Q₀`. -/
theorem Q₀_mul_Q_alg_mul_Q₀ :
    Q.drazin.Q₀ * Q.Q_alg * Q.drazin.Q₀ = 0 := by
  rw [Q.Q_alg_def, mul_smul_comm, smul_mul_assoc]
  have h : Q.drazin.Q₀ * commutator Q.drazin.P_D Q.gap.G * Q.drazin.Q₀ = 0 := by
    unfold commutator
    calc
      Q.drazin.Q₀ * (Q.drazin.P_D * Q.gap.G - Q.gap.G * Q.drazin.P_D) * Q.drazin.Q₀
          = (Q.drazin.Q₀ * Q.drazin.P_D) * Q.gap.G * Q.drazin.Q₀ -
              Q.drazin.Q₀ * Q.gap.G * (Q.drazin.P_D * Q.drazin.Q₀) := by noncomm_ring
      _ = 0 * Q.gap.G * Q.drazin.Q₀ - Q.drazin.Q₀ * Q.gap.G * 0 := by
            rw [Q.drazin.Q₀_mul_P_D, Q.drazin.P_D_mul_Q₀]
      _ = 0 := by simp
  rw [h, smul_zero]

/-- Because `Q_alg` is odd with respect to `(P_D, Q₀)`, `Q_alg^2` is block-diagonal. -/
theorem Q_alg_sq_eq_block_diag :
    Q.Q_alg * Q.Q_alg =
      Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
        Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ := by
  have hPQ : Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ = 0 := by
    calc
      Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀
          = Q.drazin.P_D * Q.Q_alg * 1 * Q.Q_alg * Q.drazin.Q₀ := by simp [mul_assoc]
      _ = Q.drazin.P_D * Q.Q_alg * (Q.drazin.P_D + Q.drazin.Q₀) * Q.Q_alg * Q.drazin.Q₀ := by
            rw [Q.drazin.P_D_add_Q₀]
      _ = (Q.drazin.P_D * Q.Q_alg * Q.drazin.P_D) * (Q.Q_alg * Q.drazin.Q₀) +
            (Q.drazin.P_D * Q.Q_alg) * (Q.drazin.Q₀ * Q.Q_alg * Q.drazin.Q₀) := by noncomm_ring
      _ = 0 := by rw [Q.P_D_mul_Q_alg_mul_P_D, Q.Q₀_mul_Q_alg_mul_Q₀]; simp
  have hQP : Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D = 0 := by
    calc
      Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D
          = Q.drazin.Q₀ * Q.Q_alg * 1 * Q.Q_alg * Q.drazin.P_D := by simp [mul_assoc]
      _ = Q.drazin.Q₀ * Q.Q_alg * (Q.drazin.P_D + Q.drazin.Q₀) * Q.Q_alg * Q.drazin.P_D := by
            rw [Q.drazin.P_D_add_Q₀]
      _ = (Q.drazin.Q₀ * Q.Q_alg) * (Q.drazin.P_D * Q.Q_alg * Q.drazin.P_D) +
            (Q.drazin.Q₀ * Q.Q_alg * Q.drazin.Q₀) * (Q.Q_alg * Q.drazin.P_D) := by noncomm_ring
      _ = 0 := by rw [Q.P_D_mul_Q_alg_mul_P_D, Q.Q₀_mul_Q_alg_mul_Q₀]; simp
  calc
    Q.Q_alg * Q.Q_alg
        = 1 * (Q.Q_alg * Q.Q_alg) * 1 := by simp
    _ = (Q.drazin.P_D + Q.drazin.Q₀) * (Q.Q_alg * Q.Q_alg) * (Q.drazin.P_D + Q.drazin.Q₀) := by
          rw [Q.drazin.P_D_add_Q₀]
    _ = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
          Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ +
          Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
          Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ := by noncomm_ring
    _ = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
          Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ := by
          rw [hPQ, hQP, add_zero, add_zero]

/-- The squared supercharge commutes with the Drazin regular projector `P_D`. -/
theorem Q_alg_sq_comm_P_D :
    Q.Q_alg * Q.Q_alg * Q.drazin.P_D = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) := by
  have hleft :
      Q.Q_alg * Q.Q_alg * Q.drazin.P_D =
        Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D := by
    calc
      Q.Q_alg * Q.Q_alg * Q.drazin.P_D
          = (Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
              Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀) * Q.drazin.P_D := by
                conv_lhs => arg 1; rw [Q.Q_alg_sq_eq_block_diag]
      _ = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * (Q.drazin.P_D * Q.drazin.P_D) +
            Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * (Q.drazin.Q₀ * Q.drazin.P_D) := by noncomm_ring
      _ = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D := by
            rw [Q.drazin.P_D_idempotent, Q.drazin.Q₀_mul_P_D]; simp
  have hright :
      Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) =
        Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D := by
    calc
      Q.drazin.P_D * (Q.Q_alg * Q.Q_alg)
          = Q.drazin.P_D * (Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
              Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀) := by
                conv_lhs => arg 2; rw [Q.Q_alg_sq_eq_block_diag]
      _ = (Q.drazin.P_D * Q.drazin.P_D) * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D +
            (Q.drazin.P_D * Q.drazin.Q₀) * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀ := by noncomm_ring
      _ = Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D := by
            rw [Q.drazin.P_D_idempotent, Q.drazin.P_D_mul_Q₀]; simp
  exact hleft.trans hright.symm

end DrazinSuperchargeData

namespace DrazinSuperchargeData

variable {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op]
  (Q : DrazinSuperchargeData Op)

/-- Readback name retained for the defining commutator formula. -/
theorem eq_two_smul_commutator :
    Q.Q_alg = (2 : ℝ) • commutator Q.drazin.P_D Q.gap.G :=
  Q.Q_alg_def

end DrazinSuperchargeData

/--
Kinetic/defect split of the squared Drazin supercharge.

The theorem-safe repo closure is the odd-odd bracket:
  {Q, Q} = 2 T_D + Z_D
  Q^2 = T_D + 1/2 Z_D
-/
structure DrazinKineticDefectSplit
    (Op : Type*)
    [Ring Op]
    [Star Op]
    [SMul ℝ Op] where

  supercharge :
    DrazinSuperchargeData Op

  T_D :
    Op

  Z_D :
    Op

  square_split :
    supercharge.Q_alg * supercharge.Q_alg = T_D + (0.5 : ℝ) • Z_D

  T_D_regular :
    supercharge.drazin.P_D * T_D * supercharge.drazin.P_D = T_D

  Z_D_supported :
    supercharge.drazin.Q₀ * Z_D * supercharge.drazin.Q₀ = Z_D

namespace DrazinKineticDefectSplit

/-- Construct the canonical kinetic/defect split directly from `P_D^2 = P_D` and `Q₀ = 1 - P_D`. -/
def ofSupercharge
    {Op : Type*} [Ring Op] [Star Op] [Module ℝ Op]
    [IsScalarTower ℝ Op Op] [SMulCommClass ℝ Op Op]
    (Q : DrazinSuperchargeData Op) :
    DrazinKineticDefectSplit Op where
  supercharge := Q
  T_D := Q.drazin.P_D * (Q.Q_alg * Q.Q_alg) * Q.drazin.P_D
  Z_D := (2 : ℝ) • (Q.drazin.Q₀ * (Q.Q_alg * Q.Q_alg) * Q.drazin.Q₀)
  square_split := by
    rw [smul_smul]
    have hhalf : (0.5 : ℝ) * 2 = 1 := by norm_num
    rw [hhalf, one_smul]
    exact Q.Q_alg_sq_eq_block_diag
  T_D_regular := by
    simp only [← mul_assoc]
    rw [Q.drazin.P_D_idempotent]
    simp only [mul_assoc, Q.drazin.P_D_idempotent]
  Z_D_supported := by
    rw [mul_smul_comm, smul_mul_assoc]
    simp only [← mul_assoc]
    rw [Q.drazin.Q₀_idempotent]
    simp only [mul_assoc, Q.drazin.Q₀_idempotent]

variable {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (S : DrazinKineticDefectSplit Op)

/-- Compatibility readback for the former structure-field name. -/
theorem split_True :
    S.supercharge.Q_alg * S.supercharge.Q_alg = S.T_D + (0.5 : ℝ) • S.Z_D :=
  S.square_split

/-- Readback of the normalized square split. -/
theorem supercharge_square_split :
    S.supercharge.Q_alg * S.supercharge.Q_alg = S.T_D + (0.5 : ℝ) • S.Z_D :=
  S.square_split

/-- Readback that the kinetic term is supported on the regular sector. -/
theorem translation_regular_support :
    S.supercharge.drazin.P_D * S.T_D * S.supercharge.drazin.P_D = S.T_D :=
  S.T_D_regular

/-- Readback that the defect term is supported on the complementary sector. -/
theorem defect_supported :
    S.supercharge.drazin.Q₀ * S.Z_D * S.supercharge.drazin.Q₀ = S.Z_D :=
  S.Z_D_supported

/-- The regular projector annihilates the defect component `Z_D` on the left. -/
theorem P_D_mul_Z_D :
    S.supercharge.drazin.P_D * S.Z_D = 0 := by
  rw [← S.Z_D_supported, ← mul_assoc, ← mul_assoc, S.supercharge.drazin.P_D_mul_Q₀]
  simp

/-- The defect projector annihilates the regular kinetic component `T_D` on the left. -/
theorem Q₀_mul_T_D :
    S.supercharge.drazin.Q₀ * S.T_D = 0 := by
  rw [← S.T_D_regular, ← mul_assoc, ← mul_assoc, S.supercharge.drazin.Q₀_mul_P_D]
  simp

end DrazinKineticDefectSplit

/--
Modular persistence of the Drazin support.

The regular support P_D is the modularly invariant kinetic lane.
-/
structure ModularPersistenceData
    (Op : Type*)
    [Ring Op]
    [Star Op] where

  drazin :
    DrazinData Op

  flow :
    InfoGeometry.OperatorAlgebra.OperatorThermodynamics.OperatorFlow Op

  /--
  The regular support P_D is modularly invariant.
  -/
  regular_invariant :
    ∀ t : ℝ, flow.flow t drazin.P_D = drazin.P_D

/--
Abstract modular-flow packet for a regular support.

This records the theorem-safe nuance: if a unital, subtraction-preserving flow
fixes the regular support, then it also fixes the complementary noise support.
The complement can be invariant as a projector while still being excluded from
the regular kinetic readout.
-/
structure ModularRegularSupport
    (Op : Type*)
    [Ring Op] where

  modularFlow :
    ℝ → Op → Op

  regularSupport :
    Op

  flow_one :
    ∀ t : ℝ, modularFlow t 1 = 1

  flow_sub :
    ∀ (t : ℝ) (X Y : Op),
      modularFlow t (X - Y) = modularFlow t X - modularFlow t Y

  regular_invariant :
    ∀ t : ℝ, modularFlow t regularSupport = regularSupport

namespace ModularRegularSupport

variable {Op : Type*} [Ring Op] (M : ModularRegularSupport Op)

/-- The complementary noise/defect support associated to the regular support. -/
def noiseSupport : Op :=
  1 - M.regularSupport

/--
If the modular flow is unital/sub-preserving and fixes the regular support, it
also fixes the complementary noise support.
-/
theorem noiseSupport_invariant :
    ∀ t : ℝ, M.modularFlow t M.noiseSupport = M.noiseSupport := by
  intro t
  calc
    M.modularFlow t M.noiseSupport
        = M.modularFlow t (1 - M.regularSupport) := rfl
    _ = M.modularFlow t 1 - M.modularFlow t M.regularSupport := by
          rw [M.flow_sub]
    _ = 1 - M.regularSupport := by
          rw [M.flow_one, M.regular_invariant]
    _ = M.noiseSupport := rfl

end ModularRegularSupport

/--
Drazin–Hodge envelope of an observable x.

This represents the physical observable after projection onto the Drazin support
and the singular defect/harmonic-zero block.
-/
structure DrazinHodgeEnvelope
    (Op : Type*)
    [Ring Op]
    [Star Op] where

  drazin :
    DrazinData Op

  /-- Harmonic/Hodge Drazin data for the background flow L. -/
  hodge :
    DrazinData Op

  x :
    Op

  /-- The physical envelope: x_phys = (1 - LLᴰ)(AAᴰ) x (AAᴰ)(1 - LLᴰ). -/
  x_phys :
    Op

  x_phys_def :
    x_phys = hodge.Q₀ * drazin.P_D * x * drazin.P_D * hodge.Q₀

/--
Fierz–Klein invariants of the Drazin–Hodge envelope.
-/
structure FierzKleinInvariants
    (Op : Type*)
    [Ring Op]
    [Star Op] where

  envelope :
    DrazinHodgeEnvelope Op

  /-- The state used to measure the invariants. -/
  phi :
    InfoGeometry.OperatorAlgebra.OperatorThermodynamics.AlgebraicState Op

  /-- The Fierz channel coefficients C_alpha. -/
  channels :
    ℕ → Op → Op

  /-- The measured coordinates F_alpha. -/
  coords :
    ℕ → ℂ

  coords_def :
    ∀ n : ℕ, coords n = phi.eval (channels n envelope.x_phys)

/-- Constructive split theorem deriving `Q_alg^2 = T_D + (1 / 2 : ℝ) • Z_D` from `P_D^2 = P_D`. -/
theorem drazinKineticDefectSplit_ofSupercharge
    {Op : Type*}
    [Ring Op]
    [Star Op]
    [Module ℝ Op]
    [IsScalarTower ℝ Op Op]
    [SMulCommClass ℝ Op Op]
    (Q : DrazinSuperchargeData Op) :
    let S := DrazinKineticDefectSplit.ofSupercharge Q
    S.supercharge.Q_alg * S.supercharge.Q_alg = S.T_D + (1 / 2 : ℝ) • S.Z_D := by
  intro S
  have hhalf : (1 / 2 : ℝ) = (0.5 : ℝ) := by norm_num
  rw [hhalf]
  exact S.square_split

/-- Compatibility theorem for reading the square split from any supplied
kinetic/defect decomposition. -/
theorem drazin_supercharge_square_split
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op]
    (S : DrazinKineticDefectSplit Op) :
    S.supercharge.Q_alg * S.supercharge.Q_alg = S.T_D + (0.5 : ℝ) • S.Z_D :=
  S.square_split

/--
If the Moore--Penrose range and domain supports agree, the dilation gap
vanishes.
-/
theorem dilation_gap_zero_of_supports_equal
    {Op : Type*}
    [Ring Op]
    [Star Op]
    [SMul ℝ Op]
    (G : DilationGapData Op)
    (h : G.mp.P_range = G.mp.P_domain)
    (hzero : G.halfScalar • (0 : Op) = 0) :
    G.G = 0 := by
  rw [G.G_def, h]
  simp only [sub_self]
  exact hzero

/--
If two self-adjoint operators generate a commutator, that commutator is
skew-adjoint.
-/
theorem star_commutator_eq_neg_of_self_adjoint
    {Op : Type*} [Ring Op] [StarRing Op] {P G : Op}
    (hP : star P = P) (hG : star G = G) :
    star (commutator P G) = -commutator P G := by
  simp [commutator, hP, hG]

/-! ## Constructive `Matrix (Fin 2) (Fin 2) ℂ` witnesses -/

private def cmatE12 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def cmatE21 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncomm : cmatE12 * cmatE21 ≠ cmatE21 * cmatE12 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [cmatE12, cmatE21, Matrix.mul_apply] at h00

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `DrazinData`. -/
def drazinDataWitness : DrazinData (Matrix (Fin 2) (Fin 2) ℂ) where
  A := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  AD := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  P_D := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  Q₀ := 1 - !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
  P_D_def := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  commute := rfl
  P_D_idempotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  P_D_self_adjoint := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  Q₀_def := rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `MoorePenroseSupportData`. -/
def moorePenroseSupportWitness : MoorePenroseSupportData (Matrix (Fin 2) (Fin 2) ℂ) where
  A := cmatE12
  A_MP := cmatE21
  P_range := cmatE12 * cmatE21
  P_domain := cmatE21 * cmatE12
  P_range_def := rfl
  P_domain_def := rfl
  P_range_idempotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cmatE12, cmatE21, Matrix.mul_apply]
  P_domain_idempotent := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cmatE12, cmatE21, Matrix.mul_apply]
  P_range_self_adjoint := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cmatE12, cmatE21, Matrix.mul_apply]
  P_domain_self_adjoint := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cmatE12, cmatE21, Matrix.mul_apply]

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `DilationGapData`. -/
def dilationGapWitness : DilationGapData (Matrix (Fin 2) (Fin 2) ℂ) where
  mp := moorePenroseSupportWitness
  halfScalar := 0.5
  G := (0.5 : ℝ) • (moorePenroseSupportWitness.P_range - moorePenroseSupportWitness.P_domain)
  G_def := rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `DrazinSuperchargeData`. -/
def drazinSuperchargeWitness : DrazinSuperchargeData (Matrix (Fin 2) (Fin 2) ℂ) where
  drazin := drazinDataWitness
  gap := dilationGapWitness
  Q_alg := (2 : ℝ) • commutator drazinDataWitness.P_D dilationGapWitness.G
  Q_alg_def := rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `DrazinKineticDefectSplit`. -/
def drazinKineticDefectSplitWitness : DrazinKineticDefectSplit (Matrix (Fin 2) (Fin 2) ℂ) :=
  DrazinKineticDefectSplit.ofSupercharge drazinSuperchargeWitness

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `ModularPersistenceData`. -/
def modularPersistenceWitness : ModularPersistenceData (Matrix (Fin 2) (Fin 2) ℂ) where
  drazin := drazinDataWitness
  flow :=
    { flow := fun _ => MulEquiv.refl _
      flow_zero := fun _ => rfl
      flow_add := fun _ _ _ => rfl }
  regular_invariant := fun _ => rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `ModularRegularSupport`. -/
def modularRegularSupportWitness : ModularRegularSupport (Matrix (Fin 2) (Fin 2) ℂ) where
  modularFlow := fun _ x => x
  regularSupport := drazinDataWitness.P_D
  flow_one := fun _ => rfl
  flow_sub := fun _ _ _ => rfl
  regular_invariant := fun _ => rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `DrazinHodgeEnvelope`. -/
def drazinHodgeEnvelopeWitness : DrazinHodgeEnvelope (Matrix (Fin 2) (Fin 2) ℂ) where
  drazin := drazinDataWitness
  hodge := drazinDataWitness
  x := cmatE12
  x_phys :=
    drazinDataWitness.Q₀ * drazinDataWitness.P_D * cmatE12 *
      drazinDataWitness.P_D * drazinDataWitness.Q₀
  x_phys_def := rfl

/-- Constructive `Matrix (Fin 2) (Fin 2) ℂ` witness for `FierzKleinInvariants`. -/
def fierzKleinInvariantsWitness : FierzKleinInvariants (Matrix (Fin 2) (Fin 2) ℂ) where
  envelope := drazinHodgeEnvelopeWitness
  phi :=
    { eval :=
        { toFun := fun M => M 0 0 + M 1 1
          map_zero' := by simp
          map_add' := fun A B => by
            simp only [Matrix.add_apply]
            exact add_add_add_comm (A 0 0) (B 0 0) (A 1 1) (B 1 1) } }
  channels := fun _ M => M
  coords := fun _ =>
    drazinHodgeEnvelopeWitness.x_phys 0 0 + drazinHodgeEnvelopeWitness.x_phys 1 1
  coords_def := fun _ => rfl

end InfoGeometry.Canonical.DrazinDilationGap

namespace InfoGeometry.Canonical.DrazinDilationGap

/-- Export compatibility name for the Drazin defect-support readback. -/
theorem defectSupport_eq_one_sub_regularSupport
    {Op : Type*} [Ring Op] [Star Op] (D : DrazinData Op) :
    D.Q₀ = 1 - D.P_D :=
  DrazinData.defectSupport_eq_one_sub_regularSupport D

/-- Export compatibility name for the dilation-gap readback. -/
theorem eq_scaled_range_sub_domain
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (G : DilationGapData Op) :
    G.G = G.halfScalar • (G.mp.P_range - G.mp.P_domain) :=
  DilationGapData.eq_scaled_range_sub_domain G

/-- Export compatibility name for the supercharge commutator readback. -/
theorem eq_two_smul_commutator
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (Q : DrazinSuperchargeData Op) :
    Q.Q_alg = (2 : ℝ) • commutator Q.drazin.P_D Q.gap.G :=
  DrazinSuperchargeData.eq_two_smul_commutator Q

/-- Export compatibility name for the kinetic/defect square split. -/
theorem supercharge_square_split
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (S : DrazinKineticDefectSplit Op) :
    S.supercharge.Q_alg * S.supercharge.Q_alg = S.T_D + (0.5 : ℝ) • S.Z_D :=
  DrazinKineticDefectSplit.supercharge_square_split S

/-- Export compatibility name for regular-sector support. -/
theorem translation_regular_support
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (S : DrazinKineticDefectSplit Op) :
    S.supercharge.drazin.P_D * S.T_D * S.supercharge.drazin.P_D = S.T_D :=
  DrazinKineticDefectSplit.translation_regular_support S

/-- Export compatibility name for defect-sector support. -/
theorem defect_supported
    {Op : Type*} [Ring Op] [Star Op] [SMul ℝ Op] (S : DrazinKineticDefectSplit Op) :
    S.supercharge.drazin.Q₀ * S.Z_D * S.supercharge.drazin.Q₀ = S.Z_D :=
  DrazinKineticDefectSplit.defect_supported S

/-- Export compatibility name for modular noise-support invariance. -/
theorem noiseSupport_invariant
    {Op : Type*} [Ring Op] (M : ModularRegularSupport Op) :
    ∀ t : ℝ, M.modularFlow t M.noiseSupport = M.noiseSupport :=
  ModularRegularSupport.noiseSupport_invariant M

end InfoGeometry.Canonical.DrazinDilationGap
