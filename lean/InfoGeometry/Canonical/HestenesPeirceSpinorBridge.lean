/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesCurrentAlgebra
import InfoGeometry.OperatorAlgebra.PeirceSpine.Tetraktys
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module

/-!
# Peirce corners reconstructed from the native Hestenes currents

All products below are the native product of `HestenesCl14.Cl14`. For the
existing currents `J = diracCurrent ψ` and `K = axialCurrent ψ`, their proved
Fierz identities give `J² = v 1`, `K² = -v 1`, and `JK + KJ = 0`, where
`v = scalarInvariant ψ ^ 2 + pseudoscalarInvariant ψ ^ 2`.

The two currents determine square-zero elements `N± = (J ± K)/2`. If `v ≠ 0`,
their normalized ordered product is an idempotent `P`, and the actual existing
Peirce constructors recover `N±`, `J`, `K`, `v 1`, and `KJ`. The reflection
`invS P` equals `v⁻¹ • (KJ)`.

Left multiplication by this reflection exchanges `J` and `K`; conjugation by
it negates both. The reflection depends on `ψ`. No identification with a
universal chirality operator or a physical spatial-parity operation is made.
The scalar `v 1` acts trivially by the associative commutator on every Clifford
element. The construction imposes no positivity, PDE, or manifold conclusion.

The square-zero identities hold even at `v = 0`. The projector, reflection,
and corner-recovery theorems explicitly require `v ≠ 0`.
-/

noncomputable section

namespace InfoGeometry.Canonical.HestenesPeirceBridge

open HestenesCl14 HestenesCurrentAlgebra
open InfoGeometry.OperatorAlgebra.PeirceSpine

/-- The actual scalar coefficient in the proved native current square. -/
def normCoefficient (ψ : ClPlus14) : ℝ :=
  scalarInvariant ψ ^ 2 + pseudoscalarInvariant ψ ^ 2

/-- Half the sum of the two native current sandwiches. -/
def nPlus (ψ : ClPlus14) : Cl14 :=
  (1 / 2 : ℝ) • (diracCurrent ψ + axialCurrent ψ)

/-- Half their difference; the minus label does not assert a time orientation. -/
def nMinus (ψ : ClPlus14) : Cl14 :=
  (1 / 2 : ℝ) • (diracCurrent ψ - axialCurrent ψ)

/-- Normalized ordered product. Its projector law requires a nonzero coefficient. -/
def currentProjector (ψ : ClPlus14) : Cl14 :=
  (normCoefficient ψ)⁻¹ • (nPlus ψ * nMinus ψ)

/-- The normalized ordered product determined by the two currents. -/
def currentGrading (ψ : ClPlus14) : Cl14 :=
  (normCoefficient ψ)⁻¹ • (axialCurrent ψ * diracCurrent ψ)

theorem normCoefficient_nonneg (ψ : ClPlus14) : 0 ≤ normCoefficient ψ :=
  current_norm_coefficient_nonneg ψ

/-- The regularity hypothesis is inhabited by the actual unit spinor. -/
@[simp] theorem normCoefficient_one : normCoefficient (1 : ClPlus14) = 1 := by
  simp [normCoefficient, scalarInvariant, pseudoscalarInvariant]

@[simp] theorem nPlus_add_nMinus (ψ : ClPlus14) :
    nPlus ψ + nMinus ψ = diracCurrent ψ := by
  dsimp only [nPlus, nMinus]
  module

@[simp] theorem nPlus_sub_nMinus (ψ : ClPlus14) :
    nPlus ψ - nMinus ψ = axialCurrent ψ := by
  dsimp only [nPlus, nMinus]
  module

/-- Nilpotence is derived from the native current identities, without regularity. -/
@[simp] theorem nPlus_sq (ψ : ClPlus14) : nPlus ψ * nPlus ψ = 0 := by
  have hs : (diracCurrent ψ + axialCurrent ψ) *
      (diracCurrent ψ + axialCurrent ψ) = 0 := by
    calc
      _ = diracCurrent ψ * diracCurrent ψ +
          (diracCurrent ψ * axialCurrent ψ + axialCurrent ψ * diracCurrent ψ) +
          axialCurrent ψ * axialCurrent ψ := by noncomm_ring
      _ = 0 := by
        rw [diracCurrent_sq, axialCurrent_sq, diracCurrent_axialCurrent_anticomm]
        abel
  simp only [nPlus, smul_mul_assoc, mul_smul_comm, hs, smul_zero]

@[simp] theorem nMinus_sq (ψ : ClPlus14) : nMinus ψ * nMinus ψ = 0 := by
  have hs : (diracCurrent ψ - axialCurrent ψ) *
      (diracCurrent ψ - axialCurrent ψ) = 0 := by
    calc
      _ = diracCurrent ψ * diracCurrent ψ -
          (diracCurrent ψ * axialCurrent ψ + axialCurrent ψ * diracCurrent ψ) +
          axialCurrent ψ * axialCurrent ψ := by noncomm_ring
      _ = 0 := by
        rw [diracCurrent_sq, axialCurrent_sq, diracCurrent_axialCurrent_anticomm]
        abel
  simp only [nMinus, smul_mul_assoc, mul_smul_comm, hs, smul_zero]

theorem nPlus_nMinus_anticomm (ψ : ClPlus14) :
    nPlus ψ * nMinus ψ + nMinus ψ * nPlus ψ = normCoefficient ψ • (1 : Cl14) := by
  simp only [nPlus, nMinus, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, sub_mul, mul_sub, diracCurrent_sq, axialCurrent_sq]
  dsimp only [normCoefficient]
  module

/-- The order is `KJ`; reversing the two null combinations changes its sign. -/
theorem nPlus_nMinus_comm (ψ : ClPlus14) :
    comm (nPlus ψ) (nMinus ψ) = axialCurrent ψ * diracCurrent ψ := by
  have hJK : diracCurrent ψ * axialCurrent ψ =
      -(axialCurrent ψ * diracCurrent ψ) :=
    eq_neg_of_add_eq_zero_left (diracCurrent_axialCurrent_anticomm ψ)
  simp only [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, nPlus, nMinus, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, sub_mul, mul_sub, hJK]
  module

private theorem nPlus_nMinus_nPlus (ψ : ClPlus14) :
    nPlus ψ * nMinus ψ * nPlus ψ = normCoefficient ψ • nPlus ψ := by
  have h := congrArg (fun X : Cl14 => X * nPlus ψ) (nPlus_nMinus_anticomm ψ)
  simpa only [add_mul, mul_assoc, nPlus_sq, mul_zero, add_zero,
    smul_mul_assoc, one_mul] using h

private theorem nMinus_nPlus_nMinus (ψ : ClPlus14) :
    nMinus ψ * nPlus ψ * nMinus ψ = normCoefficient ψ • nMinus ψ := by
  have h := congrArg (fun X : Cl14 => X * nMinus ψ) (nPlus_nMinus_anticomm ψ)
  simpa only [add_mul, mul_assoc, nMinus_sq, mul_zero, zero_add,
    smul_mul_assoc, one_mul] using h

theorem projector_mul_nPlus (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentProjector ψ * nPlus ψ = nPlus ψ := by
  rw [currentProjector, smul_mul_assoc, nPlus_nMinus_nPlus,
    smul_smul, inv_mul_cancel₀ hv, one_smul]

@[simp] theorem nPlus_mul_projector (ψ : ClPlus14) :
    nPlus ψ * currentProjector ψ = 0 := by
  simp only [currentProjector, mul_smul_comm, ← mul_assoc, nPlus_sq,
    zero_mul, smul_zero]

@[simp] theorem projector_mul_nMinus (ψ : ClPlus14) :
    currentProjector ψ * nMinus ψ = 0 := by
  simp only [currentProjector, smul_mul_assoc, mul_assoc, nMinus_sq,
    mul_zero, smul_zero]

theorem nMinus_mul_projector (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    nMinus ψ * currentProjector ψ = nMinus ψ := by
  rw [currentProjector, mul_smul_comm, ← mul_assoc, nMinus_nPlus_nMinus,
    smul_smul, inv_mul_cancel₀ hv, one_smul]

/-- Idempotence is constructed from the two native nilpotents. -/
theorem currentProjector_sq (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentProjector ψ * currentProjector ψ = currentProjector ψ := by
  change currentProjector ψ *
    ((normCoefficient ψ)⁻¹ • (nPlus ψ * nMinus ψ)) = currentProjector ψ
  rw [mul_smul_comm, ← mul_assoc, projector_mul_nPlus ψ hv]
  rfl

theorem currentProjector_isIdempotent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    IsIdempotentElem (currentProjector ψ) :=
  currentProjector_sq ψ hv

theorem projector_mul_diracCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentProjector ψ * diracCurrent ψ = nPlus ψ := by
  rw [← nPlus_add_nMinus ψ, mul_add, projector_mul_nPlus ψ hv,
    projector_mul_nMinus, add_zero]

theorem diracCurrent_mul_projector (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    diracCurrent ψ * currentProjector ψ = nMinus ψ := by
  rw [← nPlus_add_nMinus ψ, add_mul, nPlus_mul_projector,
    nMinus_mul_projector ψ hv, zero_add]

/-- The existing upper Peirce constructor recovers the first native nilpotent. -/
theorem conePlus_currentProjector (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    conePlus (currentProjector ψ) (diracCurrent ψ) = nPlus ψ := by
  rw [conePlus, projector_mul_diracCurrent ψ hv, mul_sub, mul_one,
    nPlus_mul_projector, sub_zero]

/-- The existing lower Peirce constructor recovers the second native nilpotent. -/
theorem coneMinus_currentProjector (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    coneMinus (currentProjector ψ) (diracCurrent ψ) = nMinus ψ := by
  rw [coneMinus, sub_mul, one_mul, sub_mul, diracCurrent_mul_projector ψ hv,
    projector_mul_diracCurrent ψ hv, nPlus_mul_projector, sub_zero]

theorem spinePhi_eq_diracCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) = diracCurrent ψ := by
  rw [genPhi, conePlus_currentProjector ψ hv, coneMinus_currentProjector ψ hv,
    nPlus_add_nMinus]

/-- The Peirce spine's `genJ` is the Hestenes axial current `K`. -/
theorem spineJ_eq_axialCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) = axialCurrent ψ := by
  rw [genJ, conePlus_currentProjector ψ hv, coneMinus_currentProjector ψ hv,
    nPlus_sub_nMinus]

theorem spineV_eq_normScalar (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    genV (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      normCoefficient ψ • (1 : Cl14) := by
  rw [genV, conePlus_currentProjector ψ hv, coneMinus_currentProjector ψ hv]
  exact nPlus_nMinus_anticomm ψ

theorem spineSigma_eq_axial_mul_dirac (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    genSig (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      axialCurrent ψ * diracCurrent ψ := by
  rw [genSig, conePlus_currentProjector ψ hv, coneMinus_currentProjector ψ hv,
    nPlus_nMinus_comm]

/-- The normalized current product is the actual Peirce reflection of the constructed cut. -/
theorem invS_eq_currentGrading (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    invS (currentProjector ψ) = currentGrading ψ := by
  have hone : (normCoefficient ψ)⁻¹ •
      (normCoefficient ψ • (1 : Cl14)) = (1 : Cl14) := by
    rw [smul_smul, inv_mul_cancel₀ hv, one_smul]
  calc
    invS (currentProjector ψ) =
        (normCoefficient ψ)⁻¹ • comm (nPlus ψ) (nMinus ψ) := by
      simp only [invS, currentProjector, InfoGeometry.OperatorAlgebra.PeirceSpine.comm]
      rw [← hone, ← nPlus_nMinus_anticomm ψ]
      module
    _ = currentGrading ψ := by rw [nPlus_nMinus_comm]; rfl

theorem currentGrading_sq (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentGrading ψ * currentGrading ψ = 1 := by
  have hp := currentProjector_sq ψ hv
  simpa only [invS_eq_currentGrading ψ hv] using
    (archetype_A2_peirce_cartan_grading_and_tangent_closure hp
      (diracCurrent ψ) (diracCurrent ψ)).1

/-- Left multiplication exchanges the two currents. -/
theorem grading_mul_diracCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentGrading ψ * diracCurrent ψ = axialCurrent ψ := by
  have hp := currentProjector_sq ψ hv
  calc
    currentGrading ψ * diracCurrent ψ = invS (currentProjector ψ) *
        genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by
      rw [invS_eq_currentGrading ψ hv, spinePhi_eq_diracCurrent ψ hv]
    _ = genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by peirce_nf hp
    _ = axialCurrent ψ := spineJ_eq_axialCurrent ψ hv

theorem grading_mul_axialCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentGrading ψ * axialCurrent ψ = diracCurrent ψ := by
  have hp := currentProjector_sq ψ hv
  calc
    currentGrading ψ * axialCurrent ψ = invS (currentProjector ψ) *
        genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by
      rw [invS_eq_currentGrading ψ hv, spineJ_eq_axialCurrent ψ hv]
    _ = genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by peirce_nf hp
    _ = diracCurrent ψ := spinePhi_eq_diracCurrent ψ hv

theorem diracCurrent_mul_grading (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    diracCurrent ψ * currentGrading ψ = -axialCurrent ψ := by
  have hp := currentProjector_sq ψ hv
  calc
    diracCurrent ψ * currentGrading ψ =
        genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) *
          invS (currentProjector ψ) := by
      rw [invS_eq_currentGrading ψ hv, spinePhi_eq_diracCurrent ψ hv]
    _ = -genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by peirce_nf hp
    _ = -axialCurrent ψ := by rw [spineJ_eq_axialCurrent ψ hv]

theorem axialCurrent_mul_grading (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    axialCurrent ψ * currentGrading ψ = -diracCurrent ψ := by
  have hp := currentProjector_sq ψ hv
  calc
    axialCurrent ψ * currentGrading ψ =
        genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) *
          invS (currentProjector ψ) := by
      rw [invS_eq_currentGrading ψ hv, spineJ_eq_axialCurrent ψ hv]
    _ = -genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by peirce_nf hp
    _ = -diracCurrent ψ := by rw [spinePhi_eq_diracCurrent ψ hv]

/-- Conjugation negates the current; it does not exchange the two currents. -/
theorem grading_conjugate_diracCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentGrading ψ * diracCurrent ψ * currentGrading ψ = -diracCurrent ψ := by
  rw [grading_mul_diracCurrent ψ hv, axialCurrent_mul_grading ψ hv]

theorem grading_conjugate_axialCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    currentGrading ψ * axialCurrent ψ * currentGrading ψ = -axialCurrent ψ := by
  rw [grading_mul_axialCurrent ψ hv, diracCurrent_mul_grading ψ hv]

theorem grading_comm_diracCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    comm (currentGrading ψ) (diracCurrent ψ) = (2 : ℝ) • axialCurrent ψ := by
  rw [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, grading_mul_diracCurrent ψ hv, diracCurrent_mul_grading ψ hv,
    sub_neg_eq_add, two_smul]

theorem grading_comm_axialCurrent (ψ : ClPlus14) (hv : normCoefficient ψ ≠ 0) :
    comm (currentGrading ψ) (axialCurrent ψ) = (2 : ℝ) • diracCurrent ψ := by
  rw [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, grading_mul_axialCurrent ψ hv, axialCurrent_mul_grading ψ hv,
    sub_neg_eq_add, two_smul]

/-- This scalar current invariant has zero commutator with every Clifford element. -/
theorem normScalar_comm (ψ : ClPlus14) (X : Cl14) :
    comm (normCoefficient ψ • (1 : Cl14)) X = 0 := by
  simp only [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

section Adjoint

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The same centrality statement in the native bundled adjoint representation. -/
theorem ad_normScalar_eq_zero (ψ : ClPlus14) :
    LieAlgebra.ad ℝ Cl14 (normCoefficient ψ • (1 : Cl14)) = 0 := by
  apply LinearMap.ext
  intro X
  change comm (normCoefficient ψ • (1 : Cl14)) X = 0
  exact normScalar_comm ψ X

end Adjoint

end InfoGeometry.Canonical.HestenesPeirceBridge

end
