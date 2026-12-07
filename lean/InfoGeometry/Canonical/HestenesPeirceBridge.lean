/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesCurrentAlgebra
import InfoGeometry.Canonical.HestenesCurrentGeometry
import InfoGeometry.Canonical.HestenesNativeDiracCurrent
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.Tactic.Module

/-!
# Native Hestenes currents as a Peirce spine

The carrier is the existing real spacetime Clifford algebra `HestenesCl14.Cl14`.
The currents are the actual spinor sandwiches from `HestenesCurrentAlgebra`.
Their proved Fierz relations construct two square-zero currents and, when the
scalar square coefficient is nonzero, a Peirce projector on the same carrier.

The grading involution negates both odd currents by conjugation. It does not
exchange the two null currents. Conjugation by the separately constructed
unit of the Dirac current does exchange them. No spacetime parity action,
Maxwell equation, differential conservation law, or entropy functional is
inferred from these pointwise algebraic identities.
-/

noncomputable section

namespace HestenesPeirceBridge

open HestenesCl14 HestenesCurrentAlgebra
open InfoGeometry.OperatorAlgebra.PeirceSpine

/-- The real scalar coefficient of the square of the actual Dirac current. -/
def currentNormSq (ψ : ClPlus14) : ℝ :=
  scalarInvariant ψ ^ 2 + pseudoscalarInvariant ψ ^ 2

/-- The positive null combination of the actual two currents. -/
def nullPlus (ψ : ClPlus14) : Cl14 :=
  (1 / 2 : ℝ) • (diracCurrent ψ + axialCurrent ψ)

/-- The negative null combination of the actual two currents. -/
def nullMinus (ψ : ClPlus14) : Cl14 :=
  (1 / 2 : ℝ) • (diracCurrent ψ - axialCurrent ψ)

theorem currentNormSq_nonneg (ψ : ClPlus14) : 0 ≤ currentNormSq ψ :=
  current_norm_coefficient_nonneg ψ

private theorem dirac_mul_axial (ψ : ClPlus14) :
    diracCurrent ψ * axialCurrent ψ = -(axialCurrent ψ * diracCurrent ψ) :=
  eq_neg_iff_add_eq_zero.mpr (diracCurrent_axialCurrent_anticomm ψ)

theorem nullPlus_add_nullMinus (ψ : ClPlus14) :
    nullPlus ψ + nullMinus ψ = diracCurrent ψ := by
  dsimp [nullPlus, nullMinus]
  module

theorem nullPlus_sub_nullMinus (ψ : ClPlus14) :
    nullPlus ψ - nullMinus ψ = axialCurrent ψ := by
  dsimp [nullPlus, nullMinus]
  module

theorem nullPlus_sq (ψ : ClPlus14) : nullPlus ψ * nullPlus ψ = 0 := by
  dsimp [nullPlus]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  rw [diracCurrent_sq, axialCurrent_sq, dirac_mul_axial]
  module

theorem nullMinus_sq (ψ : ClPlus14) : nullMinus ψ * nullMinus ψ = 0 := by
  dsimp [nullMinus]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  rw [diracCurrent_sq, axialCurrent_sq, dirac_mul_axial]
  module

theorem null_anticomm (ψ : ClPlus14) :
    anticomm (nullPlus ψ) (nullMinus ψ) = currentNormSq ψ • (1 : Cl14) := by
  dsimp [anticomm, nullPlus, nullMinus, currentNormSq]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
  rw [diracCurrent_sq, axialCurrent_sq]
  module

theorem null_comm (ψ : ClPlus14) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm (nullPlus ψ) (nullMinus ψ) = axialCurrent ψ * diracCurrent ψ := by
  dsimp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, nullPlus, nullMinus]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
  rw [dirac_mul_axial]
  module

private theorem nullPlus_triple (ψ : ClPlus14) :
    nullPlus ψ * nullMinus ψ * nullPlus ψ = currentNormSq ψ • nullPlus ψ := by
  have hsum := null_anticomm ψ
  change nullPlus ψ * nullMinus ψ + nullMinus ψ * nullPlus ψ =
    currentNormSq ψ • (1 : Cl14) at hsum
  have hswap : nullMinus ψ * nullPlus ψ =
      currentNormSq ψ • (1 : Cl14) - nullPlus ψ * nullMinus ψ := by
    rw [← hsum]
    abel
  rw [mul_assoc, hswap]
  simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc, nullPlus_sq,
    zero_mul, sub_zero]

private theorem nullMinus_triple (ψ : ClPlus14) :
    nullMinus ψ * nullPlus ψ * nullMinus ψ = currentNormSq ψ • nullMinus ψ := by
  have hsum := null_anticomm ψ
  change nullPlus ψ * nullMinus ψ + nullMinus ψ * nullPlus ψ =
    currentNormSq ψ • (1 : Cl14) at hsum
  have hswap : nullPlus ψ * nullMinus ψ =
      currentNormSq ψ • (1 : Cl14) - nullMinus ψ * nullPlus ψ := by
    rw [← hsum]
    abel
  rw [mul_assoc, hswap]
  simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc, nullMinus_sq,
    zero_mul, sub_zero]

/-- The normalization is meaningful as the current-support projector under
the explicit nonzero-coefficient hypothesis used below. -/
def currentProjector (ψ : ClPlus14) : Cl14 :=
  (currentNormSq ψ)⁻¹ • (nullPlus ψ * nullMinus ψ)

theorem currentProjector_mul_nullPlus (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    currentProjector ψ * nullPlus ψ = nullPlus ψ := by
  rw [currentProjector, smul_mul_assoc, nullPlus_triple, smul_smul,
    inv_mul_cancel₀ hψ, one_smul]

theorem nullPlus_mul_currentProjector (ψ : ClPlus14) :
    nullPlus ψ * currentProjector ψ = 0 := by
  simp only [currentProjector, mul_smul_comm, ← mul_assoc, nullPlus_sq,
    zero_mul, smul_zero]

theorem currentProjector_mul_nullMinus (ψ : ClPlus14) :
    currentProjector ψ * nullMinus ψ = 0 := by
  simp only [currentProjector, smul_mul_assoc, mul_assoc, nullMinus_sq,
    mul_zero, smul_zero]

theorem nullMinus_mul_currentProjector (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    nullMinus ψ * currentProjector ψ = nullMinus ψ := by
  rw [currentProjector, mul_smul_comm, ← mul_assoc, nullMinus_triple,
    smul_smul, inv_mul_cancel₀ hψ, one_smul]

theorem currentProjector_idempotent (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    currentProjector ψ * currentProjector ψ = currentProjector ψ := by
  change currentProjector ψ *
    ((currentNormSq ψ)⁻¹ • (nullPlus ψ * nullMinus ψ)) = currentProjector ψ
  rw [mul_smul_comm, ← mul_assoc, currentProjector_mul_nullPlus ψ hψ]
  rfl

theorem one_sub_currentProjector (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    1 - currentProjector ψ =
      (currentNormSq ψ)⁻¹ • (nullMinus ψ * nullPlus ψ) := by
  have hsum := null_anticomm ψ
  change nullPlus ψ * nullMinus ψ + nullMinus ψ * nullPlus ψ =
    currentNormSq ψ • (1 : Cl14) at hsum
  calc
    1 - currentProjector ψ = (currentNormSq ψ)⁻¹ •
        (currentNormSq ψ • (1 : Cl14) - nullPlus ψ * nullMinus ψ) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hψ, one_smul]
      rfl
    _ = (currentNormSq ψ)⁻¹ • (nullMinus ψ * nullPlus ψ) := by
      rw [← hsum]
      congr 1
      abel

theorem conePlus_nullPlus (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    conePlus (currentProjector ψ) (nullPlus ψ) = nullPlus ψ := by
  rw [conePlus, currentProjector_mul_nullPlus ψ hψ, mul_sub, mul_one,
    nullPlus_mul_currentProjector, sub_zero]

theorem coneMinus_nullMinus (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    coneMinus (currentProjector ψ) (nullMinus ψ) = nullMinus ψ := by
  rw [coneMinus, sub_mul, one_mul, currentProjector_mul_nullMinus, sub_zero,
    nullMinus_mul_currentProjector ψ hψ]

theorem conePlus_diracCurrent (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    conePlus (currentProjector ψ) (diracCurrent ψ) = nullPlus ψ := by
  rw [← nullPlus_add_nullMinus ψ, conePlus_add, conePlus_nullPlus ψ hψ]
  simp only [conePlus, currentProjector_mul_nullMinus, zero_mul, add_zero]

theorem coneMinus_diracCurrent (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    coneMinus (currentProjector ψ) (diracCurrent ψ) = nullMinus ψ := by
  rw [← nullPlus_add_nullMinus ψ, coneMinus_add, coneMinus_nullMinus ψ hψ]
  have hzero : coneMinus (currentProjector ψ) (nullPlus ψ) = 0 := by
    rw [coneMinus, mul_assoc, nullPlus_mul_currentProjector, mul_zero]
  rw [hzero, zero_add]

/-- Both Peirce corners are obtained by compressing the actual Dirac current. -/
theorem peirce_genPhi (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      diracCurrent ψ := by
  rw [genPhi, conePlus_diracCurrent ψ hψ, coneMinus_diracCurrent ψ hψ,
    nullPlus_add_nullMinus]

theorem peirce_genJ (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      axialCurrent ψ := by
  rw [genJ, conePlus_diracCurrent ψ hψ, coneMinus_diracCurrent ψ hψ,
    nullPlus_sub_nullMinus]

theorem peirce_genV (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    genV (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      currentNormSq ψ • (1 : Cl14) := by
  rw [genV, conePlus_diracCurrent ψ hψ, coneMinus_diracCurrent ψ hψ,
    null_anticomm]

theorem peirce_genSig (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    genSig (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
      axialCurrent ψ * diracCurrent ψ := by
  rw [genSig, conePlus_diracCurrent ψ hψ, coneMinus_diracCurrent ψ hψ,
    null_comm]

theorem invS_currentProjector (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    invS (currentProjector ψ) =
      (currentNormSq ψ)⁻¹ • (axialCurrent ψ * diracCurrent ψ) := by
  rw [invS, one_sub_currentProjector ψ hψ]
  change (currentNormSq ψ)⁻¹ • (nullPlus ψ * nullMinus ψ) -
    (currentNormSq ψ)⁻¹ • (nullMinus ψ * nullPlus ψ) = _
  rw [← smul_sub]
  exact congrArg (fun X : Cl14 => (currentNormSq ψ)⁻¹ • X) (null_comm ψ)

theorem current_grading_sq (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    invS (currentProjector ψ) * invS (currentProjector ψ) = 1 := by
  have hP := currentProjector_idempotent ψ hψ
  simp only [invS, mul_sub, sub_mul, one_mul, mul_one, hP]
  abel

theorem current_grading_comm_dirac (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm (invS (currentProjector ψ)) (diracCurrent ψ) =
      (2 : ℤ) • axialCurrent ψ := by
  have hP := currentProjector_idempotent ψ hψ
  have h : InfoGeometry.OperatorAlgebra.PeirceSpine.comm (invS (currentProjector ψ))
      (genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ)) =
      (2 : ℤ) • genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by
    peirce_nf hP
  simpa only [peirce_genPhi ψ hψ, peirce_genJ ψ hψ] using h

theorem current_grading_comm_axial (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm (invS (currentProjector ψ)) (axialCurrent ψ) =
      (2 : ℤ) • diracCurrent ψ := by
  have hP := currentProjector_idempotent ψ hψ
  have h : InfoGeometry.OperatorAlgebra.PeirceSpine.comm (invS (currentProjector ψ))
      (genJ (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ)) =
      (2 : ℤ) • genPhi (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by
    peirce_nf hP
  simpa only [peirce_genPhi ψ hψ, peirce_genJ ψ hψ] using h

theorem current_grading_mul_peirce_genV (ψ : ClPlus14)
    (hψ : currentNormSq ψ ≠ 0) :
    invS (currentProjector ψ) *
      genV (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
        axialCurrent ψ * diracCurrent ψ := by
  have hP := currentProjector_idempotent ψ hψ
  have h : invS (currentProjector ψ) *
      genV (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) =
        genSig (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ) := by
    peirce_nf hP
  exact h.trans (peirce_genSig ψ hψ)

/-- The inner derivation generated by this scalar Jordan mass vanishes on
every Clifford element, including elements outside the current-generated subalgebra. -/
theorem peirce_genV_comm_eq_zero (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0)
    (X : Cl14) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm (genV (currentProjector ψ) (diracCurrent ψ) (diracCurrent ψ)) X = 0 := by
  rw [peirce_genV ψ hψ]
  simp only [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

/-- The grading acts by a sign on the upper corner; it does not exchange the corners. -/
theorem current_grading_conjugate_nullPlus (ψ : ClPlus14)
    (hψ : currentNormSq ψ ≠ 0) :
    invS (currentProjector ψ) * nullPlus ψ * invS (currentProjector ψ) =
      -nullPlus ψ := by
  have hP := currentProjector_idempotent ψ hψ
  have h : invS (currentProjector ψ) *
      conePlus (currentProjector ψ) (nullPlus ψ) * invS (currentProjector ψ) =
      -conePlus (currentProjector ψ) (nullPlus ψ) := by
    peirce_nf hP
  simpa only [conePlus_nullPlus ψ hψ] using h

theorem current_grading_conjugate_nullMinus (ψ : ClPlus14)
    (hψ : currentNormSq ψ ≠ 0) :
    invS (currentProjector ψ) * nullMinus ψ * invS (currentProjector ψ) =
      -nullMinus ψ := by
  have hP := currentProjector_idempotent ψ hψ
  have h : invS (currentProjector ψ) *
      coneMinus (currentProjector ψ) (nullMinus ψ) * invS (currentProjector ψ) =
      -coneMinus (currentProjector ψ) (nullMinus ψ) := by
    peirce_nf hP
  simpa only [coneMinus_nullMinus ψ hψ] using h

/-- A constructed two-sided inverse of the actual Dirac current. -/
def diracCurrentUnit (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) : Units Cl14 where
  val := diracCurrent ψ
  inv := (currentNormSq ψ)⁻¹ • diracCurrent ψ
  val_inv := by
    rw [mul_smul_comm, diracCurrent_sq]
    change (currentNormSq ψ)⁻¹ • (currentNormSq ψ • (1 : Cl14)) = 1
    rw [smul_smul, inv_mul_cancel₀ hψ, one_smul]
  inv_val := by
    rw [smul_mul_assoc, diracCurrent_sq]
    change (currentNormSq ψ)⁻¹ • (currentNormSq ψ • (1 : Cl14)) = 1
    rw [smul_smul, inv_mul_cancel₀ hψ, one_smul]

@[simp] theorem diracCurrentUnit_val (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    Units.val (diracCurrentUnit ψ hψ) = diracCurrent ψ := rfl

@[simp] theorem diracCurrentUnit_inv_val (ψ : ClPlus14) (hψ : currentNormSq ψ ≠ 0) :
    Units.val ((diracCurrentUnit ψ hψ)⁻¹) =
      (currentNormSq ψ)⁻¹ • diracCurrent ψ := rfl

private theorem dirac_mul_nullPlus (ψ : ClPlus14) :
    diracCurrent ψ * nullPlus ψ = nullMinus ψ * diracCurrent ψ := by
  dsimp [nullPlus, nullMinus]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, sub_mul]
  rw [dirac_mul_axial]
  module

private theorem dirac_mul_nullMinus (ψ : ClPlus14) :
    diracCurrent ψ * nullMinus ψ = nullPlus ψ * diracCurrent ψ := by
  dsimp [nullPlus, nullMinus]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, add_mul]
  rw [dirac_mul_axial]
  module

/-- Conjugation by the certified Dirac-current unit exchanges the null currents. -/
theorem diracCurrentUnit_conjugate_nullPlus (ψ : ClPlus14)
    (hψ : currentNormSq ψ ≠ 0) :
    Units.val (diracCurrentUnit ψ hψ) * nullPlus ψ *
      Units.val ((diracCurrentUnit ψ hψ)⁻¹) = nullMinus ψ := by
  rw [diracCurrentUnit_val, diracCurrentUnit_inv_val, mul_smul_comm,
    dirac_mul_nullPlus, mul_assoc, diracCurrent_sq]
  change (currentNormSq ψ)⁻¹ •
    (nullMinus ψ * (currentNormSq ψ • (1 : Cl14))) = nullMinus ψ
  rw [mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hψ, one_smul]

theorem diracCurrentUnit_conjugate_nullMinus (ψ : ClPlus14)
    (hψ : currentNormSq ψ ≠ 0) :
    Units.val (diracCurrentUnit ψ hψ) * nullMinus ψ *
      Units.val ((diracCurrentUnit ψ hψ)⁻¹) = nullPlus ψ := by
  rw [diracCurrentUnit_val, diracCurrentUnit_inv_val, mul_smul_comm,
    dirac_mul_nullMinus, mul_assoc, diracCurrent_sq]
  change (currentNormSq ψ)⁻¹ •
    (nullPlus ψ * (currentNormSq ψ • (1 : Cl14))) = nullPlus ψ
  rw [mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hψ, one_smul]

/-! ## Actual native null-vector coordinates -/

open HestenesCl14 HestenesCurrentAlgebra HestenesCurrentGeometry
open InfoGeometry.Canonical.HestenesNativeDiracCurrent (singularSpinor)

/-- The existing singular spinor selects the positive null current through
the actual sandwich-composition law. -/
theorem diracCurrent_mul_singularSpinor (ψ : ClPlus14) :
    diracCurrent (ψ * singularSpinor) = (4 : ℝ) • nullPlus ψ := by
  have hq : diracCurrent singularSpinor = (2 : ℝ) • (gamma 0 + gamma 3) :=
    InfoGeometry.Canonical.HestenesNativeDiracCurrent.diracCurrent_singularSpinor
  rw [diracCurrent_mul_left, hq]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  change (2 : ℝ) • (diracCurrent ψ + axialCurrent ψ) = (4 : ℝ) • nullPlus ψ
  dsimp [nullPlus]
  module

/-- Native Minkowski coordinates obtained from the full current-coordinate
owner after multiplication by the explicit singular spinor. -/
def nullPlusCoordinates (ψ : ClPlus14) : V14 :=
  (1 / 4 : ℝ) • currentCoordinates (ψ * singularSpinor)

/-- The complementary null vector in the original current's coordinates. -/
def nullMinusCoordinates (ψ : ClPlus14) : V14 :=
  currentCoordinates ψ - nullPlusCoordinates ψ

theorem iota_nullPlusCoordinates (ψ : ClPlus14) :
    CliffordAlgebra.ι Q14 (nullPlusCoordinates ψ) = nullPlus ψ := by
  rw [nullPlusCoordinates, map_smul, iota_currentCoordinates,
    diracCurrent_mul_singularSpinor]
  module

theorem iota_nullMinusCoordinates (ψ : ClPlus14) :
    CliffordAlgebra.ι Q14 (nullMinusCoordinates ψ) = nullMinus ψ := by
  rw [nullMinusCoordinates, map_sub, iota_currentCoordinates,
    iota_nullPlusCoordinates, ← nullPlus_add_nullMinus ψ]
  abel

theorem nullPlusCoordinates_add_nullMinusCoordinates (ψ : ClPlus14) :
    nullPlusCoordinates ψ + nullMinusCoordinates ψ = currentCoordinates ψ := by
  dsimp [nullMinusCoordinates]
  abel

theorem nullPlus_mem_vector_range (ψ : ClPlus14) :
    nullPlus ψ ∈ LinearMap.range (CliffordAlgebra.ι Q14) :=
  ⟨nullPlusCoordinates ψ, iota_nullPlusCoordinates ψ⟩

theorem nullMinus_mem_vector_range (ψ : ClPlus14) :
    nullMinus ψ ∈ LinearMap.range (CliffordAlgebra.ι Q14) :=
  ⟨nullMinusCoordinates ψ, iota_nullMinusCoordinates ψ⟩

/-- The two null-vector embeddings also identify the axial sandwich as an
actual vector, with their coordinate difference as an explicit witness. -/
theorem axialCurrent_mem_vector_range (ψ : ClPlus14) :
    axialCurrent ψ ∈ LinearMap.range (CliffordAlgebra.ι Q14) := by
  refine ⟨nullPlusCoordinates ψ - nullMinusCoordinates ψ, ?_⟩
  rw [map_sub, iota_nullPlusCoordinates, iota_nullMinusCoordinates,
    nullPlus_sub_nullMinus]

/-- Square-zero is the native Minkowski null condition for the constructed vector. -/
theorem Q14_nullPlusCoordinates (ψ : ClPlus14) :
    Q14 (nullPlusCoordinates ψ) = 0 := by
  apply (algebraMap ℝ Cl14).injective
  simpa only [← iota_nullPlusCoordinates ψ, CliffordAlgebra.ι_sq_scalar, map_zero]
    using nullPlus_sq ψ

theorem Q14_nullMinusCoordinates (ψ : ClPlus14) :
    Q14 (nullMinusCoordinates ψ) = 0 := by
  apply (algebraMap ℝ Cl14).injective
  simpa only [← iota_nullMinusCoordinates ψ, CliffordAlgebra.ι_sq_scalar, map_zero]
    using nullMinus_sq ψ

end HestenesPeirceBridge

end
