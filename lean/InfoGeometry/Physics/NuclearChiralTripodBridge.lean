/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.NuclearGammaSpectroscopy
import InfoGeometry.Physics.NuclearTriaxialRotor
import InfoGeometry.Physics.NuclearSymmetrySectors
import InfoGeometry.Canonical.TriaxialNuclearTripodBridge
import InfoGeometry.Physics.NuclearEffectiveMultipole
import InfoGeometry.Physics.NuclearChiralMengBridge
import InfoGeometry.Physics.NuclearInternalExternalParityFactorization
set_option autoImplicit false

/-!
# Chiral nuclei: parity selection and inertia tripod

This file joins the existing four-state chiral/parity multipole model to the
hydrodynamic inertia tripod. It records the actual five-channel symmetry
characters, reuses the established selection and cascade theorems, and
transports gamma triality to the inertia cross-ratio. The finite symmetry
representatives do not specify physical reduced matrix elements. The inertia
axis permutation is not identified with chiral handedness reversal.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearChiralTripodBridge

open InfoGeometry.Nuclear.GammaSpectroscopy
open InfoGeometry.Physics.NuclearTriaxialRotor
open InfoGeometry.Physics.NuclearSymmetrySectors
open InfoGeometry.Canonical.TriaxialNuclearTripodBridge
open InfoGeometry.Physics.NuclearEffectiveMultipole
open InfoGeometry.Physics.NuclearChiralMengBridge

private theorem op_mul_involutionProjector_comm
    (A B : Module.End ℂ ChiralParitySpace) (hAB : A * B = B * A)
    (b : Bool) :
    A * InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        B b =
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        B b * A := by
  unfold InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
    mul_smul_comm, smul_mul_assoc, hAB]
/-! ## Joint chiture-parity sectors on the actual Meng carrier

`NuclearChiralMengBridge` already supplies the two commuting involutions,
their four simultaneous eigenvectors, all five channel covariance laws, and
the scalar matrix-element selection theorem. The construction below turns the
existing one-involution projectors into the joint operator projectors on that
same carrier; the block theorem then reuses the repository's spectral-block
lemma rather than rebuilding selection from coordinates. -/

/-- Joint eigensector projector for chiture and intrinsic parity on the
four-state Meng carrier. `true` denotes the `+1` sector. -/
def triaxialChPQuartetProjector (chiturePositive parityPositive : Bool) :
    Module.End ℂ ChiralParitySpace :=
  InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
      triaxialChitureOp chiturePositive *
    InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
      triaxialParityOp parityPositive

private theorem triaxialChP_singleProjectors_commute
    (chiturePositive parityPositive : Bool) :
    InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp chiturePositive *
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp parityPositive =
    InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp parityPositive *
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp chiturePositive := by
  have h₁ := op_mul_involutionProjector_comm triaxialParityOp triaxialChitureOp
    triaxialChitureOp_comm_parity.symm chiturePositive
  have h₂ := op_mul_involutionProjector_comm
    (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
      triaxialChitureOp chiturePositive)
    triaxialParityOp h₁.symm parityPositive
  exact h₂

/-- The four joint chiture-parity operators are idempotent, pairwise
orthogonal, and resolve the identity on the four-state carrier. -/
theorem triaxialChPQuartetProjector_resolution :
    (∀ χ π, triaxialChPQuartetProjector χ π * triaxialChPQuartetProjector χ π =
      triaxialChPQuartetProjector χ π) ∧
    (∀ χ π χ' π', (χ ≠ χ' ∨ π ≠ π') →
      triaxialChPQuartetProjector χ π * triaxialChPQuartetProjector χ' π' = 0) ∧
    (∑ q : Bool × Bool, triaxialChPQuartetProjector q.1 q.2) = 1 := by
  constructor
  · intro χ π
    have hχ := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_idem
      triaxialChitureOp triaxialChitureOp_sq χ
    have hπ := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_idem
      triaxialParityOp triaxialParityOp_sq π
    have hcomm := triaxialChP_singleProjectors_commute χ π
    change (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
        InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) *
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
         InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) = _
    calc
      _ = InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π *
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialChitureOp χ) *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π := by noncomm_ring
      _ = InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialParityOp π) *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π := by rw [← hcomm]
      _ = (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ) *
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π *
           InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π) := by noncomm_ring
      _ = (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π) := by
              rw [hχ, hπ]
  · constructor
    · intro χ π χ' π' hlabels
      rcases hlabels with hχ | hπ
      · have hzero := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_orth
          triaxialChitureOp triaxialChitureOp_sq χ χ' hχ
        have hcomm := triaxialChP_singleProjectors_commute χ' π
        unfold triaxialChPQuartetProjector
        let p := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialChitureOp χ
        let q := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialParityOp π
        let r := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialChitureOp χ'
        let s := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialParityOp π'
        change (p * q) * (r * s) = 0
        calc
          (p * q) * (r * s) = p * (q * (r * s)) := by noncomm_ring
          _ = p * ((q * r) * s) := by noncomm_ring
          _ = p * ((r * q) * s) := by rw [hcomm.symm]
          _ = (p * r) * (q * s) := by noncomm_ring
          _ = 0 := by
            simpa using congrArg (fun z : Module.End ℂ ChiralParitySpace => z * (q * s)) hzero
      · have hzero := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_orth
          triaxialParityOp triaxialParityOp_sq π π' hπ
        have hcomm := triaxialChP_singleProjectors_commute χ' π
        unfold triaxialChPQuartetProjector
        let p := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialChitureOp χ
        let q := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialParityOp π
        let p' := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialChitureOp χ'
        let r := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector triaxialParityOp π'
        change (p * q) * (p' * r) = 0
        calc
          (p * q) * (p' * r) = p * (q * (p' * r)) := by noncomm_ring
          _ = p * ((q * p') * r) := by noncomm_ring
          _ = p * ((p' * q) * r) := by rw [hcomm.symm]
          _ = (p * p') * (q * r) := by noncomm_ring
          _ = 0 := by
            simpa [q, r] using congrArg (fun z : Module.End ℂ ChiralParitySpace => (p * p') * z) hzero
    · unfold triaxialChPQuartetProjector
      rw [Fintype.sum_prod_type]
      calc
        (∑ χ : Bool, ∑ π : Bool,
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
                triaxialChitureOp χ *
              InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
                triaxialParityOp π) =
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialChitureOp true +
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialChitureOp false) *
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialParityOp true +
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
              triaxialParityOp false) := by
                simp only [Fintype.sum_bool]
                noncomm_ring
        _ = 1 := by
          rw [InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_add,
            InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector_add]
          simp

private theorem triaxialChPQuartetProjector_chiture_eigen
    (χ π : Bool) :
    triaxialChitureOp * triaxialChPQuartetProjector χ π =
      (if χ then (1 : ℂ) else -1) • triaxialChPQuartetProjector χ π := by
  have hχ := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.mul_involutionProjector
    triaxialChitureOp triaxialChitureOp_sq χ
  unfold triaxialChPQuartetProjector
  calc
    triaxialChitureOp *
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
         InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) =
        (triaxialChitureOp *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ) *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π := by rw [mul_assoc]
    _ = ((if χ then (1 : ℂ) else -1) •
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ) *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π := by rw [hχ]
    _ = (if χ then (1 : ℂ) else -1) •
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
           InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π) := by rw [smul_mul_assoc]

private theorem triaxialChPQuartetProjector_parity_eigen
    (χ π : Bool) :
    triaxialParityOp * triaxialChPQuartetProjector χ π =
      (if π then (1 : ℂ) else -1) • triaxialChPQuartetProjector χ π := by
  have hπ := InfoGeometry.Physics.NuclearInternalExternalParityFactorization.mul_involutionProjector
    triaxialParityOp triaxialParityOp_sq π
  have hcross := op_mul_involutionProjector_comm triaxialParityOp triaxialChitureOp
    triaxialChitureOp_comm_parity.symm χ
  unfold triaxialChPQuartetProjector
  calc
    triaxialParityOp *
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
         InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) =
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ * triaxialParityOp) *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π := by rw [← mul_assoc, hcross]
    _ = (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
        (triaxialParityOp *
          InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π)) := by rw [← mul_assoc]
    _ = (if π then (1 : ℂ) else -1) •
          (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialChitureOp χ *
           InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
            triaxialParityOp π) := by rw [hπ, mul_smul_comm]

private theorem triaxialChPQuartetProjector_chiture_right_eigen
    (χ π : Bool) :
    triaxialChPQuartetProjector χ π * triaxialChitureOp =
      (if χ then (1 : ℂ) else -1) • triaxialChPQuartetProjector χ π := by
  have hcross := op_mul_involutionProjector_comm triaxialChitureOp triaxialParityOp
    triaxialChitureOp_comm_parity π
  have hsingle := (op_mul_involutionProjector_comm triaxialChitureOp triaxialChitureOp
    rfl χ).symm.trans
      (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.mul_involutionProjector
        triaxialChitureOp triaxialChitureOp_sq χ)
  unfold triaxialChPQuartetProjector
  calc
    (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp χ *
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp π) * triaxialChitureOp =
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp χ *
      (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp π * triaxialChitureOp) := by rw [mul_assoc]
    _ = InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp χ *
      (triaxialChitureOp *
       InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp π) := by rw [hcross.symm]
    _ = (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ * triaxialChitureOp) *
        InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π := by rw [← mul_assoc]
    _ = ((if χ then (1 : ℂ) else -1) •
        InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ) *
        InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π := by rw [hsingle]
    _ = (if χ then (1 : ℂ) else -1) •
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
         InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) := by rw [smul_mul_assoc]

private theorem triaxialChPQuartetProjector_parity_right_eigen
    (χ π : Bool) :
    triaxialChPQuartetProjector χ π * triaxialParityOp =
      (if π then (1 : ℂ) else -1) • triaxialChPQuartetProjector χ π := by
  have hsingle := (op_mul_involutionProjector_comm triaxialParityOp triaxialParityOp
    rfl π).symm.trans
      (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.mul_involutionProjector
        triaxialParityOp triaxialParityOp_sq π)
  unfold triaxialChPQuartetProjector
  calc
    (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp χ *
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp π) * triaxialParityOp =
      InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialChitureOp χ *
      (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
        triaxialParityOp π * triaxialParityOp) := by rw [mul_assoc]
    _ = (if π then (1 : ℂ) else -1) •
        (InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialChitureOp χ *
         InfoGeometry.Physics.NuclearInternalExternalParityFactorization.involutionProjector
          triaxialParityOp π) := by rw [hsingle, mul_smul_comm]

/-- Operator-block quartet selection for every channel in the concrete
five-channel model. If either final symmetry sign disagrees with the channel
character times the initial sign, the corresponding projected operator block
is zero. -/
theorem triaxial_multipole_quartet_block_vanishes
    (m : MengChPSelectionRules.Multipole) (χi πi χf πf : Bool)
    (hχ : (if χf then (1 : ℂ) else -1) ≠
      MengChPSelectionRules.chitureCharacter m * (if χi then (1 : ℂ) else -1) ∨
      (if πf then (1 : ℂ) else -1) ≠
      MengChPSelectionRules.parityCharacter m * (if πi then (1 : ℂ) else -1)) :
    triaxialChPQuartetProjector χf πf *
        (triaxialMultipoleOp m * triaxialChPQuartetProjector χi πi) = 0 := by
  rcases hχ with hχ | hπ
  · exact InfoGeometry.Physics.NuclearSymmetrySectors.spectral_block_zero
      triaxialChitureOp (triaxialChPQuartetProjector χi πi)
      triaxialChitureOp (triaxialChPQuartetProjector χf πf)
      (triaxialMultipoleOp m)
      (if χi then (1 : ℂ) else -1) (if χf then (1 : ℂ) else -1)
      (MengChPSelectionRules.chitureCharacter m)
      (triaxialChPQuartetProjector_chiture_eigen χi πi)
      (triaxialChPQuartetProjector_chiture_right_eigen χf πf)
      (triaxialMultipoleOp_chiture_cov m) hχ
  · exact InfoGeometry.Physics.NuclearSymmetrySectors.spectral_block_zero
      triaxialParityOp (triaxialChPQuartetProjector χi πi)
      triaxialParityOp (triaxialChPQuartetProjector χf πf)
      (triaxialMultipoleOp m)
      (if πi then (1 : ℂ) else -1) (if πf then (1 : ℂ) else -1)
      (MengChPSelectionRules.parityCharacter m)
      (triaxialChPQuartetProjector_parity_eigen χi πi)
      (triaxialChPQuartetProjector_parity_right_eigen χf πf)
      (triaxialMultipoleOp_parity_cov m) hπ

/-- The physical hydrodynamic moments in axis order `0,1,2`, expressed in the
cross-ratio coordinate owned by `TriaxialNuclearTripodBridge`. -/
def hydrodynamicTripodCrossRatio (H : HydrodynamicInertia) : ℝ :=
  triaxialCrossRatio (momentOfInertia H 0) (momentOfInertia H 1)
    (momentOfInertia H 2)

/-- The `γ ↦ γ + 2π/3` cyclic axis permutation induces the corresponding
anharmonic action on the inertia cross-ratio. Pairwise distinct moments are
explicitly required so every displayed quotient is defined. -/
theorem hydrodynamicTripodCrossRatio_gammaTriality (H : HydrodynamicInertia)
    (h20 : momentOfInertia H 2 - momentOfInertia H 0 ≠ 0)
    (h10 : momentOfInertia H 1 - momentOfInertia H 0 ≠ 0)
    (h21 : momentOfInertia H 2 - momentOfInertia H 1 ≠ 0) :
    hydrodynamicTripodCrossRatio (gammaTriality H) =
      (1 - hydrodynamicTripodCrossRatio H)⁻¹ := by
  have hcycle := nuclear_axis_permutations_generate_tripod_s3
    (momentOfInertia H 0) (momentOfInertia H 1) (momentOfInertia H 2)
    h20 h10 h21
  rcases hcycle with ⟨_, _, _, _, hperm, _⟩
  rcases momentOfInertia_gammaTriality H with ⟨h1, h2, h0⟩
  change triaxialCrossRatio (momentOfInertia (gammaTriality H) 0)
      (momentOfInertia (gammaTriality H) 1)
      (momentOfInertia (gammaTriality H) 2) =
    (1 - triaxialCrossRatio (momentOfInertia H 0)
      (momentOfInertia H 1) (momentOfInertia H 2))⁻¹
  rw [h0, h1, h2]
  exact hperm

end InfoGeometry.Physics.NuclearChiralTripodBridge

namespace InfoGeometry.Physics.NuclearChiralTripodBridge

/-! ## Cartesian component characters for the principal-axis half-turn

These are component-level sign calculations. They do not identify the
antiunitary operator `T R₂(π)` with the complex-linear Meng chiture operator
above, and they do not assign reduced transition matrix elements.
-/

/-- Cartesian component sign for a proper half-turn about principal axis `axis`.
The axis component is fixed and the two perpendicular components change sign. -/
def principalAxisHalfTurnSign (axis component : Fin 3) : ℝ :=
  if axis = component then 1 else -1

/-- Component sign induced on a rank-two Cartesian tensor. -/
def rankTwoHalfTurnSign (axis first second : Fin 3) : ℝ :=
  principalAxisHalfTurnSign axis first * principalAxisHalfTurnSign axis second

/-- Component sign induced on a rank-three Cartesian tensor. -/
def rankThreeHalfTurnSign (axis first second third : Fin 3) : ℝ :=
  principalAxisHalfTurnSign axis first * principalAxisHalfTurnSign axis second *
    principalAxisHalfTurnSign axis third

/-- Cartesian electric multipole components are time-reversal even; magnetic
components are time-reversal odd. This records the component convention used
in the sign tables below. -/
def cartesianTimeReversalSign : NuclearSymmetrySectors.MultipoleKind → ℝ
  | NuclearSymmetrySectors.MultipoleKind.electric => 1
  | NuclearSymmetrySectors.MultipoleKind.magnetic => -1

/-- Sign of a rank-one Cartesian component under the component action
`T R_axis(π)`. The real sign does not model anti-linearity on complex scalars. -/
def rankOneChiralComponentSign (kind : NuclearSymmetrySectors.MultipoleKind)
    (axis component : Fin 3) : ℝ :=
  cartesianTimeReversalSign kind * principalAxisHalfTurnSign axis component

/-- Sign of a rank-two Cartesian component under the component action
`T R_axis(π)`. -/
def rankTwoChiralComponentSign (kind : NuclearSymmetrySectors.MultipoleKind)
    (axis first second : Fin 3) : ℝ :=
  cartesianTimeReversalSign kind * rankTwoHalfTurnSign axis first second

/-- Sign of a rank-three Cartesian component under the component action
`T R_axis(π)`. -/
def rankThreeChiralComponentSign (kind : NuclearSymmetrySectors.MultipoleKind)
    (axis first second third : Fin 3) : ℝ :=
  cartesianTimeReversalSign kind * rankThreeHalfTurnSign axis first second third

@[simp] theorem principalAxisHalfTurnSign_sq (axis component : Fin 3) :
    principalAxisHalfTurnSign axis component ^ 2 = 1 := by
  by_cases h : axis = component <;> simp [principalAxisHalfTurnSign, h]

/-- Every diagonal rank-two Cartesian component is invariant under a principal
axis half-turn. -/
theorem rankTwo_diagonal_halfTurn_invariant (axis component : Fin 3) :
    rankTwoHalfTurnSign axis component component = 1 := by
  simp [rankTwoHalfTurnSign, ← pow_two]

/-- The `x₀ x₁ x₂` rank-three component is invariant under all three proper
principal-axis half-turns, hence under the generated `D₂` action. -/
theorem rankThree_012_d2_invariant (axis : Fin 3) :
    rankThreeHalfTurnSign axis 0 1 2 = 1 := by
  fin_cases axis <;> norm_num [rankThreeHalfTurnSign, principalAxisHalfTurnSign]

/-- For the half-turn about axis `1`, the three off-diagonal quadrupole
components have signs `Q₀₁ ↦ -Q₀₁`, `Q₁₂ ↦ -Q₁₂`, and `Q₀₂ ↦ Q₀₂`. -/
theorem quadrupole_axisOne_component_signs :
    rankTwoHalfTurnSign 1 0 1 = -1 ∧
    rankTwoHalfTurnSign 1 1 2 = -1 ∧
    rankTwoHalfTurnSign 1 0 2 = 1 := by
  norm_num [rankTwoHalfTurnSign, principalAxisHalfTurnSign]

/-- The electric-dipole and magnetic-dipole component signs under
`T R₁(π)` are respectively `(-,+,-)` and `(+,-,+)`. -/
theorem dipole_chiral_component_signs :
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 0 = -1 ∧
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 1 = 1 ∧
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 2 = -1 ∧
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 0 = 1 ∧
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 1 = -1 ∧
    rankOneChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 2 = 1 := by
  norm_num [rankOneChiralComponentSign, cartesianTimeReversalSign,
    principalAxisHalfTurnSign]

/-- Under `T R₁(π)`, diagonal E2 components have sign `+`, while the listed
off-diagonal components have signs `(-,-,+)` in the order `01,12,02`. -/
theorem electricQuadrupole_chiral_component_signs :
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 0 0 = 1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 1 1 = 1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 2 2 = 1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 0 1 = -1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 1 2 = -1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric 1 0 2 = 1 := by
  norm_num [rankTwoChiralComponentSign, cartesianTimeReversalSign,
    rankTwoHalfTurnSign, principalAxisHalfTurnSign]

/-- Under `T R₁(π)`, the magnetic rank-two components have the opposite
component signs from E2. -/
theorem magneticQuadrupole_chiral_component_signs :
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 0 0 = -1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 1 1 = -1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 2 2 = -1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 0 1 = 1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 1 2 = 1 ∧
    rankTwoChiralComponentSign NuclearSymmetrySectors.MultipoleKind.magnetic 1 0 2 = -1 := by
  norm_num [rankTwoChiralComponentSign, cartesianTimeReversalSign,
    rankTwoHalfTurnSign, principalAxisHalfTurnSign]

/-- The `012` electric octupole component is even under `T R_axis(π)` for each
principal axis. -/
theorem electricOctupole_012_chiral_even :
    ∀ axis : Fin 3,
      rankThreeChiralComponentSign NuclearSymmetrySectors.MultipoleKind.electric axis 0 1 2 = 1 := by
  intro axis
  change 1 * rankThreeHalfTurnSign axis 0 1 2 = 1
  rw [rankThree_012_d2_invariant]
  norm_num

end InfoGeometry.Physics.NuclearChiralTripodBridge
