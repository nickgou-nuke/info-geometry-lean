/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset

/-!
# Integer-weight decomposition of the three-horizon Peirce corners

The three-horizon owner reconstructs an operator from its nine Peirce corners
and computes their Weyl weights. This file collects those identities into a
five-term decomposition, stating each weight as an integer scalar equation
over the associative ring itself.

These are algebraic statements over `[Ring B]`. They do not identify the
corners with Hodge cohomology, a modular commutant, or a
Tits--Kantor--Koecher algebra.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge

open InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset
open InfoGeometry.OperatorAlgebra.PeirceSpine.ParabolicMaurerCartanAndBruhatTransportPoset

variable {B : Type*} [Ring B]

/-- The exact integer-weight equation for the adjoint action of the Weyl
element. It requires no real scalar structure. -/
def IsWeylGrade (P1 P2 : B) (k : ℤ) (X : B) : Prop :=
  comm (H_weyl P1 P2) X = k • X

/-- The nine-corner Peirce reconstruction, grouped by the five integer
weights of the commutator action of `H_weyl`. The result states membership
as an explicit equation, without passing through a real eigenspace. -/
theorem peirce_five_integer_weight_decomposition
    (P1 P2 Z : B)
    (h1 : P1 * P1 = P1) (h2 : P2 * P2 = P2)
    (h12 : P1 * P2 = 0) (h21 : P2 * P1 = 0) :
    IsWeylGrade P1 P2 (-2) (block21 P1 P2 Z) ∧
    IsWeylGrade P1 P2 (-1) (block01 P1 P2 Z + block20 P1 P2 Z) ∧
    IsWeylGrade P1 P2 0 (zeroGradeSector P1 P2 Z) ∧
    IsWeylGrade P1 P2 1 (block10 P1 P2 Z + block02 P1 P2 Z) ∧
    IsWeylGrade P1 P2 2 (block12 P1 P2 Z) ∧
    block21 P1 P2 Z + (block01 P1 P2 Z + block20 P1 P2 Z) +
      zeroGradeSector P1 P2 Z + (block10 P1 P2 Z + block02 P1 P2 Z) +
      block12 P1 P2 Z = Z := by
  have hw := peirce_corner_weyl_weights P1 P2 Z h1 h2 h12 h21
  rcases hw with ⟨_, _, _, hzero, h10, h02, h12w, h01, h20, h21w⟩
  have mpos : IsWeylGrade P1 P2 1
      (block10 P1 P2 Z + block02 P1 P2 Z) := by
    change comm (H_weyl P1 P2) (block10 P1 P2 Z + block02 P1 P2 Z) = _
    calc
      comm (H_weyl P1 P2) (block10 P1 P2 Z + block02 P1 P2 Z) =
          comm (H_weyl P1 P2) (block10 P1 P2 Z) +
            comm (H_weyl P1 P2) (block02 P1 P2 Z) := by
              simp only [comm]
              noncomm_ring
      _ = block10 P1 P2 Z + block02 P1 P2 Z := by rw [h10, h02]
      _ = (1 : ℤ) • (block10 P1 P2 Z + block02 P1 P2 Z) := by simp
  have mneg : IsWeylGrade P1 P2 (-1)
      (block01 P1 P2 Z + block20 P1 P2 Z) := by
    change comm (H_weyl P1 P2) (block01 P1 P2 Z + block20 P1 P2 Z) = _
    calc
      comm (H_weyl P1 P2) (block01 P1 P2 Z + block20 P1 P2 Z) =
          comm (H_weyl P1 P2) (block01 P1 P2 Z) +
            comm (H_weyl P1 P2) (block20 P1 P2 Z) := by
              simp only [comm]
              noncomm_ring
      _ = -block01 P1 P2 Z + -block20 P1 P2 Z := by rw [h01, h20]
      _ = -(block01 P1 P2 Z + block20 P1 P2 Z) := (neg_add _ _).symm
      _ = (-1 : ℤ) • (block01 P1 P2 Z + block20 P1 P2 Z) := by rw [neg_one_zsmul]
  have mzero : IsWeylGrade P1 P2 0 (zeroGradeSector P1 P2 Z) := by
    change comm (H_weyl P1 P2) (zeroGradeSector P1 P2 Z) = _
    simpa using hzero
  have m12 : IsWeylGrade P1 P2 2 (block12 P1 P2 Z) := by
    change comm (H_weyl P1 P2) (block12 P1 P2 Z) = _
    simpa [two_smul] using h12w
  have m21 : IsWeylGrade P1 P2 (-2) (block21 P1 P2 Z) := by
    change comm (H_weyl P1 P2) (block21 P1 P2 Z) = _
    simpa [two_smul, neg_smul] using h21w
  have hrec := peirce_nine_block_decomposition P1 P2 Z h1 h2 h12 h21
  rcases hrec with ⟨_, _, _, hrec⟩
  refine ⟨m21, mneg, mzero, mpos, m12, ?_⟩
  calc
    block21 P1 P2 Z + (block01 P1 P2 Z + block20 P1 P2 Z) +
        zeroGradeSector P1 P2 Z + (block10 P1 P2 Z + block02 P1 P2 Z) +
        block12 P1 P2 Z =
      zeroGradeSector P1 P2 Z + positiveGradeSector P1 P2 Z +
        negativeGradeSector P1 P2 Z := by
          simp [positiveGradeSector, negativeGradeSector, block21, block01,
            block20, block10, block02, block12]
          abel
    _ = Z := hrec

end InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge
