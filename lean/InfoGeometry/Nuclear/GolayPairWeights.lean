/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachMetric
import InfoGeometry.Core.PeirceCompressionDefect
import InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator

/-!
# Degenerate Feshbach Metric, Peirce Compression Defect, and Pair-Hopping Weights

Connects the analytic Feshbach metric (`NuclearFeshbachMetric`) to the algebraic
Peirce compression defect (`PeirceCompressionDefect.compression_square_defect`)
for a constant-energy complementary space `(1 - P) H_op (1 - P) = d • (1 - P)`:

1. `unitLift_isUnit_of_degenerate` & `response_degenerate`:
   at any energy `E ≠ d`, the unit lift `U(E)` is invertible with inverse
   `P + (E - d)⁻¹ • (1 - P)` and `response P H_op E = (E - d)⁻¹ • (1 - P)`.
2. `feshbachMetric_eq_proj_add_compressionDefect`:
   `G(E) = P + ((E - d) ^ 2)⁻¹ • (P * H_op * (1 - P) * H_op * P)`,
   identically matching the Peirce square compression defect
   `P * (H_op * H_op) * P - (P * H_op * P) * (P * H_op * P)` scaled by `(E - d)⁻²`.
3. `modelFraction` & `omittedFraction`: exact rational decomposition of model vs
   omitted occupation probabilities (`2/35 + 33/35 = 1` for the `66`-pair
   (`C(12,2)`) benchmark at ratio `33/2`, and `1/122 + 121/122 = 1` for the
   `3025 = 55^2` Golay-sector benchmark at ratio `121`).
-/

noncomputable section

namespace InfoGeometry.Nuclear.GolayPairWeights

open ContinuousLinearMap
open scoped RealInnerProductSpace
open InfoGeometry.Core.PeirceCompressionDefect
open InfoGeometry.Physics.NuclearFeshbachResponseDeriv
open InfoGeometry.Physics.NuclearFeshbachMetric
open InfoGeometry.Combinatorics.ExtendedBinaryGolay

section DegenerateComplementarySector

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem block_of_degenerate (P H_op : H →L[ℝ] H) (E d : ℝ)
    (hDeg : (1 - P) * H_op * (1 - P) = d • (1 - P)) :
    block P H_op E = (E - d) • (1 - P) := by
  dsimp [block]
  rw [hDeg, sub_smul]

theorem unitLift_isUnit_of_degenerate (P H_op : H →L[ℝ] H) (E d : ℝ)
    (hP : P * P = P) (hDeg : (1 - P) * H_op * (1 - P) = d • (1 - P)) (hEd : E ≠ d) :
    IsUnit (unitLift P H_op E) := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hne : E - d ≠ 0 := sub_ne_zero.mpr hEd
  have hblock : unitLift P H_op E = P + (E - d) • (1 - P) := by
    dsimp [unitLift]
    rw [block_of_degenerate P H_op E d hDeg]
  refine ⟨⟨unitLift P H_op E, P + (E - d)⁻¹ • (1 - P), ?_, ?_⟩, rfl⟩
  · rw [hblock]
    calc
      (P + (E - d) • (1 - P)) * (P + (E - d)⁻¹ • (1 - P))
          = P + ((E - d)⁻¹ * (E - d)) • (1 - P) := by
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul,
              hP, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add]
      _ = P + (1 - P) := by
            rw [inv_mul_cancel₀ hne, one_smul]
      _ = 1 := by abel
  · rw [hblock]
    calc
      (P + (E - d)⁻¹ • (1 - P)) * (P + (E - d) • (1 - P))
          = P + ((E - d) * (E - d)⁻¹) • (1 - P) := by
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul,
              hP, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add]
      _ = P + (1 - P) := by
            rw [mul_inv_cancel₀ hne, one_smul]
      _ = 1 := by abel

/-- Exact closed form of `response P H_op E` when the complementary sector has scalar energy
`d` (`(1 - P) * H_op * (1 - P) = d • (1 - P)`). -/
theorem response_degenerate (P H_op : H →L[ℝ] H) (E d : ℝ)
    (hP : P * P = P) (hDeg : (1 - P) * H_op * (1 - P) = d • (1 - P)) (hEd : E ≠ d) :
    response P H_op E = (E - d)⁻¹ • (1 - P) := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hne : E - d ≠ 0 := sub_ne_zero.mpr hEd
  have hU := unitLift_isUnit_of_degenerate P H_op E d hP hDeg hEd
  have hinv_unique : Ring.inverse (unitLift P H_op E) = P + (E - d)⁻¹ • (1 - P) := by
    rcases hU with ⟨u, hu⟩
    have hmul : unitLift P H_op E * (P + (E - d)⁻¹ • (1 - P)) = 1 := by
      rw [show unitLift P H_op E = P + (E - d) • (1 - P) from
        congrArg (P + ·) (block_of_degenerate P H_op E d hDeg)]
      calc
        (P + (E - d) • (1 - P)) * (P + (E - d)⁻¹ • (1 - P))
            = P + ((E - d)⁻¹ * (E - d)) • (1 - P) := by
              simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul,
                hP, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add]
        _ = 1 := by
              rw [inv_mul_cancel₀ hne, one_smul]
              abel
    have huL : Ring.inverse (unitLift P H_op E) * unitLift P H_op E = 1 := by
      rw [← hu, Ring.inverse_unit]
      exact u.inv_mul
    calc
      Ring.inverse (unitLift P H_op E)
          = Ring.inverse (unitLift P H_op E) * (unitLift P H_op E * (P + (E - d)⁻¹ • (1 - P))) := by
            rw [hmul, mul_one]
      _ = (Ring.inverse (unitLift P H_op E) * unitLift P H_op E) * (P + (E - d)⁻¹ • (1 - P)) := by
            rw [mul_assoc]
      _ = P + (E - d)⁻¹ • (1 - P) := by rw [huL, one_mul]
  dsimp [response]
  rw [hinv_unique, mul_add, hQP, zero_add, mul_smul_comm, hQQ, smul_mul_assoc, hQQ]

section MetricIdentity

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Feshbach Metric = Projection + Inverse-Square Peirce Compression Defect:**
When `(1 - P) H_op (1 - P) = d • (1 - P)` and `E ≠ d`, the Feshbach metric is exactly
`P + ((E - d)^2)⁻¹ • (P * (H_op * H_op) * P - (P * H_op * P) * (P * H_op * P))`. -/
theorem feshbachMetric_eq_proj_add_compressionDefect (P H_op : H' →L[ℝ] H') (E d : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hDeg : (1 - P) * H_op * (1 - P) = d • (1 - P)) (hEd : E ≠ d) :
    feshbachMetric P H_op E =
      P + ((E - d) ^ 2)⁻¹ •
        (P * (H_op * H_op) * P - (P * H_op * P) * (P * H_op * P)) := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hU := unitLift_isUnit_of_degenerate P H_op E d hP hDeg hEd
  have hR := response_degenerate P H_op E d hP hDeg hEd
  have hGram := gram_eq P H_op E hP hP_adj hH_adj hU
  have hDeriv := (effective_hasDerivAt P H_op hP hU).deriv
  have hDefect : P * (H_op * H_op) * P - (P * H_op * P) * (P * H_op * P) =
      P * H_op * (1 - P) * H_op * P :=
    compression_mul_defect P H_op H_op hP
  have hF : feshbachMetric P H_op E =
      P + P * H_op * response P H_op E * response P H_op E * H_op * P := by
    dsimp [feshbachMetric]
    rw [hDeriv, sub_neg_eq_add]
  rw [hF, hR, hDefect]
  congr 1
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  have hterm : P * (H_op * ((1 - P) * ((1 - P) * (H_op * P)))) =
      P * (H_op * ((1 - P) * (H_op * P))) := by
    rw [← mul_assoc (1 - P) (1 - P) (H_op * P), hQQ]
  rw [hterm, ← mul_inv, ← sq]

end MetricIdentity

end DegenerateComplementarySector

section ExactPairingAndGolayWeights

/-- Combinatorial pair-space counts: `C(12, 2) = 66` and the extended Golay code cardinalities. -/
theorem pairSpace_card_identities :
    Nat.choose 12 2 = 66 ∧ 55 ^ 2 = 3025 ∧ code.card = 4096 ∧ encodedWeightEightWords.card = 759 := by
  refine ⟨by decide, by norm_num, card_code, encodedWeightEightWords_card⟩

/-- Model-sector probability fraction `1 / (1 + ratio)` for omitted-to-model admixing `ratio`. -/
def modelFraction (ratio : ℚ) : ℚ :=
  1 / (1 + ratio)

/-- Omitted-sector probability fraction `ratio / (1 + ratio)`. -/
def omittedFraction (ratio : ℚ) : ℚ :=
  ratio / (1 + ratio)

theorem modelFraction_add_omittedFraction (ratio : ℚ) (hne : 1 + ratio ≠ 0) :
    modelFraction ratio + omittedFraction ratio = 1 := by
  dsimp [modelFraction, omittedFraction]
  rw [← add_div, div_self hne]

/-- Exact `66`-state (`C(12, 2)`) pairing weights: `(2 / 35, 33 / 35)` at coupling ratio `33 / 2`. -/
theorem weights_66_state :
    modelFraction (33 / 2 : ℚ) = 2 / 35 ∧
      omittedFraction (33 / 2 : ℚ) = 33 / 35 ∧
      modelFraction (33 / 2 : ℚ) + omittedFraction (33 / 2 : ℚ) = 1 := by
  norm_num [modelFraction, omittedFraction]

/-- Exact `3025`-state (`55^2`) pairing weights: `(1 / 122, 121 / 122)` at coupling ratio `121`. -/
theorem weights_3025_state :
    modelFraction (121 : ℚ) = 1 / 122 ∧
      omittedFraction (121 : ℚ) = 121 / 122 ∧
      modelFraction (121 : ℚ) + omittedFraction (121 : ℚ) = 1 := by
  norm_num [modelFraction, omittedFraction]

/-- Re-exports non-commutativity of the underlying bounded Hilbert operator carrier. -/
theorem exists_noncomm_pairWeights :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), A * B ≠ B * A :=
  exists_noncomm_clm2

end ExactPairingAndGolayWeights

end InfoGeometry.Nuclear.GolayPairWeights
