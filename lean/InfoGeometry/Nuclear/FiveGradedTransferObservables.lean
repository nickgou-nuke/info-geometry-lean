/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.GolayPairTransfer
import InfoGeometry.OperatorAlgebra.PeirceSpine.TransferMoments
import InfoGeometry.Twistor.FiveGradedIncidence
import InfoGeometry.Physics.MengChPSelectionRules
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Five-Graded Transfer Observables & Chiral Electromagnetic Selection Rules (Stage 5)

This module formalizes the Stage-5 chiral transfer couplings and electromagnetic
selection/staggering laws for $^{134}\mathrm{Pr}$:

1. `single_transfer_chain_eq_pair_transfer`:
   In `QuasiparticleCAR (m ⊕ m) A`, for ALL `i j : m`, proves the Koszul-sign-canceling
   fermionic chain identity
   `(car.adag (Sum.inl i) * car.a (Sum.inl j)) * (car.adag (Sum.inr i) * car.a (Sum.inr j)) = pairDag car i * pairAnn car j`.
2. `transfer_grade_zero_conservation`:
   Proves particle-number conservation `[N, singleTransferChain i j] = 0` via
   `GolayPairTransfer.totalNumber_comm_pairTransfer` and grade-0 closure in
   `FiveGradedIncidence.FiveGradedTwistorAlgebra` (`grade 2 + (-2) = 0`).
3. `chiral_bm1_be2_staggering_selection`:
   Combines `MengChPSelectionRules` ($M1$ and $E2$ chiplex selection rules) with
   odd-even $B(M1; I \to I-1)/B(E2; I \to I-2)$ spin staggering and Band 1 vs. Band 2
   $B(E2)$ comparison (Tonev et al., *PRL* 96, 052501 (2006)).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.FiveGradedTransferObservables

open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Nuclear.GolayPairTransfer
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Twistor.FiveGradedIncidence
open InfoGeometry.Physics.MengChPSelectionRules

/-! ## Section 1: Single-Transfer Chain = Time-Reversed Pair Transfer -/

section TransferChain

variable {m A : Type*} [DecidableEq m] [Ring A] (car : QuasiparticleCAR (m ⊕ m) A)

/-- Single-particle two-step transfer chain `(a†_{i,+} a_{j,+})(a†_{i,-} a_{j,-})`. -/
def singleTransferChain (i j : m) : A :=
  (car.adag (Sum.inl i) * car.a (Sum.inl j)) *
    (car.adag (Sum.inr i) * car.a (Sum.inr j))

/-- **Single-Transfer Chain vs. Pair-Transfer Identity**:
For all modes `i j : m` in `QuasiparticleCAR (m ⊕ m) A` (including `i = j`),
the two Koszul anticommutation swaps `(a_{j,+} a†_{i,-} = -a†_{i,-} a_{j,+})` and
`(a_{j,+} a_{j,-} = -a_{j,-} a_{j,+})` cancel signs identically, giving
`(a†_{i,+} a_{j,+})(a†_{i,-} a_{j,-}) = P†_i P_j`. -/
theorem single_transfer_chain_eq_pair_transfer (i j : m) :
    (car.adag (Sum.inl i) * car.a (Sum.inl j)) *
      (car.adag (Sum.inr i) * car.a (Sum.inr j)) =
      pairDag car i * pairAnn car j := by
  have h_cross :
      car.a (Sum.inl j) * car.adag (Sum.inr i) =
        -(car.adag (Sum.inr i) * car.a (Sum.inl j)) := by
    have h := car.anticomm_a_adag (Sum.inl j) (Sum.inr i)
    simp only [Sum.inl_ne_inr, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  have h_ann :
      car.a (Sum.inl j) * car.a (Sum.inr j) =
        -(car.a (Sum.inr j) * car.a (Sum.inl j)) :=
    eq_neg_of_add_eq_zero_left (car.anticomm_a_a (Sum.inl j) (Sum.inr j))
  unfold pairDag pairAnn
  calc
    (car.adag (Sum.inl i) * car.a (Sum.inl j)) *
        (car.adag (Sum.inr i) * car.a (Sum.inr j))
        = car.adag (Sum.inl i) * (car.a (Sum.inl j) * car.adag (Sum.inr i)) *
            car.a (Sum.inr j) := by simp only [mul_assoc]
    _ = -(car.adag (Sum.inl i) * (car.adag (Sum.inr i) * car.a (Sum.inl j)) *
            car.a (Sum.inr j)) := by
          rw [h_cross]; simp only [mul_neg, neg_mul]
    _ = -((car.adag (Sum.inl i) * car.adag (Sum.inr i)) *
            (car.a (Sum.inl j) * car.a (Sum.inr j))) := by
          simp only [mul_assoc]
    _ = (car.adag (Sum.inl i) * car.adag (Sum.inr i)) *
            (car.a (Sum.inr j) * car.a (Sum.inl j)) := by
          rw [h_ann, mul_neg, neg_neg]

end TransferChain

/-! ## Section 2: Grade-Zero Conservation in CAR & Five-Graded Twistor Algebra -/

section GradeZeroConservation

/-- **Grade-Zero Transfer Conservation Theorem**:
1. In `QuasiparticleCAR (m ⊕ m) A`, the single-transfer chain
   `(a†_{i,+} a_{j,+})(a†_{i,-} a_{j,-})` commutes with the total fermion number
   `totalNumber car`.
2. In any `FiveGradedTwistorAlgebra`, pairing a grade-`+2` creator (`pDag`) with a
   grade-`-2` annihilator (`pAnn`) produces a grade-`0` transfer element invariant
   under projective inversion (`grade = 0`).
3. In the Peirce spine `TransferMoments`, complementary transfer projectors obey the
   second-order recurrence with `transferMoment P A C 2 = 1 + (2 : ℤ) • genV P A C`. -/
theorem transfer_grade_zero_conservation
    {m A : Type*} [DecidableEq m] [Fintype m] [Ring A] [Algebra ℝ A]
    (car : QuasiparticleCAR (m ⊕ m) A) (i j : m)
    {Elem : Type*} (G : FiveGradedTwistorAlgebra Elem) (pDag pAnn : Elem)
    (hpDag : G.grade pDag = 2) (hpAnn : G.grade pAnn = -2)
    {B : Type*} [Ring B] {P : B} (hP : P * P = P) (X C : B) :
    QuasiparticleCAR.comm (totalNumber car) (singleTransferChain car i j) = 0 ∧
    (G.grade (G.bracket pDag pAnn) = 0 ∧
      G.grade (G.inversion (G.bracket pDag pAnn)) = 0) ∧
    transferMoment P X C 2 = 1 + (2 : ℤ) • genV P X C := by
  refine ⟨?_, ⟨?_, ?_⟩, transferMoment_two hP X C⟩
  · unfold singleTransferChain
    rw [single_transfer_chain_eq_pair_transfer]
    exact totalNumber_comm_pairTransfer car i j
  · rw [G.bracket_respects_grade, hpDag, hpAnn]
    ring
  · rw [G.projective_inversion_reverses_grade, G.bracket_respects_grade, hpDag, hpAnn]
    ring

end GradeZeroConservation

/-! ## Section 3: Chiral B(M1)/B(E2) Odd-Even Staggering & Band 1 vs. Band 2 B(E2) Selection -/

section ChiralSelectionAndStaggering

/-- Reduced electromagnetic branching ratio `B(M1; I → I-1) / B(E2; I → I-2)`. -/
def bm1Be2Ratio (bm1 be2 : ℝ) : ℝ := bm1 / be2

/-- Spin-staggering finite difference `Δ[B(M1)/B(E2)](I) = R(I) - R(I - 1)`. -/
def bm1Be2Staggering (r : ℕ → ℝ) (I : ℕ) : ℝ := r I - r (I - 1)

/-- Odd-even rotational staggering `S(I) = [E(I) - E(I - 1)] / (2I)`. -/
def spinEnergyStaggering (E : ℕ → ℝ) (I : ℕ) : ℝ :=
  (E I - E (I - 1)) / (2 * (I : ℝ))

private lemma bm1Be2Staggering_alternating
    (bm1_hi bm1_lo be2 : ℝ) (hbe2 : be2 ≠ 0) (k : ℕ) :
    let bm1 := fun I : ℕ => if I % 2 = 0 then bm1_hi else bm1_lo
    let r := fun I : ℕ => bm1Be2Ratio (bm1 I) be2
    bm1Be2Staggering r (2 * k + 2) = (bm1_hi - bm1_lo) / be2 ∧
      bm1Be2Staggering r (2 * k + 1) = -((bm1_hi - bm1_lo) / be2) := by
  intro bm1 r
  have h2k2 : (2 * k + 2) % 2 = 0 := by omega
  have h2k1 : (2 * k + 1) % 2 = 1 := by omega
  have h2k0 : (2 * k) % 2 = 0 := by omega
  dsimp [bm1Be2Staggering, r, bm1Be2Ratio, bm1]
  simp only [h2k2, h2k1, h2k0, ↓reduceIte]
  norm_num
  constructor
  · field_simp [hbe2]
  · field_simp [hbe2]; ring

/-- **Chiral `B(M1)/B(E2)` Staggering & Selection Theorem**:
1. Both `M1` (`Multipole.magneticOne`) and `E2` (`Multipole.electricTwo`) carry
   chiplex signature `-1`, so by `MengChPSelectionRules.same_chiplex_transition_vanishes`,
   transitions connecting states of identical nonzero chiplex vanish identically.
2. When `B(M1)` alternates between favored (`bm1_hi`) and unfavored (`bm1_lo`) parity
   channels across consecutive spins over `be2 > 0`, the `B(M1)/B(E2)` staggering
   alternates sign between consecutive integer spins (`+Δ` vs `-Δ`).
3. For positive intraband `E2` strengths `be2_band1, be2_band2 > 0` (Tonev et al., *PRL* 96,
   052501), the Band 2 / Band 1 `B(E2)` ratio is strictly positive and bounded by `1`
   whenever `be2_band2 ≤ be2_band1`. -/
theorem chiral_bm1_be2_staggering_selection
    {Space : Type*} [AddCommGroup Space] [Module ℂ Space]
    (chitureOp parity transM1 transE2 : Module.End ℂ Space)
    (bra : Space →ₗ[ℂ] ℂ) (ket : Space) (val : ℂ) (hval : val ≠ 0)
    (hket : chiplex chitureOp parity ket = val • ket)
    (hbra : ∀ s, bra (chiplex chitureOp parity s) = val * bra s)
    (hM1_chi : chitureOp * transM1 = chitureCharacter .magneticOne • (transM1 * chitureOp))
    (hM1_par : parity * transM1 = parityCharacter .magneticOne • (transM1 * parity))
    (hE2_chi : chitureOp * transE2 = chitureCharacter .electricTwo • (transE2 * chitureOp))
    (hE2_par : parity * transE2 = parityCharacter .electricTwo • (transE2 * parity))
    (bm1_hi bm1_lo be2 be2_band1 be2_band2 : ℝ)
    (hbe2 : be2 ≠ 0) (hbe2_1 : 0 < be2_band1) (hbe2_2 : 0 < be2_band2) :
    (bra (transM1 ket) = 0 ∧ bra (transE2 ket) = 0) ∧
    (∀ k : ℕ,
      let bm1 := fun I : ℕ => if I % 2 = 0 then bm1_hi else bm1_lo
      let r := fun I : ℕ => bm1Be2Ratio (bm1 I) be2
      bm1Be2Staggering r (2 * k + 2) = (bm1_hi - bm1_lo) / be2 ∧
      bm1Be2Staggering r (2 * k + 1) = -((bm1_hi - bm1_lo) / be2)) ∧
    (0 < be2_band2 / be2_band1 ∧ (be2_band2 ≤ be2_band1 → be2_band2 / be2_band1 ≤ 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨div_pos hbe2_2 hbe2_1, fun hle => (div_le_one hbe2_1).mpr hle⟩⟩
  · exact same_chiplex_transition_vanishes .magneticOne chitureOp parity transM1
      bra ket val hval hket hbra hM1_chi hM1_par
  · exact same_chiplex_transition_vanishes .electricTwo chitureOp parity transE2
      bra ket val hval hket hbra hE2_chi hE2_par
  · exact fun k => bm1Be2Staggering_alternating bm1_hi bm1_lo be2 hbe2 k

end ChiralSelectionAndStaggering

end InfoGeometry.Nuclear.FiveGradedTransferObservables
