/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearSuperGrassmannian
import InfoGeometry.Quantum.Realification
import InfoGeometry.Quantum.RealificationKrein
import InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra
import InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge
import InfoGeometry.Canonical.ParaKahlerSymplecticLagrangian
import InfoGeometry.Projective.KleinQuadric
import InfoGeometry.Physics.NuclearFiveGradeSameCarrierClosure

/-!
# Companion Bridge: Doubled-Real Krein 5-Graded Super-Grassmannian ↔ Existing Owners

Non-`module` companion connecting
`InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearSuperGrassmannian` directly to the
repository's `HEAD`-clean existing owners without duplicating their proofs:

1. `InfoGeometry.Quantum.Realification` (`realify`, `internalJ`, `trace_internalJ_realify`)
   and `InfoGeometry.Quantum.RealificationKrein` (`NeutralKreinMajoranaFrame` split-quaternion
   triad `(-majoranaForm, grading, kreinMetric)`).
2. `InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge` (`ambientMetric`,
   `ambientMetricPlus`, `bruhatFrame`, `bruhatFrame_gram_eq`, `gramProjector`).
3. `InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra` (`H_grading`, `adH`,
   `adH_quintic_identity`) and `InfoGeometry.Physics.NuclearFiveGradeSameCarrierClosure`
   (`gradingOperator`, `HasGrade`, `pairCreation`, `pairAnnihilation`,
   `nuclear_same_carrier_closure_packet`).
4. `InfoGeometry.Projective.KleinQuadric` (`Plucker6`, `Plucker6.IsKlein`, `Plucker6.kleinQ`).
5. `InfoGeometry.Canonical.ParaKahlerSymplecticLagrangian` (`ParaComplexStructure`,
   `ParaKahlerStructure`, `omega_nondegenerate`, `range_plus_lagrangian_data`,
   `range_minus_lagrangian_data`).
-/

noncomputable section

namespace InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearBridge

open Matrix
open InfoGeometry.Physics
open InfoGeometry.Quantum
open InfoGeometry.SuperGrassmannian
open InfoGeometry.Canonical
open InfoGeometry.Projective

/-! ## Section 1: Bridge to `Realification` & `RealificationKrein` -/

section RealificationBridge

theorem bridge_realify_eq {m n : Type*} (A : Matrix m n ℂ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.realify A =
      Realification.realify A := rfl

theorem bridge_J_real_eq_internalJ {n : Type*} [DecidableEq n] :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real (n := n) =
      Realification.internalJ (n := n) := rfl

theorem bridge_realify_comm_J_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (∃ A : Matrix n n ℂ, Realification.realify A = M) ↔
      Commute M Realification.internalJ := by
  change (∃ A : Matrix n n ℂ,
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.realify A = M) ↔
    M * DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real =
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real * M
  exact DoubledRealKreinFiveGradedNuclearSuperGrassmannian.mem_range_realify_iff_comm_J M

theorem bridge_trace_J_real_realify {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    Matrix.trace (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real *
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.realify A) =
      -2 * (Matrix.trace A).im := by
  rw [bridge_J_real_eq_internalJ, bridge_realify_eq]
  exact Realification.trace_internalJ_realify A

theorem bridge_kreinEta_eq_grading (k : ℕ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinEta (n := Fin k) =
      NeutralKreinMajoranaFrame.grading k := rfl

theorem bridge_etaSplit_one_eq_grading (k : ℕ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaSplit
        (1 : Matrix (Fin k) (Fin k) ℝ) =
      NeutralKreinMajoranaFrame.grading k := rfl

theorem bridge_J_real_eq_neg_majoranaForm (k : ℕ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real (n := Fin k) =
      -NeutralKreinMajoranaFrame.majoranaForm k := by
  rw [bridge_J_real_eq_internalJ]
  exact Realification.NeutralFrame.internalJ_eq_neg_majoranaForm k

/-- The third split-quaternion generator `splitQuatK 1` coincides identically with the
repository's neutral Witt Krein metric `NeutralKreinMajoranaFrame.kreinMetric`. -/
theorem bridge_splitQuatK_one_eq_kreinMetric (k : ℕ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.splitQuatK
        (1 : Matrix (Fin k) (Fin k) ℝ) =
      NeutralKreinMajoranaFrame.kreinMetric k := by
  unfold DoubledRealKreinFiveGradedNuclearSuperGrassmannian.splitQuatK
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaSplit
    NeutralKreinMajoranaFrame.kreinMetric
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_neg, neg_zero]

theorem bridge_kreinAdj_etaSplit_J_real {n : Type*} [Fintype n] [DecidableEq n] :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinAdj
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaSplit
          (1 : Matrix n n ℝ))
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.J_real =
      Realification.internalJ := by
  rw [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinAdj_J_real_etaSplit
    (Matrix.one_mul 1), bridge_J_real_eq_internalJ]

end RealificationBridge

/-! ## Section 2: Bridge to `ParaKahlerBruhatHorizonBridge` -/

section BruhatBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem bridge_kreinGraphFrame_eq_bruhatFrame (X : Matrix n n ℝ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinGraphFrame X =
      ParaKahlerBruhatHorizonBridge.bruhatFrame X := rfl

omit [Fintype n] [DecidableEq n] in
theorem bridge_etaSplit_eq_ambientMetric (η : Matrix n n ℝ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaSplit η =
      ParaKahlerBruhatHorizonBridge.ambientMetric η := rfl

omit [Fintype n] [DecidableEq n] in
theorem bridge_etaComm_eq_ambientMetricPlus (η : Matrix n n ℝ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaComm η =
      ParaKahlerBruhatHorizonBridge.ambientMetricPlus η := rfl

theorem bridge_kreinGraphFrame_gram_eq_bruhat (η X : Matrix n n ℝ) :
    (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinGraphFrame X)ᵀ *
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.etaSplit η *
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinGraphFrame X =
      (ParaKahlerBruhatHorizonBridge.bruhatFrame X)ᵀ *
        ParaKahlerBruhatHorizonBridge.ambientMetric η *
        ParaKahlerBruhatHorizonBridge.bruhatFrame X := rfl

theorem bridge_kreinGraphProjector_eq_gramProjector (η X Ginv : Matrix n n ℝ) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.kreinGraphProjector η X Ginv =
      ParaKahlerBruhatHorizonBridge.gramProjector
        (ParaKahlerBruhatHorizonBridge.ambientMetric η)
        (ParaKahlerBruhatHorizonBridge.bruhatFrame X) Ginv := rfl

theorem bridge_gramProjector_isKreinSuperProjector {η X Ginv : Matrix n n ℝ}
    (hη : η * η = 1) (hηT : ηᵀ = η)
    (hGinv : Ginv * (η - Xᵀ * η * X) = 1) (hGinvT : Ginvᵀ = Ginv) :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsKreinSuperProjector
        (ParaKahlerBruhatHorizonBridge.ambientMetric η)
        (ParaKahlerBruhatHorizonBridge.gramProjector
          (ParaKahlerBruhatHorizonBridge.ambientMetric η)
          (ParaKahlerBruhatHorizonBridge.bruhatFrame X) Ginv) :=
  DoubledRealKreinFiveGradedNuclearSuperGrassmannian.isKreinSuperProjector_kreinGraphProjector
    hη hηT hGinv hGinvT

end BruhatBridge

/-! ## Section 3: Bridge to `FiveGradedLieSuperalgebra` & `NuclearFiveGradeSameCarrierClosure` -/

section FiveGradeBridge

/-- Canonical equivalence between `Fin 3` and the 1+1+1 nuclear carrier `NuclearIdx Unit Unit Unit`. -/
def fin3EquivNuclearIdx :
    Fin 3 ≃ DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx Unit Unit Unit where
  toFun
    | 0 => Sum.inl (Sum.inl ())
    | 1 => Sum.inl (Sum.inr ())
    | 2 => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr ()) => 1
    | Sum.inr () => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (_ | _) | _ <;> rfl

theorem bridge_nuclearH5_reindex_eq_H_grading {R : Type*} [Ring R] :
    Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.nuclearH5
        (ι_p := Unit) (ι_c := Unit) (ι_h := Unit) (R := R)) =
      FiveGradedLieSuperalgebra.H_grading := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fin3EquivNuclearIdx,
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.nuclearH5,
      FiveGradedLieSuperalgebra.H_grading]

theorem bridge_adH5_reindex_eq_adH {R : Type*} [Ring R]
    (X : Matrix
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx Unit Unit Unit)
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx Unit Unit Unit) R) :
    Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5 X) =
      FiveGradedLieSuperalgebra.adH
        (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X) := by
  unfold DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5 FiveGradedLieSuperalgebra.adH
  rw [← bridge_nuclearH5_reindex_eq_H_grading (R := R)]
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply]

theorem bridge_adH5_quintic_reindex_eq_FG {R : Type*} [Ring R]
    (X : Matrix
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx Unit Unit Unit)
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx Unit Unit Unit) R) :
    FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
        (FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
          (FiveGradedLieSuperalgebra.adH
            (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X))))) -
      5 • FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
        (FiveGradedLieSuperalgebra.adH
          (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X))) +
      4 • FiveGradedLieSuperalgebra.adH
        (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X) =
    Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[5] X -
        5 • DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[3] X +
        4 • DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5 X) := by
  have h5 : FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
      (FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
        (FiveGradedLieSuperalgebra.adH
          (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X))))) =
      Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[5] X) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    repeat rw [← bridge_adH5_reindex_eq_adH]
  have h3 : FiveGradedLieSuperalgebra.adH (FiveGradedLieSuperalgebra.adH
      (FiveGradedLieSuperalgebra.adH
        (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X))) =
      Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[3] X) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    repeat rw [← bridge_adH5_reindex_eq_adH]
  have h1 : FiveGradedLieSuperalgebra.adH
        (Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm X) =
      Matrix.reindex fin3EquivNuclearIdx.symm fin3EquivNuclearIdx.symm
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5 X) :=
    (bridge_adH5_reindex_eq_adH X).symm
  rw [h5, h3, h1]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply]

/-- Canonical equivalence between `Fin 4` (two-mode CAR Fock carrier `M₄(ℝ)`) and
`NuclearIdx (Fin 1) (Fin 2) (Fin 1)` (1 hole state, 2 core states, 1 particle state). -/
def fin4EquivNuclearIdx :
    Fin 4 ≃ DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx
      (Fin 1) (Fin 2) (Fin 1) where
  toFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl (Sum.inr 0)
    | 2 => Sum.inl (Sum.inr 1)
    | 3 => Sum.inl (Sum.inl 0)
  invFun
    | Sum.inr _ => 0
    | Sum.inl (Sum.inr 0) => 1
    | Sum.inl (Sum.inr 1) => 2
    | Sum.inl (Sum.inl _) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with (ip | ic) | ih
    · fin_cases ip; rfl
    · fin_cases ic <;> rfl
    · fin_cases ih; rfl

theorem bridge_nuclearH5_reindex_eq_gradingOperator :
    Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.nuclearH5
        (ι_p := Fin 1) (ι_c := Fin 2) (ι_h := Fin 1) (R := ℝ)) =
      NuclearTwoModeFiveGradeLieModel.gradingOperator := by
  rw [NuclearTwoModeFiveGradeLieModel.gradingOperator_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fin4EquivNuclearIdx,
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.nuclearH5]

theorem bridge_adH5_reindex_eq_comm_gradingOperator
    (X : Matrix (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx
        (Fin 1) (Fin 2) (Fin 1))
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx
        (Fin 1) (Fin 2) (Fin 1)) ℝ) :
    Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5 X) =
      NuclearTwoModeFiveGradeLieModel.comm
        NuclearTwoModeFiveGradeLieModel.gradingOperator
        (Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm X) := by
  unfold DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5
    NuclearTwoModeFiveGradeLieModel.comm
  rw [← bridge_nuclearH5_reindex_eq_gradingOperator]
  ext i j
  simp [Matrix.sub_apply, Matrix.mul_apply]

theorem bridge_isGrade_to_M4R_hasGrade {k : ℤ}
    {X : Matrix (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx
        (Fin 1) (Fin 2) (Fin 1))
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.NuclearIdx
        (Fin 1) (Fin 2) (Fin 1)) ℝ}
    (hX : DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsGrade k X) :
    NuclearTwoModeFiveGradeLieModel.HasGrade k
      (Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm X) := by
  unfold NuclearTwoModeFiveGradeLieModel.HasGrade
  rw [← bridge_adH5_reindex_eq_comm_gradingOperator,
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5_eq_smul_of_isGrade hX]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [zsmul_eq_mul, smul_eq_mul]

theorem bridge_M4R_pairCreation_isGrade :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsGrade 2
      (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairCreation) := by
  intro i j hij
  have hG : NuclearTwoModeFiveGradeLieModel.comm
        NuclearTwoModeFiveGradeLieModel.gradingOperator
        NuclearTwoModeFiveGradeLieModel.pairCreation =
      (2 : ℝ) • NuclearTwoModeFiveGradeLieModel.pairCreation :=
    NuclearTwoModeFiveGradeLieModel.grading_pairCreation
  have hRe : DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
          NuclearTwoModeFiveGradeLieModel.pairCreation) =
      (2 : ℤ) • Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairCreation := by
    apply (Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm).injective
    rw [bridge_adH5_reindex_eq_comm_gradingOperator]
    have hsym : Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
          NuclearTwoModeFiveGradeLieModel.pairCreation) =
        NuclearTwoModeFiveGradeLieModel.pairCreation := by
      ext a b
      simp
    rw [hsym, hG]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Equiv.apply_symm_apply]
    rw [zsmul_eq_mul, smul_eq_mul]
    norm_num
  have hij_entry := congrArg (fun M : Matrix _ _ ℝ => M i j) hRe
  rw [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5_apply,
    Matrix.smul_apply, zsmul_eq_mul] at hij_entry
  have hdiff : (((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j : ℤ) : ℝ) -
        (2 : ℝ)) *
      Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairCreation i j = 0 := by
    rw [sub_mul, hij_entry]
    norm_num
  have hne : ((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j : ℤ) : ℝ) -
        (2 : ℝ) ≠ 0 := by
    intro heq
    apply hij
    have hz : ((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j - 2 : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sub, Int.cast_ofNat, heq]
    have hz' : DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j - 2 = 0 :=
      Int.cast_eq_zero.mp hz
    omega
  exact (mul_eq_zero.mp hdiff).resolve_left hne

theorem bridge_M4R_pairAnnihilation_isGrade :
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsGrade (-2)
      (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation) := by
  intro i j hij
  have hG : NuclearTwoModeFiveGradeLieModel.comm
        NuclearTwoModeFiveGradeLieModel.gradingOperator
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation =
      (-2 : ℝ) • NuclearTwoModeFiveGradeLieModel.pairAnnihilation :=
    NuclearTwoModeFiveGradeLieModel.grading_pairAnnihilation
  have hRe : DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
          NuclearTwoModeFiveGradeLieModel.pairAnnihilation) =
      (-2 : ℤ) • Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation := by
    apply (Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm).injective
    rw [bridge_adH5_reindex_eq_comm_gradingOperator]
    have hsym : Matrix.reindex fin4EquivNuclearIdx.symm fin4EquivNuclearIdx.symm
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
          NuclearTwoModeFiveGradeLieModel.pairAnnihilation) =
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation := by
      ext a b
      simp
    rw [hsym, hG]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Equiv.apply_symm_apply]
    rw [zsmul_eq_mul, smul_eq_mul]
    norm_num
  have hij_entry := congrArg (fun M : Matrix _ _ ℝ => M i j) hRe
  rw [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5_apply,
    Matrix.smul_apply, zsmul_eq_mul] at hij_entry
  have hdiff : (((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j : ℤ) : ℝ) +
        (2 : ℝ)) *
      Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation i j = 0 := by
    rw [add_mul, hij_entry]
    norm_num
  have hne : ((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j : ℤ) : ℝ) +
        (2 : ℝ) ≠ 0 := by
    intro heq
    apply hij
    have hz : ((DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j + 2 : ℤ) : ℝ) = 0 := by
      rw [Int.cast_add, Int.cast_ofNat, heq]
    have hz' : DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight i -
        DoubledRealKreinFiveGradedNuclearSuperGrassmannian.sectorWeight j + 2 = 0 :=
      Int.cast_eq_zero.mp hz
    omega
  exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- Unified closure connecting `NuclearFiveGradeSameCarrierClosure.nuclear_same_carrier_closure_packet`
with the arbitrary-dimension `IsGrade` and Kantor–Tanaka quintic identity on `(Fin 1 ⊕ Fin 2) ⊕ Fin 1`. -/
theorem bridge_same_carrier_packet_and_five_grade
    (X Y : NuclearTwoModeFiveGradeLieModel.M4R)
    (D_der E_der : InfoGeometry.Canonical.ZornDerivationLieCARCCREnvelope.NativeZornDerLie)
    (ξ Δ Eqp omega V C₀ C₁ : ℝ)
    (ψ : InfoGeometry.Physics.NuclearBdGTwoLevelExact.V2C) :
    (NuclearFiveGradeCommonCarrierLieHom.commonRepresentationLieHom ⁅X, Y⁆ =
        ⁅NuclearFiveGradeCommonCarrierLieHom.commonRepresentationLieHom X,
          NuclearFiveGradeCommonCarrierLieHom.commonRepresentationLieHom Y⁆ ∧
      NuclearFiveGradeCommonCarrierRepresentation.RepresentedHasGrade 2
        (NuclearFiveGradeCommonCarrierRepresentation.representation
          NuclearTwoModeFiveGradeLieModel.pairCreation) ∧
      NuclearFiveGradeCommonCarrierRepresentation.RepresentedHasGrade (-2)
        (NuclearFiveGradeCommonCarrierRepresentation.representation
          NuclearTwoModeFiveGradeLieModel.pairAnnihilation)) ∧
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsGrade 2
      (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairCreation) ∧
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.IsGrade (-2)
      (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx
        NuclearTwoModeFiveGradeLieModel.pairAnnihilation) ∧
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[5]
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx X) -
      5 • DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5^[3]
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx X) +
      4 • DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5
        (Matrix.reindex fin4EquivNuclearIdx fin4EquivNuclearIdx X) = 0 := by
  have hp := NuclearFiveGradeSameCarrierClosure.nuclear_same_carrier_closure_packet
    X Y D_der E_der ξ Δ Eqp omega V C₀ C₁ ψ
  exact ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, bridge_M4R_pairCreation_isGrade,
    bridge_M4R_pairAnnihilation_isGrade,
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.adH5_quintic_identity _⟩

end FiveGradeBridge

/-! ## Section 4: Bridge to `KleinQuadric` -/

section KleinBridge

variable {R : Type*} [CommRing R]

/-- Package the 6 Plücker minors of a `2×4` frame `W` into `KleinQuadric.Plucker6 R`. -/
def plucker6OfFrame (W : Matrix (Fin 2) (Fin 4) R) : KleinQuadric.Plucker6 R where
  p01 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 0 1
  p02 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 0 2
  p03 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 0 3
  p12 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 1 2
  p13 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 1 3
  p23 := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.pluckerMinor W 2 3

theorem bridge_frame_isKlein (W : Matrix (Fin 2) (Fin 4) R) :
    KleinQuadric.Plucker6.IsKlein (plucker6OfFrame W) :=
  DoubledRealKreinFiveGradedNuclearSuperGrassmannian.plucker_klein_identity W

theorem bridge_graphSection2x4_isKlein (X : Matrix (Fin 2) (Fin 2) R) :
    KleinQuadric.Plucker6.IsKlein
      (plucker6OfFrame
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4 X)) :=
  DoubledRealKreinFiveGradedNuclearSuperGrassmannian.plucker_klein_identity
    (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4 X)

theorem bridge_graphSection2x4_kleinQ_det (X : Matrix (Fin 2) (Fin 2) R) :
    (plucker6OfFrame
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4 X)).p23 = X.det ∧
    KleinQuadric.Plucker6.kleinQ
        (plucker6OfFrame
          (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4 X)) = 0 :=
  ⟨DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4_p23_eq_det X,
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.plucker_klein_identity
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.graphSection2x4 X)⟩

end KleinBridge

/-! ## Section 5: Bridge to `ParaKahlerSymplecticLagrangian` -/

section ParaKahlerBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real-linear para-complex involution `K_tan (δX, δY) = (δX, -δY)` on `M_n(ℝ) × M_n(ℝ)`. -/
def K_tan_lin : (Matrix n n ℝ × Matrix n n ℝ) →ₗ[ℝ] (Matrix n n ℝ × Matrix n n ℝ) where
  toFun := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan
  map_add' := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan_add
  map_smul' c v := by
    ext <;> simp [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan]

/-- Neutral pseudo-Riemannian bilinear form `g_U` as a real bilinear map on `M_n(ℝ) × M_n(ℝ)`. -/
def gU_lin :
    (Matrix n n ℝ × Matrix n n ℝ) →ₗ[ℝ] (Matrix n n ℝ × Matrix n n ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v₁ v₂ => DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU
      (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v₁ v₂)
    (fun u v w => by
      simp only [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU,
        LinearMap.toAddMonoidHom_coe, Matrix.traceLinearMap_apply, Prod.fst_add, Prod.snd_add,
        add_mul, Matrix.trace_add]
      abel)
    (fun c u v => by
      rcases u with ⟨u1, u2⟩
      rcases v with ⟨v1, v2⟩
      change Matrix.trace ((c • u1) * v2 + (c • u2) * v1) =
        c * Matrix.trace (u1 * v2 + u2 * v1)
      simp only [smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add])
    (fun u v w => by
      simp only [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU,
        LinearMap.toAddMonoidHom_coe, Matrix.traceLinearMap_apply, Prod.fst_add, Prod.snd_add,
        mul_add, Matrix.trace_add]
      abel)
    (fun c u v => by
      rcases u with ⟨u1, u2⟩
      rcases v with ⟨v1, v2⟩
      change Matrix.trace (u1 * (c • v2) + u2 * (c • v1)) =
        c * Matrix.trace (u1 * v2 + u2 * v1)
      simp only [mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add])

/-- Symplectic 2-form `-ω_U(v₁, v₂) = g_U(v₁, K_tan v₂)` matching `ParaKahlerStructure.compatibility`. -/
def negOmegaU_lin :
    (Matrix n n ℝ × Matrix n n ℝ) →ₗ[ℝ] (Matrix n n ℝ × Matrix n n ℝ) →ₗ[ℝ] ℝ :=
  (gU_lin (n := n)).compl₂ (K_tan_lin (n := n))

private theorem negOmegaU_lin_apply (v₁ v₂ : Matrix n n ℝ × Matrix n n ℝ) :
    negOmegaU_lin v₁ v₂ =
      -DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU
        (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v₁ v₂ := by
  change DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU
      (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v₁
      (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan v₂) =
    -DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU
      (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v₁ v₂
  rw [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU_eq_neg_omegaU_K_tan,
    DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan_involutive]

theorem bridge_paraComplexStructure :
    SuperGrassmannianManifold.ParaComplexStructure (K_tan_lin (n := n)) where
  involutive v := DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan_involutive v

theorem bridge_paraKahlerStructure :
    SuperGrassmannianManifold.ParaKahlerStructure
      (gU_lin (n := n)) (negOmegaU_lin (n := n)) (K_tan_lin (n := n)) where
  g_symm v w := by
    simp only [gU_lin, LinearMap.mk₂_apply]
    exact DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU_symm _
      (fun a b => Matrix.trace_mul_comm a b) v w
  omega_skew v w := by
    rw [negOmegaU_lin_apply, negOmegaU_lin_apply,
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU_skew _
        (fun a b => Matrix.trace_mul_comm a b) v w]
  compatibility v w := by
    change gU_lin v w = gU_lin v (K_tan_lin (K_tan_lin w))
    rw [show K_tan_lin (K_tan_lin w) = w from
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan_involutive w]
  omega_anti_inv v w := by
    rw [negOmegaU_lin_apply, negOmegaU_lin_apply]
    change -DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU _
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan v)
        (DoubledRealKreinFiveGradedNuclearSuperGrassmannian.K_tan w) =
      -(-DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU _ v w)
    rw [DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU_K_tan_anti_inv]

omit [DecidableEq n] in
private theorem trace_mul_self_transpose_eq_zero_imp {M : Matrix n n ℝ}
    (h : Matrix.trace (M * Mᵀ) = 0) : M = 0 := by
  have hsum : (∑ i : n, ∑ j : n, M i j * M i j) = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ∑ j : n, M i j * M i j := fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (M i j))
  have hrow : ∀ i : n, ∑ j : n, M i j * M i j = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  ext i j
  have hcol : M i j * M i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (M i k))).mp (hrow i) j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hcol

theorem bridge_gU_lin_nondegenerate :
    ∀ v : Matrix n n ℝ × Matrix n n ℝ, (∀ w, gU_lin v w = 0) → v = 0 := by
  intro v hv
  have h1 := hv (0, v.1ᵀ)
  have h2 := hv (v.2ᵀ, 0)
  simp only [gU_lin, LinearMap.mk₂_apply, DoubledRealKreinFiveGradedNuclearSuperGrassmannian.gU,
    LinearMap.toAddMonoidHom_coe, Matrix.traceLinearMap_apply, Matrix.mul_zero, add_zero,
    zero_add] at h1 h2
  ext i j
  · exact congrArg (fun M : Matrix n n ℝ => M i j) (trace_mul_self_transpose_eq_zero_imp h1)
  · exact congrArg (fun M : Matrix n n ℝ => M i j) (trace_mul_self_transpose_eq_zero_imp h2)

theorem bridge_negOmegaU_nondegenerate :
    ∀ v : Matrix n n ℝ × Matrix n n ℝ, (∀ w, negOmegaU_lin v w = 0) → v = 0 :=
  ParaKahlerSymplecticLagrangian.omega_nondegenerate (bridge_paraKahlerStructure (n := n))
    (bridge_gU_lin_nondegenerate (n := n))

/-- `ParaKahlerSymplecticLagrangian` positive sheet (`T^+`) Lagrangian data for `(gU_lin, omegaU)`. -/
theorem bridge_plus_lagrangian_data :
    (∀ v ∈ LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorPlus (K_tan_lin (n := n))),
      ∀ w ∈ LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorPlus (K_tan_lin (n := n))),
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU
        (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v w = 0) ∧
    2 * Module.finrank ℝ (LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorPlus (K_tan_lin (n := n)))) =
      Module.finrank ℝ (Matrix n n ℝ × Matrix n n ℝ) := by
  have h := ParaKahlerSymplecticLagrangian.range_plus_lagrangian_data
    (bridge_paraComplexStructure (n := n))
    (bridge_paraKahlerStructure (n := n)) (bridge_gU_lin_nondegenerate (n := n))
  refine ⟨fun v hv w hw => ?_, h.2⟩
  have hneg := negOmegaU_lin_apply v w ▸ h.1 v hv w hw
  exact neg_eq_zero.mp hneg

/-- `ParaKahlerSymplecticLagrangian` negative sheet (`T^-`) Lagrangian data for `(gU_lin, omegaU)`. -/
theorem bridge_minus_lagrangian_data :
    (∀ v ∈ LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorMinus (K_tan_lin (n := n))),
      ∀ w ∈ LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorMinus (K_tan_lin (n := n))),
      DoubledRealKreinFiveGradedNuclearSuperGrassmannian.omegaU
        (Matrix.traceLinearMap n ℝ ℝ).toAddMonoidHom v w = 0) ∧
    2 * Module.finrank ℝ (LinearMap.range
        (NaturalGradientSubmersionFlow.paraProjectorMinus (K_tan_lin (n := n)))) =
      Module.finrank ℝ (Matrix n n ℝ × Matrix n n ℝ) := by
  have h := ParaKahlerSymplecticLagrangian.range_minus_lagrangian_data
    (bridge_paraComplexStructure (n := n))
    (bridge_paraKahlerStructure (n := n)) (bridge_gU_lin_nondegenerate (n := n))
  refine ⟨fun v hv w hw => ?_, h.2⟩
  have hneg := negOmegaU_lin_apply v w ▸ h.1 v hv w hw
  exact neg_eq_zero.mp hneg

end ParaKahlerBridge

end InfoGeometry.Physics.DoubledRealKreinFiveGradedNuclearBridge
