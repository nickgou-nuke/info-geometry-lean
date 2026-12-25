/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import InfoGeometry.Synthesis.BakamjianThomasTwistorLift
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Axiom-Audit Tests: Drazin–Twistor–Bakamjian–Thomas Lift

Black-box acceptance tests, concrete non-vacuity witnesses, and module-wide
programmatic `Lean.collectAxioms` + `isUnsafe || isPartial` audits for:
- `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin`
- `InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge`
- `InfoGeometry.Synthesis.BakamjianThomasTwistorLift`
-/

set_option autoImplicit false

namespace DrazinTwistorBakamjianAcceptanceTests

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge
open InfoGeometry.Synthesis.BakamjianThomasTwistorLift
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.DrazinMoorePenrosePartition
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open InfoGeometry.Twistor.TwoTwistorGramMass
open InfoGeometry.Twistor.RealTwistorBlockInversion
open InfoGeometry.Twistor.RealInfinityMatrixPencil
open InfoGeometry.Twistor.RealInfinityMatrixPencilBridge
open InfoGeometry.Quantum.NeutralKreinMajoranaFrame
open InfoGeometry.Canonical.Cl55InfinityWittBoundary
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Orthogonal.O55RelativisticSpinCliffordBridge

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

-- ============================================================================
-- Section 1: Programmatic `#eval` `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

#eval (do
  let env ← Lean.getEnv
  let targets : Array Lean.Name := #[
    `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin,
    `InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge,
    `InfoGeometry.Synthesis.BakamjianThomasTwistorLift
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let forbidden : Array Lean.Name := #[`Lean.ofReduceBool, `Lean.trustCompiler]
  let mut totalCount : Nat := 0
  let mut ownerCounts : Lean.NameMap Nat := {}
  let mut allAxioms : Array Lean.Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in audited module {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      if forbidden.contains ax then
        throwError "Forbidden compiler-trust axiom {ax} in {name}"
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalCount := totalCount + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    Lean.logInfo m!"DTB_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in {target}"
  if totalCount == 0 then
    throwError "Zero declarations audited"
  Lean.logInfo m!"DTB_AUDIT_TOTAL_COUNT: {totalCount}"
  Lean.logInfo m!"DTB_AUDIT_AXIOMS: {allAxioms.qsort Lean.Name.lt}"
  : Lean.Elab.Command.CommandElabM Unit)

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: `DrazinMoorePenrosePartitionBridge` Concrete Acceptance Tests
-- ============================================================================

section PartitionBridgeAcceptance

/-- Concrete `3 × 3` matrix with 1D invertible core (`2`) and 2D Goldstone Jordan block. -/
private def mat3A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0;
     0, 0, 1;
     0, 0, 0]

private noncomputable def mat3D : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0;
     0, 0, 0;
     0, 0, 0]

private noncomputable def mat3MP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0;
     0, 0, 0;
     0, 1, 0]

private lemma mat3A_drazin : IsDrazinInverse mat3A mat3D 2 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3D, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3D, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3D, Matrix.mul_apply, Fin.sum_univ_three]

private lemma mat3A_moorePenrose : IsMoorePenroseInverse mat3A mat3MP := by
  refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3MP, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3MP, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3MP, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3A, mat3MP, Matrix.mul_apply, Fin.sum_univ_three]

theorem acceptance_matrix_dmp_annihilates_Nrad :
    dmpInverse mat3A mat3D mat3MP * mat3A = IsDrazinInverse.projection mat3A mat3D ∧
    dmpInverse mat3A mat3D mat3MP * (mat3A * IsDrazinInverse.complementaryProjection mat3A mat3D) = 0 ∧
    IsDrazinInverse.complementaryProjection mat3A mat3D * dmpInverse mat3A mat3D mat3MP = 0 ∧
    dmpInverse mat3A mat3D mat3MP = mat3D := by
  refine ⟨(matrix_dmp_annihilates_Nrad mat3A mat3D mat3MP mat3A_drazin mat3A_moorePenrose).1,
    (matrix_dmp_annihilates_Nrad mat3A mat3D mat3MP mat3A_drazin mat3A_moorePenrose).2.1,
    (matrix_dmp_annihilates_Nrad mat3A mat3D mat3MP mat3A_drazin mat3A_moorePenrose).2.2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dmpInverse, mat3A, mat3D, mat3MP, Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete `4 × 4` symplectic witness (2D invertible core + 2D Goldstone radical)
    for testing nontrivial `endDmp` and `endDmp_properties`. -/
private def mat4SympM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, 2, 0, 0;
     -2, 0, 0, 0;
      0, 0, 0, 1;
      0, 0, 0, 0]

private noncomputable def mat4SympMD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![    0, -1 / 2, 0, 0;
     1 / 2,      0, 0, 0;
         0,      0, 0, 0;
         0,      0, 0, 0]

private noncomputable def mat4SympG1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![    0, -1 / 2, 0, 0;
     1 / 2,      0, 0, 0;
         0,      0, 0, 0;
         0,      0, 1, 0]

private def mat4SympJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, 1,  0, 0;
     -1, 0,  0, 0;
      0, 0,  0, 1;
      0, 0, -1, 0]

private noncomputable def witnessFin4Symplectic : SymplecticIndex2Drazin ℝ (Fin 4 → ℝ) :=
  matrixSymplecticIndex2Drazin two_ne_zero mat4SympM mat4SympMD mat4SympJ
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4SympM, mat4SympMD, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4SympM, mat4SympMD, Matrix.mul_apply, Fin.sum_univ_four])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4SympM, mat4SympMD, Matrix.mul_apply, Fin.sum_univ_four]; norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [mat4SympJ])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4SympM, mat4SympJ, Matrix.mul_apply, Fin.sum_univ_four])
    (by
      intro x hx
      have h0 := hx ![0, 1, 0, 0]
      have h1 := hx ![1, 0, 0, 0]
      have h2 := hx ![0, 0, 0, 1]
      have h3 := hx ![0, 0, 1, 0]
      simp [dotProduct, Matrix.mulVec, mat4SympJ, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i
      fin_cases i
      · exact h0
      · simpa using h1
      · exact h2
      · simpa using h3)

theorem acceptance_endDmp_nontrivial :
    let S := witnessFin4Symplectic
    let m : Module.End ℝ (Fin 4 → ℝ) := mulVecLinear mat4SympG1
    (endDmp S m).comp S.M = S.Pcore ∧
    (endDmp S m).comp S.Nrad = 0 ∧
    S.Qrad.comp (endDmp S m) = 0 ∧
    (endDmp S m).comp (S.parabolicFlow 5) = endDmp S m ∧
    endDmp S m ![2, 4, 7, 9] = ![-2, 1, 0, 0] := by
  intro S m
  have hm : S.M.comp (m.comp S.M) = S.M := by
    change (mulVecLinear mat4SympM).comp ((mulVecLinear mat4SympG1).comp (mulVecLinear mat4SympM)) =
      mulVecLinear mat4SympM
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4SympM, mat4SympG1, Matrix.mul_apply, Fin.sum_univ_four]
  have hprops := endDmp_properties S m hm
  have heval : endDmp S m ![2, 4, 7, 9] = ![-2, 1, 0, 0] := by
    change (mulVecLinear mat4SympMD) ((mulVecLinear mat4SympM)
      ((mulVecLinear mat4SympG1) ![2, 4, 7, 9])) = ![-2, 1, 0, 0]
    ext i
    fin_cases i <;>
      simp [mulVecLinear, mat4SympMD, mat4SympM, mat4SympG1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]
    norm_num
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2 5, heval⟩

theorem acceptance_lambda_delta_deformation_and_pairing :
    deformedGoldstoneBlock 2 0 = tvGoldstoneBlock 2 ∧
    deformedGoldstoneBlock 2 3 = !![(0 : ℝ), 2; 3, 0] ∧
    (deformedGoldstoneBlock 2 0 * deformedGoldstoneBlock 2 0 = 0 ∧
      IsDrazinInverse (deformedGoldstoneBlock 2 0) 0 2 ∧
      raisedInfinityMatrix 0 * raisedInfinityMatrix 0 = 0 ∧
      raisedInfinityMatrix 0 ≠ 0 ∧
      IsDrazinInverse (raisedInfinityMatrix 0) 0 2 ∧
      cl55EquivMat32 (deformedInfinityClifford55 0) *
        cl55EquivMat32 (deformedInfinityClifford55 0) = 0 ∧
      cl55EquivMat32 (deformedInfinityClifford55 0) ≠ 0 ∧
      IsDrazinInverse (cl55EquivMat32 (deformedInfinityClifford55 0)) 0 2) ∧
    (deformedGoldstoneBlock 2 3 * deformedGoldstoneBlock 2 3 =
        (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsDrazinInverse (deformedGoldstoneBlock 2 3)
        ((6 : ℝ)⁻¹ • deformedGoldstoneBlock 2 3) 0 ∧
      (∃ P_plus P_minus : Matrix (Fin 2) (Fin 2) ℝ,
        P_plus + P_minus = 1 ∧ P_plus * P_minus = 0 ∧ P_minus * P_plus = 0 ∧
        P_plus * P_plus = P_plus ∧ P_minus * P_minus = P_minus ∧
        deformedGoldstoneBlock 2 3 * P_plus = Real.sqrt 6 • P_plus ∧
        deformedGoldstoneBlock 2 3 * P_minus = (-Real.sqrt 6) • P_minus) ∧
      raisedInfinityMatrix (6 / 6) * raisedInfinityMatrix (6 / 6) =
        (-(6 / 6 : ℝ)) • (1 : DoubledMat4R) ∧
      IsDrazinInverse (raisedInfinityMatrix (6 / 6))
        ((-(6 / 6 : ℝ))⁻¹ • raisedInfinityMatrix (6 / 6)) 0 ∧
      cl55EquivMat32 (deformedInfinityClifford55 3) *
        cl55EquivMat32 (deformedInfinityClifford55 3) =
        (3 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) ∧
      IsDrazinInverse (cl55EquivMat32 (deformedInfinityClifford55 3))
        ((3 : ℝ)⁻¹ • cl55EquivMat32 (deformedInfinityClifford55 3)) 0) ∧
    (tvSymplectic2 * deformedGoldstoneBlock 2 0 +
        (deformedGoldstoneBlock 2 0)ᵀ * tvSymplectic2 = 0 ∧
      dotProduct ((deformedGoldstoneBlock 2 0).mulVec tvGoldstoneQ)
        (tvSymplectic2.mulVec tvGoldstoneQ) = 2) ∧
    (tvSymplectic2 * deformedGoldstoneBlock 2 5 +
        (deformedGoldstoneBlock 2 5)ᵀ * tvSymplectic2 = 0 ∧
      dotProduct ((deformedGoldstoneBlock 2 5).mulVec tvGoldstoneQ)
        (tvSymplectic2.mulVec tvGoldstoneQ) = 2) := by
  have hd := lambda_delta_deformation_dichotomy 2 3 6
  have hpeirce := hd.2.2.2.1 (by norm_num)
  have hL := hd.2.2.2.2.1 (by norm_num)
  have hCl := hd.2.2.2.2.2 (by norm_num)
  refine ⟨hd.1.1, rfl,
    ⟨hd.1.2.1, hd.1.2.2.1, hd.1.2.2.2.1, hd.1.2.2.2.2.1, hd.1.2.2.2.2.2.1,
      hd.1.2.2.2.2.2.2.1, hd.1.2.2.2.2.2.2.2.1, hd.1.2.2.2.2.2.2.2.2⟩,
    ⟨by simpa [show (2 : ℝ) * 3 = 6 by norm_num] using hd.2.1,
      by simpa [show (2 : ℝ) * 3 = 6 by norm_num] using hd.2.2.1 (by norm_num) (by norm_num),
      by simpa [show (2 : ℝ) * 3 = 6 by norm_num] using hpeirce,
      hL.1, hL.2, hCl.1, hCl.2⟩,
    deformedGoldstone_symplectic_pairing_invariant 2 0,
    deformedGoldstone_symplectic_pairing_invariant 2 5⟩

/-- Concrete two-twistor frame with non-zero spatial momentum `P = (3, 1, 0, 2)`
    and `I(Z₀, Z₁) = 2 ≠ 0` (`M_inv = 2`). -/
private noncomputable def witnessPairBoost : PairFrame :=
  ![((![0, 0] : Spinor2), (![2, 0] : Spinor2)),
    ((![0, 0] : Spinor2), (![1, 1] : Spinor2))]

theorem acceptance_canonical_correspondence_and_inertia_bridge :
    let C := canonicalTwistorGoldstoneCorrespondence
    let Cdef : TwistorGoldstoneNilpotentCorrespondence := default
    let z : TwistorSpace := (![1, 0], ![2, 0])
    let w : TwistorSpace := (![0, 1], ![1, 3])
    (C.I_complex * C.I_complex = 0 ∧ C.I_complex ≠ 0 ∧
      C.I_real4 * C.I_real4 = 0 ∧ C.I_real4 ≠ 0 ∧
      C.I_cl55_mat32 * C.I_cl55_mat32 = 0 ∧ C.I_cl55_mat32 ≠ 0 ∧
      C.N_goldstone * C.N_goldstone = 0 ∧ C.N_goldstone ≠ 0 ∧
      Cdef.N_goldstone = C.N_goldstone) ∧
    (SymplecticIndex2Drazin.trivialReal.ω
        (SymplecticIndex2Drazin.trivialReal.Nrad (SymplecticIndex2Drazin.trivialReal.parabolicFlow 4 ![0, 1]))
        (SymplecticIndex2Drazin.trivialReal.parabolicFlow 4 ![0, 1]) = 1 ∧
      InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor z w =
        dotProduct (Sum.elim z.1 z.2)
          (kreinMetric 2 *ᵥ (raisedInfinityMatrix 0 *ᵥ Sum.elim w.1 w.2)) ∧
      pairMassSq (witnessPairBoost 0) (witnessPairBoost 1) = 4 ∧
      paperMassSq witnessPairBoost = 8 ∧
      (paperMassSq witnessPairBoost : ℂ) =
        2 * (momentum (witnessPairBoost 0) + momentum (witnessPairBoost 1)).det) := by
  intro C Cdef z w
  have hq : SymplecticIndex2Drazin.trivialReal.M ![1, 0] = 0 := by
    dsimp only [SymplecticIndex2Drazin.trivialReal, matrixSymplecticIndex2Drazin,
      mulVecLinear, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct]
  have hp : SymplecticIndex2Drazin.trivialReal.M ![0, 1] = (1 : ℝ) • ![1, 0] := by
    dsimp only [SymplecticIndex2Drazin.trivialReal, matrixSymplecticIndex2Drazin,
      mulVecLinear, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct]
  have hω : SymplecticIndex2Drazin.trivialReal.ω ![1, 0] ![0, 1] = 1 := by
    dsimp only [SymplecticIndex2Drazin.trivialReal, matrixSymplecticIndex2Drazin,
      sympForm, LinearMap.coe_mk, AddHom.coe_mk]
    simp [Matrix.mulVec, dotProduct]
  have hcorr := infinityTwistor_drazin_inertia_correspondence
    SymplecticIndex2Drazin.trivialReal ![1, 0] ![0, 1] 1 4 hq hp hω z w witnessPairBoost
  have hIval : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
      (witnessPairBoost 0) (witnessPairBoost 1) = 2 := by
    simp [InfoGeometry.Twistor.InfinityTwistor.infinityTwistor, witnessPairBoost]
  have hpmass : pairMassSq (witnessPairBoost 0) (witnessPairBoost 1) = 4 := by
    rw [hcorr.2.2.1, hIval]
    norm_num
  have hpaper : paperMassSq witnessPairBoost = 8 := by
    rw [hcorr.2.2.2.1, hIval]
    norm_num
  refine ⟨⟨C.I_complex_sq, C.I_complex_ne, C.I_real4_sq, C.I_real4_ne,
      C.I_cl55_mat32_sq, C.I_cl55_mat32_ne, C.N_goldstone_sq, C.N_goldstone_ne, rfl⟩,
    ⟨hcorr.1.2, hcorr.2.1.2, hpmass, hpaper, hcorr.2.2.2.2⟩⟩

end PartitionBridgeAcceptance

-- ============================================================================
-- Section 3: `BakamjianThomasTwistorLift` Concrete Acceptance Tests
-- ============================================================================

section BakamjianThomasTwistorLiftAcceptance

private noncomputable def witnessPairRest : PairFrame :=
  ![((![1, 0] : Spinor2), (![1, 0] : Spinor2)),
    ((![0, 1] : Spinor2), (![0, 1] : Spinor2))]

private lemma witnessPairBoost_infinity_ne :
    InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
      (witnessPairBoost 0) (witnessPairBoost 1) ≠ 0 := by
  have h : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
      (witnessPairBoost 0) (witnessPairBoost 1) = 2 := by
    simp [InfoGeometry.Twistor.InfinityTwistor.infinityTwistor, witnessPairBoost]
  rw [h]
  norm_num

private lemma witnessPairRest_infinity_ne :
    InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
      (witnessPairRest 0) (witnessPairRest 1) ≠ 0 := by
  have h : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
      (witnessPairRest 0) (witnessPairRest 1) = 1 := by
    simp [InfoGeometry.Twistor.InfinityTwistor.infinityTwistor, witnessPairRest]
  rw [h]
  norm_num

theorem acceptance_twistor_momentum_and_mass :
    twistorRestMassSq witnessPairRest = 1 ∧
    twistorRestMass witnessPairRest = 1 ∧
    0 < twistorRestMass witnessPairRest ∧
    twistorTotalMomentum4 witnessPairRest = ![1, 0, 0, 0] ∧
    twistorRestMassSq witnessPairBoost = 4 ∧
    twistorRestMass witnessPairBoost = 2 ∧
    twistorTotalMomentum4 witnessPairBoost = ![3, 1, 0, 2] ∧
    minkDot (twistorTotalMomentum4 witnessPairBoost) (twistorTotalMomentum4 witnessPairBoost) = 4 ∧
    0 ≤ twistorTotalMomentum4 witnessPairBoost 0 := by
  have hrest_sq : twistorRestMassSq witnessPairRest = 1 := by
    rw [twistorRestMassSq_eq_infinity_normSq]
    have h : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
        (witnessPairRest 0) (witnessPairRest 1) = 1 := by
      simp [InfoGeometry.Twistor.InfinityTwistor.infinityTwistor, witnessPairRest]
    rw [h]
    norm_num
  have hrest_m : twistorRestMass witnessPairRest = 1 := by
    rw [twistorRestMass, hrest_sq, Real.sqrt_one]
  have hrest_p : twistorTotalMomentum4 witnessPairRest = ![1, 0, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [twistorTotalMomentum4, twistorMomentumMatrix, momentum, witnessPairRest]
  have hboost_sq : twistorRestMassSq witnessPairBoost = 4 := by
    rw [twistorRestMassSq_eq_infinity_normSq]
    have h : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor
        (witnessPairBoost 0) (witnessPairBoost 1) = 2 := by
      simp [InfoGeometry.Twistor.InfinityTwistor.infinityTwistor, witnessPairBoost]
    rw [h]
    norm_num
  have hboost_m : twistorRestMass witnessPairBoost = 2 := by
    rw [twistorRestMass, hboost_sq]
    norm_num
  have hboost_p : twistorTotalMomentum4 witnessPairBoost = ![3, 1, 0, 2] := by
    ext i
    fin_cases i <;>
      simp [twistorTotalMomentum4, twistorMomentumMatrix, momentum, witnessPairBoost]
    norm_num
  have hnorm := twistorTotalMomentum4_normSq witnessPairBoost
  refine ⟨hrest_sq, hrest_m, twistorRestMass_pos witnessPairRest witnessPairRest_infinity_ne,
    hrest_p, hboost_sq, hboost_m, hboost_p, ?_, hnorm.2.2.2⟩
  rw [hnorm.2.1, hboost_sq]

theorem acceptance_twistor_lifted_bakamjian_thomas :
    let bt := twistorLiftedBakamjianThomas witnessPairBoost witnessPairBoost_infinity_ne
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let Jval : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let P4 := twistorTotalMomentum4 witnessPairBoost
    let p : Fin 3 → ℝ := ![P4 1, P4 2, P4 3]
    bt.M_inv = (twistorRestMass witnessPairBoost : ℝ) • (1 : Module.End ℂ SmoothRHBWavefunction) ∧
    (bt.P0 * bt.P0 - (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) = bt.M_inv * bt.M_inv ∧
      bt.W0 * bt.P0 - bt.W1 * bt.P 0 - bt.W2 * bt.P 1 - bt.W3 * bt.P 2 = 0 ∧
      bt.W0 * bt.W0 - (bt.W1 * bt.W1 + bt.W2 * bt.W2 + bt.W3 * bt.W3) =
        -(bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2))) ∧
    (bt.totalJ 0 * bt.totalJ 1 - bt.totalJ 1 * bt.totalJ 0 = Complex.I • bt.totalJ 2 ∧
      bt.btBoost 0 * bt.btBoost 1 - bt.btBoost 1 * bt.btBoost 0 = -(Complex.I • bt.totalJ 2)) ∧
    P4 0 ^ 2 - btMomentumSquared p = twistorRestMass witnessPairBoost ^ 2 ∧
    btEnergy (twistorRestMass witnessPairBoost) p ^ 2 - btMomentumSquared p =
      twistorRestMass witnessPairBoost ^ 2 ∧
    btPauliLubanskiTime p Jval * btEnergy (twistorRestMass witnessPairBoost) p -
      (∑ i : Fin 3, btPauliLubanskiSpace (twistorRestMass witnessPairBoost) p Jval i * p i) = 0 ∧
    (let L : Fin 3 → ℝ :=
      ![x 1 * p 2 - x 2 * p 1, x 2 * p 0 - x 0 * p 2, x 0 * p 1 - x 1 * p 0]
     let Jtot : Fin 3 → ℝ := fun i => L i + Jval i
     let pCrossJ : Fin 3 → ℝ :=
      ![p 1 * Jval 2 - p 2 * Jval 1, p 2 * Jval 0 - p 0 * Jval 2, p 0 * Jval 1 - p 1 * Jval 0]
     let Kbt : Fin 3 → ℝ := fun i =>
      Real.sqrt (twistorRestMass witnessPairBoost ^ 2 + dot3 p p) * x i +
        pCrossJ i / (twistorRestMass witnessPairBoost +
          Real.sqrt (twistorRestMass witnessPairBoost ^ 2 + dot3 p p))
     let W := pauliLubanski Jtot (fun i => -Kbt i)
      ![Real.sqrt (twistorRestMass witnessPairBoost ^ 2 + dot3 p p), p 0, p 1, p 2]
     minkDot W ![Real.sqrt (twistorRestMass witnessPairBoost ^ 2 + dot3 p p), p 0, p 1, p 2] = 0 ∧
     minkDot W W = -(twistorRestMass witnessPairBoost ^ 2 * dot3 Jval Jval)) := by
  intro bt x Jval P4 p
  rcases twistorLiftedBT_casimirs witnessPairBoost witnessPairBoost_infinity_ne with
    ⟨hMinv, hcas, _, _, hJ01, _, _, _, _, _, _, _, _, _, _, _, hK01, _⟩
  rcases btCasimir_from_twistorPair witnessPairBoost witnessPairBoost_infinity_ne x Jval with
    ⟨hshell, hcov, herl⟩
  exact ⟨hMinv, hcas, ⟨hJ01, hK01⟩, hshell, hcov.1, hcov.2.1, herl⟩

theorem acceptance_twistor_souriau_lorentz_and_massieu :
    let Λ := boostZMat (5 / 4) (3 / 4)
    let ζ : PoincareThermalElement :=
      ⟨fourTempOfVelocity restVelocity 2, restThermalVorticity 2 0 ![0, 0, 1],
        restThermalVorticity_antisymm 2 0 ![0, 0, 1]⟩
    let L : Fin 3 → ℝ := ![0, 0, 2]
    let J_spin : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let K_bt : Fin 3 → ℝ := ![1, 0, 0]
    let Qrest : PoincareCharge :=
      ⟨![twistorRestMass witnessPairBoost, 0, 0, 0],
        lorentzBivectorOfJK (fun i => L i + J_spin i) (fun i => -K_bt i),
        lorentzBivectorOfJK_antisymm _ _⟩
    covariantSouriauPairing (lorentzTransformThermal Λ ζ)
        (lorentzTransformCharge Λ (twistorLiftedPoincareCharge witnessPairBoost L J_spin K_bt)) =
      covariantSouriauPairing ζ (twistorLiftedPoincareCharge witnessPairBoost L J_spin K_bt) ∧
    covariantNuclearSouriauPairing ζ Qrest (-1 / 2) (-2 / 2) 20 30 =
      (twistorRestMass witnessPairBoost - dot3 ![0, 0, 1] (fun i => L i + J_spin i) - 1 * 20 - 2 * 30) / 2 ∧
    (2 : ℝ) * (covariantNuclearSouriauPairing
        (lorentzTransformThermal Λ ζ) (lorentzTransformCharge Λ Qrest)
        (-1 / 2) (-2 / 2) 20 30 - 3) =
      twistorRestMass witnessPairBoost - 2 * 3 - dot3 ![0, 0, 1] (fun i => L i + J_spin i) - 1 * 20 - 2 * 30 := by
  have hΛ : IsLorentzMatrix (boostZMat (5 / 4 : ℝ) (3 / 4 : ℝ)) :=
    (boostZMat_properOrthochronous (by norm_num) (by norm_num)).1
  have hlinv := twistorLifted_souriau_lorentz_invariant (boostZMat (5 / 4) (3 / 4)) hΛ
    ⟨fourTempOfVelocity restVelocity 2, restThermalVorticity 2 0 ![0, 0, 1],
      restThermalVorticity_antisymm 2 0 ![0, 0, 1]⟩
    witnessPairBoost ![0, 0, 2] ![0, 0, 1 / 2] ![1, 0, 0]
  have hmass := twistorLifted_souriau_rest_frame_and_massieu (boostZMat (5 / 4) (3 / 4)) hΛ
    2 3 two_ne_zero witnessPairBoost 1 2 20 30 ![0, 0, 1] ![0, 0, 2] ![0, 0, 1 / 2] ![1, 0, 0]
  refine ⟨hlinv, ?_, ?_⟩
  · simpa [neg_div] using hmass.1
  · simpa [neg_div] using hmass.2

theorem acceptance_su22_mat32_embedding_and_cl55_infinity :
    Function.Injective su22ToMat32 ∧
    Module.finrank ℝ (LieHom.range su22ToMat32) = 15 ∧
    (∃ A B : su22Lie, ⁅su22ToMat32 A, su22ToMat32 B⁆ = su22ToMat32 ⁅A, B⁆ ∧
      ⁅su22ToMat32 A, su22ToMat32 B⁆ ≠ 0) ∧
    (let I32 := cl55EquivMat32 infinityClifford55
     I32 * I32 = 0 ∧ I32 ≠ 0 ∧ IsDrazinInverse I32 0 2) := by
  obtain ⟨A, B, hAB⟩ := su22Lie_noncomm_witness
  refine ⟨su22ToMat32_injective, su22ToMat32_range_finrank, ?_, cl55_infinity_mat32_index2⟩
  refine ⟨A, B, (LieHom.map_lie su22ToMat32 A B).symm, ?_⟩
  rw [← LieHom.map_lie su22ToMat32 A B]
  intro h0
  exact hAB (su22ToMat32_injective (h0.trans (map_zero su22ToMat32).symm))

end BakamjianThomasTwistorLiftAcceptance

-- ============================================================================
-- Section 4: Trap T16 Non-Commutativity Witnesses for Test Carriers
-- ============================================================================

section TrapT16Witnesses

theorem test_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm

theorem test_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨mat3A, mat3MP, ?_⟩
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [mat3A, mat3MP, Matrix.mul_apply, Fin.sum_univ_three] at h11

theorem test_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  InfoGeometry.Synthesis.BakamjianThomasTwistorLift.mat4_real_noncomm

theorem test_mat32_real_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  InfoGeometry.Synthesis.BakamjianThomasTwistorLift.mat32_real_noncomm

theorem test_su22_carrier_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A :=
  su22_carrier_noncomm

end TrapT16Witnesses

end DrazinTwistorBakamjianAcceptanceTests
