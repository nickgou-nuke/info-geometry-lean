/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Axiom-Audit Tests: Goldstone–Thouless–Valatin–Drazin / Fitting's Lemma

Black-box acceptance tests, concrete non-vacuity witnesses, and module-wide
axiom/safety audits for `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin`
and `InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge`:
1. Programmatic `Lean.collectAxioms` audit over all declarations in both
   `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin` and
   `InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge` (`> 0` declarations
   each, zero unsafe/partial declarations, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).
2. Concrete `Fin 3` core + Goldstone `Index2Drazin` witness and concrete `Fin 6`
   core + Type-A Goldstone + Type-B zero-mode `SymplecticIndex2Drazin` witness
   exercising `Index2Drazin.unique`, Fitting `IsCompl`, `coreLinearEquiv`,
   `radRestriction_sq_eq_zero`, inertia extraction, contamination invariance,
   Type-B obstruction, and `ParabolicSouriauFlow` (`ω_Qrad_selfAdj`,
   `parabolicFlow_add`, `Nrad_ham`, `parabolicFlow_preserves_symp`,
   `parabolicFlow_preserves_inertia`), plus `InfoGeometry.PartitionBridge` probes
   (`CoreRadicalPartition.ofIndex2Drazin`, `CoreRadicalPartition.trivialReal`,
   `symplectic_orthogonality_bridge`, `moorePenrose_partition_failure`).
3. Concrete projector obstruction witnesses (`jordan2MP` and a `3 × 3` `{1}`-inverse).
4. Concrete non-real `Fin 2 ⊕ Fin 2` Block-RPA witness (`rpaMatrix_krein_selfAdjoint`,
   `i_smul_rpaMatrix_krein_skew`, `rpaMatrix_infinitesimal_symplectic`, and
   `matrixSymplecticIndex2Drazin`).
5. Explicit OpenGauss T16 matrix non-commutativity witnesses.
-/

set_option autoImplicit false

namespace GoldstoneThoulessValatinDrazinAcceptanceTests

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge

-- ============================================================================
-- Section 1: Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin,
    `InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"GTVD_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in {target}"
  if count == 0 then
    throwError "Zero declarations audited"
  logInfo m!"GTVD_AUDIT_COUNT: {count}"
  logInfo m!"GTVD_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Concrete `Fin 3` (`Index2Drazin`) & `Fin 6` (`SymplecticIndex2Drazin`)
-- ============================================================================

section ConcreteFittingAndSymplecticWitnesses

/-- Concrete `3 × 3` matrix with a 1D invertible core (`2`) and a 2D Goldstone Jordan block. -/
private def mat3CoreGoldstone : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0;
     0, 0, 1;
     0, 0, 0]

private noncomputable def mat3CoreGoldstoneD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0;
     0, 0, 0;
     0, 0, 0]

private lemma mat3CoreGoldstone_drazin :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse
      (mulVecLinear mat3CoreGoldstone) (mulVecLinear mat3CoreGoldstoneD) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · change (mulVecLinear mat3CoreGoldstone).comp (mulVecLinear mat3CoreGoldstoneD) =
      (mulVecLinear mat3CoreGoldstoneD).comp (mulVecLinear mat3CoreGoldstone)
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3CoreGoldstone, mat3CoreGoldstoneD, Matrix.mul_apply, Fin.sum_univ_three]
  · change (mulVecLinear mat3CoreGoldstoneD).comp
      ((mulVecLinear mat3CoreGoldstone).comp (mulVecLinear mat3CoreGoldstoneD)) =
      mulVecLinear mat3CoreGoldstoneD
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3CoreGoldstone, mat3CoreGoldstoneD, Matrix.mul_apply, Fin.sum_univ_three]
  · have hpow : mat3CoreGoldstone ^ 3 * mat3CoreGoldstoneD = mat3CoreGoldstone ^ 2 := by
      rw [pow_succ, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3CoreGoldstone, mat3CoreGoldstoneD, Matrix.mul_apply, Fin.sum_univ_three]
    have hA2 : (mulVecLinear mat3CoreGoldstone) ^ 2 = mulVecLinear (mat3CoreGoldstone ^ 2) := by
      rw [pow_two, pow_two]
      exact mulVecLinear_mul _ _
    have hA3 : (mulVecLinear mat3CoreGoldstone) ^ 3 = mulVecLinear (mat3CoreGoldstone ^ 3) := by
      rw [pow_succ, hA2]
      exact mulVecLinear_mul _ _
    calc (mulVecLinear mat3CoreGoldstone) ^ (2 + 1) * mulVecLinear mat3CoreGoldstoneD
        = (mulVecLinear (mat3CoreGoldstone ^ 3)).comp (mulVecLinear mat3CoreGoldstoneD) := by
            rw [show 2 + 1 = 3 by norm_num, hA3]; rfl
      _ = mulVecLinear (mat3CoreGoldstone ^ 3 * mat3CoreGoldstoneD) := mulVecLinear_mul _ _
      _ = mulVecLinear (mat3CoreGoldstone ^ 2) := congrArg mulVecLinear hpow
      _ = (mulVecLinear mat3CoreGoldstone) ^ 2 := hA2.symm

/-- Concrete `Fin 3` `Index2Drazin` witness exercising `unique`, `IsCompl`,
    `coreLinearEquiv`, and `radRestriction_sq_eq_zero`. -/
noncomputable def witnessFin3Index2Drazin : Index2Drazin ℝ (Fin 3 → ℝ) :=
  Index2Drazin.ofIsDrazinInverse mat3CoreGoldstone_drazin

theorem acceptance_fin3_index2Drazin_fitting :
    let D := witnessFin3Index2Drazin
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    let e1 : Fin 3 → ℝ := ![0, 1, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    (∀ D' : Index2Drazin ℝ (Fin 3 → ℝ), D'.M = D.M →
      D'.MD = D.MD ∧ D'.Pcore = D.Pcore ∧ D'.Qrad = D.Qrad) ∧
    IsCompl (LinearMap.range (D.M.comp D.M)) (LinearMap.ker (D.M.comp D.M)) ∧
    IsCompl (LinearMap.range D.Pcore) (LinearMap.range D.Qrad) ∧
    D.radRestriction.comp D.radRestriction = 0 ∧
    D.M (D.MD (D.M (D.M e0))) = D.M (D.M e0) ∧
    D.MD e1 = 0 ∧
    D.M e2 = e1 := by
  intro D e0 e1 e2
  have he0 : D.M (D.M e0) ∈ LinearMap.range (D.M.comp D.M) := ⟨e0, rfl⟩
  have he1_ker : e1 ∈ LinearMap.ker (D.M.comp D.M) := by
    change D.M (D.M e1) = 0
    ext i
    fin_cases i <;> simp [D, witnessFin3Index2Drazin, Index2Drazin.ofIsDrazinInverse,
      mulVecLinear, mat3CoreGoldstone, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1]
  refine ⟨fun D' hM => ⟨Index2Drazin.unique hM, Index2Drazin.Pcore_eq_of_M_eq hM,
      Index2Drazin.Qrad_eq_of_M_eq hM⟩,
    D.isCompl_range_M_sq_ker_M_sq, D.isCompl_range_Pcore_range_Qrad,
    D.radRestriction_sq_eq_zero, D.M_MD_on_range_M_sq _ he0,
    D.MD_eq_zero_on_ker_M_sq _ he1_ker, ?_⟩
  ext i
  fin_cases i <;> simp [D, witnessFin3Index2Drazin, Index2Drazin.ofIsDrazinInverse,
    mulVecLinear, mat3CoreGoldstone, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e1, e2]

/-- Note: an odd-dimensional real space (`Fin 3 → ℝ`) admits no nondegenerate
    alternating form, so the combined core + Type-A Goldstone + Type-B zero-mode
    `SymplecticIndex2Drazin` witness lives on `Fin 6 → ℝ` (`2 + 2 + 2`). -/
private def mat6SympM : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0;
      0, 0, 0, 2, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0]

private def mat6SympMD : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, 0, 0, 0, 0;
     1,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0;
     0,  0, 0, 0, 0, 0]

private def mat6SympJ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 0, 1,  0, 0,  0, 0;
     -1, 0,  0, 0,  0, 0;
      0, 0,  0, 1,  0, 0;
      0, 0, -1, 0,  0, 0;
      0, 0,  0, 0,  0, 1;
      0, 0,  0, 0, -1, 0]

private lemma mat6Symp_J_sq : mat6SympJ * (-mat6SympJ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6SympJ, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Symp_comm : mat6SympM * mat6SympMD = mat6SympMD * mat6SympM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6SympM, mat6SympMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Symp_refl : mat6SympMD * mat6SympM * mat6SympMD = mat6SympMD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6SympM, mat6SympMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Symp_idx2 :
    mat6SympM * mat6SympM * (1 - mat6SympM * mat6SympMD) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6SympM, mat6SympMD, Matrix.mul_apply, Fin.sum_univ_six]

private lemma mat6Symp_J_trans : mat6SympJᵀ = -mat6SympJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat6SympJ]

private lemma mat6Symp_ham : mat6SympJ * mat6SympM + mat6SympMᵀ * mat6SympJ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat6SympM, mat6SympJ, Matrix.mul_apply, Fin.sum_univ_six]

noncomputable def witnessFin6Symplectic : SymplecticIndex2Drazin ℝ (Fin 6 → ℝ) :=
  matrixSymplecticIndex2Drazin two_ne_zero mat6SympM mat6SympMD mat6SympJ
    mat6Symp_comm mat6Symp_refl mat6Symp_idx2 mat6Symp_J_trans mat6Symp_ham
    (by
      intro x hx
      have hJTx : mat6SympJᵀ.mulVec x = 0 := by
        ext i
        have h0 := hx (Pi.single i 1)
        rw [dotProduct_mulVec_eq_transpose] at h0
        simpa [dotProduct, Pi.single_apply] using h0
      have hJx : mat6SympJ.mulVec x = 0 := by
        rw [mat6Symp_J_trans, Matrix.neg_mulVec, neg_eq_zero] at hJTx
        exact hJTx
      calc x = (1 : Matrix (Fin 6) (Fin 6) ℝ).mulVec x := (Matrix.one_mulVec x).symm
        _ = ((-mat6SympJ) * mat6SympJ).mulVec x := by
              rw [show (-mat6SympJ) * mat6SympJ = 1 by
                rw [neg_mul, ← mul_neg]; exact mat6Symp_J_sq]
        _ = (-mat6SympJ).mulVec (mat6SympJ.mulVec x) := (dotProduct_mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hJx, Matrix.mulVec_zero])

private def fin6_q : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
private def fin6_p : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]
private noncomputable def fin6_u : Fin 6 → ℝ := (2 : ℝ)⁻¹ • fin6_p
private def fin6_v : Fin 6 → ℝ := ![3, -5, 0, 0, 0, 0]
private def fin6_qB1 : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]
private def fin6_qB2 : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1]
private def fin6_e0 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

private lemma fin6_hq : witnessFin6Symplectic.M fin6_q = 0 := by
  change mat6SympM.mulVec fin6_q = 0
  ext i
  fin_cases i <;> simp [mat6SympM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_q]

private lemma fin6_hp : witnessFin6Symplectic.M fin6_p = (2 : ℝ) • fin6_q := by
  change mat6SympM.mulVec fin6_p = (2 : ℝ) • fin6_q
  ext i
  fin_cases i <;> simp [mat6SympM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_p, fin6_q]

private lemma fin6_hω : witnessFin6Symplectic.ω fin6_q fin6_p = 1 := by
  change dotProduct fin6_q (mat6SympJ.mulVec fin6_p) = 1
  simp [mat6SympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_q, fin6_p]

theorem acceptance_fin6_symplectic_fitting_and_uniqueness :
    (∀ D' : Index2Drazin ℝ (Fin 6 → ℝ), D'.M = witnessFin6Symplectic.M →
      D'.MD = witnessFin6Symplectic.MD) ∧
    IsCompl (LinearMap.range (witnessFin6Symplectic.M.comp witnessFin6Symplectic.M))
      (LinearMap.ker (witnessFin6Symplectic.M.comp witnessFin6Symplectic.M)) ∧
    ((witnessFin6Symplectic.coreLinearEquiv
        ⟨witnessFin6Symplectic.M (witnessFin6Symplectic.M fin6_e0), ⟨fin6_e0, rfl⟩⟩ : Fin 6 → ℝ) =
      witnessFin6Symplectic.M (witnessFin6Symplectic.M (witnessFin6Symplectic.M fin6_e0)) ∧
      (witnessFin6Symplectic.coreLinearEquiv.symm
        ⟨witnessFin6Symplectic.M (witnessFin6Symplectic.M fin6_e0), ⟨fin6_e0, rfl⟩⟩ : Fin 6 → ℝ) =
      witnessFin6Symplectic.M fin6_e0) ∧
    witnessFin6Symplectic.radRestriction.comp witnessFin6Symplectic.radRestriction = 0 := by
  have he0_core :
      (witnessFin6Symplectic.coreLinearEquiv.symm
        ⟨witnessFin6Symplectic.M (witnessFin6Symplectic.M fin6_e0), ⟨fin6_e0, rfl⟩⟩ : Fin 6 → ℝ) =
      witnessFin6Symplectic.M fin6_e0 := by
    change mat6SympMD.mulVec (mat6SympM.mulVec (mat6SympM.mulVec fin6_e0)) =
      mat6SympM.mulVec fin6_e0
    ext i
    fin_cases i <;>
      simp [mat6SympM, mat6SympMD, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_e0]
  exact ⟨fun D' hM => Index2Drazin.unique hM,
    witnessFin6Symplectic.isCompl_range_M_sq_ker_M_sq,
    ⟨rfl, he0_core⟩,
    witnessFin6Symplectic.radRestriction_sq_eq_zero⟩

private lemma fin6_hqB2 : witnessFin6Symplectic.M fin6_qB2 = 0 := by
  change mat6SympM.mulVec fin6_qB2 = 0
  ext i
  fin_cases i <;> simp [mat6SympM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_qB2]

private lemma fin6_hωB : witnessFin6Symplectic.ω fin6_qB1 fin6_qB2 ≠ 0 := by
  have hval : witnessFin6Symplectic.ω fin6_qB1 fin6_qB2 = 1 := by
    change dotProduct fin6_qB1 (mat6SympJ.mulVec fin6_qB2) = 1
    simp [mat6SympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, fin6_qB1, fin6_qB2]
  rw [hval]
  exact one_ne_zero

private lemma fin6_hstab :
    0 ≤ witnessFin6Symplectic.stab ![1, 0, 0, 1, 1, 0] ![1, 0, 0, 1, 1, 0] := by
  have hval : witnessFin6Symplectic.stab ![1, 0, 0, 1, 1, 0] ![1, 0, 0, 1, 1, 0] = 3 := by
    change dotProduct (mat6SympM.mulVec ![1, 0, 0, 1, 1, 0])
      (mat6SympJ.mulVec ![1, 0, 0, 1, 1, 0]) = 3
    simp [mat6SympM, mat6SympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    norm_num
  rw [hval]
  norm_num

theorem acceptance_fin6_symplectic_complete_suite :
    (witnessFin6Symplectic.M fin6_u = fin6_q ∧
      witnessFin6Symplectic.ω fin6_q fin6_u *
        witnessFin6Symplectic.ω (witnessFin6Symplectic.Nrad fin6_p) fin6_p = 1) ∧
    (witnessFin6Symplectic.Nrad
        (fin6_p + (7 : ℝ) • fin6_q + witnessFin6Symplectic.Pcore fin6_v) = (2 : ℝ) • fin6_q ∧
      witnessFin6Symplectic.ω
        (witnessFin6Symplectic.Nrad
          (fin6_p + (7 : ℝ) • fin6_q + witnessFin6Symplectic.Pcore fin6_v))
        (fin6_p + (7 : ℝ) • fin6_q + witnessFin6Symplectic.Pcore fin6_v) = 2) ∧
    (¬ ∃ w : Fin 6 → ℝ, witnessFin6Symplectic.M w = fin6_qB1) ∧
    (0 ≤ witnessFin6Symplectic.stab ![1, 0, 0, 1, 1, 0] ![1, 0, 0, 1, 1, 0]) :=
  ⟨witnessFin6Symplectic.thoulessValatin_mul_invInertia fin6_q fin6_p 2 two_ne_zero
      fin6_hq fin6_hp fin6_hω,
    witnessFin6Symplectic.invInertia_contaminated fin6_q fin6_p 2 7 fin6_v
      fin6_hq fin6_hp fin6_hω,
    witnessFin6Symplectic.typeB_goldstone_no_cranking_partner fin6_qB1 fin6_qB2 fin6_hqB2 fin6_hωB,
    fin6_hstab⟩

/-- Concrete black-box probes for `ParabolicSouriauFlow` (`ω_Qrad_selfAdj`,
    `parabolicFlow_add`, `Nrad_ham`, `parabolicFlow_preserves_symp`,
    `parabolicFlow_preserves_inertia`) on `witnessFin6Symplectic`. -/
theorem acceptance_fin6_parabolic_souriau_flow :
    let S := witnessFin6Symplectic
    let x : Fin 6 → ℝ := ![1, 2, 0, 1, 0, 0]
    let y : Fin 6 → ℝ := ![0, 1, 1, 3, 0, 0]
    S.ω (S.Qrad x) y = S.ω x (S.Qrad y) ∧
    (S.parabolicFlow (3 : ℝ)).comp (S.parabolicFlow (-5 : ℝ)) = S.parabolicFlow ((3 : ℝ) + (-5 : ℝ)) ∧
    S.ω (S.Nrad x) y + S.ω x (S.Nrad y) = 0 ∧
    S.ω (S.parabolicFlow (7 : ℝ) x) (S.parabolicFlow (7 : ℝ) y) = S.ω x y ∧
    S.ω (S.Nrad (S.parabolicFlow (7 : ℝ) x)) (S.parabolicFlow (7 : ℝ) y) = S.ω (S.Nrad x) y :=
  ⟨witnessFin6Symplectic.ω_Qrad_selfAdj _ _,
    witnessFin6Symplectic.parabolicFlow_add 3 (-5),
    witnessFin6Symplectic.Nrad_ham _ _,
    witnessFin6Symplectic.parabolicFlow_preserves_symp 7 _ _,
    witnessFin6Symplectic.parabolicFlow_preserves_inertia 7 _ _⟩

/-- Extended `ParabolicSouriauFlow` acceptance probe on `witnessFin6Symplectic`,
    exercising `parabolicFlow`, `parabolicFlow_apply`, `parabolicFlow_zero`,
    `parabolicFlow_add`, `parabolicFlow_comp_neg`, `Nrad_Qrad`, `Nrad_ham`,
    `parabolicFlow_preserves_symp`, `parabolicFlow_Nrad_invariant`,
    `parabolicFlow_preserves_inertia`, and `parabolicFlow_preserves_stab`. -/
theorem acceptance_fin6_parabolic_souriau_flow_full :
    let S := witnessFin6Symplectic
    let x : Fin 6 → ℝ := ![1, 2, 0, 1, 0, 0]
    let y : Fin 6 → ℝ := ![0, 1, 1, 3, 0, 0]
    S.parabolicFlow (7 : ℝ) x = x + (7 : ℝ) • S.Nrad x ∧
    S.parabolicFlow (0 : ℝ) = LinearMap.id ∧
    (S.parabolicFlow (3 : ℝ)).comp (S.parabolicFlow (-5 : ℝ)) = S.parabolicFlow ((3 : ℝ) + (-5 : ℝ)) ∧
    (S.parabolicFlow (7 : ℝ)).comp (S.parabolicFlow (-7 : ℝ)) = LinearMap.id ∧
    S.Nrad (S.Qrad x) = S.Nrad x ∧
    S.ω (S.Nrad x) y + S.ω x (S.Nrad y) = 0 ∧
    S.ω (S.parabolicFlow (7 : ℝ) x) (S.parabolicFlow (7 : ℝ) y) = S.ω x y ∧
    S.Nrad (S.parabolicFlow (7 : ℝ) x) = S.Nrad x ∧
    S.ω (S.Nrad (S.parabolicFlow (7 : ℝ) x)) (S.parabolicFlow (7 : ℝ) y) = S.ω (S.Nrad x) y ∧
    S.stab (S.parabolicFlow (7 : ℝ) x) (S.parabolicFlow (7 : ℝ) y) = S.stab x y :=
  ⟨witnessFin6Symplectic.parabolicFlow_apply 7 _,
    witnessFin6Symplectic.parabolicFlow_zero,
    witnessFin6Symplectic.parabolicFlow_add 3 (-5),
    witnessFin6Symplectic.parabolicFlow_comp_neg 7,
    witnessFin6Symplectic.Nrad_Qrad _,
    witnessFin6Symplectic.Nrad_ham _ _,
    witnessFin6Symplectic.parabolicFlow_preserves_symp 7 _ _,
    witnessFin6Symplectic.parabolicFlow_Nrad_invariant 7 _,
    witnessFin6Symplectic.parabolicFlow_preserves_inertia 7 _ _,
    witnessFin6Symplectic.parabolicFlow_preserves_stab 7 _ _⟩

private def trivialRealJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0

private lemma trivialReal_M (v : Fin 2 → ℝ) :
    SymplecticIndex2Drazin.trivialReal.M v = (jordan2 1).mulVec v := rfl

private lemma trivialReal_MD (v : Fin 2 → ℝ) :
    SymplecticIndex2Drazin.trivialReal.MD v = (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v := rfl

private lemma trivialReal_ω (u v : Fin 2 → ℝ) :
    SymplecticIndex2Drazin.trivialReal.ω u v = dotProduct u (trivialRealJ.mulVec v) := rfl

private lemma trivialReal_Nrad (v : Fin 2 → ℝ) :
    SymplecticIndex2Drazin.trivialReal.Nrad v = (jordan2 1).mulVec v := by
  change SymplecticIndex2Drazin.trivialReal.M
    (v - SymplecticIndex2Drazin.trivialReal.M (SymplecticIndex2Drazin.trivialReal.MD v)) =
    (jordan2 1).mulVec v
  rw [trivialReal_MD, Matrix.zero_mulVec, map_zero, sub_zero, trivialReal_M]

/-- Concrete `2 × 2` symplectic witness (`SymplecticIndex2Drazin.trivialReal`,
    generated by `jordan2 1` and `!![0, 1; -1, 0]`) verifying all `ParabolicSouriauFlow`
    theorems and explicit numerical shear values. -/
theorem acceptance_fin2_parabolic_souriau_flow :
    let S2 : SymplecticIndex2Drazin ℝ (Fin 2 → ℝ) := SymplecticIndex2Drazin.trivialReal
    let x : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![3, 5]
    let p : Fin 2 → ℝ := ![0, 1]
    S2.parabolicFlow (4 : ℝ) x = x + (4 : ℝ) • S2.Nrad x ∧
    S2.parabolicFlow (4 : ℝ) x = ![9, 2] ∧
    S2.parabolicFlow (0 : ℝ) = LinearMap.id ∧
    (S2.parabolicFlow (2 : ℝ)).comp (S2.parabolicFlow (3 : ℝ)) = S2.parabolicFlow ((2 : ℝ) + 3) ∧
    (S2.parabolicFlow (4 : ℝ)).comp (S2.parabolicFlow (-4 : ℝ)) = LinearMap.id ∧
    S2.Nrad (S2.Qrad x) = S2.Nrad x ∧
    S2.ω (S2.Nrad x) y + S2.ω x (S2.Nrad y) = 0 ∧
    S2.ω (S2.parabolicFlow (4 : ℝ) x) (S2.parabolicFlow (4 : ℝ) y) = S2.ω x y ∧
    S2.ω (S2.parabolicFlow (4 : ℝ) x) (S2.parabolicFlow (4 : ℝ) y) = -1 ∧
    S2.Nrad (S2.parabolicFlow (4 : ℝ) x) = S2.Nrad x ∧
    S2.ω (S2.Nrad (S2.parabolicFlow (4 : ℝ) p)) (S2.parabolicFlow (4 : ℝ) p) = S2.ω (S2.Nrad p) p ∧
    S2.ω (S2.Nrad (S2.parabolicFlow (4 : ℝ) p)) (S2.parabolicFlow (4 : ℝ) p) = 1 ∧
    S2.stab (S2.parabolicFlow (4 : ℝ) x) (S2.parabolicFlow (4 : ℝ) y) = S2.stab x y ∧
    S2.stab (S2.parabolicFlow (4 : ℝ) x) (S2.parabolicFlow (4 : ℝ) y) = 10 := by
  intro S2 x y p
  have hflow_val : S2.parabolicFlow (4 : ℝ) x = ![9, 2] := by
    rw [S2.parabolicFlow_apply, trivialReal_Nrad]
    ext i
    fin_cases i <;>
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, jordan2, Matrix.of_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hsymp_val : S2.ω x y = -1 := by
    rw [trivialReal_ω]
    simp [trivialRealJ, Matrix.mulVec, dotProduct, x, y]
    norm_num
  have hinert_val : S2.ω (S2.Nrad p) p = 1 := by
    rw [trivialReal_Nrad, trivialReal_ω]
    simp [jordan2, trivialRealJ, Matrix.mulVec, dotProduct, p]
  have hstab_val : S2.stab x y = 10 := by
    change S2.ω (S2.M x) y = 10
    rw [trivialReal_M, trivialReal_ω]
    simp [jordan2, trivialRealJ, Matrix.mulVec, dotProduct, x, y]
    norm_num
  refine ⟨S2.parabolicFlow_apply 4 x, hflow_val, S2.parabolicFlow_zero,
    S2.parabolicFlow_add 2 3, S2.parabolicFlow_comp_neg 4, S2.Nrad_Qrad x,
    S2.Nrad_ham x y, S2.parabolicFlow_preserves_symp 4 x y, ?_,
    S2.parabolicFlow_Nrad_invariant 4 x, S2.parabolicFlow_preserves_inertia 4 p p, ?_,
    S2.parabolicFlow_preserves_stab 4 x y, ?_⟩
  · rw [S2.parabolicFlow_preserves_symp 4 x y, hsymp_val]
  · rw [S2.parabolicFlow_preserves_inertia 4 p p, hinert_val]
  · rw [S2.parabolicFlow_preserves_stab 4 x y, hstab_val]

/-- Concrete acceptance checks exercising all 12 standalone public aliases in
    `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.ParabolicSouriauFlow`
    on both `witnessFin6Symplectic` and `SymplecticIndex2Drazin.trivialReal`. -/
theorem acceptance_parabolic_souriau_flow_public_aliases :
    let S6 := witnessFin6Symplectic
    let S2 : SymplecticIndex2Drazin ℝ (Fin 2 → ℝ) := SymplecticIndex2Drazin.trivialReal
    let x6 : Fin 6 → ℝ := ![1, 2, 0, 1, 0, 0]
    let y6 : Fin 6 → ℝ := ![0, 1, 1, 3, 0, 0]
    let x2 : Fin 2 → ℝ := ![1, 2]
    let y2 : Fin 2 → ℝ := ![3, 5]
    (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) x6 = x6 + (7 : ℝ) • S6.Nrad x6 ∧
      ParabolicSouriauFlow.parabolicFlow S6 (0 : ℝ) = LinearMap.id ∧
      (ParabolicSouriauFlow.parabolicFlow S6 (3 : ℝ)).comp
          (ParabolicSouriauFlow.parabolicFlow S6 (-5 : ℝ)) =
        ParabolicSouriauFlow.parabolicFlow S6 ((3 : ℝ) + (-5 : ℝ)) ∧
      (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ)).comp
          (ParabolicSouriauFlow.parabolicFlow S6 (-7 : ℝ)) = LinearMap.id ∧
      S6.Nrad (S6.Qrad x6) = S6.Nrad x6 ∧
      S6.ω (S6.Nrad x6) y6 + S6.ω x6 (S6.Nrad y6) = 0 ∧
      S6.ω (S6.Nrad x6) (S6.Nrad y6) = 0 ∧
      S6.ω (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) x6)
          (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) y6) = S6.ω x6 y6 ∧
      S6.Nrad (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) x6) = S6.Nrad x6 ∧
      S6.ω (S6.Nrad (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) x6))
          (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) y6) = S6.ω (S6.Nrad x6) y6 ∧
      S6.stab (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) x6)
          (ParabolicSouriauFlow.parabolicFlow S6 (7 : ℝ) y6) = S6.stab x6 y6) ∧
    (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) x2 = x2 + (4 : ℝ) • S2.Nrad x2 ∧
      ParabolicSouriauFlow.parabolicFlow S2 (0 : ℝ) = LinearMap.id ∧
      (ParabolicSouriauFlow.parabolicFlow S2 (2 : ℝ)).comp
          (ParabolicSouriauFlow.parabolicFlow S2 (3 : ℝ)) =
        ParabolicSouriauFlow.parabolicFlow S2 ((2 : ℝ) + 3) ∧
      (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ)).comp
          (ParabolicSouriauFlow.parabolicFlow S2 (-4 : ℝ)) = LinearMap.id ∧
      S2.Nrad (S2.Qrad x2) = S2.Nrad x2 ∧
      S2.ω (S2.Nrad x2) y2 + S2.ω x2 (S2.Nrad y2) = 0 ∧
      S2.ω (S2.Nrad x2) (S2.Nrad y2) = 0 ∧
      S2.ω (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) x2)
          (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) y2) = S2.ω x2 y2 ∧
      S2.Nrad (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) x2) = S2.Nrad x2 ∧
      S2.ω (S2.Nrad (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) x2))
          (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) y2) = S2.ω (S2.Nrad x2) y2 ∧
      S2.stab (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) x2)
          (ParabolicSouriauFlow.parabolicFlow S2 (4 : ℝ) y2) = S2.stab x2 y2) :=
  ⟨⟨ParabolicSouriauFlow.parabolicFlow_apply witnessFin6Symplectic 7 _,
      ParabolicSouriauFlow.parabolicFlow_zero witnessFin6Symplectic,
      ParabolicSouriauFlow.parabolicFlow_add witnessFin6Symplectic 3 (-5),
      ParabolicSouriauFlow.parabolicFlow_comp_neg witnessFin6Symplectic 7,
      ParabolicSouriauFlow.Nrad_Qrad witnessFin6Symplectic _,
      ParabolicSouriauFlow.Nrad_ham witnessFin6Symplectic _ _,
      ParabolicSouriauFlow.ω_Nrad_Nrad witnessFin6Symplectic _ _,
      ParabolicSouriauFlow.parabolicFlow_preserves_symp witnessFin6Symplectic 7 _ _,
      ParabolicSouriauFlow.parabolicFlow_Nrad_invariant witnessFin6Symplectic 7 _,
      ParabolicSouriauFlow.parabolicFlow_preserves_inertia witnessFin6Symplectic 7 _ _,
      ParabolicSouriauFlow.parabolicFlow_preserves_stab witnessFin6Symplectic 7 _ _⟩,
    ⟨ParabolicSouriauFlow.parabolicFlow_apply SymplecticIndex2Drazin.trivialReal 4 _,
      ParabolicSouriauFlow.parabolicFlow_zero SymplecticIndex2Drazin.trivialReal,
      ParabolicSouriauFlow.parabolicFlow_add SymplecticIndex2Drazin.trivialReal 2 3,
      ParabolicSouriauFlow.parabolicFlow_comp_neg SymplecticIndex2Drazin.trivialReal 4,
      ParabolicSouriauFlow.Nrad_Qrad SymplecticIndex2Drazin.trivialReal _,
      ParabolicSouriauFlow.Nrad_ham SymplecticIndex2Drazin.trivialReal _ _,
      ParabolicSouriauFlow.ω_Nrad_Nrad SymplecticIndex2Drazin.trivialReal _ _,
      ParabolicSouriauFlow.parabolicFlow_preserves_symp SymplecticIndex2Drazin.trivialReal 4 _ _,
      ParabolicSouriauFlow.parabolicFlow_Nrad_invariant SymplecticIndex2Drazin.trivialReal 4 _,
      ParabolicSouriauFlow.parabolicFlow_preserves_inertia SymplecticIndex2Drazin.trivialReal 4 _ _,
      ParabolicSouriauFlow.parabolicFlow_preserves_stab SymplecticIndex2Drazin.trivialReal 4 _ _⟩⟩

/-- Concrete non-vacuous probes for `stab_add_ker`, `dikinEllipsoid`, and
    `dikin_flat_along_radical` on `witnessFin6Symplectic`. -/
theorem acceptance_fin6_dikin_ellipsoid_flatness :
    let S := witnessFin6Symplectic
    let x : Fin 6 → ℝ := ![1, 0, 0, 1, 1, 0]
    x ∈ S.dikinEllipsoid 0 2 ∧
    S.stab x x = 3 ∧
    (∀ c : ℝ, S.stab (x + c • fin6_q) (x + c • fin6_q) = S.stab x x) ∧
    (∀ c : ℝ, x + c • fin6_q ∈ S.dikinEllipsoid 0 2) ∧
    S.stab (x + (42 : ℝ) • fin6_q) (x + (42 : ℝ) • fin6_q) = 3 := by
  intro S x
  have hstab_val : S.stab x x = 3 := by
    change dotProduct (mat6SympM.mulVec x) (mat6SympJ.mulVec x) = 3
    simp [mat6SympM, mat6SympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, x]
    norm_num
  have hx_mem : x ∈ S.dikinEllipsoid 0 2 := by
    change S.stab (x - 0) (x - 0) ≤ (2 : ℝ) ^ 2
    rw [sub_zero, hstab_val]
    norm_num
  have hker : ∀ c : ℝ, S.stab (x + c • fin6_q) (x + c • fin6_q) = S.stab x x :=
    fun c => S.stab_add_ker x fin6_q c fin6_hq
  have hflat : ∀ c : ℝ, x + c • fin6_q ∈ S.dikinEllipsoid 0 2 :=
    fun c => (S.dikin_flat_along_radical 0 x fin6_q c 2 fin6_hq).2 hx_mem
  refine ⟨hx_mem, hstab_val, hker, hflat, ?_⟩
  rw [hker 42, hstab_val]

end ConcreteFittingAndSymplecticWitnesses

-- ============================================================================
-- Section 2b: Concrete `InfoGeometry.PartitionBridge` Probes
-- ============================================================================

section PartitionBridgeProbes

theorem acceptance_partition_bridge_probes :
    let P6 := CoreRadicalPartition.ofIndex2Drazin witnessFin6Symplectic.toIndex2Drazin
    let Ptriv := CoreRadicalPartition.trivialReal
    let x : Fin 6 → ℝ := ![1, 2, 0, 1, 0, 0]
    let y : Fin 6 → ℝ := ![0, 1, 1, 3, 0, 0]
    (P6.P_core.comp P6.P_core = P6.P_core ∧ P6.Q_rad.comp P6.Q_rad = P6.Q_rad) ∧
    (Ptriv.P_core.comp Ptriv.P_core = Ptriv.P_core ∧ Ptriv.Q_rad.comp Ptriv.Q_rad = Ptriv.Q_rad) ∧
    (IsSymplecticallyOrthogonal witnessFin6Symplectic.ω P6 ∧
      witnessFin6Symplectic.ω (P6.P_core x) (P6.Q_rad y) = 0) ∧
    (let J := jordan2 (2 : ℝ)
     let P_mp := jordan2 (2 : ℝ) * jordan2MP (2 : ℝ)
     P_mp * P_mp = P_mp ∧ P_mpᴴ = P_mp ∧ J * P_mp ≠ P_mp * J) := by
  intro P6 Ptriv x y
  refine ⟨⟨P6.P_core_idem, P6.Q_rad_idem⟩,
    ⟨Ptriv.P_core_idem, Ptriv.Q_rad_idem⟩,
    ⟨symplectic_orthogonality_bridge witnessFin6Symplectic,
      symplectic_orthogonality_bridge witnessFin6Symplectic x y⟩,
    moorePenrose_partition_failure 2 two_ne_zero⟩

end PartitionBridgeProbes

-- ============================================================================
-- Section 3: Concrete Projector Obstruction Witnesses (`jordan2MP` & `3 × 3`)
-- ============================================================================

section ProjectorObstructionWitnesses

theorem acceptance_jordan2_moorePenrose_projectors_not_commute :
    jordan2 1 * (jordan2 1 * jordan2MP 1) ≠ (jordan2 1 * jordan2MP 1) * jordan2 1 ∧
    jordan2 1 * (jordan2MP 1 * jordan2 1) ≠ (jordan2MP 1 * jordan2 1) * jordan2 1 := by
  have h1 : jordan2 1 * jordan2MP 1 * jordan2 1 = jordan2 1 :=
    (jordan2_moorePenrose_witness 1 one_ne_zero).1
  have hOverlap :
      LinearMap.ker (mulVecLinear (jordan2 1)) ⊓ LinearMap.range (mulVecLinear (jordan2 1)) ≠ ⊥ := by
    intro hbot
    let q : Fin 2 → ℝ := ![1, 0]
    let u : Fin 2 → ℝ := ![0, 1]
    have hq_ker : q ∈ LinearMap.ker (mulVecLinear (jordan2 1)) := by
      change (jordan2 1).mulVec q = 0
      ext i
      fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct, q]
    have hq_range : q ∈ LinearMap.range (mulVecLinear (jordan2 1)) := by
      refine ⟨u, ?_⟩
      change (jordan2 1).mulVec u = q
      ext i
      fin_cases i <;> simp [jordan2, Matrix.mulVec, dotProduct, q, u]
    have hmem : q ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := by
      rw [← hbot]
      exact ⟨hq_ker, hq_range⟩
    rw [Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [q] at h0
  exact matrix_gInv_projectors_not_commute (jordan2 1) (jordan2MP 1) h1 hOverlap

/-- Concrete `3 × 3` `{1}`-inverse projector obstruction witness via `matrix_gInv_projectors_not_commute`. -/
theorem acceptance_mat3_gInv_projectors_not_commute :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 0, 0; 0, 0, 0; 0, 1, 0]
    mat3CoreGoldstone * (mat3CoreGoldstone * X) ≠
      (mat3CoreGoldstone * X) * mat3CoreGoldstone ∧
    mat3CoreGoldstone * (X * mat3CoreGoldstone) ≠
      (X * mat3CoreGoldstone) * mat3CoreGoldstone := by
  intro X
  have h1 : mat3CoreGoldstone * X * mat3CoreGoldstone = mat3CoreGoldstone := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3CoreGoldstone, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hOverlap :
      LinearMap.ker (mulVecLinear mat3CoreGoldstone) ⊓
        LinearMap.range (mulVecLinear mat3CoreGoldstone) ≠ ⊥ := by
    intro hbot
    let q : Fin 3 → ℝ := ![0, 1, 0]
    let u : Fin 3 → ℝ := ![0, 0, 1]
    have hq_ker : q ∈ LinearMap.ker (mulVecLinear mat3CoreGoldstone) := by
      change mat3CoreGoldstone.mulVec q = 0
      ext i
      fin_cases i <;> simp [mat3CoreGoldstone, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q]
    have hq_range : q ∈ LinearMap.range (mulVecLinear mat3CoreGoldstone) := by
      refine ⟨u, ?_⟩
      change mat3CoreGoldstone.mulVec u = q
      ext i
      fin_cases i <;> simp [mat3CoreGoldstone, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q, u]
    have hmem : q ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := by
      rw [← hbot]
      exact ⟨hq_ker, hq_range⟩
    rw [Submodule.mem_bot] at hmem
    have h1' := congrFun hmem 1
    simp [q] at h1'
  exact matrix_gInv_projectors_not_commute mat3CoreGoldstone X h1 hOverlap

end ProjectorObstructionWitnesses

-- ============================================================================
-- Section 4: Concrete Non-Real `Fin 2 ⊕ Fin 2` Block-RPA Witness
-- ============================================================================

section BlockRPAWitness

private def rpaBlockA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, (2 : ℂ)]

private def rpaBlockB : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, Complex.I]

private lemma rpaBlockA_herm : rpaBlockAᴴ = rpaBlockA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpaBlockA]

private lemma rpaBlockB_symm : rpaBlockBᵀ = rpaBlockB := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpaBlockB]

/-- Non-real `Fin 2 ⊕ Fin 2` QRPA matrix: sector 0 is a complex index-2 Goldstone
    Jordan block (`1 + i² = 0`) and sector 1 is a nondegenerate core block (`4 + i² = 3`). -/
private def rpaMat2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  rpaMatrix rpaBlockA rpaBlockB

private noncomputable def rpaMat2D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks
    !![(0 : ℂ), 0; 0, (2 / 3 : ℂ)]
    !![(0 : ℂ), 0; 0, (Complex.I / 3 : ℂ)]
    !![(0 : ℂ), 0; 0, (Complex.I / 3 : ℂ)]
    !![(0 : ℂ), 0; 0, (-2 / 3 : ℂ)]

private lemma rpaSympForm_fin2_sq :
    rpaSympForm (Fin 2) * (-rpaSympForm (Fin 2)) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [rpaSympForm, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma rpaMat2_mul_rpaMat2D :
    rpaMat2 * rpaMat2D =
      Matrix.fromBlocks !![(0 : ℂ), 0; 0, (1 : ℂ)] 0 0 !![(0 : ℂ), 0; 0, (1 : ℂ)] := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring_nf; norm_num [Complex.I_sq]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring_nf
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]; norm_num
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]; norm_num

private lemma rpaMat2D_mul_rpaMat2 :
    rpaMat2D * rpaMat2 =
      Matrix.fromBlocks !![(0 : ℂ), 0; 0, (1 : ℂ)] 0 0 !![(0 : ℂ), 0; 0, (1 : ℂ)] := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring_nf; norm_num [Complex.I_sq]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]; norm_num
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring_nf
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaMat2D, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]; norm_num

private lemma rpaMat2_comm : rpaMat2 * rpaMat2D = rpaMat2D * rpaMat2 :=
  rpaMat2_mul_rpaMat2D.trans rpaMat2D_mul_rpaMat2.symm

private lemma rpaMat2_refl : rpaMat2D * rpaMat2 * rpaMat2D = rpaMat2D := by
  rw [rpaMat2D_mul_rpaMat2]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2D, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2D, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2D, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2D, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma rpaMat2_sq :
    rpaMat2 * rpaMat2 =
      Matrix.fromBlocks !![(0 : ℂ), 0; 0, (3 : ℂ)] 0 0 !![(0 : ℂ), 0; 0, (3 : ℂ)] := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      simp [Complex.ext_iff]; norm_num

private lemma rpaMat2_idx2 : rpaMat2 * rpaMat2 * (1 - rpaMat2 * rpaMat2D) = 0 := by
  rw [rpaMat2_sq, rpaMat2_mul_rpaMat2D]
  have hsub :
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) -
          Matrix.fromBlocks !![(0 : ℂ), 0; 0, (1 : ℂ)] 0 0 !![(0 : ℂ), 0; 0, (1 : ℂ)] =
        Matrix.fromBlocks !![(1 : ℂ), 0; 0, (0 : ℂ)] 0 0 !![(1 : ℂ), 0; 0, (0 : ℂ)] := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp
      | inr j => fin_cases i <;> fin_cases j <;> simp
    | inr i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp
      | inr j => fin_cases i <;> fin_cases j <;> simp
  rw [hsub]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Non-real `Fin 2 ⊕ Fin 2` Block-RPA witness instantiating `matrixSymplecticIndex2Drazin`
    and exercising all Krein and symplectic QRPA theorems. -/
noncomputable def witnessBlockRPASymplectic :
    SymplecticIndex2Drazin ℂ (Fin 2 ⊕ Fin 2 → ℂ) :=
  matrixSymplecticIndex2Drazin (by norm_num) rpaMat2 rpaMat2D (rpaSympForm (Fin 2))
    rpaMat2_comm rpaMat2_refl rpaMat2_idx2 (rpaSympForm_transpose (n := Fin 2))
    (rpaMatrix_infinitesimal_symplectic rpaBlockA rpaBlockB rpaBlockA_herm rpaBlockB_symm)
    (by
      intro x hx
      have hJTx : (rpaSympForm (Fin 2))ᵀ.mulVec x = 0 := by
        ext i
        have h0 := hx (Pi.single i 1)
        rw [dotProduct_mulVec_eq_transpose] at h0
        simpa [dotProduct, Pi.single_apply] using h0
      have hJx : (rpaSympForm (Fin 2)).mulVec x = 0 := by
        rw [rpaSympForm_transpose (n := Fin 2), Matrix.neg_mulVec, neg_eq_zero] at hJTx
        exact hJTx
      calc x = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).mulVec x :=
            (Matrix.one_mulVec x).symm
        _ = ((-rpaSympForm (Fin 2)) * rpaSympForm (Fin 2)).mulVec x := by
              rw [show (-rpaSympForm (Fin 2)) * rpaSympForm (Fin 2) = 1 by
                rw [neg_mul, ← mul_neg]; exact rpaSympForm_fin2_sq]
        _ = (-rpaSympForm (Fin 2)).mulVec ((rpaSympForm (Fin 2)).mulVec x) :=
              (dotProduct_mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hJx, Matrix.mulVec_zero])

theorem acceptance_blockRPA_nonreal_krein_and_drazin :
    rpaMat2 (Sum.inl 0) (Sum.inr 0) = Complex.I ∧
    (rpaMetric (Fin 2) * rpaMat2)ᴴ = rpaMetric (Fin 2) * rpaMat2 ∧
    rpaMetric (Fin 2) * rpaMat2 - rpaMat2ᴴ * rpaMetric (Fin 2) = 0 ∧
    rpaMetric (Fin 2) * (Complex.I • rpaMat2) +
      (Complex.I • rpaMat2)ᴴ * rpaMetric (Fin 2) = 0 ∧
    rpaSympForm (Fin 2) * rpaMat2 + rpaMat2ᵀ * rpaSympForm (Fin 2) = 0 ∧
    (let q : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![Complex.I, 0]
     let p : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, 0]
     q ≠ 0 ∧ witnessBlockRPASymplectic.M q = 0 ∧ witnessBlockRPASymplectic.M p = q ∧
       witnessBlockRPASymplectic.Pcore q = 0 ∧ witnessBlockRPASymplectic.Qrad p = p) := by
  refine ⟨by simp [rpaMat2, rpaMatrix, rpaBlockB],
    rpaMetric_mul_rpaMatrix_hermitian rpaBlockA rpaBlockB rpaBlockA_herm rpaBlockB_symm,
    rpaMatrix_krein_selfAdjoint rpaBlockA rpaBlockB rpaBlockA_herm rpaBlockB_symm,
    i_smul_rpaMatrix_krein_skew rpaBlockA rpaBlockB rpaBlockA_herm rpaBlockB_symm,
    rpaMatrix_infinitesimal_symplectic rpaBlockA rpaBlockB rpaBlockA_herm rpaBlockB_symm, ?_⟩
  intro q p
  have hq_ne : q ≠ 0 := by
    intro h0
    have h := congrFun h0 (Sum.inl 0)
    simp [q] at h
  have hMq : witnessBlockRPASymplectic.M q = 0 := by
    change rpaMat2.mulVec q = 0
    ext i
    cases i with
    | inl i =>
      fin_cases i <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB, Matrix.mulVec, dotProduct, q]
    | inr i =>
      fin_cases i <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB, Matrix.mulVec, dotProduct, q]
  have hMp : witnessBlockRPASymplectic.M p = q := by
    change rpaMat2.mulVec p = q
    ext i
    cases i with
    | inl i =>
      fin_cases i <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB, Matrix.mulVec, dotProduct, p, q]
    | inr i =>
      fin_cases i <;>
        simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB, Matrix.mulVec, dotProduct, p, q]
  have hP := (witnessBlockRPASymplectic.goldstone_thouless_valatin_drazin_inertia q p hMq hMp hq_ne).2.2.2.1
  have hQ := (witnessBlockRPASymplectic.goldstone_thouless_valatin_drazin_inertia q p hMq hMp hq_ne).2.2.2.2.2.2.1
  exact ⟨hq_ne, hMq, hMp, hP, hQ⟩

end BlockRPAWitness

-- ============================================================================
-- Section 5: OpenGauss T16 Matrix Non-Commutativity Witnesses
-- ============================================================================

section T16NoncommutativityWitnesses

theorem fin2_real_matrix_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨j2Mat, j2MPMat, jordan2_real_noncomm⟩

theorem fin3_real_matrix_noncommutative :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨mat3CoreGoldstone, !![1 / 2, 0, 0; 0, 0, 0; 0, 1, 0], ?_⟩
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
  simp [mat3CoreGoldstone, Matrix.mul_apply, Fin.sum_univ_three] at h11

theorem fin6_real_matrix_noncommutative :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  refine ⟨mat6SympM, mat6SympJ, ?_⟩
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 2 2) h
  simp [mat6SympM, mat6SympJ, Matrix.mul_apply, Fin.sum_univ_six] at h22

theorem fin2_complex_matrix_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(1 : ℂ), 0; 0, 0], !![(0 : ℂ), 1; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem fin2sum_complex_matrix_noncommutative :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨rpaMat2, rpaSympForm (Fin 2), ?_⟩
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => M (Sum.inl 0) (Sum.inr 0)) h
  simp [rpaMat2, rpaMatrix, rpaBlockA, rpaBlockB, rpaSympForm, Matrix.mul_apply] at h00
  norm_num at h00

theorem acceptance_matrix_carriers_noncommutative :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A) :=
  ⟨fin2_real_matrix_noncommutative,
    fin3_real_matrix_noncommutative,
    fin6_real_matrix_noncommutative,
    fin2_complex_matrix_noncommutative,
    fin2sum_complex_matrix_noncommutative⟩

end T16NoncommutativityWitnesses

-- ============================================================================
-- Section 6: Hyperpower Invariance Acceptance Probes (`p = 2, 3`, `X₀ = α • M³`)
-- ============================================================================

section HyperpowerInvarianceProbes

theorem acceptance_hyperpower_residual_and_rad_invariance :
    let D3 := witnessFin3Index2Drazin
    let X₀3 : Module.End ℝ (Fin 3 → ℝ) := (1 / 10 : ℝ) • D3.M ^ 3
    let DRPA := witnessBlockRPASymplectic.toIndex2Drazin
    let X₀RPA : Module.End ℂ (Fin 2 ⊕ Fin 2 → ℂ) := (1 / 5 : ℂ) • DRPA.M ^ 3
    (1 - D3.M * hyperpowerStep 2 D3.M X₀3 = (1 - D3.M * X₀3) ^ 2) ∧
    (1 - D3.M * hyperpowerStep 3 D3.M X₀3 = (1 - D3.M * X₀3) ^ 3) ∧
    (hyperpowerIter 2 D3.M X₀3 4 * D3.Qrad = 0 ∧
      D3.Qrad * hyperpowerIter 2 D3.M X₀3 4 = 0 ∧
      D3.M * hyperpowerIter 2 D3.M X₀3 4 = hyperpowerIter 2 D3.M X₀3 4 * D3.M) ∧
    (hyperpowerIter 3 D3.M X₀3 4 * D3.Qrad = 0 ∧
      D3.Qrad * hyperpowerIter 3 D3.M X₀3 4 = 0 ∧
      D3.M * hyperpowerIter 3 D3.M X₀3 4 = hyperpowerIter 3 D3.M X₀3 4 * D3.M) ∧
    (hyperpowerIter 3 DRPA.M X₀RPA 3 * DRPA.Qrad = 0 ∧
      DRPA.Qrad * hyperpowerIter 3 DRPA.M X₀RPA 3 = 0 ∧
      DRPA.M * hyperpowerIter 3 DRPA.M X₀RPA 3 = hyperpowerIter 3 DRPA.M X₀RPA 3 * DRPA.M) := by
  intro D3 X₀3 DRPA X₀RPA
  exact ⟨hyperpowerStep_residual_pow 2 D3.M X₀3,
    hyperpowerStep_residual_pow 3 D3.M X₀3,
    D3.hyperpowerIter_rad_invariance 2 (by omega) (1 / 10 : ℝ) 4,
    D3.hyperpowerIter_rad_invariance 3 (by omega) (1 / 10 : ℝ) 4,
    DRPA.hyperpowerIter_rad_invariance 3 (by omega) (1 / 5 : ℂ) 3⟩

theorem acceptance_matrix_hyperpower_pow_seed_invariance :
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1 - mat6SympM * mat6SympMD
    let X₀ : Matrix (Fin 6) (Fin 6) ℝ := (1 / 8 : ℝ) • mat6SympM ^ 3
    (1 - mat6SympM * hyperpowerStep 3 mat6SympM X₀ = (1 - mat6SympM * X₀) ^ 3) ∧
    (hyperpowerIter 3 mat6SympM X₀ 5 * Q = 0 ∧
      Q * hyperpowerIter 3 mat6SympM X₀ 5 = 0 ∧
      mat6SympM * hyperpowerIter 3 mat6SympM X₀ 5 =
        hyperpowerIter 3 mat6SympM X₀ 5 * mat6SympM) := by
  intro Q X₀
  have hMQ : mat6SympM ^ 2 * Q = 0 := by
    simpa [Q, pow_two] using mat6Symp_idx2
  have hQcomm : Q * mat6SympM = mat6SympM * Q := by
    dsimp [Q]
    calc
      (1 - mat6SympM * mat6SympMD) * mat6SympM
          = mat6SympM - mat6SympM * (mat6SympMD * mat6SympM) := by noncomm_ring
      _ = mat6SympM - mat6SympM * (mat6SympM * mat6SympMD) := by rw [← mat6Symp_comm]
      _ = mat6SympM * (1 - mat6SympM * mat6SympMD) := by noncomm_ring
  have hQM : Q * mat6SympM ^ 2 = 0 := by
    calc
      Q * mat6SympM ^ 2 = (Q * mat6SympM) * mat6SympM := by rw [pow_two, mul_assoc]
      _ = (mat6SympM * Q) * mat6SympM := by rw [hQcomm]
      _ = mat6SympM * (Q * mat6SympM) := by rw [mul_assoc]
      _ = mat6SympM * (mat6SympM * Q) := by rw [hQcomm]
      _ = mat6SympM ^ 2 * Q := by rw [pow_two, mul_assoc]
      _ = 0 := hMQ
  exact ⟨hyperpowerStep_residual_pow 3 mat6SympM X₀,
    hyperpowerIter_invariance_of_pow_seed 3 hMQ hQM (by omega) (1 / 8 : ℝ) 5⟩

private lemma symp_hyperpower_probe {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (p : ℕ) (α : 𝕜) (X₀ : Module.End 𝕜 V)
    (hX₀ : X₀ = α • S.M ^ 3) (m : ℕ) :
    (∀ x y, S.ω (hyperpowerIter p S.M X₀ m x) y +
        S.ω x (hyperpowerIter p S.M X₀ m y) = 0) ∧
      hyperpowerIter p S.M X₀ m * S.Qrad = 0 ∧
      S.Qrad * hyperpowerIter p S.M X₀ m = 0 ∧
      S.M * hyperpowerIter p S.M X₀ m = hyperpowerIter p S.M X₀ m * S.M := by
  subst hX₀
  exact S.hyperpowerIter_ham_of_odd_pow_seed p (k := 1) (by omega) α m

theorem acceptance_symplectic_hyperpower_and_core_error :
    let S6 := witnessFin6Symplectic
    let D6 := S6.toIndex2Drazin
    let X₀6 : Module.End ℝ (Fin 6 → ℝ) := (1 / 8 : ℝ) • S6.M ^ 3
    let SRPA := witnessBlockRPASymplectic
    let X₀RPA : Module.End ℂ (Fin 2 ⊕ Fin 2 → ℂ) := (1 / 5 : ℂ) • SRPA.M ^ 3
    (1 - S6.M * hyperpowerIter 3 S6.M X₀6 2 = (1 - S6.M * X₀6) ^ (3 ^ 2)) ∧
    (D6.Pcore - D6.M * hyperpowerIter 2 D6.M X₀6 3 = (D6.Pcore - D6.M * X₀6) ^ (2 ^ 3)) ∧
    (D6.Pcore - D6.M * hyperpowerIter 3 D6.M X₀6 2 = (D6.Pcore - D6.M * X₀6) ^ (3 ^ 2)) ∧
    ((∀ x y, S6.ω (hyperpowerIter 3 S6.M X₀6 4 x) y +
        S6.ω x (hyperpowerIter 3 S6.M X₀6 4 y) = 0) ∧
      hyperpowerIter 3 S6.M X₀6 4 * S6.Qrad = 0 ∧
      S6.Qrad * hyperpowerIter 3 S6.M X₀6 4 = 0 ∧
      S6.M * hyperpowerIter 3 S6.M X₀6 4 = hyperpowerIter 3 S6.M X₀6 4 * S6.M) ∧
    ((∀ x y, SRPA.ω (hyperpowerIter 3 SRPA.M X₀RPA 3 x) y +
        SRPA.ω x (hyperpowerIter 3 SRPA.M X₀RPA 3 y) = 0) ∧
      hyperpowerIter 3 SRPA.M X₀RPA 3 * SRPA.Qrad = 0 ∧
      SRPA.Qrad * hyperpowerIter 3 SRPA.M X₀RPA 3 = 0 ∧
      SRPA.M * hyperpowerIter 3 SRPA.M X₀RPA 3 = hyperpowerIter 3 SRPA.M X₀RPA 3 * SRPA.M) := by
  intro S6 D6 X₀6 SRPA X₀RPA
  have hrad0 := D6.hyperpowerIter_rad_invariance 2 (l := 3) (by omega) (1 / 8 : ℝ) 0
  have hX0Q : X₀6 * D6.Qrad = 0 := by simpa only [hyperpowerIter_zero] using hrad0.1
  have hQX0 : D6.Qrad * X₀6 = 0 := by simpa only [hyperpowerIter_zero] using hrad0.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hyperpowerIter_residual_pow 3 S6.M X₀6 2
  · exact D6.hyperpowerIter_core_error 2 hX0Q hQX0 (by omega) 3
  · exact D6.hyperpowerIter_core_error 3 hX0Q hQX0 (by omega) 2
  · exact symp_hyperpower_probe S6 3 (1 / 8 : ℝ) X₀6 rfl 4
  · exact symp_hyperpower_probe SRPA 3 (1 / 5 : ℂ) X₀RPA rfl 3

end HyperpowerInvarianceProbes

end GoldstoneThoulessValatinDrazinAcceptanceTests
