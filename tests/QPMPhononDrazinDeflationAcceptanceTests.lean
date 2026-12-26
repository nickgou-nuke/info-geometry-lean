/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.QPMPhononDrazinDeflation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Axiom-Audit Tests: Multi-Phonon QPM Drazin Deflation

Black-box acceptance tests, concrete non-vacuity witnesses, and module-wide
programmatic `Lean.collectAxioms` + `isUnsafe || isPartial` audits for
`InfoGeometry.Nuclear.QPMPhononDrazinDeflation`:

1. Programmatic `Lean.collectAxioms` + `info.isUnsafe || info.isPartial` audit
   over every declaration owned by `InfoGeometry.Nuclear.QPMPhononDrazinDeflation`
   (`count > 0`, zero unsafe/partial declarations, axioms strictly subset of
   ``#[`propext, `Classical.choice, `Quot.sound]``).
2. Concrete `Index2Drazin ℝ (Fin 3 → ℝ)` witness (1D physical core `e₀` + 2D
   index-2 Goldstone Jordan block `M e₁ = 0`, `M e₂ = e₁`), constructing
   `PhononDrazinSplit`, verifying `Q_rad = LinearMap.id - P_core` via
   `Q_rad_eq_id_sub_P_core` (`P_core ≠ 0`, `Q_rad ≠ 0`), `Q_rad_comp_P_core`,
   and `P_core_comp_Q_rad`.
3. Non-trivial 2-phonon (`V ⊗[ℝ] V`) and 3-phonon (`(V ⊗[ℝ] V) ⊗[ℝ] V`) tensor
   core projection witnesses: `tensorCore2` preserves `e₀ ⊗ₜ e₀ ≠ 0` and
   annihilates `e₁ ⊗ₜ e₀`, `e₀ ⊗ₜ e₂`, `e₁ ⊗ₜ e₂`; `tensorCore3` preserves
   `(e₀ ⊗ₜ e₀) ⊗ₜ e₀ ≠ 0` and annihilates spurious components in all 3 slots;
   `IsCompl` direct-sum splittings and `Index2Drazin` additive tensor
   nilpotency (`N₂^3 = 0`, `N₃^4 = 0`).
4. Non-trivial `deflate2`, `deflate3`, `deflatedSecularOp`,
   `multiPhonon_secular_eigen_immunity`, and
   `multiPhonon_secularDeterminant_invariant` witnesses preserving nonzero
   physical core coupling while annihilating injected spurious Goldstone states.
-/

set_option autoImplicit false

noncomputable section

namespace QPMPhononDrazinDeflationAcceptanceTests

open scoped BigOperators Matrix TensorProduct
open Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Nuclear.QPMPhononDrazinDeflation
open InfoGeometry.Nuclear.SolovievQuasiparticlePhononEigenproblem

-- ============================================================================
-- Section 1: Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.Nuclear.QPMPhononDrazinDeflation
  unless env.header.moduleNames.contains target do
    throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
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
  if count == 0 then
    throwError "Zero declarations audited in {target}"
  logInfo m!"QPM_DRAZIN_AUDIT_COUNT: {count}"
  logInfo m!"QPM_DRAZIN_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Concrete `Index2Drazin ℝ (Fin 3 → ℝ)` & `PhononDrazinSplit`
-- ============================================================================

section ConcreteFin3Witness

abbrev V3 := Fin 3 → ℝ

/-- Concrete `3 × 3` matrix with 1D physical core (`2`) and 2D index-2 Goldstone
Jordan block (`M e₁ = 0`, `M e₂ = e₁`). -/
private def mat3QPM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0;
     0, 0, 1;
     0, 0, 0]

private def mat3QPMD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0;
     0, 0, 0;
     0, 0, 0]

private lemma mat3QPM_drazin :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse
      (mulVecLinear mat3QPM) (mulVecLinear mat3QPMD) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · change (mulVecLinear mat3QPM).comp (mulVecLinear mat3QPMD) =
      (mulVecLinear mat3QPMD).comp (mulVecLinear mat3QPM)
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3QPM, mat3QPMD, Matrix.mul_apply, Fin.sum_univ_three]
  · change (mulVecLinear mat3QPMD).comp
      ((mulVecLinear mat3QPM).comp (mulVecLinear mat3QPMD)) =
      mulVecLinear mat3QPMD
    rw [mulVecLinear_mul, mulVecLinear_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3QPM, mat3QPMD, Matrix.mul_apply, Fin.sum_univ_three]
  · have hpow : mat3QPM ^ 3 * mat3QPMD = mat3QPM ^ 2 := by
      rw [pow_succ, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3QPM, mat3QPMD, Matrix.mul_apply, Fin.sum_univ_three]
    have hA2 : (mulVecLinear mat3QPM) ^ 2 = mulVecLinear (mat3QPM ^ 2) := by
      rw [pow_two, pow_two]
      exact mulVecLinear_mul _ _
    have hA3 : (mulVecLinear mat3QPM) ^ 3 = mulVecLinear (mat3QPM ^ 3) := by
      rw [pow_succ, hA2]
      exact mulVecLinear_mul _ _
    calc (mulVecLinear mat3QPM) ^ (2 + 1) * mulVecLinear mat3QPMD
        = (mulVecLinear (mat3QPM ^ 3)).comp (mulVecLinear mat3QPMD) := by
            rw [show 2 + 1 = 3 by norm_num, hA3]; rfl
      _ = mulVecLinear (mat3QPM ^ 3 * mat3QPMD) := mulVecLinear_mul _ _
      _ = mulVecLinear (mat3QPM ^ 2) := congrArg mulVecLinear hpow
      _ = (mulVecLinear mat3QPM) ^ 2 := hA2.symm

/-- Concrete `Fin 3` `Index2Drazin` witness: 1D core + 2D Goldstone Jordan block. -/
def witnessFin3Index2Drazin : Index2Drazin ℝ V3 :=
  Index2Drazin.ofIsDrazinInverse mat3QPM_drazin

/-- Canonical `PhononDrazinSplit` induced by `witnessFin3Index2Drazin`. -/
def witnessFin3Split : PhononDrazinSplit ℝ V3 :=
  PhononDrazinSplit.ofIndex2Drazin witnessFin3Index2Drazin

private def e₀ : V3 := ![1, 0, 0]
private def e₁ : V3 := ![0, 1, 0]
private def e₂ : V3 := ![0, 0, 1]

private lemma e₀_ne_zero : e₀ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [e₀] at h0

private lemma e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [e₁] at h1

private lemma witness_M_e₀ : witnessFin3Index2Drazin.M e₀ = (2 : ℝ) • e₀ := by
  change mat3QPM.mulVec e₀ = (2 : ℝ) • e₀
  ext i
  fin_cases i <;> simp [mat3QPM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₀]

private lemma witness_M_e₁ : witnessFin3Index2Drazin.M e₁ = 0 := by
  change mat3QPM.mulVec e₁ = 0
  ext i
  fin_cases i <;> simp [mat3QPM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₁]

private lemma witness_M_e₂ : witnessFin3Index2Drazin.M e₂ = e₁ := by
  change mat3QPM.mulVec e₂ = e₁
  ext i
  fin_cases i <;> simp [mat3QPM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₁, e₂]

private lemma witness_Pcore_e₀ : witnessFin3Split.P_core e₀ = e₀ := by
  change mat3QPM.mulVec (mat3QPMD.mulVec e₀) = e₀
  ext i
  fin_cases i <;> simp [mat3QPM, mat3QPMD, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₀]

private lemma witness_Pcore_e₁ : witnessFin3Split.P_core e₁ = 0 := by
  change mat3QPM.mulVec (mat3QPMD.mulVec e₁) = 0
  ext i
  fin_cases i <;> simp [mat3QPM, mat3QPMD, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₁]

private lemma witness_Pcore_e₂ : witnessFin3Split.P_core e₂ = 0 := by
  change mat3QPM.mulVec (mat3QPMD.mulVec e₂) = 0
  ext i
  fin_cases i <;> simp [mat3QPM, mat3QPMD, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₂]

private lemma witness_Qrad_e₀ : witnessFin3Split.Q_rad e₀ = 0 := by
  rw [witnessFin3Split.Q_rad_eq_id_sub_P_core, LinearMap.sub_apply, LinearMap.id_apply,
    witness_Pcore_e₀, sub_self]

private lemma witness_Qrad_e₁ : witnessFin3Split.Q_rad e₁ = e₁ := by
  rw [witnessFin3Split.Q_rad_eq_id_sub_P_core, LinearMap.sub_apply, LinearMap.id_apply,
    witness_Pcore_e₁, sub_zero]

private lemma witness_Qrad_e₂ : witnessFin3Split.Q_rad e₂ = e₂ := by
  rw [witnessFin3Split.Q_rad_eq_id_sub_P_core, LinearMap.sub_apply, LinearMap.id_apply,
    witness_Pcore_e₂, sub_zero]

/-- Acceptance probe for 1-phonon `PhononDrazinSplit` and `eq_sub_of_add_eq'` derivation
(`P_core ≠ 0`, `Q_rad ≠ 0`, Jordan chain `M q = 0, M u = q`). -/
theorem acceptance_fin3_base_split :
    witnessFin3Index2Drazin.M e₁ = 0 ∧
    witnessFin3Index2Drazin.M e₂ = e₁ ∧
    witnessFin3Index2Drazin.M e₀ = (2 : ℝ) • e₀ ∧
    witnessFin3Split.Q_rad = LinearMap.id - witnessFin3Split.P_core ∧
    witnessFin3Split.P_core ≠ 0 ∧
    witnessFin3Split.Q_rad ≠ 0 ∧
    witnessFin3Split.Q_rad.comp witnessFin3Split.P_core = 0 ∧
    witnessFin3Split.P_core.comp witnessFin3Split.Q_rad = 0 ∧
    witnessFin3Split.Q_rad.comp witnessFin3Split.Q_rad = witnessFin3Split.Q_rad ∧
    witnessFin3Split.P_core e₀ = e₀ ∧
    witnessFin3Split.Q_rad e₁ = e₁ ∧
    witnessFin3Split.Q_rad e₂ = e₂ := by
  have hPne : witnessFin3Split.P_core ≠ 0 := by
    intro h0
    have h := congrArg (fun f : V3 →ₗ[ℝ] V3 => f e₀) h0
    rw [witness_Pcore_e₀] at h
    exact e₀_ne_zero h
  have hQne : witnessFin3Split.Q_rad ≠ 0 := by
    intro h0
    have h := congrArg (fun f : V3 →ₗ[ℝ] V3 => f e₁) h0
    rw [witness_Qrad_e₁] at h
    exact e₁_ne_zero h
  exact ⟨witness_M_e₁, witness_M_e₂, witness_M_e₀,
    witnessFin3Split.Q_rad_eq_id_sub_P_core, hPne, hQne,
    witnessFin3Split.Q_rad_comp_P_core, witnessFin3Split.P_core_comp_Q_rad,
    witnessFin3Split.Q_rad_idem, witness_Pcore_e₀, witness_Qrad_e₁, witness_Qrad_e₂⟩

-- ============================================================================
-- Section 3: Non-Vacuous 2-Phonon & 3-Phonon Tensor Core Projection Witnesses
-- ============================================================================

private def coord0 : V3 →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordSum : V3 →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1 + v 2
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

private def eval2Zero : (V3 ⊗[ℝ] V3) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun u => (u 0) • coord0
      map_add' := fun u₁ u₂ => by ext v; simp [coord0, add_mul]
      map_smul' := fun c u => by ext v; simp [coord0, mul_assoc] }

private def eval3Zero : ((V3 ⊗[ℝ] V3) ⊗[ℝ] V3) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun x => (eval2Zero x) • coord0
      map_add' := fun x₁ x₂ => by ext v; simp [map_add, coord0, add_mul]
      map_smul' := fun c x => by ext v; simp [map_smul, coord0, mul_assoc] }

private def eval2Sum : (V3 ⊗[ℝ] V3) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun u => (coordSum u) • coordSum
      map_add' := fun u₁ u₂ => by ext v; simp [map_add, add_mul]
      map_smul' := fun c u => by ext v; simp [map_smul, mul_assoc] }

private def eval3Sum : ((V3 ⊗[ℝ] V3) ⊗[ℝ] V3) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun x => (eval2Sum x) • coordSum
      map_add' := fun x₁ x₂ => by ext v; simp [map_add, add_mul]
      map_smul' := fun c x => by ext v; simp [map_smul, mul_assoc] }

private lemma eval2Zero_core : eval2Zero (e₀ ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval2Zero, coord0, e₀]

private lemma eval3Zero_core : eval3Zero ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 1 := by
  rw [eval3Zero, TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
    eval2Zero_core, one_mul]
  simp [coord0, e₀]

private lemma tmul2_core_ne_zero : e₀ ⊗ₜ[ℝ] e₀ ≠ 0 := by
  intro h0
  have h := congrArg eval2Zero h0
  rw [eval2Zero_core, map_zero] at h
  exact one_ne_zero h

private lemma tmul3_core_ne_zero : (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ ≠ 0 := by
  intro h0
  have h := congrArg eval3Zero h0
  rw [eval3Zero_core, map_zero] at h
  exact one_ne_zero h

private lemma coordSum_e₀ : coordSum e₀ = 1 := by simp [coordSum, e₀]
private lemma coordSum_e₁ : coordSum e₁ = 1 := by simp [coordSum, e₁]
private lemma coordSum_e₂ : coordSum e₂ = 1 := by simp [coordSum, e₂]

private lemma eval2Sum_e₀_e₀ : eval2Sum (e₀ ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval2Sum, coordSum_e₀]

private lemma eval2Sum_e₁_e₀ : eval2Sum (e₁ ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval2Sum, coordSum_e₁, coordSum_e₀]

private lemma eval2Sum_e₀_e₂ : eval2Sum (e₀ ⊗ₜ[ℝ] e₂) = 1 := by
  simp [eval2Sum, coordSum_e₀, coordSum_e₂]

private lemma eval3Sum_core : eval3Sum ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval3Sum, eval2Sum_e₀_e₀, coordSum_e₀]

private lemma eval3Sum_slot1 : eval3Sum ((e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval3Sum, eval2Sum_e₁_e₀, coordSum_e₀]

private lemma eval3Sum_slot2 : eval3Sum ((e₀ ⊗ₜ[ℝ] e₂) ⊗ₜ[ℝ] e₀) = 1 := by
  simp [eval3Sum, eval2Sum_e₀_e₂, coordSum_e₀]

private lemma eval3Sum_slot3 : eval3Sum ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₁) = 1 := by
  simp [eval3Sum, eval2Sum_e₀_e₀, coordSum_e₁]

/-- Acceptance probe for 2-phonon and 3-phonon tensor core projectors, spurious
annihilation across all tensor slots, `IsCompl` decompositions, and additive
`Index2Drazin` tensor nilpotency (`N₂^3 = 0`, `N₃^4 = 0`). -/
theorem acceptance_fin3_tensorCore2_and_tensorCore3 :
    let D := witnessFin3Index2Drazin
    let S := witnessFin3Split
    (tensorCore2 D (e₀ ⊗ₜ[ℝ] e₀) = e₀ ⊗ₜ[ℝ] e₀ ∧
      e₀ ⊗ₜ[ℝ] e₀ ≠ 0 ∧
      tensorCore2 D (e₁ ⊗ₜ[ℝ] e₀) = 0 ∧
      tensorCore2 D (e₀ ⊗ₜ[ℝ] e₂) = 0 ∧
      tensorCore2 D (e₁ ⊗ₜ[ℝ] e₂) = 0 ∧
      (tensorCore2 D).comp (tensorCore2 D) = tensorCore2 D ∧
      tensorCore2Of S.P_core + tensorSpurious2 S.P_core S.Q_rad = LinearMap.id ∧
      IsCompl (LinearMap.range (tensorCore2Of S.P_core))
        (LinearMap.range (tensorSpurious2 S.P_core S.Q_rad))) ∧
    (tensorCore3 D ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ ∧
      (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ ≠ 0 ∧
      tensorCore3 D ((e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 0 ∧
      tensorCore3 D ((e₂ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 0 ∧
      tensorCore3 D ((e₀ ⊗ₜ[ℝ] e₁) ⊗ₜ[ℝ] e₀) = 0 ∧
      tensorCore3 D ((e₀ ⊗ₜ[ℝ] e₂) ⊗ₜ[ℝ] e₀) = 0 ∧
      tensorCore3 D ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₁) = 0 ∧
      tensorCore3 D ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂) = 0 ∧
      (tensorCore3 D).comp (tensorCore3 D) = tensorCore3 D ∧
      tensorCore3Of S.P_core + tensorSpurious3 S.P_core S.Q_rad = LinearMap.id ∧
      IsCompl (LinearMap.range (tensorCore3Of S.P_core))
        (LinearMap.range (tensorSpurious3 S.P_core S.Q_rad))) ∧
    ((M₂ D).comp (tensorCore2 D) = (tensorCore2 D).comp (M₂ D) ∧
      (M₃ D).comp (tensorCore3 D) = (tensorCore3 D).comp (M₃ D) ∧
      N₂ D ^ 3 = 0 ∧
      N₃ D ^ 4 = 0 ∧
      (tensorCore2 D).comp (N₂ D) = 0 ∧
      (tensorCore3 D).comp (N₃ D) = 0) := by
  intro D S
  have hP0 : D.Pcore e₀ = e₀ := witness_Pcore_e₀
  have hQ1 : D.Qrad e₁ = e₁ := witness_Qrad_e₁
  have hQ2 : D.Qrad e₂ = e₂ := witness_Qrad_e₂
  refine ⟨⟨?_, tmul2_core_ne_zero, ?_, ?_, ?_,
      tensorCore2_idem D, S.tensorCore2_add_spurious2, S.isCompl_range_tensorCore2_spurious2⟩,
    ⟨?_, tmul3_core_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_,
      tensorCore3_idem D, S.tensorCore3_add_spurious3, S.isCompl_range_tensorCore3_spurious3⟩,
    ⟨M₂_comm_tensorCore2 D, M₃_comm_tensorCore3 D,
      N₂_pow_three_eq_zero D, N₃_pow_four_eq_zero D,
      tensorCore2_comp_N₂_eq_zero D, tensorCore3_comp_N₃_eq_zero D⟩⟩
  · simp [tensorCore2, hP0]
  · rw [← hQ1]; exact tensorCore2_annihilates_left_radical D e₁ e₀
  · rw [← hQ2]; exact tensorCore2_annihilates_right_radical D e₀ e₂
  · rw [← hQ1]; exact tensorCore2_annihilates_left_radical D e₁ e₂
  · simp [tensorCore3, tensorCore2, hP0]
  · rw [← hQ1]; exact tensorCore3_annihilates_pos1_radical D e₁ e₀ e₀
  · rw [← hQ2]; exact tensorCore3_annihilates_pos1_radical D e₂ e₀ e₀
  · rw [← hQ1]; exact tensorCore3_annihilates_pos2_radical D e₀ e₁ e₀
  · rw [← hQ2]; exact tensorCore3_annihilates_pos2_radical D e₀ e₂ e₀
  · rw [← hQ1]; exact tensorCore3_annihilates_pos3_radical D e₀ e₀ e₁
  · rw [← hQ2]; exact tensorCore3_annihilates_pos3_radical D e₀ e₀ e₂

-- ============================================================================
-- Section 4: Non-Trivial `deflate2`, `deflate3`, and `deflatedSecularOp`
-- ============================================================================

section NonTrivialSecularDeflationWitnesses

/-- Non-trivial 2-phonon operator coupling all basis vectors into `e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₀`
(so the raw operator both responds to spurious states and leaks core amplitude into `e₁ ⊗ₜ e₀`). -/
private def sampleH₂ : Module.End ℝ (V3 ⊗[ℝ] V3) :=
  eval2Sum.smulRight (e₀ ⊗ₜ[ℝ] e₀ + e₁ ⊗ₜ[ℝ] e₀)

/-- Non-trivial 3-phonon operator coupling all basis vectors into
`(e₀ ⊗ₜ e₀) ⊗ₜ e₀ + (e₁ ⊗ₜ e₀) ⊗ₜ e₂`. -/
private def sampleH₃ : Module.End ℝ ((V3 ⊗[ℝ] V3) ⊗[ℝ] V3) :=
  eval3Sum.smulRight ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ + (e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂)

abbrev MultiState3 := ℝ × V3 × (V3 ⊗[ℝ] V3) × ((V3 ⊗[ℝ] V3) ⊗[ℝ] V3)

private def secFunctional : MultiState3 →ₗ[ℝ] ℝ where
  toFun x := 3 * x.1 + 2 * coordSum x.2.1 + 5 * eval2Sum x.2.2.1 + 7 * eval3Sum x.2.2.2
  map_add' x y := by
    simp [coordSum.map_add, eval2Sum.map_add, eval3Sum.map_add]
    ring
  map_smul' c x := by
    simp [coordSum.map_smul, eval2Sum.map_smul, eval3Sum.map_smul]
    ring

private def coreMultiState : MultiState3 :=
  (1, e₀, e₀ ⊗ₜ[ℝ] e₀, (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀)

private def spuriousMultiState : MultiState3 :=
  (0, e₁, e₁ ⊗ₜ[ℝ] e₀ + e₀ ⊗ₜ[ℝ] e₂,
    (e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ + (e₀ ⊗ₜ[ℝ] e₂) ⊗ₜ[ℝ] e₀ + (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₁)

/-- Non-trivial coupled multi-phonon secular operator with nonzero off-diagonal
quasiparticle-phonon couplings and deliberate spurious Goldstone leakage prior to deflation. -/
private def sampleHsec : Module.End ℝ MultiState3 :=
  secFunctional.smulRight
    (1, e₀ + e₁, e₀ ⊗ₜ[ℝ] e₀ + e₁ ⊗ₜ[ℝ] e₀,
      (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ + (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂)

private lemma secFunctional_core : secFunctional coreMultiState = 17 := by
  simp [secFunctional, coreMultiState, coordSum_e₀, eval2Sum_e₀_e₀, eval3Sum_core]
  norm_num

private lemma secFunctional_spurious : secFunctional spuriousMultiState = 33 := by
  simp [secFunctional, spuriousMultiState, map_add, coordSum_e₁,
    eval2Sum_e₁_e₀, eval2Sum_e₀_e₂, eval3Sum_slot1, eval3Sum_slot2, eval3Sum_slot3]
  norm_num

/-- Acceptance probe for `deflate2`, `deflate3`, `deflatedSecularOp`,
`multiPhonon_secular_eigen_immunity`, and `multiPhonon_secularDeterminant_invariant`
showing preservation of nonzero physical core coupling and total annihilation of
injected spurious Goldstone perturbations. -/
theorem acceptance_fin3_deflated_secular_immunity :
    let S := witnessFin3Split
    let c₂ : V3 ⊗[ℝ] V3 := e₀ ⊗ₜ[ℝ] e₀
    let s₂ : V3 ⊗[ℝ] V3 := e₁ ⊗ₜ[ℝ] e₀ + e₀ ⊗ₜ[ℝ] e₂
    let c₃ : (V3 ⊗[ℝ] V3) ⊗[ℝ] V3 := (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀
    let s₃ : (V3 ⊗[ℝ] V3) ⊗[ℝ] V3 :=
      (e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ + (e₀ ⊗ₜ[ℝ] e₂) ⊗ₜ[ℝ] e₀ + (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₁
    (sampleH₂ s₂ ≠ 0 ∧
      deflate2 S.P_core sampleH₂ c₂ = c₂ ∧
      deflate2 S.P_core sampleH₂ c₂ ≠ 0 ∧
      deflate2 S.P_core sampleH₂ s₂ = 0 ∧
      deflate2 S.P_core sampleH₂ (c₂ + s₂) = c₂) ∧
    (sampleH₃ s₃ ≠ 0 ∧
      deflate3 S.P_core sampleH₃ c₃ = c₃ ∧
      deflate3 S.P_core sampleH₃ c₃ ≠ 0 ∧
      deflate3 S.P_core sampleH₃ s₃ = 0 ∧
      deflate3 S.P_core sampleH₃ (c₃ + s₃) = c₃) ∧
    ((sampleHsec spuriousMultiState).1 = 33 ∧
      P_multi ℝ S coreMultiState = coreMultiState ∧
      P_multi ℝ S spuriousMultiState = 0 ∧
      deflatedSecularOp ℝ S sampleHsec coreMultiState = (17 : ℝ) • coreMultiState ∧
      deflatedSecularOp ℝ S sampleHsec coreMultiState ≠ 0 ∧
      deflatedSecularOp ℝ S sampleHsec spuriousMultiState = 0 ∧
      deflatedSecularOp ℝ S sampleHsec (coreMultiState + spuriousMultiState) =
        (17 : ℝ) • coreMultiState ∧
      (∀ s' : MultiState3, P_multi ℝ S s' = 0 →
        deflatedSecularOp ℝ S sampleHsec (coreMultiState + s') =
          (17 : ℝ) • (coreMultiState + s') → s' = 0)) ∧
    (let V_couple : (V3 ⊗[ℝ] V3) × ((V3 ⊗[ℝ] V3) ⊗[ℝ] V3) →ₗ[ℝ] ℝ :=
      { toFun := fun p => 2 * eval2Sum p.1 + 3 * eval3Sum p.2
        map_add' := fun p q => by simp [map_add]; ring
        map_smul' := fun a p => by simp [map_smul]; ring }
     deflatedCoupling23 S V_couple c₂ c₃ = 5 ∧
     secularDeterminant 4 6 (deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃)) 1 =
       secularDeterminant 4 6 (deflatedCoupling23 S V_couple c₂ c₃) 1 ∧
     secularDeterminant 4 6 (deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃)) 1 = -10) := by
  intro S c₂ s₂ c₃ s₃
  have hP0 : S.P_core e₀ = e₀ := witness_Pcore_e₀
  have hP1 : S.P_core e₁ = 0 := witness_Pcore_e₁
  have hP2 : S.P_core e₂ = 0 := witness_Pcore_e₂
  have hc2 : tensorCore2Of S.P_core c₂ = c₂ := by
    simp [tensorCore2Of, c₂, hP0]
  have hs2 : tensorCore2Of S.P_core s₂ = 0 := by
    simp [tensorCore2Of, s₂, map_add, hP0, hP1, hP2]
  have hc3 : tensorCore3Of S.P_core c₃ = c₃ := by
    simp [tensorCore3Of, tensorCore2Of, c₃, hP0]
  have hs3 : tensorCore3Of S.P_core s₃ = 0 := by
    simp [tensorCore3Of, tensorCore2Of, s₃, map_add, hP0, hP1, hP2]
  have hH2s : sampleH₂ s₂ ≠ 0 := by
    intro h0
    have hev := congrArg eval2Sum h0
    have hval : eval2Sum (sampleH₂ s₂) = 4 := by
      simp [sampleH₂, s₂, map_add, eval2Sum_e₁_e₀, eval2Sum_e₀_e₂, eval2Sum_e₀_e₀]
      norm_num
    rw [hval, map_zero] at hev
    norm_num at hev
  have hH2c : deflate2 S.P_core sampleH₂ c₂ = c₂ := by
    dsimp [deflate2]
    rw [hc2]
    simp [sampleH₂, eval2Sum_e₀_e₀, c₂, tensorCore2Of, map_add, hP0, hP1]
  have hH3s : sampleH₃ s₃ ≠ 0 := by
    intro h0
    have hev := congrArg eval3Sum h0
    have hval_mix : eval3Sum ((e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂) = 1 := by
      rw [eval3Sum, TensorProduct.lift.tmul]
      simp [eval2Sum_e₁_e₀, coordSum_e₂]
    have hval_s3 : eval3Sum s₃ = 3 := by
      simp only [s₃, map_add, eval3Sum_slot1, eval3Sum_slot2, eval3Sum_slot3]
      norm_num
    have hval : eval3Sum (sampleH₃ s₃) = 6 := by
      change eval3Sum (eval3Sum s₃ • ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀ + (e₁ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂)) = 6
      rw [map_smul, hval_s3, map_add, eval3Sum_core, hval_mix, smul_eq_mul]
      norm_num
    rw [hval, map_zero] at hev
    norm_num at hev
  have hH3c : deflate3 S.P_core sampleH₃ c₃ = c₃ := by
    dsimp [deflate3]
    rw [hc3]
    simp [sampleH₃, eval3Sum_core, c₃, tensorCore3Of, tensorCore2Of, map_add, hP0, hP1, hP2]
  have hPcore : P_multi ℝ S coreMultiState = coreMultiState := by
    refine Prod.ext rfl (Prod.ext hP0 (Prod.ext hc2 hc3))
  have hPspur : P_multi ℝ S spuriousMultiState = 0 := by
    refine Prod.ext rfl (Prod.ext hP1 (Prod.ext hs2 hs3))
  have hHsec_spur_1 : (sampleHsec spuriousMultiState).1 = 33 := by
    change secFunctional spuriousMultiState * (1 : ℝ) = 33
    rw [secFunctional_spurious, mul_one]
  have hDefSec_core :
      deflatedSecularOp ℝ S sampleHsec coreMultiState = (17 : ℝ) • coreMultiState := by
    dsimp [deflatedSecularOp]
    rw [hPcore]
    change P_multi ℝ S (secFunctional coreMultiState •
      (1, e₀ + e₁, c₂ + e₁ ⊗ₜ[ℝ] e₀, c₃ + (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂)) = (17 : ℝ) • coreMultiState
    rw [secFunctional_core, map_smul]
    congr 1
    change (1, S.P_core (e₀ + e₁), tensorCore2Of S.P_core (e₀ ⊗ₜ[ℝ] e₀ + e₁ ⊗ₜ[ℝ] e₀),
      tensorCore3Of S.P_core (c₃ + (e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₂)) = coreMultiState
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [coreMultiState, map_add, hP0, hP1]
    · simp [coreMultiState, tensorCore2Of, map_add, hP0, hP1]
    · simp [coreMultiState, tensorCore3Of, tensorCore2Of, c₃, map_add, hP0, hP2]
  have hDefSec_core_ne : deflatedSecularOp ℝ S sampleHsec coreMultiState ≠ 0 := by
    rw [hDefSec_core]
    intro h0
    have h1 := congrArg (fun x : MultiState3 => x.1) h0
    simp [coreMultiState] at h1
  have hDefSec_spur : deflatedSecularOp ℝ S sampleHsec spuriousMultiState = 0 := by
    simp [deflatedSecularOp, LinearMap.comp_apply, hPspur]
  have hDefSec_sum :
      deflatedSecularOp ℝ S sampleHsec (coreMultiState + spuriousMultiState) =
        (17 : ℝ) • coreMultiState := by
    rw [map_add, hDefSec_core, hDefSec_spur, add_zero]
  refine ⟨⟨hH2s, hH2c, by rw [hH2c]; exact tmul2_core_ne_zero,
      deflate2_annihilates_spurious_apply S sampleH₂ hs2,
      by rw [deflate2_spurious_shift_invariant S sampleH₂ c₂ s₂ hs2, hH2c]⟩,
    ⟨hH3s, hH3c, by rw [hH3c]; exact tmul3_core_ne_zero,
      deflate3_annihilates_spurious_apply S sampleH₃ hs3,
      by rw [deflate3_spurious_shift_invariant S sampleH₃ c₃ s₃ hs3, hH3c]⟩,
    ⟨hHsec_spur_1, hPcore, hPspur, hDefSec_core, hDefSec_core_ne, hDefSec_spur, hDefSec_sum,
      fun s' hs' heig =>
        multiPhonon_secular_eigen_immunity ℝ S sampleHsec coreMultiState s' 17
          hPcore hs' (by norm_num) heig⟩,
    ?_⟩
  intro V_couple
  have hVcore : deflatedCoupling23 S V_couple c₂ c₃ = 5 := by
    rw [deflatedCoupling23, hc2, hc3]
    change 2 * eval2Sum (e₀ ⊗ₜ[ℝ] e₀) + 3 * eval3Sum ((e₀ ⊗ₜ[ℝ] e₀) ⊗ₜ[ℝ] e₀) = 5
    rw [eval2Sum_e₀_e₀, eval3Sum_core]
    norm_num
  have hs₂_mem : s₂ ∈ LinearMap.range (tensorSpurious2 S.P_core S.Q_rad) := by
    rw [← S.ker_tensorCore2_eq_range_spurious2]
    exact hs2
  have hs₃_mem : s₃ ∈ LinearMap.range (tensorSpurious3 S.P_core S.Q_rad) := by
    rw [← S.ker_tensorCore3_eq_range_spurious3]
    exact hs3
  have hdet_inv := (multiPhonon_secularDeterminant_invariant S V_couple 4 6 1 1 0
    c₂ c₃ s₂ s₃ hs₂_mem hs₃_mem).1
  have hdet_val : secularDeterminant 4 6 (deflatedCoupling23 S V_couple c₂ c₃) 1 = -10 := by
    rw [hVcore, secularDeterminant]
    norm_num
  exact ⟨hVcore, hdet_inv, hdet_inv.trans hdet_val⟩

end NonTrivialSecularDeflationWitnesses

end ConcreteFin3Witness

end QPMPhononDrazinDeflationAcceptanceTests
end noncomputable section
