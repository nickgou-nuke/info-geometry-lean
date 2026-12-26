/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.HessianCurvatureJordan
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import MathArchetypes
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance Tests: Erlangen Program Orders 0–3 & Singular Boundary

Independent black-box acceptance and regression test suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across:
   - `InfoGeometry.PureMath.ErlangenLogPotentialOrder01` (L1)
   - `InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2` (L2)
   - `InfoGeometry.PureMath.HessianCurvatureJordan` (L3)
   - `InfoGeometry.PureMath.ParabolicBoundaryDrazinLog` (L4)
   - `MathArchetypes`
   confirming zero `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Explicit Trap T16 non-commutativity witnesses (`A * B ≠ B * A`) for every
   `Matrix` carrier (`ℝ` and `ℂ`) exercised in this suite.
3. Concrete non-vacuous acceptance checks across Order 0, Order 1, Order 2,
   Order 3, and the Singular Boundary (`G/P` 5-grading + index-2 Drazin Laurent
   pole + regular core `CFC.log` + logarithmic pole & `4 × 4` witness).
-/

set_option autoImplicit false

noncomputable section

namespace ErlangenProgramOrders0To3Tests

open Filter Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Core
open InfoGeometry.PureMath
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.HessianCurvatureJordan
open InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
open InfoGeometry.PureMath.DrazinCoreCartanBridge

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.ErlangenLogPotentialOrder01
     , `InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
     , `InfoGeometry.PureMath.HessianCurvatureJordan
     , `InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
     , `MathArchetypes
     ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in Erlangen Program L1–L4 + MathArchetypes"
  logInfo m!"ERLANGEN_L1_TO_L4_AUDIT_COUNT: {count}"
  logInfo m!"ERLANGEN_L1_TO_L4_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ` Carriers)
-- ============================================================================

section TrapT16Witnesses

theorem t16_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ErlangenLogPotentialOrder01.mat2_real_noncomm_witness

theorem t16_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ErlangenMetricAndKahlersOrder2.mat2_complex_noncomm_witness

theorem t16_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat3_real_noncomm_witness

theorem t16_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat4_real_noncomm_witness

theorem t16_mat_n_real_noncomm (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A :=
  ErlangenLogPotentialOrder01.mat_n_plus_two_real_noncomm_witness n

theorem t16_mat_n_complex_noncomm (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A :=
  ErlangenMetricAndKahlersOrder2.mat_n_plus_two_complex_noncomm_witness n

theorem t16_mat_block22_real_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat_block22_real_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Shared Concrete Matrix Fixtures
-- ============================================================================

section SharedFixtures

private def spd2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma spd2_mat_symm : spd2Mat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spd2Mat]

private lemma spd2_mat_pos_def : spd2Mat.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos spd2_mat_symm fun x hx => ?_
  have hquad : star x ⬝ᵥ spd2Mat *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, spd2Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private def spd2Witness : SPD 2 where
  mat := spd2Mat
  symm := spd2_mat_symm
  pos := spd2_mat_pos_def

private def gl2Upper : GL (Fin 2) ℝ :=
  ⟨!![2, 1; 0, 1], !![(1 / 2 : ℝ), -(1 / 2); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def symm2UMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
private def symm2VMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma symm2U_isSymm : symm2UMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symm2UMat]

private lemma symm2V_isSymm : symm2VMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symm2VMat]

private def symm2U : SymmMat 2 := ⟨symm2UMat, symm2U_isSymm⟩
private def symm2V : SymmMat 2 := ⟨symm2VMat, symm2V_isSymm⟩

private lemma symm2UMat_ne_zero : symm2UMat ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [symm2UMat] at h00

end SharedFixtures

-- ============================================================================
-- Section 3: Order 0 Acceptance (Cocycle, O(n) vs Krein (1,1), Transitivity)
-- ============================================================================

section Order0Acceptance

theorem order0_cocycle_and_potential_acceptance :
    Matrix.trace (hatPhi spd2Witness) = negLogDetReal spd2Witness ∧
    negLogDetReal (gl2Upper • spd2Witness) =
      negLogDetReal spd2Witness + Multiplicative.toAdd (detCocycle 2 gl2Upper) ∧
    Multiplicative.toAdd (detCocycle 2 (gl2Upper * gl2Upper)) =
      Multiplicative.toAdd (detCocycle 2 gl2Upper) +
        Multiplicative.toAdd (detCocycle 2 gl2Upper) ∧
    hatPhi (spd2Witness.rescale 3 (by norm_num)) =
      hatPhi spd2Witness - Real.log 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    thermalMassieu (symm2UMat + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      thermalMassieu symm2UMat - 2 := by
  refine ⟨trace_hat_phi_eq_neg_log_det spd2Witness,
    neg_log_det_real_congr_cocycle gl2Upper spd2Witness,
    det_cocycle_mul_apply gl2Upper gl2Upper,
    hat_phi_rescale spd2Witness (by norm_num),
    massieu_shift_cocycle symm2UMat symm2U_isSymm 2⟩

theorem order0_stabilizers_and_transitivity_acceptance :
    MulAction.stabilizer (GL (Fin 2) ℝ) (SPD.identity 2) = orthogonalSubgroup 2 ∧
    gl2Upper ∉ orthogonalSubgroup 2 ∧
    IsHomogeneousSpace (GL (Fin 2) ℝ) (SPD 2) ∧
    (∃ g : GL (Fin 2) ℝ, g • SPD.identity 2 = spd2Witness) ∧
    (∀ q : (GL (Fin 2) ℝ) ⧸ orthogonalSubgroup 2,
      spdEquivQuotientOrthogonal 2 (gl2Upper • q) =
        gl2Upper • spdEquivQuotientOrthogonal 2 q) ∧
    (let γ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
     let Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![(5 / 3 : ℝ), 4 / 3; 4 / 3, 5 / 3]
     let Binv : Matrix (Fin 2) (Fin 2) ℝ := !![(5 / 3 : ℝ), -(4 / 3); -(4 / 3), 5 / 3]
     let B : GL (Fin 2) ℝ := ⟨Bmat, Binv,
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bmat, Binv, Matrix.mul_apply, Fin.sum_univ_two],
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bmat, Binv, Matrix.mul_apply, Fin.sum_univ_two]⟩
     ¬ γ₁₁.PosDef ∧ B ∈ kreinStabilizerSubgroup γ₁₁ ∧ B ∉ orthogonalSubgroup 2) ∧
    spdSymmetricConeTwo.homogeneous = spd_is_homogeneous_space := by
  have hgl_not_orth : gl2Upper ∉ orthogonalSubgroup 2 := by
    intro h
    change gl2Upper.val * gl2Upper.valᵀ = 1 at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [gl2Upper, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hkrein := krein_signature_11_witness
  refine ⟨stabilizer_spd_eq_orthogonal, hgl_not_orth, spd_is_homogeneous_space,
    spd_is_homogeneous_space (SPD.identity 2) spd2Witness,
    fun q => spd_equiv_quotient_orthogonal_smul gl2Upper q,
    ⟨hkrein.2.2.1, hkrein.2.2.2.1, hkrein.2.2.2.2⟩,
    rfl⟩

end Order0Acceptance

-- ============================================================================
-- Section 4: Order 1 Acceptance (Koszul 1-Form, Full-Cone BKM Inverse, MC, Duals)
-- ============================================================================

section Order1Acceptance

theorem order1_koszul_and_full_cone_bkm_inverse_acceptance :
    HasFDerivAt negLogDetMat (koszulOneForm spd2Mat) spd2Mat ∧
    fderiv ℝ negLogDetMat spd2Mat symm2UMat = -Matrix.trace (spd2Mat⁻¹ * symm2UMat) ∧
    kuboMoriL (4 • spd2Mat) (resolventInvL (4 • spd2Mat) symm2UMat) = symm2UMat ∧
    resolventInvL (4 • spd2Mat) (kuboMoriL (4 • spd2Mat) symm2VMat) = symm2VMat ∧
    Matrix.trace (resolventInvL (4 • spd2Mat) symm2UMat) =
      Matrix.trace ((4 • spd2Mat)⁻¹ * symm2UMat) ∧
    HasFDerivAt
      (fun Y : SymmMatrix 2 => -(⟨CFC.log Y.1, IsSelfAdjoint.log⟩ : SymmMatrix 2))
      (-symmResolventInvLCLM (spd2Witness.rescale 4 (by norm_num)).pos)
      ⟨(spd2Witness.rescale 4 (by norm_num)).mat, (spd2Witness.rescale 4 (by norm_num)).symm⟩ := by
  have h4pos : (4 • spd2Mat).PosDef := spd2_mat_pos_def.smul (by norm_num)
  exact ⟨has_fderiv_at_neg_log_det_real spd2_mat_pos_def,
    fderiv_neg_log_det_real_apply spd2_mat_pos_def symm2UMat,
    kubo_mori_l_comp_resolvent_inv_l h4pos symm2UMat,
    resolvent_inv_l_comp_kubo_mori_l h4pos symm2VMat,
    trace_resolvent_inv_l_eq h4pos symm2UMat,
    has_fderiv_at_neg_cfc_log_symm_matrix (spd2Witness.rescale 4 (by norm_num))⟩

theorem order1_mc_pullback_and_duals_acceptance :
    mcSolderForm (gl2Upper.val * gl2Upper.valᵀ) (symm2UMat * gl2Upper.valᵀ + gl2Upper.val * symm2UMatᵀ) =
      gl2Upper.invᵀ * (gl2Upper.inv * symm2UMat + (gl2Upper.inv * symm2UMat)ᵀ) * gl2Upper.valᵀ ∧
    Matrix.trace (mcSolderForm (gl2Upper.val * gl2Upper.valᵀ)
        (symm2UMat * gl2Upper.valᵀ + gl2Upper.val * symm2UMatᵀ)) =
      2 * Matrix.trace (gl2Upper.inv * symm2UMat) ∧
    -(souriauDualMap spd2Witness)⁻¹ = spd2Witness.mat ∧
    souriauDualMap (gl2Upper • spd2Witness) =
      gl2Upper.invᵀ * souriauDualMap spd2Witness * gl2Upper.inv ∧
    negLogDetReal spd2Witness + souriauDualPotential (souriauDualMap spd2Witness) =
      Matrix.trace (spd2Witness.mat * souriauDualMap spd2Witness) ∧
    (gibbsDualMap symm2UMat).PosDef ∧
    Matrix.trace (gibbsDualMap symm2UMat) = 1 ∧
    fderiv ℝ thermalMassieu symm2UMat symm2VMat =
      -Matrix.trace (gibbsDualMap symm2UMat * symm2VMat) := by
  have hg := gibbs_dual_map_pos_def_and_trace symm2UMat symm2U_isSymm
  exact ⟨mc_solder_gram_pullback gl2Upper symm2UMat,
    mc_solder_gram_pullback_trace gl2Upper symm2UMat,
    souriau_dual_map_involution spd2Witness,
    souriau_dual_map_coadjoint_equivariant gl2Upper spd2Witness,
    souriau_legendre_contact spd2Witness,
    hg.1, hg.2,
    fderiv_thermal_massieu_apply symm2UMat symm2U_isSymm symm2VMat⟩

end Order1Acceptance

-- ============================================================================
-- Section 5: Order 2 Acceptance (Dikin 2nd Derivative, BKM, Triad & Tomita)
-- ============================================================================

section Order2Acceptance

private def diagPos2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 5]

private lemma diagPos2_pos_def : diagPos2.PosDef := by
  have hsymm : diagPos2.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagPos2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : star x ⬝ᵥ diagPos2 *ᵥ x = 2 * x 0 ^ 2 + 5 * x 1 ^ 2 := by
    simp only [star_trivial, diagPos2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 1)]
  · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0)]

private def diagSPD2 : SPD 2 where
  mat := diagPos2
  symm := diagPos2_pos_def.isHermitian
  pos := diagPos2_pos_def

private lemma diagPos2_comm_symm2U : Commute diagPos2 symm2UMat := by
  change diagPos2 * symm2UMat = symm2UMat * diagPos2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagPos2, symm2UMat, Matrix.mul_apply, Fin.sum_univ_two]

private def herm2Pos : Matrix (Fin 2) (Fin 2) ℂ := ofRealMat spd2Mat

private lemma herm2Pos_strictly_pos : IsStrictlyPositive herm2Pos :=
  Matrix.isStrictlyPositive_iff_posDef.mpr (of_real_mat_pos_def spd2Witness)

theorem order2_dikin_and_bkm_acceptance :
    HasFDerivAt (fderiv ℝ negLogDetMat) (dikinHessianCLM spd2Mat) spd2Mat ∧
    dikinMetric (gl2Upper • spd2Witness) (congruenceAction gl2Upper.val symm2UMat)
        (congruenceAction gl2Upper.val symm2VMat) =
      dikinMetric spd2Witness symm2UMat symm2VMat ∧
    0 < dikinMetric spd2Witness symm2U.1 symm2U.1 ∧
    bkmMetricResolvent (4 • spd2Mat) symm2UMat symm2VMat =
      bkmMetricResolvent (4 • spd2Mat) symm2VMat symm2UMat ∧
    0 < bkmMetricResolvent (4 • spd2Mat) symm2UMat symm2UMat ∧
    0 < complexBkmMetric herm2Pos (ofRealMat symm2UMat) (ofRealMat symm2UMat) ∧
    bkmMetricResolvent diagSPD2.mat symm2UMat symm2VMat =
      dikinMetric diagSPD2 (diagSPD2.mat * symm2UMat) symm2VMat := by
  have h4pos : (4 • spd2Mat).PosDef := spd2_mat_pos_def.smul (by norm_num)
  have hofReal_ne : ofRealMat symm2UMat ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [ofRealMat, symm2UMat] at h00
  have hcol := bkm_metric_collapse_dikin_of_commute diagSPD2 symm2UMat symm2VMat
    symm2U_isSymm (Or.inl diagPos2_comm_symm2U)
  exact ⟨has_fderiv_at_grad_neg_log_det_real spd2_mat_pos_def,
    dikin_metric_gl_congr_invariant gl2Upper spd2Witness symm2UMat symm2VMat,
    dikin_metric_pos spd2Witness symm2U (by simpa [symm2U] using symm2UMat_ne_zero),
    bkm_metric_resolvent_symm h4pos symm2UMat symm2VMat,
    bkm_metric_resolvent_pos h4pos symm2UMat_ne_zero,
    complex_bkm_metric_pos herm2Pos_strictly_pos hofReal_ne,
    hcol.1⟩

theorem order2_triad_and_tomita_acceptance :
    let ξ : SymmMat 2 × SymmMat 2 := (symm2U, symm2V)
    let η : SymmMat 2 × SymmMat 2 := (symm2V, symm2U)
    coneParaK 2 (coneParaK 2 ξ) = ξ ∧
    coneKahlerJ 2 (coneKahlerJ 2 ξ) = -ξ ∧
    coneParaK 2 (coneKahlerJ 2 ξ) + coneKahlerJ 2 (coneParaK 2 ξ) = 0 ∧
    dikinKahlerMetric spd2Witness (coneKahlerJ 2 ξ) η = dikinSymp spd2Witness ξ η ∧
    dikinParaMetric spd2Witness (coneParaK 2 ξ) η = dikinSymp spd2Witness ξ η ∧
    bkmKahlerMetric (4 • spd2Mat) (coneKahlerJ 2 ξ) η = bkmSymp (4 • spd2Mat) ξ η ∧
    kksCoadjointForm spd2Mat symm2UMat symm2VMat =
      -kksCoadjointForm spd2Mat symm2VMat symm2UMat ∧
    tomitaDeltaReal spd2Mat (resolventInvL spd2Mat symm2UMat) =
      resolventInvL spd2Mat (tomitaDeltaReal spd2Mat symm2UMat) ∧
    tomitaJComplex (tomitaDeltaComplex herm2Pos (tomitaJComplex (ofRealMat symm2UMat))) =
      tomitaDeltaComplex herm2Pos⁻¹ (ofRealMat symm2UMat) ∧
    Matrix.trace (herm2Pos * modularAutomorphismComplex herm2Pos 1 (ofRealMat symm2UMat)) =
      Matrix.trace (herm2Pos * ofRealMat symm2UMat) := by
  have h4pos : (4 • spd2Mat).PosDef := spd2_mat_pos_def.smul (by norm_num)
  have hdikin := dikin_kahler_para_kahler_triad spd2Witness (symm2U, symm2V) (symm2V, symm2U)
  have hbkm := bkm_kahler_para_kahler_triad h4pos (symm2U, symm2V) (symm2V, symm2U)
  have htom_r := tomita_commutes_with_resolvent_and_kubo_mori_real spd2_mat_pos_def symm2UMat
  have htom_c := tomita_delta_intertwining_and_self_adjoint herm2Pos_strictly_pos
    (ofRealMat symm2UMat) (ofRealMat symm2VMat)
  have hmod_c := modular_automorphism_complex_laws herm2Pos_strictly_pos 1 1
    (ofRealMat symm2UMat) (ofRealMat symm2VMat)
  exact ⟨cone_para_k_sq (symm2U, symm2V),
    cone_kahler_j_sq (symm2U, symm2V),
    cone_para_k_comp_kahler_j (symm2U, symm2V),
    hdikin.2.1, hdikin.2.2.1, hbkm.2.1,
    kks_coadjoint_form_skew spd2Mat symm2UMat symm2VMat,
    htom_r.1, htom_c.1, hmod_c.2.2.2.2⟩

end Order2Acceptance

-- ============================================================================
-- Section 6: Order 3 Acceptance (Skewness, Dual Flatness, Cartan, K ≤ 0)
-- ============================================================================

section Order3Acceptance

theorem order3_hessian_curvature_acceptance :
    HasDerivAt (fun t : ℝ => Matrix.trace ((spd2Mat + t • symm2UMat)⁻¹ * symm2VMat *
        (spd2Mat + t • symm2UMat)⁻¹ * symm2UMat))
      (skewnessTensor spd2Witness symm2UMat symm2VMat symm2UMat) 0 ∧
    skewnessTensor spd2Witness symm2UMat symm2VMat symm2UMat =
      skewnessTensor spd2Witness symm2VMat symm2UMat symm2UMat ∧
    coneHessianMetric 1 spd2Witness (tTensor (spdInvSymm spd2Witness) symm2U symm2V).1 symm2U.1 =
      skewnessTensor spd2Witness symm2U.1 symm2V.1 symm2U.1 ∧
    (spdDualConnectionManifold spd2Witness).nabla_m symm2U symm2V =
      tTensor (spdInvSymm spd2Witness) symm2U symm2V ∧
    alphaRiemannCurvature (-1) spd2Witness symm2U symm2V = 0 ∧
    MathArchetypes.HessianCurvatureJordan.riemannCurvature spd2Witness symm2U symm2V symm2U =
      (-1 / 4 : ℝ) • cartanTriple (spdInvSymm spd2Witness) symm2U symm2V symm2U ∧
    riemannCurvature spd2Witness symm2U symm2V symm2U +
      riemannCurvature spd2Witness symm2V symm2U symm2U +
      riemannCurvature spd2Witness symm2U symm2U symm2V = 0 ∧
    riemannCurvature (glCongrSPD gl2Upper spd2Witness)
        (glCongrSymm gl2Upper symm2U) (glCongrSymm gl2Upper symm2V)
        (glCongrSymm gl2Upper symm2V) =
      glCongrSymm gl2Upper (riemannCurvature spd2Witness symm2U symm2V symm2V) ∧
    coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) symm2U symm2V symm2V).1 symm2U.1 =
      -(1 / 4 : ℝ) * frobeniusNormSq (symm2U.1 * symm2V.1 - symm2V.1 * symm2U.1) ∧
    coneHessianMetric 1 spd2Witness
        (riemannCurvature spd2Witness symm2U symm2V symm2V).1 symm2U.1 ≤ 0 ∧
    (∃ U V : SymmMat 2, U.1 * V.1 ≠ V.1 * U.1 ∧
      coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) U V V).1 U.1 = -2 ∧
      coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) U V V).1 U.1 < 0) :=
  ⟨has_deriv_at_dikin_metric_spd spd2Witness symm2UMat symm2VMat symm2UMat,
    skewness_tensor_symm_12 spd2Witness symm2UMat symm2VMat symm2UMat,
    dikin_metric_t_tensor_eq_skewness spd2Witness symm2U symm2V symm2U,
    rfl,
    nabla_minus_one_flat spd2Witness symm2U symm2V,
    riemann_curvature_eq_cartan_triple spd2Witness symm2U symm2V symm2U,
    first_bianchi_identity spd2Witness symm2U symm2V symm2U,
    riemann_curvature_gl_congr_equivariant gl2Upper spd2Witness symm2U symm2V symm2V,
    sectional_curvature_at_identity_frobenius symm2U symm2V,
    sectional_curvature_spd_nonpos spd2Witness symm2U symm2V,
    sectional_curvature_strict_neg_witness_mat2⟩

end Order3Acceptance

-- ============================================================================
-- Section 7: Singular Boundary Acceptance (`G/P`, Drazin Laurent, Core Log, 4x4)
-- ============================================================================

section SingularBoundaryAcceptance

private def tripFrame3 : InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
    (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem singular_boundary_parabolic_acceptance :
    IsHomogeneousSpace (Matrix (Fin 3) (Fin 3) ℝ)ˣ
      ((Matrix (Fin 3) (Fin 3) ℝ)ˣ ⧸ parabolicSubgroup tripFrame3) ∧
    (∀ N ∈ parabolicNilradical tripFrame3, N ^ 3 = 0) ∧
    (let N₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
     let N₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
     N₁ ∈ parabolicNilradical tripFrame3 ∧
     N₂ ∈ parabolicNilradical tripFrame3 ∧
     N₁ * N₂ ≠ N₂ * N₁) := by
  have hgp := parabolic_quotient_is_homogeneous_space tripFrame3
  have hw := mat3_parabolic_noncomm_witness
  exact ⟨hgp.1, fun _ hN => parabolic_nilradical_pow_three_eq_zero tripFrame3 hN,
    ⟨hw.1, hw.2.1, hw.2.2.2⟩⟩

theorem singular_boundary_drazin_log_mat4_acceptance :
    let P_core := drazinCoreProj mat4WitnessM mat4WitnessMD
    let Q_rad := drazinRadProj mat4WitnessM mat4WitnessMD
    let N_rad := drazinRadNilp mat4WitnessM mat4WitnessMD
    N_rad * N_rad = 0 ∧
    Q_rad * logCore mat4WitnessM mat4WitnessMD = 0 ∧
    logCore mat4WitnessM mat4WitnessMD * Q_rad = 0 ∧
    Ring.inverse (mat4WitnessM + (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      (1 + (2 : ℝ))⁻¹ • P_core + (2 : ℝ)⁻¹ • Q_rad - ((2 : ℝ) ^ 2)⁻¹ • N_rad ∧
    NormedSpace.exp (logReg mat4WitnessM mat4WitnessMD (1 / 2 : ℝ)) =
      mat4WitnessM + (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    Matrix.det (mat4WitnessM + (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      (1 + (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 ∧
    Tendsto (fun ε : ℝ => Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
      (𝓝[>] 0) (nhds 0) ∧
    Tendsto (fun ε : ℝ => -Real.log (Matrix.det (mat4WitnessM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ))))
      (𝓝[>] 0) atTop := by
  have h4 := mat4_witness_boundary_drazin_log_pole
  have hP_sa : IsSelfAdjoint (drazinCoreProj mat4WitnessM mat4WitnessMD) := by
    have hP_eq : drazinCoreProj mat4WitnessM mat4WitnessMD = mat4WitnessMD := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [drazinCoreProj, InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection,
          mat4WitnessM, mat4WitnessMD]
    rw [hP_eq]
    change star mat4WitnessMD = mat4WitnessMD
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, mat4WitnessMD]
  have hpos : IsStrictlyPositive (drazinCorePart mat4WitnessM mat4WitnessMD +
      drazinRadProj mat4WitnessM mat4WitnessMD) := by
    rw [h4.2.1]; exact isStrictlyPositive_one
  have hcore := log_core_zero_leakage_and_exp_recovery mat4_witness_is_drazin hP_sa hpos
  have hreg := h4.2.2.2.2.1 (1 / 2 : ℝ) (by norm_num)
  exact ⟨h4.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
    h4.2.2.2.1 2 (by norm_num) (by norm_num),
    hreg.2.1, hreg.2.2, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2⟩

theorem singular_boundary_block_pole_acceptance :
    let C : Matrix (Fin 2) (Fin 2) ℝ := spd2Mat
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    Matrix.det (Matrix.fromBlocks C 0 0 N + (1 / 2 : ℝ) •
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) =
      Matrix.det (C + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (1 / 2 : ℝ) ^ 2 ∧
    Tendsto (fun ε : ℝ => -Real.log (Matrix.det (Matrix.fromBlocks C 0 0 N +
        ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))))
      (𝓝[>] 0) atTop := by
  have hN2 : (!![(0 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hblk := block_determinant_boundary_pole (k := 2) (m := 2) (by decide) spd2Mat !![0, 1; 0, 0] hN2
  exact ⟨hblk.1 (1 / 2 : ℝ) (by norm_num), (hblk.2.2 spd2_mat_pos_def).2⟩

end SingularBoundaryAcceptance

-- ============================================================================
-- Section 8: `#print axioms` Spot Checks Across L1–L4 & Acceptance Theorems
-- ============================================================================

-- Order 0 & 1 (L1)
#print axioms ErlangenLogPotentialOrder01.neg_log_det_real_congr_cocycle
#print axioms ErlangenLogPotentialOrder01.stabilizer_spd_eq_orthogonal
#print axioms ErlangenLogPotentialOrder01.stabilizer_krein_eq_indefinite_unitary
#print axioms ErlangenLogPotentialOrder01.spd_is_homogeneous_space
#print axioms ErlangenLogPotentialOrder01.kubo_mori_l_comp_resolvent_inv_l
#print axioms ErlangenLogPotentialOrder01.resolvent_inv_l_comp_kubo_mori_l
#print axioms ErlangenLogPotentialOrder01.has_fderiv_at_neg_rescaled_log_all_pos_def
#print axioms ErlangenLogPotentialOrder01.mc_solder_gram_pullback
#print axioms ErlangenLogPotentialOrder01.souriau_legendre_contact
#print axioms order0_cocycle_and_potential_acceptance
#print axioms order0_stabilizers_and_transitivity_acceptance
#print axioms order1_koszul_and_full_cone_bkm_inverse_acceptance
#print axioms order1_mc_pullback_and_duals_acceptance

-- Order 2 (L2)
#print axioms ErlangenMetricAndKahlersOrder2.has_fderiv_at_grad_neg_log_det_real
#print axioms ErlangenMetricAndKahlersOrder2.dikin_metric_gl_congr_invariant
#print axioms ErlangenMetricAndKahlersOrder2.bkm_metric_resolvent_pos
#print axioms ErlangenMetricAndKahlersOrder2.bkm_metric_collapse_dikin_of_commute
#print axioms ErlangenMetricAndKahlersOrder2.dikin_kahler_para_kahler_triad
#print axioms ErlangenMetricAndKahlersOrder2.tomita_commutes_with_resolvent_and_kubo_mori_real
#print axioms order2_dikin_and_bkm_acceptance
#print axioms order2_triad_and_tomita_acceptance

-- Order 3 (L3 + MathArchetypes.HessianCurvatureJordan)
#print axioms HessianCurvatureJordan.skewness_tensor_totally_symmetric
#print axioms HessianCurvatureJordan.has_deriv_at_dikin_metric_spd
#print axioms HessianCurvatureJordan.levi_civita_curvature_eq_shima_koszul
#print axioms HessianCurvatureJordan.riemann_curvature_eq_cartan_triple
#print axioms HessianCurvatureJordan.first_bianchi_identity
#print axioms HessianCurvatureJordan.riemann_curvature_gl_congr_equivariant
#print axioms HessianCurvatureJordan.sectional_curvature_spd_nonpos
#print axioms MathArchetypes.HessianCurvatureJordan.sectional_curvature_strict_neg_witness_mat2
#print axioms order3_hessian_curvature_acceptance

-- Singular Boundary (L4)
#print axioms ParabolicBoundaryDrazinLog.parabolic_quotient_is_homogeneous_space
#print axioms ParabolicBoundaryDrazinLog.drazin_index2_resolvent_pole_isolation
#print axioms ParabolicBoundaryDrazinLog.log_core_zero_leakage_and_exp_recovery
#print axioms ParabolicBoundaryDrazinLog.log_reg_pole_asymptotic
#print axioms ParabolicBoundaryDrazinLog.mat4_witness_boundary_drazin_log_pole
#print axioms singular_boundary_parabolic_acceptance
#print axioms singular_boundary_drazin_log_mat4_acceptance
#print axioms singular_boundary_block_pole_acceptance

end ErlangenProgramOrders0To3Tests

end noncomputable section
