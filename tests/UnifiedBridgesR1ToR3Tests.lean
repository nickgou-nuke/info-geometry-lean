/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
import InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
import InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import InfoGeometry.Nuclear.EmergentCollectiveGeometry
import InfoGeometry.Nuclear.ChiralDrazin
import InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge
import InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge
import InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic

/-!
# Black-Box Acceptance Tests: Unified Bridges R1–R3

Independent black-box acceptance suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across all 9 R1–R3 modules
   (6 existing verified modules + 3 new unified bridge modules), confirming zero
   `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Trap T16 non-commutativity witnesses across `ℝ`, `ℂ`, `ℚ`, and `ℤ` matrix carriers.
3. Black-box behavioral checks and cross-module bridges across:
   - R1: Mostafazadeh–Krein bridge on the Langer–Drazin core (`Q_rad` decoupling,
     coupled Newton–Schulz whitening, positive core metric `η_+`, Hilbert similarity,
     Souriau radical pairing, and bare-`H_core` failure).
   - R2: Structure-constant vielbeins, universal `ad_β(β) = 0` singularity trap,
     3D solvable cone `b_+(2)`, `sl(3)` Cartan cone on `n_+`, `Sym^+(2)` Jordan
     quadratic representation `P_β`, `vielbeinMetric` Euler laws, `S₃`-symmetric
     `amariTensor`, and `[E_a, E_b] ≠ 0` curvature non-commutativity.
   - R3: Unified Pauli–Dikin generating potential `Φ(R) = -ln det[R(I - R)]`
     Orders 0–3, Andreev equator `(1/2) I` global minimum/criticality/skewness vanishing,
     off-equator nonzero skewness, non-commuting operator Fréchet separation, and
     both pure-state horizons `R → 0⁺`, `R → 1⁻`.
4. Explicit `#print axioms` audit on key exported R1–R3 theorems.
-/

set_option autoImplicit false

noncomputable section

namespace UnifiedBridgesR1ToR3Tests

open Filter Matrix
open scoped BigOperators MatrixOrder Topology

open InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
open InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
open InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.WeylDikinAnomalyClock
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.Nuclear.EmergentCollectiveGeometry
open InfoGeometry.Nuclear.ChiralDrazin
open InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge
open InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge
open InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric
     , `InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
     , `InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
     , `InfoGeometry.PureMath.GradedKillingRadicalPairing
     , `InfoGeometry.Nuclear.EmergentCollectiveGeometry
     , `InfoGeometry.Nuclear.ChiralDrazin
     , `InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge
     , `InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge
     , `InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3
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
      throwError "Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in R1–R3 target modules"
  logInfo m!"UNIFIED_R1_R3_AUDIT_COUNT: {count}"
  logInfo m!"UNIFIED_R1_R3_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_mat2_real : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  _root_.InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.mat2_real_noncomm_witness

theorem t16_mat3_real : ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.mat3_real_noncomm_witness

theorem t16_mat4_real : ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  _root_.InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.mat4_real_noncomm_witness

theorem t16_mat4_complex : ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  _root_.InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.mat4_complex_noncomm

theorem t16_mat4_rat : mat4QE01 * mat4QE10 ≠ mat4QE10 * mat4QE01 :=
  _root_.InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.mat4_rat_noncomm

theorem t16_mat5_int : ∃ A B : Matrix (Fin 5) (Fin 5) ℤ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.GradedKillingRadicalPairing.mat5_int_noncomm

theorem t16_mat6_rat : ∃ A B : Matrix (Fin 6) (Fin 6) ℚ, A * B ≠ B * A :=
  ⟨mat6QE01, mat6QE10, _root_.InfoGeometry.Nuclear.ChiralDrazin.mat6q_e01_e10_noncomm⟩

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1 Acceptance Checks (Mostafazadeh–Krein on Langer–Drazin Core)
-- ============================================================================

section R1Acceptance

theorem r1_complex_4x4_bridge_acceptance :
    let B := witnessBridge4
    B.η * B.matH ≠ B.matH * B.η ∧
    B.pCoreᴴ ≠ B.pCore ∧
    B.qRad ≠ 0 ∧
    B.nRad ≠ 0 ∧
    B.nRad * B.nRad = 0 ∧
    B.opC * B.opC = B.pCore ∧
    B.opC * B.qRad = 0 ∧
    B.qRad * B.opC = 0 ∧
    B.etaPlus = B.hCore * B.B_D_sqrt ∧
    B.etaPlusᴴ = B.etaPlus ∧
    B.etaPlus * B.qRad = 0 ∧
    B.qRadᴴ * B.etaPlus = 0 ∧
    B.etaPlus * B.mCore = B.mCoreᴴ * B.etaPlus ∧
    (B.W * B.mCore * B.W_D)ᴴ = B.W * B.mCore * B.W_D ∧
    B.mCore * B.mCore ≠ B.pCore ∧
    ¬ ∃ H_inv : Matrix (Fin 4) (Fin 4) ℂ, H_inv * B.hCore = 1 := by
  intro B
  have hw := mostafazadeh_core_witness_4x4
  have hdec := B.mostafazadeh_core_c_involution_and_decoupling
  have hsim := B.mostafazadeh_hilbert_similarity
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
    hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.2.2,
    hsim.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩

private lemma r1_core_positivity_and_whitening_of_bridge {n : ℕ}
    (B : MostafazadehCoreDrazinBridge n) :
    (∀ v : Fin n → ℂ, B.pCore *ᵥ v = v → v ≠ 0 →
      0 < (star v ⬝ᵥ (B.etaPlus *ᵥ v)).re) ∧
    (∀ m : ℕ,
      let s := InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution.whitenSeq
        B.pCore B.bCore B.B_D_sqrt m
      s.Y * B.qRad = 0 ∧ B.qRad * s.Y = 0 ∧
      s.Z * B.qRad = 0 ∧ B.qRad * s.Z = 0) := by
  refine ⟨B.eta_plus_core_strict_pos, fun m => ?_⟩
  rcases B.coupled_whiten_core_and_kernel_decoupling m with
    ⟨_, _, _, _, h1, h2, h3, h4, _⟩
  exact ⟨h1, h2, h3, h4⟩

theorem r1_complex_4x4_core_positivity_and_whitening :
    (∀ v : Fin 4 → ℂ, witnessBridge4.pCore *ᵥ v = v → v ≠ 0 →
      0 < (star v ⬝ᵥ (witnessBridge4.etaPlus *ᵥ v)).re) ∧
    (∀ m : ℕ,
      let s := InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution.whitenSeq
        witnessBridge4.pCore witnessBridge4.bCore witnessBridge4.B_D_sqrt m
      s.Y * witnessBridge4.qRad = 0 ∧ witnessBridge4.qRad * s.Y = 0 ∧
      s.Z * witnessBridge4.qRad = 0 ∧ witnessBridge4.qRad * s.Z = 0) :=
  r1_core_positivity_and_whitening_of_bridge witnessBridge4

theorem r1_real_bare_h_core_obstruction_acceptance :
    ∃ (P R P_core : Matrix (Fin 4) (Fin 4) ℝ),
      let M := P * (R.transpose * R)
      let M_core := P_core * M
      let H_core := P * M_core
      let N_rad := M * (1 - P_core)
      P * P = 1 ∧
      M_core * M_core = (4 : ℝ) • P_core ∧
      N_rad ≠ 0 ∧
      N_rad * N_rad = 0 ∧
      M_core * M_core ≠ P_core ∧
      ¬ ∃ H_inv : Matrix (Fin 4) (Fin 4) ℝ, H_inv * H_core = 1 := by
  obtain ⟨P, R, P_core, hP2, _, _, _, hMc2, hNne, hN2, hne, hnoinv⟩ :=
    bare_h_core_fails_involution_and_metric
  exact ⟨P, R, P_core, hP2, hMc2, hNne, hN2, hne, hnoinv⟩

theorem r1_chiral_elliptic_core_acceptance :
    (ellipticCoreDrazin2 (3 : ℚ) (by norm_num)).coreProj = LinearMap.id ∧
    (ellipticCoreDrazin2 (3 : ℚ) (by norm_num)).radNilp = 0 :=
  elliptic_core_full_rank 3 (by norm_num)

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Acceptance Checks (Vielbeins, Cones, Metric & Curvature)
-- ============================================================================

section R2Acceptance

theorem r2_adjoint_trap_acceptance :
    (adMat su2StructureConstants ![1, 0, 0] *ᵥ ![1, 0, 0] = 0 ∧
      Matrix.det (adMat su2StructureConstants ![1, 0, 0]) = 0) ∧
    (adMat sl2StructureConstants ![1, 0, 0] *ᵥ ![1, 0, 0] = 0 ∧
      Matrix.det (adMat sl2StructureConstants ![1, 0, 0]) = 0) ∧
    (adMat b2LieStructureConstants ![1, 2, 1] *ᵥ ![1, 2, 1] = 0 ∧
      ¬ ∃ A_inv : Matrix (Fin 3) (Fin 3) ℝ, A_inv * adMat b2LieStructureConstants ![1, 2, 1] = 1) :=
  ⟨⟨su2_ad_mat_singular_witness.1, su2_ad_mat_singular_witness.2.1⟩,
   ⟨sl2_ad_mat_singular_witness.1, sl2_ad_mat_singular_witness.2.1⟩,
   b2_lie_ad_mat_singular_witness⟩

theorem r2_solvable_b2_cone_acceptance :
    let β : Fin 3 → ℝ := ![2, 3, 1]
    0 < Matrix.det (solvB2Pencil β) ∧
    Matrix.det (solvB2Pencil β) = 12 ∧
    ∑ a : Fin 3, β a • solvB2Vielbein β a = 1 ∧
    (∀ b : Fin 3, ∑ a : Fin 3, β a * vielbeinMetric (solvB2Vielbein β) a b =
      (solvB2Vielbein β b).trace) ∧
    ∑ a : Fin 3, ∑ b : Fin 3, β a * β b * vielbeinMetric (solvB2Vielbein β) a b = 3 ∧
    (∀ a b c : Fin 3,
      amariTensor (solvB2Vielbein β) a b c = amariTensor (solvB2Vielbein β) b a c ∧
      amariTensor (solvB2Vielbein β) a b c = amariTensor (solvB2Vielbein β) a c b ∧
      ∑ k : Fin 3, β k * amariTensor (solvB2Vielbein β) a b k =
        -2 * vielbeinMetric (solvB2Vielbein β) a b) ∧
    amariTensor (solvB2Vielbein β) 0 0 0 ≠ 0 ∧
    solvB2Vielbein β 0 * solvB2Vielbein β 2 ≠ solvB2Vielbein β 2 * solvB2Vielbein β 0 := by
  intro β
  have h0 : (0 : ℝ) < β 0 := by norm_num [β]
  have h1 : (0 : ℝ) < β 1 := by norm_num [β]
  have h0ne : β 0 ≠ 0 := h0.ne'
  have h1ne : β 1 ≠ 0 := h1.ne'
  have hdet_eq : Matrix.det (solvB2Pencil β) = 12 := by
    rw [solv_b2_pencil_det]
    norm_num [β]
  have hmet := solv_b2_vielbein_metric_euler β h0ne h1ne
  exact ⟨solv_b2_cone_det_pos β h0 h1, hdet_eq, solv_b2_vielbein_euler β h0ne h1ne,
    hmet.1, hmet.2, fun a b c => solv_b2_amari_symm_and_euler β h0ne h1ne a b c,
    (solv_b2_amari_nonzero β h0ne).2, solv_b2_curvature_noncomm β h0ne⟩

theorem r2_sl3_cartan_nilradical_acceptance :
    let β : Fin 2 → ℝ := ![2, 3]
    (sl3CartanDiag β).trace = 0 ∧
    (¬ ∃ c : Fin 3 → ℝ, sl3CartanDiag β = ∑ k : Fin 3, c k • sl3NilradicalBasis k) ∧
    0 < Matrix.det (sl3NilAd β) ∧
    Matrix.det (sl3NilAd β) = 30 ∧
    ∑ a : Fin 2, β a • sl3CartanVielbein β a = 1 ∧
    ∑ a : Fin 2, ∑ b : Fin 2, β a * β b * vielbeinMetric (sl3CartanVielbein β) a b = 3 := by
  intro β
  have hβne : β ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [β] at h0
  have h0 : (0 : ℝ) < β 0 := by norm_num [β]
  have h1 : (0 : ℝ) < β 1 := by norm_num [β]
  have h01 : β 0 + β 1 ≠ 0 := by norm_num [β]
  have hdet_eq : Matrix.det (sl3NilAd β) = 30 := by
    rw [sl3_nil_ad_det]
    norm_num [β]
  exact ⟨sl3_cartan_trace_zero β, sl3_cartan_not_in_nilradical β hβne,
    sl3_nil_ad_chamber_det_pos β h0 h1, hdet_eq,
    sl3_cartan_vielbein_euler β h0.ne' h1.ne' h01,
    sl3_cartan_vielbein_quad_contract β h0.ne' h1.ne' h01⟩

theorem r2_sym2_jordan_cone_acceptance :
    Matrix.det (sym2QuadRep 2 2 1) = 27 ∧
    Matrix.det (sym2LeftRep 2 2 1) = 6 ∧
    sym2WitnessMat.PosDef ∧
    ∑ a : Fin 3, sym2WitnessBeta a • sym2WitnessVielbein a = 1 ∧
    ∑ a : Fin 3, ∑ b : Fin 3, sym2WitnessBeta a * sym2WitnessBeta b *
      vielbeinMetric sym2WitnessVielbein a b = 3 ∧
    amariTensor sym2WitnessVielbein 0 0 2 = 16 / 27 ∧
    sym2WitnessVielbein 0 * sym2WitnessVielbein 2 ≠
      sym2WitnessVielbein 2 * sym2WitnessVielbein 0 := by
  have hdetP : Matrix.det (sym2QuadRep 2 2 1) = 27 := by
    rw [sym2_quad_rep_det]; norm_num
  have hdetL : Matrix.det (sym2LeftRep 2 2 1) = 6 := by
    rw [sym2_left_rep_det]; norm_num
  exact ⟨hdetP, hdetL, sym2_witness_mat_pos_def.1, sym2_witness_vielbein_euler,
    sym2_witness_vielbein_metric_euler.2, sym2_witness_amari_symm_and_euler.2.2.1,
    sym2_witness_curvature_noncomm⟩

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Acceptance Checks (`Φ(R) = -ln det[R(I - R)]` Orders 0–3)
-- ============================================================================

section R3Acceptance

theorem r3_order0_equator_and_horizons_acceptance (n : ℕ) [NeZero n] :
    IsPauliInterior ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 2 * (n : ℝ) * Real.log 2 ∧
    (∀ R : Matrix (Fin n) (Fin n) ℝ, IsPauliInterior R →
      pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ pauliPhiMat R ∧
      (pauliPhiMat R = pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
        R = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      pauliPhiMat R = negLogDetMat R + negLogDetMat (1 - R) ∧
      pauliPhiMat (1 - R) = pauliPhiMat R) ∧
    (∀ R : Matrix (Fin n) (Fin n) ℝ, R * R = R → Matrix.det (R * (1 - R)) = 0) ∧
    Filter.Tendsto (fun t : ℝ => pauliPhiMat (t • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (𝓝[>] 0) Filter.atTop ∧
    Filter.Tendsto (fun t : ℝ => pauliPhiMat (t • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (𝓝[<] 1) Filter.atTop := by
  refine ⟨is_pauli_interior_andreev_equator n, pauli_phi_andreev_equator_val n, ?_, ?_,
    pauli_phi_tendsto_at_top_zero, pauli_phi_tendsto_at_top_one⟩
  · intro R hR
    exact ⟨pauli_phi_ge_andreev_equator hR, pauli_phi_eq_andreev_equator_iff hR,
      (pauli_phi_eq_sum_neg_log_det hR).1, pauli_phi_particle_hole_symm R⟩
  · intro R hR
    exact pauli_horizon_idempotent_det_zero hR

theorem r3_orders_1_to_3_derivatives_and_equator_acceptance :
    (pauliGradCLM ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0) ∧
    (∀ V W : Matrix (Fin 2) (Fin 2) ℝ,
      pauliHessianCLM ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) V W =
        8 * Matrix.trace (V * W)) ∧
    (∀ U V W : Matrix (Fin 2) (Fin 2) ℝ,
      pauliSkewness ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) U V W = 0) ∧
    (∃ R U V W : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R ∧ R ≠ (1 / 2 : ℝ) • 1 ∧ pauliSkewness R U V W ≠ 0) ∧
    (∃ R V W : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R ∧ R * V ≠ V * R ∧
      pauliHessianCLM R V W ≠
        Matrix.trace ((R⁻¹ * R⁻¹ + (1 - R)⁻¹ * (1 - R)⁻¹) * V * W)) ∧
    (∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R₁ ∧ IsPauliInterior R₂ ∧ R₁ * R₂ ≠ R₂ * R₁) := by
  refine ⟨pauli_grad_andreev_equator_zero 2, pauli_hessian_andreev_equator 2,
    pauli_skewness_andreev_equator_zero 2, ?_,
    pauli_hessian_noncomm_separation_witness, pauli_interior_noncomm_witness⟩
  obtain ⟨R, U, V, W, hR, hne, _, hsk⟩ := pauli_skewness_off_equator_nonzero_witness
  exact ⟨R, U, V, W, hR, hne, hsk⟩

theorem r3_calculus_chain_acceptance {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPauliInterior R) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt pauliPhiMat (pauliGradCLM R) R ∧
    HasFDerivAt (fderiv ℝ pauliPhiMat) (pauliHessianCLM R) R ∧
    HasDerivAt (fun t : ℝ => pauliHessianCLM (R + t • U) V W) (pauliSkewness R U V W) 0 :=
  ⟨has_fderiv_at_pauli_phi hR, has_fderiv_at_grad_pauli_phi hR,
    has_deriv_at_pauli_hessian hR U V W⟩

end R3Acceptance

-- ============================================================================
-- Section 6: Explicit `#print axioms` Audit Across Key Exported R1–R3 Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric.core_rad_decoupling_and_positivity
#print axioms InfoGeometry.PureMath.MostafazadehBogoliubovCoreMetric.bare_h_core_fails_involution_and_metric
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.MostafazadehCoreDrazinBridge.coupled_whiten_core_and_kernel_decoupling
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.MostafazadehCoreDrazinBridge.mostafazadeh_core_c_involution_and_decoupling
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.MostafazadehCoreDrazinBridge.mostafazadeh_hilbert_similarity
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.MostafazadehCoreDrazinBridge.eta_plus_core_strict_pos
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.MostafazadehCoreDrazinBridge.radical_souriau_decoupling
#print axioms InfoGeometry.Synthesis.MostafazadehKreinDrazinCoreBridge.mostafazadeh_core_witness_4x4

#print axioms InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge.vielbein_metric_symm
#print axioms InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge.vielbein_metric_euler_contract
#print axioms InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge.vielbein_metric_quad_contract
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.ad_mat_mul_vec_self_eq_zero
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.ad_mat_not_left_invertible
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.solv_b2_vielbein_metric_euler
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.solv_b2_amari_symm_and_euler
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.solv_b2_curvature_noncomm
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.sl3_cartan_vielbein_quad_contract
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.sym2_quad_rep_det
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.sym2_witness_vielbein_metric_euler
#print axioms InfoGeometry.PureMath.SolvableJordanVielbeinCurvatureBridge.sym2_witness_curvature_noncomm

#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_phi_ge_andreev_equator
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_phi_eq_andreev_equator_iff
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_horizon_idempotent_det_zero
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_phi_tendsto_at_top_zero
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_phi_tendsto_at_top_one
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.has_fderiv_at_pauli_phi
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_grad_logit_bridge
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.has_fderiv_at_grad_pauli_phi
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_hessian_pos
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_hessian_commuting_slice
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_hessian_noncomm_separation_witness
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.has_deriv_at_pauli_hessian
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_skewness_totally_symmetric
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_skewness_andreev_equator_zero
#print axioms InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3.pauli_skewness_off_equator_nonzero_witness

#print axioms r1_complex_4x4_bridge_acceptance
#print axioms r2_solvable_b2_cone_acceptance
#print axioms r2_sym2_jordan_cone_acceptance
#print axioms r3_order0_equator_and_horizons_acceptance
#print axioms r3_orders_1_to_3_derivatives_and_equator_acceptance
#print axioms r3_calculus_chain_acceptance

end AxiomPrints

end UnifiedBridgesR1ToR3Tests
