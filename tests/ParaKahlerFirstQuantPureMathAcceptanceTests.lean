/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.OddsDensityResolventPolar
import InfoGeometry.PureMath.BlockGraphProjectorInvolution
import InfoGeometry.PureMath.FubiniStudyBkmBerezinian
import InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance & Axiom-Audit Suite:
# First-Quantized Para-Kahler & Operator-Algebraic PureMath Modules

Standalone black-box acceptance and axiom-audit suite across the four Wave 1-3 `PureMath`
modules:
- **Section 0**: Programmatic `Lean.collectAxioms` audit across every declaration in all 4 modules
  (`InfoGeometry.PureMath.OddsDensityResolventPolar`,
  `InfoGeometry.PureMath.BlockGraphProjectorInvolution`,
  `InfoGeometry.PureMath.FubiniStudyBkmBerezinian`,
  `InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan`), asserting strictly
  `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms, and zero
  `unsafe`/`partial` declarations.
- **Section 1 (Area 1)**: Non-commutative odds-density bijection (`odds_density_roundtrip_left`,
  `odds_density_roundtrip_right`, `resolvent_variance_eq_density_one_sub`,
  `cayley_of_odds_relations`), unconditional `(1 + Wᴴ W).PosDef`, polar exponential
  `Wᴴ W = exp(-H)` and `Tr(CFC.log (1 + exp(-H))) = ln det (1 + Wᴴ W)`, and logit recovery.
- **Section 2 (Area 2)**: Graph purification projectors `graphProjBot`/`graphProjTop`,
  involutions `(2 • P - 1)^2 = 1`, `P_bot(W) + P_top(-W) = 1`, top-left density block
  `toBlocks₁₁ = R`, off-diagonal `K * Kᴴ = R * (1 - R)`, and trace-zero involutions.
- **Section 3 (Area 3)**: Fubini-Study metric properties, polar Jacobian vs invalid
  `(1 - R) ⊗ R` counterexample, radial pullback, 1-body vs Boltzmann BKM separation,
  primal/dual covariance duality & witness, and arbitrary-dimension / `OSpMat` super-Berezinian
  with swapped-block sign-flip counterexample.
- **Section 4 (Area 4)**: Twin-frame block algebra, `K`-twisted symplectic pairing vs vanishing
  untwisted/real-transpose traces, interleaved split-Clifford CAR (`m = 1, 2`), deformed-CAR
  counterexamples (`q = 0`, `q = 3`, `su(3)`, `2 × 2`), `ad_N` sheet involution vs `parityProd`,
  and coupled block Maurer-Cartan projections (`++`, `--`, `+-`, `-+`, `even`, `odd`).
- **Section 5**: Closed Trap T16 non-commutativity witnesses across all matrix carriers.
- **Section 6**: `#print axioms` checks on headline theorems across all 4 modules.
-/

set_option autoImplicit false

namespace ParaKahlerFirstQuantPureMathAcceptanceTests

open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

-- ============================================================================
-- Section 0: Module-Wide Axiom & Safety Audit Across All 4 PureMath Modules
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.PureMath.OddsDensityResolventPolar,
    `InfoGeometry.PureMath.BlockGraphProjectorInvolution,
    `InfoGeometry.PureMath.FubiniStudyBkmBerezinian,
    `InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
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
      throwError "Unsafe or partial declaration detected: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalCount := totalCount + 1
  if totalCount == 0 then
    throwError "Zero declarations audited across the 4 target PureMath modules"
  logInfo m!"PARAKAHLER_PUREMATH_AUDIT_COUNT: {totalCount}"
  logInfo m!"PARAKAHLER_PUREMATH_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 1: Area 1 — Odds-Density Bijection, Resolvent & Polar Log-Det
-- ============================================================================

section Area1Acceptance

open InfoGeometry.PureMath.OddsDensityResolventPolar

-- 1.1 Abstract non-commutative ring odds-density bijection and Cayley relations
example {A : Type*} [Ring A] {X U V : A}
    (hUl : U * (1 + X) = 1) (hUr : (1 + X) * U = 1)
    (hVl : V * (1 - oddsToDensityOfInv X U) = 1) :
    1 - oddsToDensityOfInv X U = U ∧
    ((1 + X) * (1 - oddsToDensityOfInv X U) = 1 ∧
      (1 - oddsToDensityOfInv X U) * (1 + X) = 1) ∧
    X * U = U * X ∧
    densityToOddsOfInv (oddsToDensityOfInv X U) V = X ∧
    U * X * U = oddsToDensityOfInv X U * (1 - oddsToDensityOfInv X U) ∧
    (cayleyOfOddsInv X U = 1 - 2 * oddsToDensityOfInv X U ∧
      1 - cayleyOfOddsInv X U = 2 * oddsToDensityOfInv X U ∧
      1 + cayleyOfOddsInv X U = 2 * (1 - oddsToDensityOfInv X U)) :=
  ⟨one_sub_odds_to_density_eq_inv hUr,
    one_add_odds_inv_eq_one_sub_density hUl hUr,
    commute_odds_resolvent hUl hUr,
    odds_density_roundtrip_left hUl hUr hVl,
    resolvent_variance_eq_density_one_sub hUl hUr,
    cayley_of_odds_relations hUr⟩

example {A : Type*} [Ring A] {R V U : A}
    (hVl : V * (1 - R) = 1) (hVr : (1 - R) * V = 1)
    (hUr : (1 + densityToOddsOfInv R V) * U = 1) :
    oddsToDensityOfInv (densityToOddsOfInv R V) U = R ∧
    R * (1 - R) = (1 - R) * R :=
  ⟨odds_density_roundtrip_right hVl hVr hUr, commute_density_one_sub R⟩

-- 1.2 Complex matrix odds-density, polar exponential, trace-log-det, and logit recovery
example {n : ℕ} {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hU : Uᴴ * U = 1) (hH : H.IsHermitian) :
    (1 + gramMatrix W).PosDef ∧
    (1 - densityOfWeight W).PosDef ∧
    densityToOddsMat (densityOfWeight W) = gramMatrix W ∧
    (1 + gramMatrix W)⁻¹ * gramMatrix W * (1 + gramMatrix W)⁻¹ =
      densityOfWeight W * (1 - densityOfWeight W) ∧
    gramMatrix W = NormedSpace.exp (-H) ∧
    densityOfWeight W = (1 + NormedSpace.exp H)⁻¹ ∧
    Real.log (Matrix.det (1 + gramMatrix W)).re =
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-H)))).re ∧
    -CFC.log (densityOfWeight W * (1 - densityOfWeight W)⁻¹) = H := by
  have hG := polar_gram_eq_exp_neg hW hU hH
  exact ⟨pos_def_one_add_gram W,
    one_sub_density_of_weight_pos_def W,
    density_to_odds_of_weight W,
    resolvent_variance_of_weight W,
    hG,
    density_of_polar_eq_inv_one_add_exp hW hU hH,
    complex_log_det_polar_eq_trace_cfc_log hW hU hH,
    logit_density_recover_gen hG hH⟩

-- 1.3 Real matrix odds-density, polar exponential, trace-log-det, and PosSemidef bijections
example {n : ℕ} {W U H : Matrix (Fin n) (Fin n) ℝ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℝ) • H))
    (hU : Uᵀ * U = 1) (hH : H.IsSymm) :
    (1 + realGramMatrix W).PosDef ∧
    realDensityToOddsMat (realDensityOfWeight W) = realGramMatrix W ∧
    realGramMatrix W = NormedSpace.exp (-H) ∧
    realDensityOfWeight W = (1 + NormedSpace.exp H)⁻¹ ∧
    Real.log (Matrix.det (1 + realGramMatrix W)) =
      Matrix.trace (CFC.log (1 + NormedSpace.exp (-H))) ∧
    -CFC.log (realDensityOfWeight W * (1 - realDensityOfWeight W)⁻¹) = H := by
  have hG := real_polar_gram_eq_exp_neg hW hU hH
  exact ⟨pos_def_one_add_real_gram W,
    real_density_to_odds_of_weight W,
    hG,
    real_density_of_polar_eq_inv_one_add_exp hW hU hH,
    real_trace_cfc_log_polar hW hU hH,
    real_logit_density_recover_gen hG hH⟩

example {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosSemidef) :
    (X * (1 + X)⁻¹).PosSemidef ∧ (1 - X * (1 + X)⁻¹).PosDef ∧
    (Y * (1 + Y)⁻¹).PosSemidef ∧ (1 - Y * (1 + Y)⁻¹).PosDef :=
  ⟨(odds_density_pos_semidef_bijection_complex.1 X hX).1,
    (odds_density_pos_semidef_bijection_complex.1 X hX).2.1,
    (odds_density_pos_semidef_bijection_real.1 Y hY).1,
    (odds_density_pos_semidef_bijection_real.1 Y hY).2.1⟩

end Area1Acceptance

-- ============================================================================
-- Section 2: Area 2 — Block Graph Projectors, Involutions & Density Block R
-- ============================================================================

section Area2Acceptance

open InfoGeometry.PureMath.OddsDensityResolventPolar
open InfoGeometry.PureMath.BlockGraphProjectorInvolution

-- 2.1 Abstract push-through resolvent and off-diagonal block identity
example {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    {W U1 U2 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) (hU1r : (1 + Wᴴ * W) * U1 = 1)
    (hU2l : U2 * (1 + W * Wᴴ) = 1) (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    W * U1 = U2 * W ∧ Wᴴ * U2 = U1 * Wᴴ ∧
    graphProjectorBot W U1 + graphProjectorTop (-W) U2 = 1 ∧
    (graphProjectorTop W U2).toBlocks₁₁ = Wᴴ * W * U1 ∧
    (Wᴴ * U2) * (Wᴴ * U2)ᴴ = (Wᴴ * W * U1) * (1 - Wᴴ * W * U1) :=
  ⟨(push_through_resolvent hU1l hU1r hU2l hU2r).1,
    (push_through_resolvent hU1l hU1r hU2l hU2r).2,
    graph_projector_bot_add_top_neg hU1l hU1r hU2l hU2r,
    graph_projector_top_block11_eq_density hU1l hU1r hU2l hU2r,
    (off_diag_block_mul_adj_eq_density_one_sub hU1l hU1r hU2l hU2r).1⟩

-- 2.2 Unconditional complex matrix graph projectors and involutions
example {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    graphProjBot W * graphProjBot W = graphProjBot W ∧
    graphProjTop W * graphProjTop W = graphProjTop W ∧
    (graphProjBot W)ᴴ = graphProjBot W ∧
    (graphProjTop W)ᴴ = graphProjTop W ∧
    graphProjBot W + graphProjTop (-W) = 1 ∧
    graphInvolutionBot W * graphInvolutionBot W = 1 ∧
    graphInvolutionTop W * graphInvolutionTop W = 1 ∧
    (graphInvolutionBot W)ᴴ = graphInvolutionBot W ∧
    (graphInvolutionTop W)ᴴ = graphInvolutionTop W ∧
    (graphProjTop W).toBlocks₁₁ = densityOfWeight W ∧
    (graphProjTop W).toBlocks₁₂ * ((graphProjTop W).toBlocks₁₂)ᴴ =
      densityOfWeight W * (1 - densityOfWeight W) ∧
    Matrix.trace (graphInvolutionBot W) = 0 ∧
    Matrix.trace (graphInvolutionTop W) = 0 :=
  ⟨graph_proj_bot_idempotent W,
    graph_proj_top_idempotent W,
    graph_proj_bot_hermitian W,
    graph_proj_top_hermitian W,
    graph_proj_bot_add_top_neg W,
    graph_involution_bot_sq_eq_one W,
    graph_involution_top_sq_eq_one W,
    graph_involution_bot_hermitian W,
    graph_involution_top_hermitian W,
    graph_proj_top_to_blocks11_eq_density_of_weight W,
    graph_proj_top_off_diag_mul_adj W,
    graph_involution_bot_trace_zero W,
    graph_involution_trace_zero W⟩

-- 2.3 Unconditional real matrix graph projectors and involutions
example {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphProjBot W * realGraphProjBot W = realGraphProjBot W ∧
    realGraphProjTop W * realGraphProjTop W = realGraphProjTop W ∧
    (realGraphProjBot W)ᵀ = realGraphProjBot W ∧
    (realGraphProjTop W)ᵀ = realGraphProjTop W ∧
    realGraphProjBot W + realGraphProjTop (-W) = 1 ∧
    realGraphInvolutionBot W * realGraphInvolutionBot W = 1 ∧
    realGraphInvolutionTop W * realGraphInvolutionTop W = 1 ∧
    (realGraphProjTop W).toBlocks₁₁ = realDensityOfWeight W ∧
    Matrix.trace (realGraphInvolutionBot W) = 0 ∧
    Matrix.trace (realGraphInvolutionTop W) = 0 :=
  ⟨real_graph_proj_bot_idempotent W,
    real_graph_proj_top_idempotent W,
    real_graph_proj_bot_symm W,
    real_graph_proj_top_symm W,
    real_graph_proj_bot_add_top_neg W,
    real_graph_involution_bot_sq_eq_one W,
    real_graph_involution_top_sq_eq_one W,
    real_graph_proj_top_to_blocks11_eq_real_density_of_weight W,
    real_graph_involution_bot_trace_zero W,
    real_graph_involution_trace_zero W⟩

end Area2Acceptance

-- ============================================================================
-- Section 3: Area 3 — Fubini-Study, 1-Body vs Many-Body BKM & Super-Berezinian
-- ============================================================================

section Area3Acceptance

open InfoGeometry.PureMath.OddsDensityResolventPolar
open InfoGeometry.PureMath.FubiniStudyBkmBerezinian
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.Order12OperatorCalculusMatrix
open InfoGeometry.InformationGeometry.BKM
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

-- 3.1 Fubini-Study symmetry, positivity, and unitary bi-invariance
example {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ) (hdW : dW₁ ≠ 0) :
    fubiniStudyMetric W dW₁ dW₂ = fubiniStudyMetric W dW₂ dW₁ ∧
    0 ≤ fubiniStudyMetric W dW₁ dW₁ ∧
    0 < fubiniStudyMetric W dW₁ dW₁ ∧
    (fubiniStudyMetric W dW₁ dW₁ = 0 ↔ dW₁ = 0) ∧
    fubiniStudyMetric (U.1 * W * V.1) (U.1 * dW₁ * V.1) (U.1 * dW₂ * V.1) =
      fubiniStudyMetric W dW₁ dW₂ :=
  ⟨fubini_study_symm W dW₁ dW₂,
    fubini_study_nonneg W dW₁,
    fubini_study_pos W hdW,
    fubini_study_eq_zero_iff W dW₁,
    fubini_study_unitary_biinvariant U V W dW₁ dW₂⟩

-- 3.2 Polar Jacobian, commuting radial pullback, 1-body BKM, and 2nd directional derivative
example {n : ℕ} {W U H δH dW : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hH : H.IsHermitian)
    (hδ : δH.IsHermitian) (hcomm : Commute H δH)
    (hdW : dW = -(1 / 2 : ℂ) • (W * δH)) :
    fubiniStudyMetric W dW dW =
      (Matrix.trace ((1 - densityOfWeight W) * dWᴴ *
        (U * (1 - densityOfWeight W) * Uᴴ) * dW)).re ∧
    fubiniStudyMetric W dW dW =
      (1 / 4 : ℝ) *
        (Matrix.trace (densityOfWeight W * (1 - densityOfWeight W) *
          (δH * δH))).re ∧
    oneBodyBkmMetric H δH δH = 4 * fubiniStudyMetric W dW dW ∧
    HasDerivAt (deriv (fun t : ℝ =>
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-(H + (t : ℂ) • δH))))).re))
      (oneBodyBkmMetric H δH δH) 0 :=
  ⟨fubini_study_eq_polar_jacobian hW hUl hUr hH dW dW,
    fubini_study_radial_pullback hW hUl hUr hH hδ hcomm hdW,
    one_body_bkm_commute_eq_four_fubini_study hW hUl hUr hH hδ hcomm hdW,
    (one_body_commute_second_directional_deriv hW hUl hH hδ hcomm).2⟩

-- 3.3 1-body vs Boltzmann BKM kernel separation & primal/dual covariance duality
example (h₁ h₂ h : ℝ) :
    oneBodyBkmWeight h₁ h₂ = oneBodyBkmWeight h₂ h₁ ∧
    0 < oneBodyBkmWeight h₁ h₂ ∧
    deriv (deriv phiOneBody) h = oneBodyBkmWeight h h ∧
    oneBodyBkmWeight h h < bkmWeightScalar h h :=
  ⟨one_body_bkm_weight_symm h₁ h₂,
    one_body_bkm_weight_pos h₁ h₂,
    second_deriv_phi_one_body h,
    one_body_bkm_lt_boltzmann_diag h⟩

example {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (A B V W : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ (kuboMoriLComplex ρ A) (kuboMoriLComplex ρ B) =
      dualBkmCovariance ρ A B ∧
    dualBkmCovariance ρ (complexResolventInvL ρ V) (complexResolventInvL ρ W) =
      complexBkmMetric ρ V W :=
  ⟨complex_bkm_metric_kubo_mori_eq_dual hρ A B,
    dual_bkm_covariance_resolvent_inv_eq_primal hρ V W⟩

-- 3.4 Counterexamples: wrong (1 - R) ⊗ R tensor, primal vs dual separation, swapped Berezinian
example :
    (∃ W U dW : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U ≠ 1 ∧
      (Matrix.trace ((1 - densityOfWeight W) * dWᴴ * densityOfWeight W * dW)).re ≠
        fubiniStudyMetric W dW dW) ∧
    (∃ (ρ A : Matrix (Fin 2) (Fin 2) ℂ),
      IsStrictlyPositive ρ ∧ complexBkmMetric ρ A A ≠ dualBkmCovariance ρ A A) ∧
    (∃ (W_even W_odd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      let M_std : OSpMat 1 1 ℝ := superGramBlock W_even W_odd
      let M_swap : OSpMat 1 1 ℝ :=
        Matrix.fromBlocks (1 + W_oddᵀ * W_odd) 0 0 (1 - W_evenᵀ * W_even)
      ospNegLogBerezinian M_swap 1 = -ospNegLogBerezinian M_std 1 ∧
      ospNegLogBerezinian M_swap 1 ≠ ospNegLogBerezinian M_std 1) :=
  ⟨fubini_study_wrong_tensor_witness,
    primal_vs_dual_bkm_separation_witness,
    osp_super_log_berezinian_swapped_order_flips_sign⟩

-- 3.5 Arbitrary-dimension complex and OSpMat super-Berezinian trace-log identities
example {n_even n_odd : ℕ}
    {W_even H_even : Matrix (Fin n_even) (Fin n_even) ℂ}
    {W_odd H_odd : Matrix (Fin n_odd) (Fin n_odd) ℂ}
    (hEven_eq : W_evenᴴ * W_even = NormedSpace.exp (-H_even))
    (hOdd_eq : W_oddᴴ * W_odd = NormedSpace.exp (-H_odd))
    (hHeven : H_even.PosDef) (hHodd : H_odd.IsHermitian) :
    (1 - NormedSpace.exp (-H_even)).PosDef ∧
    -Real.log (complexBerezinianDiag (1 - W_evenᴴ * W_even) (1 + W_oddᴴ * W_odd)).re =
      complexSuperLogBerezinian W_even W_odd ∧
    complexSuperLogBerezinian W_even W_odd =
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-H_odd)))).re -
        (Matrix.trace (CFC.log (1 - NormedSpace.exp (-H_even)))).re := by
  have hEven_pd : (1 - NormedSpace.exp (-H_even)).PosDef :=
    pos_def_one_sub_exp_neg_of_pos_def_complex hHeven
  have hEven_w : (1 - W_evenᴴ * W_even).PosDef := by rwa [hEven_eq]
  exact ⟨hEven_pd,
    complex_super_log_berezinian_eq_neg_log_ratio hEven_w,
    complex_super_log_berezinian_eq_trace_log hEven_eq hOdd_eq hHeven hHodd⟩

example {n_even n_odd : ℕ}
    (W_even H_even : Matrix (Fin n_even ⊕ Fin n_even) (Fin n_even ⊕ Fin n_even) ℝ)
    (W_odd H_odd : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (Dinv : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (hEven_eq : W_evenᵀ * W_even = NormedSpace.exp (-H_even))
    (hOdd_eq : W_oddᵀ * W_odd = NormedSpace.exp (-H_odd))
    (hHeven : H_even.PosDef) (hHodd : H_odd.IsSymm) :
    IsEvenSuperMat (superGramBlock W_even W_odd) ∧
    ospNegLogBerezinian (superGramBlock W_even W_odd) Dinv =
      Matrix.trace (CFC.log (1 + NormedSpace.exp (-H_odd))) -
        Matrix.trace (CFC.log (1 - NormedSpace.exp (-H_even))) :=
  ⟨super_gram_block_is_even W_even W_odd,
    osp_super_log_berezinian_eq_trace_log W_even H_even W_odd H_odd Dinv
      hEven_eq hOdd_eq hHeven hHodd⟩

end Area3Acceptance

-- ============================================================================
-- Section 4: Area 4 — Twin-Frame Symplectic, Split-Clifford CAR & Maurer-Cartan
-- ============================================================================

section Area4Acceptance

open InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
open InfoGeometry.PureMath.Order12OperatorCalculusAbstract

-- 4.1 Twin-frame block algebra and K-twisted symplectic pairing vs vanishing traces
example {n : ℕ} (e₁ e₂ : Matrix (Fin n) (Fin n) ℂ)
    (r₁ r₂ : Matrix (Fin n) (Fin n) ℝ) :
    blockGradingK n * blockGradingK n = 1 ∧
    (blockGradingK n)ᴴ = blockGradingK n ∧
    twinBlockOp e₁ * twinBlockOp e₂ =
      Matrix.fromBlocks (e₁ * e₂ᴴ) 0 0 (e₁ᴴ * e₂) ∧
    (1 / 2 : ℂ) * Matrix.trace (twinBlockOp e₁ * twinBlockOp e₂ -
      twinBlockOp e₂ * twinBlockOp e₁) = 0 ∧
    kTwistedSymplectic e₁ e₂ = Matrix.trace (e₁ * e₂ᴴ - e₂ * e₁ᴴ) ∧
    kTwistedSymplectic e₂ e₁ = -kTwistedSymplectic e₁ e₂ ∧
    realTransposeTwistedSymplectic r₁ r₂ = 0 :=
  ⟨block_grading_k_sq n,
    block_grading_k_hermitian n,
    twin_block_op_mul e₁ e₂,
    untwisted_twin_block_comm_trace_zero e₁ e₂,
    k_twisted_symplectic_eq e₁ e₂,
    k_twisted_symplectic_skew e₁ e₂,
    real_transpose_twisted_symplectic_zero r₁ r₂⟩

example :
    let e₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let e₂ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    kTwistedSymplectic e₁ e₂ ≠ 0 :=
  k_twisted_symplectic_nondegenerate_witness

-- 4.2 Interleaved split-Clifford CAR (m = 1 and m = 2), ad_N vs parity, deformed counterexamples
example (r s : Fin 1) :
    star (ladderMinus splitCliffordReal1 r) = ladderPlus splitCliffordReal1 r ∧
    ladderMinus splitCliffordReal1 r * ladderPlus splitCliffordReal1 s +
      ladderPlus splitCliffordReal1 s * ladderMinus splitCliffordReal1 r =
        (if r = s then 1 else 0) ∧
    ladderMinus splitCliffordReal1 r * ladderPlus splitCliffordReal1 s +
      ladderPlus splitCliffordReal1 s * ladderMinus splitCliffordReal1 r -
        (if r = s then 1 else 0) = 0 := by
  exact ⟨star_ladder_minus_eq_ladder_plus splitCliffordReal1 r,
    ladder_anticomm_minus_plus splitCliffordReal1 r s,
    standard_car_deformed_remainder_zero splitCliffordReal1 r s⟩

example (r s : Fin 2) :
    star (ladderMinus splitCliffordReal2 r) = ladderPlus splitCliffordReal2 r ∧
    ladderMinus splitCliffordReal2 r * ladderPlus splitCliffordReal2 s +
      ladderPlus splitCliffordReal2 s * ladderMinus splitCliffordReal2 r =
        (if r = s then 1 else 0) ∧
    ladderMinus splitCliffordReal2 r * ladderMinus splitCliffordReal2 s +
      ladderMinus splitCliffordReal2 s * ladderMinus splitCliffordReal2 r = 0 ∧
    ladderPlus splitCliffordReal2 r * ladderPlus splitCliffordReal2 s +
      ladderPlus splitCliffordReal2 s * ladderPlus splitCliffordReal2 r = 0 ∧
    numberSum splitCliffordReal2 * ladderPlus splitCliffordReal2 s -
      ladderPlus splitCliffordReal2 s * numberSum splitCliffordReal2 =
        ladderPlus splitCliffordReal2 s ∧
    numberSum splitCliffordReal2 * ladderMinus splitCliffordReal2 s -
      ladderMinus splitCliffordReal2 s * numberSum splitCliffordReal2 =
        -ladderMinus splitCliffordReal2 s ∧
    parityProd splitCliffordReal2 * parityProd splitCliffordReal2 = 1 ∧
    (parityProd splitCliffordReal2 * ladderMinus splitCliffordReal2 s *
      parityProd splitCliffordReal2 = -ladderMinus splitCliffordReal2 s ∧
     parityProd splitCliffordReal2 * ladderPlus splitCliffordReal2 s *
      parityProd splitCliffordReal2 = -ladderPlus splitCliffordReal2 s) :=
  ⟨star_ladder_minus_eq_ladder_plus splitCliffordReal2 r,
    ladder_anticomm_minus_plus splitCliffordReal2 r s,
    ladder_anticomm_minus_minus splitCliffordReal2 r s,
    ladder_anticomm_plus_plus splitCliffordReal2 r s,
    ad_number_ladder_plus splitCliffordReal2 s,
    ad_number_ladder_minus splitCliffordReal2 s,
    parity_prod_sq_eq_one splitCliffordReal2,
    parity_prod_negates_both splitCliffordReal2 s⟩

example :
    (deformedQ0Ladder * deformedQ0Ladderᵀ + deformedQ0Ladderᵀ * deformedQ0Ladder - 1 ≠ 0 ∧
      deformedQ0Ladder * deformedQ0Ladder ≠ 0) ∧
    (deformedQ3Ladder * deformedQ3Ladderᵀ + deformedQ3Ladderᵀ * deformedQ3Ladder - 1 ≠ 0 ∧
      deformedQ3Ladder * deformedQ3Ladder ≠ 0) ∧
    (deformedSu3Mode1 * deformedSu3Mode1ᵀ + deformedSu3Mode1ᵀ * deformedSu3Mode1 - 1 ≠ 0 ∧
      deformedSu3Mode1 * deformedSu3Mode2ᵀ + deformedSu3Mode2ᵀ * deformedSu3Mode1 ≠ 0) ∧
    (deformedTwoByTwoOp * deformedTwoByTwoOpᵀ +
      deformedTwoByTwoOpᵀ * deformedTwoByTwoOp - 1 ≠ 0 ∧
      deformedTwoByTwoOp * deformedTwoByTwoOp ≠ 0) :=
  ⟨deformed_q0_breaks_car,
    deformed_q3_breaks_car,
    deformed_su3_breaks_car,
    deformed_two_by_two_breaks_car⟩

-- 4.3 Maurer-Cartan block projections (++, --, +-, -+, even, odd) and origin coupling
example {A : Type*} [Ring A] [Algebra ℝ A]
    (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0)
    (hlin₁ : ∀ (r : ℝ) (x : A), D₁ (r • x) = r • D₁ x)
    (hlin₂ : ∀ (r : ℝ) (x : A), D₂ (r • x) = r • D₂ x)
    {K : A} (hK : K * K = 1) (hD₁K : D₁ K = 0) (hD₂K : D₂ K = 0) :
    let P := sheetProjPlus K
    let M := sheetProjMinus K
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    P + M = 1 ∧ P * P = P ∧ M * M = M ∧ P * M = 0 ∧
    (D₁ (blockProj P P Ω₂) - D₂ (blockProj P P Ω₁) +
      (blockProj P P Ω₁ * blockProj P P Ω₂ - blockProj P P Ω₂ * blockProj P P Ω₁) +
      (blockProj P M Ω₁ * blockProj M P Ω₂ - blockProj P M Ω₂ * blockProj M P Ω₁) = 0) ∧
    (D₁ (blockProj M M Ω₂) - D₂ (blockProj M M Ω₁) +
      (blockProj M M Ω₁ * blockProj M M Ω₂ - blockProj M M Ω₂ * blockProj M M Ω₁) +
      (blockProj M P Ω₁ * blockProj P M Ω₂ - blockProj M P Ω₂ * blockProj P M Ω₁) = 0) ∧
    (D₁ (blockProj P M Ω₂) - D₂ (blockProj P M Ω₁) +
      (blockProj P P Ω₁ * blockProj P M Ω₂ - blockProj P P Ω₂ * blockProj P M Ω₁) +
      (blockProj P M Ω₁ * blockProj M M Ω₂ - blockProj P M Ω₂ * blockProj M M Ω₁) = 0) ∧
    (D₁ (blockProj M P Ω₂) - D₂ (blockProj M P Ω₁) +
      (blockProj M P Ω₁ * blockProj P P Ω₂ - blockProj M P Ω₂ * blockProj P P Ω₁) +
      (blockProj M M Ω₁ * blockProj M P Ω₂ - blockProj M M Ω₂ * blockProj M P Ω₁) = 0) :=
  ⟨sheet_proj_plus_add_minus K,
    sheet_proj_plus_sq hK,
    sheet_proj_minus_sq hK,
    sheet_proj_plus_mul_minus hK,
    mc_block_pp_eq D₁ D₂ g hcomm hlin₁ hlin₂ hK hD₁K hD₂K,
    mc_block_mm_eq D₁ D₂ g hcomm hlin₁ hlin₂ hK hD₁K hD₂K,
    mc_block_pm_eq D₁ D₂ g hcomm hlin₁ hlin₂ hK hD₁K hD₂K,
    mc_block_mp_eq D₁ D₂ g hcomm hlin₁ hlin₂ hK hD₁K hD₂K⟩

example {A : Type*} [Ring A] [Algebra ℝ A]
    (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0)
    {K : A} (hK : K * K = 1) (hD₁K : D₁ K = 0) (hD₂K : D₂ K = 0) :
    let Ω₁ := mcLeft D₁ g
    let Ω₂ := mcLeft D₂ g
    let E₁ := cartanEven K Ω₁
    let E₂ := cartanEven K Ω₂
    let O₁ := cartanOdd K Ω₁
    let O₂ := cartanOdd K Ω₂
    (D₁ E₂ - D₂ E₁ + (E₁ * E₂ - E₂ * E₁) + (O₁ * O₂ - O₂ * O₁) = 0) ∧
    (D₁ O₂ - D₂ O₁ + (E₁ * O₂ - O₂ * E₁) + (O₁ * E₂ - E₂ * O₁) = 0) ∧
    blockProj (sheetProjPlus originK4) (sheetProjMinus originK4) originOm1 *
        blockProj (sheetProjMinus originK4) (sheetProjPlus originK4) originOm2 -
      blockProj (sheetProjPlus originK4) (sheetProjMinus originK4) originOm2 *
        blockProj (sheetProjMinus originK4) (sheetProjPlus originK4) originOm1 ≠ 0 := by
  have hmc := mc_cartan_even_odd_eq D₁ D₂ g hcomm hK hD₁K hD₂K
  exact ⟨hmc.1, hmc.2, mc_origin_coupling_ne_zero⟩

end Area4Acceptance

-- ============================================================================
-- Section 5: Closed Trap T16 Non-Commutativity Witnesses Across All Carriers
-- ============================================================================

section NoncommutativityWitnesses

open InfoGeometry.PureMath.OddsDensityResolventPolar
open InfoGeometry.PureMath.BlockGraphProjectorInvolution
open InfoGeometry.PureMath.FubiniStudyBkmBerezinian
open InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

theorem accept_all_matrix_carriers_noncomm :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : OSpMat 1 1 ℝ, A * B ≠ B * A) ∧
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      realGramMatrix W₁ * realGramMatrix W₂ ≠ realGramMatrix W₂ * realGramMatrix W₁ ∧
      realDensityOfWeight W₁ * realDensityOfWeight W₂ ≠
        realDensityOfWeight W₂ * realDensityOfWeight W₁) ∧
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ,
      gramMatrix W₁ * gramMatrix W₂ ≠ gramMatrix W₂ * gramMatrix W₁ ∧
      densityOfWeight W₁ * densityOfWeight W₂ ≠
        densityOfWeight W₂ * densityOfWeight W₁) ∧
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ,
      graphProjTop W₁ * graphProjTop W₂ ≠ graphProjTop W₂ * graphProjTop W₁) ∧
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      realGraphProjTop W₁ * realGraphProjTop W₂ ≠
        realGraphProjTop W₂ * realGraphProjTop W₁) ∧
    (witnessBlockMat2ComplexA * witnessBlockMat2ComplexB ≠
      witnessBlockMat2ComplexB * witnessBlockMat2ComplexA) :=
  ⟨mat2_real_noncomm,
    mat2_complex_noncomm,
    ⟨witnessMat3RealA, witnessMat3RealB, mat3_real_noncomm_witness⟩,
    ⟨witnessMat4RealA, witnessMat4RealB, mat4_real_noncomm_witness⟩,
    block_sum2_real_noncomm,
    block_sum2_complex_noncomm,
    fbk_osp11_real_noncomm_witness,
    real_gram_and_density_noncomm_witness,
    complex_gram_and_density_noncomm_witness,
    graph_proj_top_noncomm_witness_complex,
    graph_proj_top_noncomm_witness_real,
    block_mat2_complex_noncomm_witness⟩

end NoncommutativityWitnesses

-- ============================================================================
-- Section 6: `#print axioms` Checks Across All Four PureMath Modules
-- ============================================================================

section AxiomChecks

-- Module 1: OddsDensityResolventPolar
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_roundtrip_left
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_roundtrip_right
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_pos_semidef_bijection_complex
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.polar_gram_eq_exp_neg
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.density_of_polar_eq_inv_one_add_exp
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.trace_cfc_log_complex_pos_def
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.complex_log_det_polar_eq_trace_cfc_log
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.logit_density_recover_gen

-- Module 2: BlockGraphProjectorInvolution
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.push_through_resolvent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_bot_idempotent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_top_idempotent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_bot_add_top_neg
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_involution_sq_eq_one
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_proj_top_to_blocks11_eq_density_of_weight
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_proj_top_off_diag_mul_adj
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_involution_trace_zero

-- Module 3: FubiniStudyBkmBerezinian
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_eq_zero_iff
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_unitary_biinvariant
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_eq_polar_jacobian
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_wrong_tensor_witness
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_radial_pullback
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_bkm_metric_commute_eq_trace
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_commute_second_directional_deriv
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_bkm_lt_boltzmann_diag
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.complex_bkm_metric_kubo_mori_eq_dual
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.complex_super_log_berezinian_eq_trace_log
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.osp_super_log_berezinian_eq_trace_log
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.osp_super_log_berezinian_swapped_order_flips_sign

-- Module 4: TwinFrameSymplecticSplitCliffordMaurerCartan
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.untwisted_twin_block_comm_trace_zero
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.k_twisted_symplectic_eq
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.k_twisted_symplectic_nondegenerate_witness
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.real_transpose_twisted_symplectic_zero
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.ladder_anticomm_minus_plus
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.ad_number_sq_on_sheets
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.parity_prod_sq_eq_one
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.parity_prod_negates_both
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.mc_block_pp_eq
#print axioms InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan.mc_cartan_even_odd_eq

end AxiomChecks

end ParaKahlerFirstQuantPureMathAcceptanceTests
