/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.GeneralizedWeilBilinear
import InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
import InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
import InfoGeometry.Physics.MetricGramCongruence
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Physics.PrimeOperatorCurvatureJet
import InfoGeometry.Physics.ArithmeticModularWeilRealization
import InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter
import InfoGeometry.Physics.BismutExprelPeirceGramBridge
import InfoGeometry.Physics.SouriauWeilFaithfulnessBridge
import InfoGeometry.Physics.ModularBlockSpectralGaloisBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance & Axiom-Audit Tests: Polarized Gram–Weil, Arithmetic Faithfulness, & Cross-Lane Bridges

Independent black-box acceptance and regression suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over all
   9 integrated archive modules and all 3 Track A bridge modules (12 modules total).
2. Trap T16 non-commutativity witnesses over `ℝ` and `ℂ`, plus non-commuting twist `(K, S)`.
3. Non-vacuous instantiations of `GeneralizedWeilBilinear`, `MatrixWeilPositiveSemidefinite`,
   `ChiralPeirceCurvatureGramRefinement`, and `MetricGramCongruence` (separating PSD vs PD).
4. Non-vacuous instantiations of `SynthesisFaithfulnessCriterion`, `HermitianBKMSynthesis`,
   `PrimeOperatorCurvatureJet`, and `ArithmeticModularWeilRealization`.
5. Non-vacuous instantiations of `BismutExprelPeirceGramBridge`, `SouriauWeilFaithfulnessBridge`,
   and `ModularBlockSpectralGaloisBridge` (including `realifiedWignerSmithForm` passivity).
6. Explicit `#print axioms` checks over all 36 `PolarizedGramWeilRefinement` declarations,
   all 46 + 5 `ArithmeticModularSpectralFaithfulness` declarations, and key theorems from
   all 3 Track A bridge modules.
-/

set_option autoImplicit false

noncomputable section

namespace CrossLanePolarizedWeilFaithfulnessTests

open Matrix
open scoped BigOperators

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Physics.GeneralizedWeilBilinear,
    `InfoGeometry.Physics.MatrixWeilPositiveSemidefinite,
    `InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement,
    `InfoGeometry.Physics.MetricGramCongruence,
    `InfoGeometry.Canonical.SynthesisFaithfulnessCriterion,
    `InfoGeometry.Canonical.HermitianBKMSynthesis,
    `InfoGeometry.Physics.PrimeOperatorCurvatureJet,
    `InfoGeometry.Physics.ArithmeticModularWeilRealization,
    `InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter,
    `InfoGeometry.Physics.BismutExprelPeirceGramBridge,
    `InfoGeometry.Physics.SouriauWeilFaithfulnessBridge,
    `InfoGeometry.Physics.ModularBlockSpectralGaloisBridge
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
  let mut counts : Array Nat := Array.replicate targets.size 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    let some targetIdx := targets.idxOf? owner | continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isCompilerCtorIdxImpl || isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in audited module {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {owner}:{name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    counts := counts.modify targetIdx (· + 1)
    totalCount := totalCount + 1
  for i in [:targets.size] do
    let c := counts[i]!
    if c == 0 then
      throwError "Zero declarations audited in {targets[i]!}"
    logInfo m!"AUDITED_MODULE_COUNT {targets[i]!}: {c}"
  logInfo m!"CROSS_LANE_POLARIZED_WEIL_TOTAL_AUDIT_COUNT: {totalCount}"
  logInfo m!"CROSS_LANE_POLARIZED_WEIL_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Witnesses

private def nilpUpper (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 1;
     0, 0]

private def nilpLower (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 0;
     1, 0]

theorem t16_noncomm_2x2_real :
    nilpUpper ℝ * nilpLower ℝ ≠ nilpLower ℝ * nilpUpper ℝ := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [nilpUpper, nilpLower, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t16_noncomm_2x2_complex :
    nilpUpper ℂ * nilpLower ℂ ≠ nilpLower ℂ * nilpUpper ℂ := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [nilpUpper, nilpLower, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t16_bridge_witnesses_and_noncomm :
    (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).N ^ 2 ≠ 0 ∧
      (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.semisimpleTriple3 ℂ).D *
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.semisimpleTriple3 ℂ).Q = 0 ∧
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex.chiralCurvatureMoment
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B 2 = 1 ∧
      (∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X) ∧
      (∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X * Y ≠ Y * X) :=
  InfoGeometry.Physics.BismutExprelPeirceGramBridge.concrete_witnesses_and_noncommutativity

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Polarized Gram–Weil & Metric Congruence Acceptance Probes
-- ============================================================================

section PolarizedGramWeilProbes

open InfoGeometry.Physics.GeneralizedWeilBilinear
open InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
open InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
open InfoGeometry.Physics.MetricGramCongruence

private def psdRankOneK : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, 0]

private def diagFlipS : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, -1]

private def pdDiagK : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 0;
     0, 1]

private def swapS : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     1, 0]

/-- Non-vacuous separation between PSD and PD under `matrix_twisted_psd_iff`:
    for rank-1 `K = diag(1, 0)` and `S = diag(1, -1)`, `S ≠ 1` yet `K * S = K`,
    so the twisted quadratic form `v ⬝ᵥ ((K * S) *ᵥ v)` is everywhere nonnegative. -/
theorem probe_psd_twisted_nonneg_with_nontrivial_involution :
    diagFlipS ≠ 1 ∧
      diagFlipS * diagFlipS = 1 ∧
      psdRankOneK * diagFlipS = psdRankOneK ∧
      (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((psdRankOneK * diagFlipS) *ᵥ v)) := by
  have hne : diagFlipS ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [diagFlipS] at h11
    norm_num at h11
  have hS : diagFlipS * diagFlipS = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagFlipS, Matrix.mul_apply, Fin.sum_univ_two]
  have hKS : psdRankOneK * diagFlipS = psdRankOneK := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psdRankOneK, diagFlipS, Matrix.mul_apply, Fin.sum_univ_two]
  have hsym : psdRankOneKᵀ = psdRankOneK := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psdRankOneK]
  have hpsd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (psdRankOneK *ᵥ v) := by
    intro v
    have hval : v ⬝ᵥ (psdRankOneK *ᵥ v) = v 0 * v 0 := by
      simp [psdRankOneK, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hval]
    exact mul_self_nonneg (v 0)
  have htw := (matrix_twisted_psd_iff psdRankOneK diagFlipS hsym hpsd hS).mpr hKS
  exact ⟨hne, hS, hKS, htw⟩

/-- Non-commuting involution `swapS` against `pdDiagK`: `pdDiagK * swapS ≠ swapS * pdDiagK`,
    `swapS * swapS = 1`, `swapS ≠ 1`, and `matrix_twisted_pd_iff` forbids twisted positivity. -/
theorem probe_pd_noncommuting_involution_refutes_twisted_positivity :
    pdDiagK * swapS ≠ swapS * pdDiagK ∧
      swapS * swapS = 1 ∧
      ¬ (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((pdDiagK * swapS) *ᵥ v)) := by
  have hnc : pdDiagK * swapS ≠ swapS * pdDiagK := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [pdDiagK, swapS, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hS : swapS * swapS = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapS, Matrix.mul_apply, Fin.sum_univ_two]
  have hsym : pdDiagKᵀ = pdDiagK := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pdDiagK]
  have hpd : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (pdDiagK *ᵥ v) := by
    intro v hv
    have hval : v ⬝ᵥ (pdDiagK *ᵥ v) = 2 * (v 0 * v 0) + v 1 * v 1 := by
      simp [pdDiagK, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      exact mul_left_comm (v 0) 2 (v 0) |>.symm ▸ rfl
    rw [hval]
    have h0 : 0 ≤ 2 * (v 0 * v 0) := mul_nonneg (by norm_num) (mul_self_nonneg (v 0))
    have h1 : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1z
        apply hv
        ext i
        fin_cases i <;> simp [hv0, h1z]
      exact add_pos_of_nonneg_of_pos h0 (mul_self_pos.mpr hv1)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (mul_self_pos.mpr hv0)) h1
  have hne : swapS ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [swapS] at h01
  have hnot : ¬ (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((pdDiagK * swapS) *ᵥ v)) := by
    intro htw
    exact hne ((matrix_twisted_pd_iff pdDiagK swapS hsym hpd hS).mp htw)
  exact ⟨hnc, hS, hnot⟩

/-- Concrete 5×5 `ChiralPeirceCurvatureGramRefinement` and `MetricGramCongruence` checks
    on `ChiralHodgeDrazinBerezinianJetExample.triple` and `witnessMetricFamily`. -/
theorem probe_chiral_bkm_gram_and_metric_witness :
    let p : Fin 5 → ℝ := fun _ => 1
    let T := InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
    let A := InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
    let B := InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B
    (InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram p
      (fun i : Fin 3 =>
        InfoGeometry.Physics.PolarizedChiralCurvatureGram.chiralFeature T A B i.val)).PosSemidef ∧
      witnessMetricFamily.H () = (1 : Matrix (Fin 5) (Fin 5) ℝ) ∧
      witnessMetricFamily.gram () (fun i : Fin 3 => i.val) =
        witnessMetricFamily.gram ((1 : InfoGeometry.Canonical.KleinPresentedGroup.KleinGroup) • ())
          (fun i : Fin 3 => i.val) := by
  intro p T A B
  have hp : ∀ i : Fin 5, 0 < p i := fun _ => by norm_num
  have hpsd := bkm_gram_posSemidef p hp
    (fun i : Fin 3 =>
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.chiralFeature T A B i.val)
  have hinv := witnessMetricFamily.gram_invariant 1 () (fun i : Fin 3 => i.val)
  exact ⟨hpsd, rfl, hinv.symm⟩

end PolarizedGramWeilProbes

-- ============================================================================
-- Section 4: Arithmetic Modular Spectral Faithfulness Acceptance Probes
-- ============================================================================

section ArithmeticFaithfulnessProbes

open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.ArithmeticModularWeilRealization

private def testDensity2 : KuboMoriBogoliubov.FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 3, 2 / 3]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by simp [Fin.sum_univ_two]; norm_num

private def projP2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0;
     0, 0]

private def projQ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0;
     0, 1]

private def obsX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0;
     2, 0]

private def obsY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 3;
     0, 4]

/-- Non-vacuous noncommutative BKM right-support orthogonality and strict positivity
    for `testDensity2` (`![1/3, 2/3]`) on noncommuting `obsX2 * obsY2 ≠ obsY2 * obsX2`. -/
theorem probe_hermitian_bkm_orthogonal_right_support :
    obsX2 * obsY2 ≠ obsY2 * obsX2 ∧
      0 < realBKM testDensity2 obsX2 obsX2 ∧
      hermitianBKM testDensity2 obsX2 obsY2 = 0 ∧
      hermitianBKM testDensity2 obsX2 obsY2 =
        Matrix.trace (obsX2ᴴ * kuboAction testDensity2 obsY2) := by
  have hnc : obsX2 * obsY2 ≠ obsY2 * obsX2 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [obsX2, obsY2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hX_ne : obsX2 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [obsX2] at h00
  have hP_herm : projP2ᴴ = projP2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projP2]
  have hQP : projQ2 * projP2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projQ2, projP2, Matrix.mul_apply, Fin.sum_univ_two]
  have hXP : obsX2 * projP2 = obsX2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [obsX2, projP2, Matrix.mul_apply, Fin.sum_univ_two]
  have hYQ : obsY2 * projQ2 = obsY2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [obsY2, projQ2, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_comm : Commute (Matrix.diagonal (fun i => (testDensity2.eigenvalues i : ℂ))) projQ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projQ2, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact ⟨hnc, realBKM_pos testDensity2 obsX2 hX_ne,
    orthogonal_right_support testDensity2 obsX2 obsY2 projP2 projQ2 hP_herm hQP hXP hYQ hQ_comm,
    hermitian_eq_trace testDensity2 obsX2 obsY2⟩

/-- Concrete nilpotent curvature jet truncation and synthesis stability on `2×2` matrices. -/
theorem probe_prime_curvature_jet_truncation (Γ Ω Q : Matrix (Fin 2) (Fin 2) ℂ)
    (a : ℕ → ℂ) (f : ℝ → ℂ) :
    let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    jetFeature Γ Ω N Q 2 = 0 ∧
      jetSynthesis Γ Ω N Q a 5 = jetSynthesis Γ Ω N Q a 2 ∧
      primePowerShift 2 3 (fun u => f (-u)) = primePowerShift 2 3 f := by
  intro N
  have hN2 : N ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨jetFeature_truncates Γ Ω N Q 2 2 hN2 le_rfl,
    jetSynthesis_stable Γ Ω N Q a 2 hN2 3,
    primePowerShift_reflect 2 3 f⟩

private def diagSynth2 : (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := Matrix.diagonal v
  map_add' _ _ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' _ _ := by ext i j; by_cases h : i = j <;> simp [h]

private def swapFin2 (i : Fin 2) : Fin 2 := 1 - i

/-- Concrete critical-line reflection separation (`1/2 + 14i` fixed vs `1/3 + 14i` moved)
    and concrete instantiation of `finite_arithmetic_modular_weil_realization` on an
    off-critical conjugate pair `(z_off, criticalMirror z_off)`, refuting twisted positivity. -/
theorem probe_critical_mirror_and_finite_weil_realization :
    let z_crit : ℂ := (1 / 2 : ℂ) + 14 * Complex.I
    let z_off : ℂ := (1 / 3 : ℂ) + 14 * Complex.I
    let rho : Fin 2 → ℂ := fun i => if i = 0 then z_off else criticalMirror z_off
    criticalMirror z_crit = z_crit ∧
      criticalMirror z_off ≠ z_off ∧
      (((∀ v : Fin 2 → ℂ,
          0 ≤ (hermitianBKM testDensity2 (diagSynth2 v)
            (diagSynth2 (spectralReflection swapFin2 v))).re) ↔
        ∀ i : Fin 2, (rho i).re = 1 / 2) ∧
        ¬ (∀ v : Fin 2 → ℂ,
          0 ≤ (hermitianBKM testDensity2 (diagSynth2 v)
            (diagSynth2 (spectralReflection swapFin2 v))).re)) := by
  intro z_crit z_off rho
  have hcrit : criticalMirror z_crit = z_crit := by
    refine (mirror_fixed_iff z_crit).mpr ?_
    simp [z_crit]
  have hoff : criticalMirror z_off ≠ z_off := by
    intro heq
    have hre := (mirror_fixed_iff z_off).mp heq
    simp [z_off] at hre
  have hsigma : Function.Involutive swapFin2 := by
    intro i
    fin_cases i <;> rfl
  have hrho : ∀ i : Fin 2, rho (swapFin2 i) = criticalMirror (rho i) := by
    intro i
    fin_cases i
    · rfl
    · change z_off = criticalMirror (criticalMirror z_off)
      apply Complex.ext <;> simp [criticalMirror, z_off]
  have hinj : Function.Injective rho := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have hre := congrArg Complex.re hij
      simp [rho, criticalMirror, z_off] at hre
      norm_num at hre
    · have hre := congrArg Complex.re hij
      simp [rho, criticalMirror, z_off] at hre
      norm_num at hre
    · rfl
  have ht : Transverse diagSynth2 (spectralReflection swapFin2) := by
    intro v hv
    ext i
    have hii := congr_fun (congr_fun hv i) i
    simpa [diagSynth2] using hii
  have heq := finite_arithmetic_modular_weil_realization
    swapFin2 hsigma rho hrho hinj testDensity2 diagSynth2 ht id Function.surjective_id
    (fun v => (hermitianBKM testDensity2 (diagSynth2 v)
      (diagSynth2 (spectralReflection swapFin2 v))).re)
    (fun _ => rfl)
  have hnot_all : ¬ (∀ i : Fin 2, (rho i).re = 1 / 2) := by
    intro hall
    have h0 := hall 0
    simp [rho, z_off] at h0
  exact ⟨hcrit, hoff, heq, fun hpos => hnot_all (heq.mp hpos)⟩

end ArithmeticFaithfulnessProbes

-- ============================================================================
-- Section 5: Track A Cross-Lane Bridge Concrete Acceptance Probes
-- ============================================================================

section CrossLaneBridgeProbes

open InfoGeometry.Physics.BismutExprelPeirceGramBridge
open InfoGeometry.Physics.SouriauWeilFaithfulnessBridge
open InfoGeometry.Physics.ModularBlockSpectralGaloisBridge

/-- Concrete 5×5 `tripleToBismutTriple` and 2×2 Schur–Dirac bridge check. -/
theorem probe_bismut_exprel_peirce_gram_bridge :
    let T5 := tripleToBismutTriple
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
    let B1 : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let C1 : Matrix (Fin 1) (Fin 1) ℝ := !![3]
    T5.N ^ T5.k = 0 ∧
      Matrix.trace (T5.Γ * NormedSpace.exp ((-1 : ℝ) • T5.Δ)) = Matrix.trace T5.Γ ∧
      Matrix.det ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          Matrix.det ((5 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
            Matrix.fromBlocks 0 B1 C1 0) =
        Matrix.det ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          Matrix.det (((5 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - B1 * C1) := by
  intro T5 B1 C1
  have hst := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mckean_singer_heat_supertrace_eq T5 1
  have hschur := chiralDirac_schur_and_supertrace_bridge B1 C1 (z := (5 : ℝ)) (by norm_num)
  exact ⟨T5.nilpotent_radical, hst.1.trans hst.2, hschur.2.2.2⟩

/-- Concrete Souriau–Weil faithfulness probe connecting `primeGibbsFaithfulState`,
    `susceptibility`, Galois invariance, `criticalMirror`, and `toddReal_prime_eulerFactor`. -/
theorem probe_souriau_weil_faithfulness_bridge :
    let n : Fin 2 → ℕ := fun i => i.val + 2
    let rho := primeGibbsFaithfulState n 2
    let cObs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i =>
      (InfoGeometry.Canonical.SouriauModularGibbs.centered
        (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n 2)
        (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n) i : ℂ)
    let s0 : ℂ := (1 / 2 : ℂ) + 14 * Complex.I
    (InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM rho cObs cObs).re =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n 2 ∧
      InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility
          (fun i => n (Equiv.swap (0 : Fin 2) 1 i)) 2 =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n 2 ∧
      InfoGeometry.Physics.ArithmeticModularWeilRealization.criticalMirror s0 = s0 ∧
      InfoGeometry.Modular.ExprelDrazinTodd.toddReal (1 * Real.log (2 : ℝ)) /
          (1 * Real.log (2 : ℝ)) =
        (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
  intro n rho cObs s0
  have hG := primeGibbs_hermitianBKM_eq_susceptibility
    (MonoidHom.id (Equiv.Perm (Fin 2))) (Equiv.swap 0 1) n 2
  have hcrit : InfoGeometry.Physics.ArithmeticModularWeilRealization.criticalMirror s0 = s0 := by
    refine (InfoGeometry.Physics.ArithmeticModularWeilRealization.mirror_fixed_iff s0).mpr ?_
    simp [s0]
  have hp1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have htodd := InfoGeometry.Modular.ExprelDrazinTodd.toddReal_prime_eulerFactor hp1 (by norm_num : (0 : ℝ) < 1)
  exact ⟨hG.1, hG.2.1, hcrit, htodd⟩

/-- Concrete `ModularBlockSpectralGaloisBridge` probe verifying reciprocal BKM weight duality
    and `realifiedWignerSmithForm` passivity for `D = 0, W = 1, E = 0, η = 1, R = (-I) • 1`. -/
theorem probe_modular_block_spectral_galois_bridge (v : Fin 1 → ℂ) :
    let W1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R1 : Matrix (Fin 1) (Fin 1) ℂ := (-Complex.I) • 1
    (∀ i j : Fin 2,
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.bkmLogMean
          (testDensity2.eigenvalues i) (testDensity2.eigenvalues j) *
        testDensity2.bkmWeight i j = 1) ∧
      0 ≤ realifiedWignerSmithForm W1 R1 1 v v := by
  intro W1 R1
  let D1 : Matrix (Fin 1) (Fin 1) ℂ := 0
  have hD : D1.IsHermitian := by
    ext i j
    fin_cases i; fin_cases j; simp [D1]
  have hKR : InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicPencil D1 W1 0 1 * R1 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.livsicPencil,
      D1, W1, R1, Matrix.mul_apply]
  exact ⟨fun i j => bkmLogMean_mul_bkmWeight_eq_one testDensity2 i j,
    realifiedWignerSmithForm_nonneg hD W1 0 (by norm_num : (0 : ℝ) ≤ 1) R1 hKR v⟩

end CrossLaneBridgeProbes

-- ============================================================================
-- Section 6: Explicit `#print axioms` Checks
-- ============================================================================

section AxiomPrints

-- ----------------------------------------------------------------------------
-- 6.1: ALL 36 declarations from PolarizedGramWeilRefinement-Lean4.zip/verification/Audit.lean
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkmBilinear
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkm_bilinear_symmetric
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkm_bilinear_positive
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.kuboAction_constant
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkmFactor
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkm_gram_factor
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkm_gram_posSemidef
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.bkm_gram_posDef_of_synthesis_injective
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.feature_conjugation_parity
#print axioms InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement.parity_cross_zero
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.Form
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.twistForm
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.psd_null_in_radical
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.twisted_psd_iff_radical
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.twisted_psd_iff_pair_invariance
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.twisted_pd_iff_identity
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.signed_polarization
#print axioms InfoGeometry.Physics.GeneralizedWeilBilinear.signed_twisted_criterion
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrixForm
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrixForm_eval
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrixForm_symmetric
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrixAction
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrixAction_involutive
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.coord
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.coord_dot
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.mulVec_coord
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrix_twisted_psd_iff
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrix_PosSemidef_twisted_iff
#print axioms InfoGeometry.Physics.MatrixWeilPositiveSemidefinite.matrix_twisted_pd_iff
#print axioms InfoGeometry.Physics.MetricGramCongruence.metricPair
#print axioms InfoGeometry.Physics.MetricGramCongruence.metric_pair_congruence
#print axioms InfoGeometry.Physics.MetricGramCongruence.metric_pair_factor
#print axioms InfoGeometry.Physics.MetricGramCongruence.MetricFamily
#print axioms InfoGeometry.Physics.MetricGramCongruence.MetricFamily.gram
#print axioms InfoGeometry.Physics.MetricGramCongruence.MetricFamily.gram_invariant
#print axioms InfoGeometry.Physics.MetricGramCongruence.MetricFamily.descendedGram

-- ----------------------------------------------------------------------------
-- 6.2: ALL 46 declarations from ArithmeticModularSpectralFaithfulness-Lean4.zip/verification/Audit.lean
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.imMatrix
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_re
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_entry_sum
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_symm
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_add_right
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_smul_right
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_smul_left
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM_zero
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM_neg_right
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM_pos
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.kuboAction
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_eq_trace
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.kuboAction_mul_right
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.block_support_of_commute_density
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.orthogonal_right_support
#print axioms InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_twisted_nonneg_iff
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.twisted
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.twisted_nonneg_iff_synthesis
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.synthesis_invariant_iff_difference
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.Transverse
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.transverse_iff_ker_range
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.transverse_twisted_nonneg_iff
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.FamilyTransverse
#print axioms InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.family_twisted_nonneg_iff
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.spectralReflection
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.spectralReflection_involutive
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.spectralReflection_eq_id_iff
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.criticalMirror
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.mirror_fixed_iff
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.reflection_identity_iff_critical
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.evaluation_reflection
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.poleTerm
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.finite_arithmetic_modular_weil_realization
#print axioms InfoGeometry.Physics.ArithmeticModularWeilRealization.family_arithmetic_modular_weil_realization
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.primePowerShift
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.primePowerShift_reflect
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.finitePrimeContribution
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.finitePrimeContribution_reflect
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.shiftedRadical
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetFeature
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetFeature_truncates
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetSynthesis
#print axioms InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetSynthesis_stable

-- ----------------------------------------------------------------------------
-- 6.3: ALL 5 declarations from ArithmeticModularSpectralFaithfulness-Lean4.zip/verification/OptionalAudit.lean
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter.prime_shift_matches_comb
#print axioms InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter.complexFeature
#print axioms InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter.density
#print axioms InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter.synthesis
#print axioms InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter.descended_arithmetic_realization

-- ----------------------------------------------------------------------------
-- 6.4: Key Theorems from All 3 Track A Cross-Lane Bridge Modules
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.tripleToBismutTriple
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.toDiracDrazinData_and_chiralSplit
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.chiralDirac_schur_and_supertrace_bridge
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.chiralPerturbation_supertrace_and_neumann_bridge
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.bismutPeirce_bkmGram_posSemidef
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.bismutPeirce_bkmGram_posDef_of_inj
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.metricFamily_gram_invariant_and_witness
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.chiral_peirce_orthogonal_right_support
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.bismut_exprel_parity_and_heat_supertrace
#print axioms InfoGeometry.Physics.BismutExprelPeirceGramBridge.concrete_witnesses_and_noncommutativity

#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.bkmWeight_eq_logMean
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.bkmInnerProduct_eq_kuboPair
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.modular_kuboMori_bernoulli_todd_unification
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.modular_drazin_bernoulli_todd_matrix_and_zeta_bridge
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.primeGibbsFaithfulState
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.primeGibbs_hermitianBKM_eq_susceptibility
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.grandCanonical_infiniteLimit_and_kleinAdapter_bridge
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.criticalMirror_unified_and_half_density_bridge
#print axioms InfoGeometry.Physics.SouriauWeilFaithfulnessBridge.weil_positivity_vs_convolution_boundary

#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.bkmLogMean_mul_bkmWeight_eq_one
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realClifford_orthogonalFlow_and_blockSign_bridge
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.spectralBerezinian_charDet_bridge
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.frobenius_blaschke_and_criticalMirror_bridge
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realifiedWignerSmithForm
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realifiedWignerSmithForm_nonneg
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realifiedCanonicalWignerSmithForm
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realifiedCanonicalWignerSmithForm_nonneg
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.realifiedWignerSmithForm_symm_and_twisted_iff
#print axioms InfoGeometry.Physics.ModularBlockSpectralGaloisBridge.livsic_wignerSmith_realified_weil_form_and_schur_bridge

-- ----------------------------------------------------------------------------
-- 6.5: Black-Box Acceptance Theorems Defined in This Test Suite
-- ----------------------------------------------------------------------------
#print axioms t16_noncomm_2x2_real
#print axioms t16_noncomm_2x2_complex
#print axioms probe_psd_twisted_nonneg_with_nontrivial_involution
#print axioms probe_pd_noncommuting_involution_refutes_twisted_positivity
#print axioms probe_chiral_bkm_gram_and_metric_witness
#print axioms probe_hermitian_bkm_orthogonal_right_support
#print axioms probe_prime_curvature_jet_truncation
#print axioms probe_critical_mirror_and_finite_weil_realization
#print axioms probe_bismut_exprel_peirce_gram_bridge
#print axioms probe_souriau_weil_faithfulness_bridge
#print axioms probe_modular_block_spectral_galois_bridge

end AxiomPrints

end CrossLanePolarizedWeilFaithfulnessTests
