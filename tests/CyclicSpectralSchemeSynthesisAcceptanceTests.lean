/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.DrazinCyclicModule
import InfoGeometry.Physics.SpectralJetScheme
import InfoGeometry.Physics.SynthesisUniversalQuotient
import InfoGeometry.Physics.SynthesisGrassmannianBundle
import InfoGeometry.Physics.ModularSynthesisSoldering
import InfoGeometry.Physics.SynthesisBerezinianWeilBridge
import InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects
import InfoGeometry.Physics.CoarseGrainedOrbitFibration
import InfoGeometry.Canonical.SynthesisGrassmannianBundle
import InfoGeometry.Canonical.SynthesisBerezinianWeilBridge
import InfoGeometry.Canonical.PlanarFatPointScheme
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.EquivariantJetBundleFibration
import InfoGeometry.Canonical.DoubledCantorJetColimit
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import InfoGeometry.Physics.SpectralJetRankWallExample
import InfoGeometry.Canonical.ONeillPeirceSubmersion
import InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Black-Box Acceptance Tests: Cyclic Spectral Scheme, Synthesis Grassmannian, Soldering & Extensions

Independent black-box acceptance, concrete instantiation, and axiom-audit suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) scan across all 19
   owned modules (`DrazinCyclicModule`, `SpectralJetScheme`, `SynthesisUniversalQuotient`,
   `SynthesisGrassmannianBundle`, `ModularSynthesisSoldering`, `SynthesisBerezinianWeilBridge`,
   `DiscreteGaussBonnetChiralDefects`, `CoarseGrainedOrbitFibration`, `SpectralJetRankWallExample`,
   `Canonical.SynthesisGrassmannianBundle`, `Canonical.SynthesisBerezinianWeilBridge`,
   `Canonical.PlanarFatPointScheme`, `Canonical.EquivariantSpectralJetBundleChernWeil`,
   `Canonical.EquivariantJetBundleFibration`, `Canonical.DoubledCantorJetColimit`,
   `Canonical.ProjectorChernWeilBianchi`, `Canonical.CoarseGrainedOrbitFibration`,
   `Canonical.ONeillPeirceSubmersion`, `Canonical.CoarseGrainedONeillPeirceBridge`), confirming
   zero `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Trap T16 non-commutativity witnesses over `ℝ` and `ℂ` matrix carriers.
3. Concrete non-vacuous behavioral acceptance checks covering R1, R2, R3, and Follow-ups 1–8.
4. Explicit `#print axioms` checks on key exported theorems across the modules.
-/

set_option autoImplicit false

noncomputable section

namespace CyclicSpectralSchemeSynthesisAcceptanceTests

open Matrix Polynomial
open scoped BigOperators InnerProductSpace

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Physics.DrazinCyclicModule,
    `InfoGeometry.Physics.SpectralJetScheme,
    `InfoGeometry.Physics.SynthesisUniversalQuotient,
    `InfoGeometry.Physics.SynthesisGrassmannianBundle,
    `InfoGeometry.Physics.ModularSynthesisSoldering,
    `InfoGeometry.Physics.SynthesisBerezinianWeilBridge,
    `InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects,
    `InfoGeometry.Physics.CoarseGrainedOrbitFibration,
    `InfoGeometry.Canonical.SynthesisGrassmannianBundle,
    `InfoGeometry.Canonical.SynthesisBerezinianWeilBridge,
    `InfoGeometry.Canonical.PlanarFatPointScheme,
    `InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil,
    `InfoGeometry.Canonical.EquivariantJetBundleFibration,
    `InfoGeometry.Canonical.DoubledCantorJetColimit,
    `InfoGeometry.Canonical.ProjectorChernWeilBianchi,
    `InfoGeometry.Canonical.CoarseGrainedOrbitFibration,
    `InfoGeometry.Physics.SpectralJetRankWallExample,
    `InfoGeometry.Canonical.ONeillPeirceSubmersion,
    `InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
    let mut count : Nat := 0
    let mut allAxioms : Array Name := #[]
    for (name, info) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != target then continue
      let isCompilerCtorIdxImpl := !info.isAxiom && match name with
        | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
        | _ => false
      let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
      if isCompilerCtorIdxImpl || isUnsafeRec then continue
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration in audited module {target}: {name}"
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {target}: {name}"
        if !allAxioms.contains ax then
          allAxioms := allAxioms.push ax
      count := count + 1
    if count == 0 then
      throwError "Zero declarations audited in {target}"
    totalCount := totalCount + count
    logInfo m!"AUDIT_MODULE {target}: count={count} axioms={allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_TOTAL_DECLARATIONS: {totalCount}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Witnesses

private def noncommR1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def noncommR2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
private def noncommC1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def noncommC2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
private def noncommC3_1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
private def noncommC3_2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

theorem t16_noncomm_real_2x2 : noncommR1 * noncommR2 ≠ noncommR2 * noncommR1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [noncommR1, noncommR2, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t16_noncomm_complex_2x2 : noncommC1 * noncommC2 ≠ noncommC2 * noncommC1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [noncommC1, noncommC2, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t16_noncomm_complex_3x3 : noncommC3_1 * noncommC3_2 ≠ noncommC3_2 * noncommC3_1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [noncommC3_1, noncommC3_2, Matrix.mul_apply, Fin.sum_univ_three] at h00

theorem t16_real_2x2_cantor :
    (InfoGeometry.Canonical.cantorChiralTriple 1).Γ *
        (InfoGeometry.Canonical.cantorChiralTriple 1).d ≠
      (InfoGeometry.Canonical.cantorChiralTriple 1).d *
        (InfoGeometry.Canonical.cantorChiralTriple 1).Γ :=
  InfoGeometry.Canonical.cantor_2x2_noncomm_witness

theorem t16_real_2x2_orbit :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Physics.CoarseGrainedOrbitFibration.orbitFibration_noncomm_witness_real

theorem t16_real_3x3_planar :
    InfoGeometry.Canonical.PlanarFatPointAlg.planarRadicalX ℝ *
        (InfoGeometry.Canonical.PlanarFatPointAlg.planarRadicalX ℝ)ᵀ ≠
      (InfoGeometry.Canonical.PlanarFatPointAlg.planarRadicalX ℝ)ᵀ *
        InfoGeometry.Canonical.PlanarFatPointAlg.planarRadicalX ℝ :=
  InfoGeometry.Canonical.PlanarFatPointAlg.planarRadicalX_mul_transpose_ne

theorem t16_real_3x3_chern_weil :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  InfoGeometry.Canonical.chern_weil_matrix_noncomm_witness3

theorem t16_complex_2x2_jet :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Physics.SpectralJetScheme.complex_matrix_noncomm_witness

theorem t16_complex_2x2_grassmann :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.matrix2_complex_noncomm_witness

theorem t16_complex_2x2_orbit :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Physics.CoarseGrainedOrbitFibration.orbitFibration_noncomm_witness_complex

theorem t16_real_5x5_rank_wall :
    InfoGeometry.Physics.SpectralJetRankWallExample.N *
        InfoGeometry.Physics.SpectralJetRankWallExample.E20 ≠
      InfoGeometry.Physics.SpectralJetRankWallExample.E20 *
        InfoGeometry.Physics.SpectralJetRankWallExample.N :=
  InfoGeometry.Physics.SpectralJetRankWallExample.matrix_noncomm_witness

theorem t16_complex_2x2_oneill_bridge :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.coarseGrainedONeill_matrix2_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1 Acceptance (`DrazinCyclicModule` & `SpectralJetScheme`)
-- ============================================================================

section R1Acceptance

open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.DrazinCyclicModule
open InfoGeometry.Physics.SpectralJetScheme

private lemma example5_seed_eq_W :
    seed triple A B = W := by
  unfold seed
  rw [curvature_W, triple_Q]
  dsimp [triple]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Γ, W, Q,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]

private lemma example5_seed_ne_zero : seed triple A B ≠ 0 := by
  rw [example5_seed_eq_W]
  intro h0
  have h20 := congrFun (congrFun h0 2) 0
  norm_num [W] at h20

private lemma example5_seed_mul_N_lt_three_ne_zero :
    ∀ m < 3, seed triple A B * triple.N ^ m ≠ 0 := by
  intro m hm
  rw [example5_seed_eq_W, triple_N]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · intro h0
    have h20 := congrFun (congrFun h0 2) 0
    norm_num [W] at h20
  · intro h0
    have h21 := congrFun (congrFun h0 2) 1
    norm_num [W, N, Matrix.mul_apply, Fin.sum_univ_succ] at h21
  · intro h0
    rw [pow_two, NN] at h0
    have h22' := congrFun (congrFun h0 2) 2
    norm_num [W, N2, Matrix.mul_apply, Fin.sum_univ_succ] at h22'

theorem r1_drazin_cyclic_and_local_jet_scheme_acceptance :
    let W0 := seed triple A B
    let hW0 : W0 ≠ 0 := example5_seed_ne_zero
    let hnil : W0 * triple.N ^ triple.k = 0 := seed_mul_N_pow_k_eq_zero triple A B
    minAnnihilatingOrder W0 triple.N triple.k hW0 hnil = 3 ∧
    relAnnihilator W0 triple.N = Ideal.span {Polynomial.X ^ 3} ∧
    IsLocalRing (JetAlgebra 3) ∧
    (jetGenerator 3) ^ 3 = 0 ∧
    (jetGenerator 3) ^ 2 ≠ 0 ∧
    Nonempty ((Polynomial ℝ ⧸ relAnnihilator W0 triple.N) ≃ₐ[ℝ] JetAlgebra 3) ∧
    Nonempty (JetAlgebra 3 ≃ₗ[ℝ] (Fin 3 → ℝ)) ∧
    (∀ j : ℕ, InfoGeometry.Physics.PolarizedChiralCurvatureGram.chiralFeature triple A B j =
      (rightMulN triple.N ^ j) W0) ∧
    (∀ v : Fin triple.k → ℝ,
      chiralSynthesis triple A B v =
        W0 * Polynomial.aeval triple.N
          (∑ j : Fin triple.k, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ))) := by
  intro W0 hW0 hnil
  have htriple_k : triple.k = 3 := rfl
  have hnil3 : W0 * triple.N ^ 3 = 0 := by simpa [htriple_k] using hnil
  have hmin_order : minAnnihilatingOrder W0 triple.N triple.k hW0 hnil = 3 := by
    apply le_antisymm
    · rw [← htriple_k]
      exact minAnnihilatingOrder_le W0 triple.N triple.k hW0 hnil
    · by_contra hlt
      have hlt' : minAnnihilatingOrder W0 triple.N triple.k hW0 hnil < 3 := Nat.lt_of_not_ge hlt
      exact example5_seed_mul_N_lt_three_ne_zero _ hlt'
        (seed_mul_N_pow_minOrder_eq_zero W0 triple.N triple.k hW0 hnil)
  have hann : relAnnihilator W0 triple.N = Ideal.span {Polynomial.X ^ 3} :=
    relAnnihilator_eq_span_X_pow_of_minOrder W0 triple.N 3 (by decide) hnil3
      example5_seed_mul_N_lt_three_ne_zero
  exact ⟨hmin_order, hann, isLocalRing_jetAlgebra 3 (by decide),
    jetGenerator_pow_eq_zero 3, jetGenerator_pow_ne_zero 3 (by decide),
    ⟨relAnnihilatorAlgEquivJetAlgebra W0 triple.N 3 hann⟩,
    ⟨jetAlgebraEquivFin 3⟩,
    fun j => chiralFeature_eq_rightMulN_pow triple A B j,
    fun v => chiralSynthesis_eq_seed_mul_poly triple A B v⟩

private def crtLam2 : Fin 2 → ℂ := ![1, -1]

private lemma crtLam2_inj : Function.Injective crtLam2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [crtLam2] at hij ⊢ <;> norm_num at hij

theorem r1_complex_crt_and_shifted_radical_acceptance :
    let mult : Fin 2 → ℕ := ![2, 1]
    Nonempty ((Polynomial ℂ ⧸ Ideal.span {∏ i : Fin 2, (Polynomial.X - Polynomial.C (crtLam2 i)) ^ (mult i)}) ≃ₐ[ℂ]
      (∀ i : Fin 2, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (crtLam2 i)) ^ (mult i)})) ∧
    (let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
     let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
     let Wc : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
     (shiftedRadical D Q 1) ^ 2 = 0 ∧
     ∀ p ∈ Ideal.span {(Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2},
       (Wc * Q) * Polynomial.aeval D p = 0) := by
  intro mult
  refine ⟨⟨crtComplexJetAlgEquiv crtLam2 crtLam2_inj mult⟩, ?_⟩
  intro D Q Wc
  have hQ : Q * Q = Q := Matrix.one_mul 1
  have hDQ : Commute D Q := Commute.one_right D
  have hnil : (shiftedRadical D Q 1) ^ 2 = 0 := by
    have hshift : shiftedRadical D Q 1 = !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shiftedRadical, D, Q]
    rw [hshift, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hnil, fun p hp => shiftedRadical_nilpotent_ideal_mem Wc D Q 1 Nat.zero_lt_two hQ hDQ hnil hp⟩

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Acceptance (`SynthesisUniversalQuotient`)
-- ============================================================================

section R2Acceptance

open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.DrazinCyclicModule
open InfoGeometry.Physics.SpectralJetScheme
open InfoGeometry.Physics.SynthesisUniversalQuotient

private def prob5 : Fin 5 → ℝ := ![1 / 15, 2 / 15, 3 / 15, 4 / 15, 5 / 15]

private lemma prob5_pos : ∀ i : Fin 5, 0 < prob5 i := by
  intro i
  fin_cases i <;> norm_num [prob5]

theorem r2_cyclic_scheme_synthesis_grassmannian_acceptance :
    let W0 := seed triple A B
    relAnnihilator W0 triple.N = Ideal.span {Polynomial.X ^ 3} ∧
    Nonempty (JetAlgebra 3 ≃ₗ[ℝ] (Polynomial ℝ ⧸ (relAnnihilator W0 triple.N).restrictScalars ℝ)) ∧
    Nonempty ((Polynomial ℝ ⧸ (relAnnihilator W0 triple.N).restrictScalars ℝ) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W0 triple.N 3)) ∧
    Nonempty (((Fin 3 → ℝ) ⧸ LinearMap.ker (krylovSynthesis W0 triple.N 3)) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W0 triple.N 3)) ∧
    Module.finrank ℝ (LinearMap.range (krylovSynthesis W0 triple.N 3)) = 3 ∧
    LinearMap.ker (Matrix.toLin' (InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram prob5
        (fun j : Fin 3 => W0 * triple.N ^ (j : ℕ)))) =
      LinearMap.ker (krylovSynthesis W0 triple.N 3) ∧
    (InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram prob5
        (fun j : Fin 3 => W0 * triple.N ^ (j : ℕ))).PosDef := by
  intro W0
  have hnil3 : W0 * triple.N ^ 3 = 0 := by
    simpa [show triple.k = 3 from rfl] using seed_mul_N_pow_k_eq_zero triple A B
  have hcorr := cyclic_scheme_synthesis_grassmannian_correspondence
    W0 triple.N 3 (by decide) hnil3 example5_seed_mul_N_lt_three_ne_zero prob5 prob5_pos
  have hinj : Function.Injective
      (InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis
        (fun j : Fin 3 => W0 * triple.N ^ (j : ℕ))) := by
    change Function.Injective (krylovSynthesis W0 triple.N 3)
    rw [← LinearMap.ker_eq_bot]
    exact krylovSynthesis_ker_eq_bot_of_minOrder W0 triple.N 3 (by decide) hnil3
      example5_seed_mul_N_lt_three_ne_zero
  exact ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.1, hcorr.2.2.2.2.1, hcorr.2.2.2.2.2,
    bkm_gram_posDef_of_synthesis_injective prob5 prob5_pos _ hinj⟩

/-- Rank-deficient synthesis frame `F_deg = ![E₀₀, 0]` proving `ker(S* K_ρ S) = ker S ≠ ⊥`. -/
theorem r2_rank_deficient_kernel_equality_acceptance :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let Fdeg : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 0; 0, 0], 0]
    let vNull : Fin 2 → ℝ := ![0, 1]
    LinearMap.ker (Matrix.toLin' (InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram p Fdeg)) =
      LinearMap.ker (synthesisLinear Fdeg) ∧
    vNull ∈ LinearMap.ker (synthesisLinear Fdeg) ∧
    vNull ≠ 0 ∧
    Nonempty (((Fin 2 → ℝ) ⧸ LinearMap.ker (synthesisLinear Fdeg)) ≃ₗ[ℝ]
      LinearMap.range (synthesisLinear Fdeg)) := by
  intro p Fdeg vNull
  have hp : ∀ i : Fin 2, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  have hvker : vNull ∈ LinearMap.ker (synthesisLinear Fdeg) := by
    rw [LinearMap.mem_ker, synthesisLinear_apply]
    unfold InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis
    rw [Fin.sum_univ_two]
    simp [Fdeg, vNull]
  have hvne : vNull ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    norm_num [vNull] at h1
  exact ⟨ker_bkm_gram_linear_eq_ker_synthesis p hp Fdeg, hvker, hvne, ⟨synthesisQuotientEquiv Fdeg⟩⟩

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Acceptance (`SynthesisGrassmannianBundle`, `ModularSynthesisSoldering`,
--            `SynthesisBerezinianWeilBridge`)
-- ============================================================================

section R3Acceptance

open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SynthesisUniversalQuotient
open InfoGeometry.Physics.SynthesisGrassmannianBundle
open InfoGeometry.Physics.ModularSynthesisSoldering
open InfoGeometry.Physics.SynthesisBerezinianWeilBridge

private def r3Frame2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 0; 0, 0], !![0, 0; 0, 1]]

private def r3Prob2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma r3Prob2_pos : ∀ i : Fin 2, 0 < r3Prob2 i := by
  intro i; fin_cases i <;> norm_num [r3Prob2]

private lemma r3Frame2_gram :
    gram r3Prob2 r3Frame2 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  change InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair r3Prob2 (r3Frame2 i) (r3Frame2 j) = _
  unfold InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair
    InfoGeometry.Canonical.FiniteTomitaKuboMori.hsPair
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;>
    simp [r3Frame2, r3Prob2, Fin.sum_univ_two, InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same]

theorem r3_grassmannian_bundle_and_connection_acceptance :
    let S : Unit → ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := fun _ => synthesisLinear r3Frame2
    let A := bkmWeightedFrame r3Prob2 r3Frame2
    let Ginv : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let hleft : Ginv * (Aᵀ * A) = 1 := by
      rw [bkmWeightedFrame_gram_eq r3Prob2 r3Prob2_pos r3Frame2, r3Frame2_gram]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv]
    let hright : (Aᵀ * A) * Ginv = 1 := by
      rw [bkmWeightedFrame_gram_eq r3Prob2 r3Prob2_pos r3Frame2, r3Frame2_gram]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv]
    let C := CertifiedGramPseudoinverse.ofInvertibleGram A Ginv (by simp [Ginv]) hleft hright
    let P_const : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![1, 0; 0, 0]
    let f : ℝ → ℂ := fun s => (s : ℂ) + 1
    let ψ : ℝ → Fin 2 → ℂ := fun s => ![(s : ℂ) ^ 2, 0]
    (Function.Injective (LinearMap.ker (S ())).subtype ∧
      Function.Surjective (S ()).rangeRestrict ∧
      LinearMap.range (LinearMap.ker (S ())).subtype = LinearMap.ker (S ()).rangeRestrict) ∧
    Module.finrank ℝ (quotientSpace S ()) = 2 ∧
    (C.observableProjector * C.observableProjector = C.observableProjector ∧
      C.observableProjectorᵀ = C.observableProjector ∧
      C.observableProjector * A = A) ∧
    grassmannVecConnection P_const (fun s => f s • ψ s) 1 =
      deriv f 1 • ψ 1 + f 1 • grassmannVecConnection P_const ψ 1 := by
  intro S A Ginv hleft hright C P_const f ψ
  have hconst : HasConstantRank S 2 := by
    intro _
    have hinj : Function.Injective (S ()) := by
      intro v w hvw
      have h00 := congrFun (congrFun hvw 0) 0
      have h11 := congrFun (congrFun hvw 1) 1
      ext i
      fin_cases i
      · simpa [S, synthesisLinear_apply, synthesis, r3Frame2, Fin.sum_univ_two] using h00
      · simpa [S, synthesisLinear_apply, synthesis, r3Frame2, Fin.sum_univ_two] using h11
    have hEq : (Fin 2 → ℝ) ≃ₗ[ℝ] classifyingMap S () := LinearEquiv.ofInjective (S ()) hinj
    rw [← hEq.finrank_eq, Module.finrank_fin_fun]
  have hf : DifferentiableAt ℝ f 1 := by
    exact (Complex.ofRealCLM.differentiableAt.add (differentiableAt_const (1 : ℂ)))
  have hψ : DifferentiableAt ℝ ψ 1 := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · exact Complex.ofRealCLM.differentiableAt.pow 2
    · exact differentiableAt_const (0 : ℂ)
  have hproj : ∀ s, P_const s *ᵥ ψ s = ψ s := by
    intro s
    ext i
    fin_cases i <;> simp [P_const, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨fiber_short_exact S (), locallyFreeQuotient_finrank_eq S hconst (),
    ⟨C.observableProjector_idem, C.observableProjector_symm, C.observableProjector_mul_self_left⟩,
    grassmannVecConnection_leibniz P_const f ψ 1 hf hψ hproj⟩

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

attribute [local instance 100] LieRing.ofAssociativeRing

private def r3Flip (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def r3TElem : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v i := v (r3Flip i)
  invFun v i := v (r3Flip i)
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def r3PMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma r3PMat_sq : r3PMat * r3PMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [r3PMat, Matrix.mul_apply, Fin.sum_univ_two]

private def r3UElem : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun X := r3PMat * X * r3PMat
  invFun X := r3PMat * X * r3PMat
  left_inv X := by
    calc
      r3PMat * (r3PMat * X * r3PMat) * r3PMat = (r3PMat * r3PMat) * X * (r3PMat * r3PMat) := by
        noncomm_ring
      _ = X := by rw [r3PMat_sq, one_mul, mul_one]
  right_inv X := by
    calc
      r3PMat * (r3PMat * X * r3PMat) * r3PMat = (r3PMat * r3PMat) * X * (r3PMat * r3PMat) := by
        noncomm_ring
      _ = X := by rw [r3PMat_sq, one_mul, mul_one]
  map_add' X Y := by noncomm_ring
  map_smul' c X := by simp

private def r3THom : Multiplicative (ZMod 2) →* ((Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) where
  toFun g := if g.toAdd = 0 then 1 else r3TElem
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if g₁.toAdd + g₂.toAdd = 0 then 1 else r3TElem) =
      (if g₁.toAdd = 0 then 1 else r3TElem) * (if g₂.toAdd = 0 then 1 else r3TElem)
    rcases zmod2_cases g₁.toAdd with h1 | h1 <;>
      rcases zmod2_cases g₂.toAdd with h2 | h2
    · rw [h1, h2, add_zero, ite_eq_left rfl, one_mul]
    · rw [h1, h2, zero_add, ite_eq_right h10, ite_eq_left rfl, one_mul]
    · rw [h1, h2, add_zero, ite_eq_right h10, ite_eq_left rfl, mul_one]
    · have hadd : g₁.toAdd + g₂.toAdd = 0 := by rw [h1, h2]; rfl
      rw [hadd, ite_eq_left rfl, h1, h2, ite_eq_right h10]
      ext v i
      fin_cases i <;> rfl

private def r3UHom : Multiplicative (ZMod 2) →* (Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) where
  toFun g := if g.toAdd = 0 then 1 else r3UElem
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if g₁.toAdd + g₂.toAdd = 0 then 1 else r3UElem) =
      (if g₁.toAdd = 0 then 1 else r3UElem) * (if g₂.toAdd = 0 then 1 else r3UElem)
    rcases zmod2_cases g₁.toAdd with h1 | h1 <;>
      rcases zmod2_cases g₂.toAdd with h2 | h2
    · rw [h1, h2, add_zero, ite_eq_left rfl, one_mul]
    · rw [h1, h2, zero_add, ite_eq_right h10, ite_eq_left rfl, one_mul]
    · rw [h1, h2, add_zero, ite_eq_right h10, ite_eq_left rfl, mul_one]
    · have hadd : g₁.toAdd + g₂.toAdd = 0 := by rw [h1, h2]; rfl
      rw [hadd, ite_eq_left rfl, h1, h2, ite_eq_right h10]
      ext X i j
      exact congrFun (congrFun (r3UElem.left_inv X).symm i) j

theorem r3_modular_soldering_equivariance_and_lie_acceptance :
    let Eeq : EquivariantSynthesis (Multiplicative (ZMod 2)) (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
      { S := synthesisLinear r3Frame2
        T := r3THom
        U := r3UHom
        equivariant := fun g v => by
          rcases zmod2_cases g.toAdd with hg | hg
          · change (synthesisLinear r3Frame2) ((if g.toAdd = 0 then 1 else r3TElem) v) =
              (if g.toAdd = 0 then 1 else r3UElem) ((synthesisLinear r3Frame2) v)
            rw [hg, ite_eq_left rfl, ite_eq_left rfl]
            rfl
          · have h10 : (1 : ZMod 2) ≠ 0 := by decide
            change (synthesisLinear r3Frame2) ((if g.toAdd = 0 then 1 else r3TElem) v) =
              (if g.toAdd = 0 then 1 else r3UElem) ((synthesisLinear r3Frame2) v)
            rw [hg, ite_eq_right h10]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [synthesisLinear_apply, synthesis, r3Frame2, r3TElem, r3UElem, r3PMat,
                r3Flip, Fin.sum_univ_two] }
    (∀ g v w, bkmPullbackMetric r3Prob2 r3Frame2 (Eeq.T g v) (Eeq.T g w) =
      bkmPullbackMetric r3Prob2 r3Frame2 v w) ∧
    (∀ L : LieIntertwiner ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ),
      ∀ ξ η v, L.S (L.dT ⁅ξ, η⁆ v) = L.dU ξ (L.dU η (L.S v)) - L.dU η (L.dU ξ (L.S v))) ∧
    (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < bkmPullbackMetric r3Prob2 r3Frame2 v v) ∧
    (let Ginv : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let hleft : Ginv * gram r3Prob2 r3Frame2 = 1 := by
       rw [r3Frame2_gram]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv]
     let hright : gram r3Prob2 r3Frame2 * Ginv = 1 := by
       rw [r3Frame2_gram]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv]
     bkmPhaseSoldering r3Prob2 r3Frame2 0 Ginv hleft hright (![1, 0], ![2, 4]) =
       (![1, 0], ![1, 2])) := by
  intro Eeq
  have hiso : ∀ g X Y, kuboPair r3Prob2 (Eeq.U g X) (Eeq.U g Y) = kuboPair r3Prob2 X Y := by
    intro g X Y
    rcases zmod2_cases g.toAdd with hg | hg
    · change kuboPair r3Prob2 ((if g.toAdd = 0 then 1 else r3UElem) X)
          ((if g.toAdd = 0 then 1 else r3UElem) Y) = kuboPair r3Prob2 X Y
      rw [hg, ite_eq_left rfl]
      rfl
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      change kuboPair r3Prob2 ((if g.toAdd = 0 then 1 else r3UElem) X)
          ((if g.toAdd = 0 then 1 else r3UElem) Y) = kuboPair r3Prob2 X Y
      rw [hg, ite_eq_right h10]
      unfold kuboPair hsPair kuboAction
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp [r3UElem, r3PMat, r3Prob2, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same]
      ring
  have hinj : Function.Injective (synthesis r3Frame2) := by
    intro v w hvw
    have h00 := congrFun (congrFun hvw 0) 0
    have h11 := congrFun (congrFun hvw 1) 1
    ext i
    fin_cases i
    · simpa [synthesis, r3Frame2, Fin.sum_univ_two] using h00
    · simpa [synthesis, r3Frame2, Fin.sum_univ_two] using h11
  refine ⟨fun g v w => equivariant_bkmPullback_invariant r3Prob2 r3Frame2 Eeq rfl hiso g v w,
    fun L ξ η v => lieIntertwiner_bracket L ξ η v,
    fun v hv => bkmPullbackMetric_posDef_of_injective r3Prob2 r3Prob2_pos r3Frame2 hinj hv,
    ?_⟩
  intro Ginv hleft hright
  rw [bkmPhaseSoldering_apply, r3Frame2_gram]
  refine Prod.ext rfl ?_
  ext i
  fin_cases i
  · simp
  · simp; norm_num

theorem r3_berezinian_gns_and_master_acceptance :
    -- 1. Graded Berezinian Schur complement identity on concrete 1⊕1 matrix
    (let A : Matrix (Fin 1) (Fin 1) ℝ := !![5]
     let D : Matrix (Fin 1) (Fin 1) ℝ := !![2]
     let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let C : Matrix (Fin 1) (Fin 1) ℝ := !![3]
     let Dinv : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
     gradedBerezinian A D B C Dinv = 7 / 4 ∧
     (Matrix.fromBlocks A B C D).det / (D.det ^ 2) = gradedBerezinian A D B C Dinv) ∧
    -- 2. GNS / Kolmogorov Hilbert realization (`K_{ij}`, `‖v‖_K²`, `ker K = ker S`, `DenseRange`)
    (let gns := kolmogorovGNSMap r3Prob2 r3Prob2_pos r3Frame2
     ⟪gns (Pi.single 0 1), gns (Pi.single 0 1)⟫_ℝ = kolmogorovKernel r3Prob2 r3Frame2 0 0 ∧
     ⟪gns (Pi.single 0 1), gns (Pi.single 1 1)⟫_ℝ = 0 ∧
     ‖gns ![3, 4]‖ ^ 2 = kuboPair r3Prob2 (synthesis r3Frame2 ![3, 4]) (synthesis r3Frame2 ![3, 4]) ∧
     LinearMap.ker gns = LinearMap.ker (synthesisLinear r3Frame2) ∧
     DenseRange gns) ∧
    -- 3. 5×5 Jordan-Dirac positive-metric obstruction
    (¬ ∃ H : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDefMetric H ∧
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.Dᵀ * H =
        H * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.D) := by
  refine ⟨?_, ?_, example5_no_posMetric⟩
  · intro A D B C Dinv
    have hDinv : D * Dinv = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D, Dinv]
    have hD : D.det ≠ 0 := by
      simp [D]
    have hval : gradedBerezinian A D B C Dinv = 7 / 4 := by
      unfold gradedBerezinian
      simp [A, D, B, C, Dinv]
      norm_num
    exact ⟨hval, gradedBerezinian_schur_eq_fromBlocks_div A D B C Dinv hDinv hD⟩
  · intro gns
    have h01 : ⟪gns (Pi.single 0 1), gns (Pi.single 1 1)⟫_ℝ = 0 := by
      rw [kolmogorovGNSMap_basis_inner r3Prob2 r3Prob2_pos r3Frame2 0 1]
      change gram r3Prob2 r3Frame2 0 1 = 0
      rw [r3Frame2_gram]
      simp
    exact ⟨kolmogorovGNSMap_basis_inner r3Prob2 r3Prob2_pos r3Frame2 0 0,
      h01,
      kolmogorovGNSMap_norm_sq r3Prob2 r3Prob2_pos r3Frame2 ![3, 4],
      kolmogorovGNSMap_ker_eq_synthesis_ker r3Prob2 r3Prob2_pos r3Frame2,
      kolmogorovGNSMap_denseRange r3Prob2 r3Prob2_pos r3Frame2⟩

end R3Acceptance

-- ============================================================================
-- Section 6: Follow-up 1 (`P_S` vs `P_D` Obstruction & Scheme Weil Positivity)
-- ============================================================================

section FollowUp1Acceptance

open InfoGeometry.Canonical
open InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
open InfoGeometry.Physics.SynthesisGrassmannianBundle
open InfoGeometry.Physics.SynthesisBerezinianWeilBridge

/-- Concrete `3 × 3` complex `ChiralHodgeDrazin` with nontrivial `activeProj = diag(1, 1, 0)`
showing `F.grassmannProj` (`P_S`) and `C.activeProj` (`P_D`) fail to commute in
`susceptibility_chiralHodge_commutator_bridge`. -/
private def testChiralHodgeDrazin3 : ChiralHodgeDrazin (Matrix (Fin 3) (Fin 3) ℂ) where
  d := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  δ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  Γ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
  ΔD := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  k := 1
  d_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_anticomm_d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_anticomm_delta := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  comm_ΔD := by
    unfold ChiralHodgeDiracDatum.laplacian
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  drazin_ΔD := by
    unfold ChiralHodgeDiracDatum.laplacian
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  nilpotent_rad := by
    unfold ChiralHodgeDiracDatum.laplacian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  comm_gamma_ΔD := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  comm_dirac_ΔD := by
    unfold ChiralHodgeDiracDatum.dirac
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem followup1_ps_pd_noncomm_and_weil_scheme_acceptance :
    (∃ (F : SusceptibilitySynthesisFrame (Fin 2) (Fin 1)) (P_D : Matrix (Fin 2) (Fin 2) ℂ),
      P_D * P_D = P_D ∧ P_Dᴴ = P_D ∧
      F.grassmannProj * P_D ≠ P_D * F.grassmannProj) ∧
    (∃ F3 : SusceptibilitySynthesisFrame (Fin 3) (Fin 1),
      F3.grassmannProj * testChiralHodgeDrazin3.activeProj ≠
        testChiralHodgeDrazin3.activeProj * F3.grassmannProj ∧
      (F3.grassmannProj * testChiralHodgeDrazin3.activeProj) *
          (F3.grassmannProj * testChiralHodgeDrazin3.activeProj) -
          F3.grassmannProj * testChiralHodgeDrazin3.activeProj =
        F3.grassmannProj * (-projCommutator F3.grassmannProj testChiralHodgeDrazin3.activeProj) *
          testChiralHodgeDrazin3.activeProj) ∧
    -- Concrete Weil positivity ↔ scheme trivial involution & transverse lift to T = id
    (let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
       { toFun := fun v _ => v 0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
     let T_swap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
       { toFun := fun v => ![v 1, v 0]
         map_add' := fun v w => by ext i; fin_cases i <;> rfl
         map_smul' := fun c v => by ext i; fin_cases i <;> rfl }
     let B : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x y => x 0 * y 0
     ¬ (∀ v : Fin 2 → ℝ, 0 ≤ B (S v) (S (T_swap v))) ∧
     (∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
       Disjoint (LinearMap.ker S) (LinearMap.range (LinearMap.id - T)) →
       (∀ v, S (T v) = S v) → T = LinearMap.id)) := by
  refine ⟨witness_PS_PD_noncommuting, ?_, ?_⟩
  · let A3 : Matrix (Fin 3) (Fin 1) ℂ := !![1; 0; 1]
    let G3 : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)⁻¹]
    have hAA : A3ᴴ * A3 = !![(2 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j; simp [A3, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    have hGAA : G3 * (A3ᴴ * A3) = 1 := by
      rw [hAA]; ext i j; fin_cases i; fin_cases j; simp [G3, Matrix.mul_apply]
    let F3 : SusceptibilitySynthesisFrame (Fin 3) (Fin 1) :=
      { A := A3
        G_plus := G3
        penrose_right := by simp only [Matrix.mul_assoc]; rw [hGAA, Matrix.mul_one]
        penrose_inner := by rw [hGAA, Matrix.one_mul]
        G_plus_hermitian := by ext i j; fin_cases i; fin_cases j; simp [G3] }
    have hbridge := susceptibility_chiralHodge_commutator_bridge F3 testChiralHodgeDrazin3
    have hne : F3.grassmannProj * testChiralHodgeDrazin3.activeProj ≠
        testChiralHodgeDrazin3.activeProj * F3.grassmannProj := by
      intro hcomm
      have h02 := congrFun (congrFun hcomm 0) 2
      simp [F3, SusceptibilitySynthesisFrame.grassmannProj, A3, G3,
        ChiralHodgeDrazin.activeProj, ChiralHodgeDiracDatum.laplacian, testChiralHodgeDrazin3,
        Matrix.mul_apply, Fin.sum_univ_three] at h02
      norm_num [Matrix.vecMul, dotProduct] at h02
    exact ⟨F3, hne, hbridge.1⟩
  · intro S T_swap B
    have hT2 : T_swap.comp T_swap = LinearMap.id := by
      ext v i
      fin_cases i <;> simp [T_swap]
    have hB_def : ∀ w : Fin 1 → ℝ, 0 ≤ B w w ∧ (B w w = 0 → w = 0) := by
      intro w
      refine ⟨mul_self_nonneg (w 0), fun h => ?_⟩
      ext i
      fin_cases i
      exact mul_self_eq_zero.mp h
    have hB_sub : ∀ w u₁ u₂ : Fin 1 → ℝ, B w (u₁ - u₂) = B w u₁ - B w u₂ := by
      intro w u₁ u₂
      simp [B, mul_sub]
    constructor
    · intro hpos
      have htriv := (weil_positivity_iff_scheme_trivial_involution S T_swap hT2 B hB_def hB_sub).mp hpos
      have h10 := congrFun (htriv ![1, 0]) 0
      simp [S, T_swap] at h10
    · intro T hdisj hscheme
      exact scheme_trivial_involution_implies_eq_id_of_transverse S T hdisj hscheme

end FollowUp1Acceptance

-- ============================================================================
-- Section 7: Follow-up 2 (Simplicial 0/1/2-Simplex Nerve)
-- ============================================================================

section FollowUp2Acceptance

open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.DrazinCyclicModule

theorem followup2_simplicial_nerve_acceptance :
    (∀ Q A B : Matrix (Fin 2) (Fin 2) ℝ,
      Q * Q = Q → Commute Q A ∨ Commute Q B →
      Q * A * (1 - Q) * B * Q - Q * B * (1 - Q) * A * Q = 0) ∧
    (oneSimplexBKMForm prob5).IsSymm ∧
    0 < oneSimplexBKMForm prob5 A A ∧
    triangleHolonomy triple.Q A B = -triple.peirceCurvature A B ∧
    simplicialThreeTensor triple 2 ![B, A, 1] = -simplicialThreeTensor triple 2 ![A, B, 1] ∧
    simplicialThreeTensor triple 2 ![A, B, 1] ≠ 0 := by
  have hAne : A ≠ 0 := by
    intro h0
    have h30 := congrFun (congrFun h0 3) 0
    norm_num [A] at h30
  exact ⟨fun Q X Y hQ hc => zeroSimplex_commuting_zero_curvature Q X Y hQ hc,
    oneSimplexBKMForm_isSymm prob5,
    oneSimplexBKMForm_pos prob5 prob5_pos hAne,
    triangleHolonomy_eq_neg_peirceCurvature triple A B,
    simplicialThreeTensor_antisymm triple 2 A B 1,
    simplicialThreeTensor_witness5_nonzero⟩

end FollowUp2Acceptance

-- ============================================================================
-- Section 8: Follow-up 3 (`PlanarFatPointScheme` & `DiscreteGaussBonnetChiralDefects`)
-- ============================================================================

section FollowUp3Acceptance

open InfoGeometry.Canonical
open InfoGeometry.Canonical.PlanarFatPointAlg
open InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects

theorem followup3_planar_fat_point_acceptance :
    (xGen : PlanarFatPointAlg ℝ) ^ 2 = 0 ∧
    (yGen : PlanarFatPointAlg ℝ) ^ 2 = 0 ∧
    (xGen : PlanarFatPointAlg ℝ) * yGen = 0 ∧
    Function.Injective (toMatrixAlgHom ℝ) ∧
    peirceTriangleSimplex_algHom (canonicalPeirceTriangleSimplex ℝ) = toMatrixAlgHom ℝ ∧
    Nonempty ((MvPolynomial (Fin 2) ℝ ⧸ originMaximalIdeal ℝ ^ 2) ≃ₐ[ℝ] PlanarFatPointAlg ℝ) ∧
    (let f : MvPolynomial (Fin 2) ℝ :=
       MvPolynomial.C 2 + MvPolynomial.C 3 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
     triangleDifferenceEval (1 / 2 : ℝ) f =
       jetEval ℝ f + (1 / 2 : ℝ) • quadraticRemainder (1 / 2 : ℝ) f) ∧
    triangleDifferenceEval (1 / 2 : ℝ) (MvPolynomial.C 2 + MvPolynomial.C 3 * MvPolynomial.X 0 +
        MvPolynomial.C 5 * MvPolynomial.X 1) =
      jetEval ℝ (MvPolynomial.C 2 + MvPolynomial.C 3 * MvPolynomial.X 0 +
        MvPolynomial.C 5 * MvPolynomial.X 1) :=
  ⟨xGen_sq, yGen_sq, xGen_mul_yGen, toMatrixAlgHom_injective ℝ,
   peirceTriangleSimplex_algHom_eq_toMatrixAlgHom ℝ,
   ⟨quotientSchemeEquiv ℝ⟩,
   triangleDifferenceEval_eq_jetEval_add_smul (1 / 2 : ℝ) (by norm_num) _,
   triangleDifferenceEval_linear_exact (1 / 2 : ℝ) (by norm_num) 2 3 5⟩

theorem followup3_discrete_gauss_bonnet_and_chiral_defects_acceptance :
    totalCurvatureDefect fullereneC60 = 6 * ((fullereneC60.V : ℤ) - (fullereneC60.E : ℤ) + (fullereneC60.F : ℤ)) ∧
    fullereneC60.faceCount 5 = 12 ∧
    stoneWalesPairCurvature (stoneWalesDipoleShift 12 0).1 (stoneWalesDipoleShift 12 0).2 =
      stoneWalesPairCurvature 12 0 ∧
    (¬ ∃ c : Fin 5 → ZMod 2, ∀ i : Fin 5, c (i + 1) = c i + 1) ∧
    (¬ ∃ c : Fin 7 → ZMod 2, ∀ i : Fin 7, c (i + 1) = c i + 1) ∧
    (InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.peirceCurvature
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B ≠ 0 ∧
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.chiralFeature
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B 2 ≠ 0 ∧
      (InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.Γ *
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.Q).trace = 1) := by
  have h567 : fullereneC60.faceSupport ⊆ {5, 6, 7} := by
    intro n hn
    simp only [fullereneC60, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    rcases hn with rfl | rfl <;> simp
  have hS2 : (fullereneC60.V : ℤ) - (fullereneC60.E : ℤ) + (fullereneC60.F : ℤ) = 2 := by
    norm_num [fullereneC60]
  have h7 : fullereneC60.faceCount 7 = 0 := by
    simp [fullereneC60]
  have hdef := defect_nonzero_peirce_and_chiral_index
  exact ⟨trivalent_discrete_gauss_bonnet fullereneC60,
    fullerene_twelve_pentagons fullereneC60 h567 hS2 h7,
    stone_wales_curvature_invariant 12 0,
    pentagon_heptagon_z2_frustration.1,
    pentagon_heptagon_z2_frustration.2,
    hdef.1, hdef.2.1, hdef.2.2.1⟩

end FollowUp3Acceptance

-- ============================================================================
-- Section 9: Follow-up 4 (`EquivariantSpectralJetBundleChernWeil` & `CoarseGrainedOrbitFibration`)
-- ============================================================================

section FollowUp4Acceptance

open InfoGeometry.Canonical
open InfoGeometry.Physics.CoarseGrainedOrbitFibration
open InfoGeometry.Physics.ModularSynthesisSoldering
open InfoGeometry.Physics.SynthesisUniversalQuotient

private def testFaithfulState2 : KuboMoriBogoliubov.FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 4, 3 / 4]
  p_pos := by intro i; fin_cases i <;> norm_num
  p_sum := by simp [Fin.sum_univ_two]; norm_num

theorem followup4_chern_weil_wall_crossing_and_bianchi_acceptance :
    (0 : ℝ) ∈ witnessJetFamily.constantLengthStratum 1 ∧
    (2 : ℝ) ∈ witnessJetFamily.constantLengthStratum 3 ∧
    Disjoint (witnessJetFamily.constantLengthStratum 1) (witnessJetFamily.constantLengthStratum 3) ∧
    (∀ P dP₁ dP₂ : Matrix (Fin 2) (Fin 2) ℝ,
      projectorCurvatureForm P dP₁ dP₂ = -projectorCurvatureForm P dP₂ dP₁) ∧
    gradedSupercurvature
        (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.fromBlocks !![3, 0; 0, 4] (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 !![2]) = 5 ∧
    (∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (dP : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ddP : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      P * P = P → (∀ a, dP a = dP a * P + P * dP a) → (∀ a b, ddP a b = ddP b a) →
      P * (dCurvature P dP ddP 0 1 0 + dCurvature P dP ddP 1 0 0 +
        dCurvature P dP ddP 0 0 1) * P = 0) := by
  have hstr : gradedSupercurvature
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.fromBlocks !![3, 0; 0, 4] (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 !![2]) = 5 := by
    rw [gradedSupercurvature_fromBlocks]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  exact ⟨witnessJetFamily_at_zero_len1,
    witnessJetFamily_nonzero_len3 2 (by norm_num),
    witnessJetFamily.constantLengthStratum_disjoint (by decide),
    projectorCurvatureForm_skew,
    hstr,
    fun P dP ddP hP hdP hddP => projected_chern_weil_bianchi P dP ddP hP hdP hddP 0 1 0⟩

theorem followup4_coarse_grained_orbit_fibration_acceptance :
    let p := testFaithfulState2.eigenvalues
    let hp := testFaithfulState2.p_pos
    let cgMap := CoarseGrainingMap.diagonalPinch p hp
    let F2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 1; 0, 0], !![0, 0; 0, 1]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 5]
    (Commute L testFaithfulState2.densityMatrix ∧
      testFaithfulState2.bkmInnerProduct
        (H * testFaithfulState2.densityMatrix - testFaithfulState2.densityMatrix * H)
        (InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction p L) = 0 ∧
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p
        (H * testFaithfulState2.densityMatrix - testFaithfulState2.densityMatrix * H)
        (InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction p L) = 0) ∧
    (∀ δρ : Matrix (Fin 2) (Fin 2) ℂ,
      ∃ Hc Lc : Matrix (Fin 2) (Fin 2) ℂ,
        Commute Lc (densityMatC testFaithfulState2) ∧
        δρ = verticalOrbitTangent testFaithfulState2 Hc + horizontalBKMTangent testFaithfulState2 Lc ∧
        Matrix.trace ((verticalOrbitTangent testFaithfulState2 Hc)ᴴ * horizontalBKMTangent testFaithfulState2 Lc) = 0) ∧
    (∀ v : Fin 2 → ℝ,
      bkmPullbackMetric p (fun i => cgMap.proj (F2 i)) v v ≤ bkmPullbackMetric p F2 v v) ∧
    (LinearMap.ker (synthesisLinear F2) ≤ LinearMap.ker (synthesisLinear (fun i => cgMap.proj (F2 i))) ∧
      LinearMap.ker (bkmPullbackMetric p F2) ≤ LinearMap.ker (bkmPullbackMetric p (fun i => cgMap.proj (F2 i)))) ∧
    (InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p (cgMap.proj !![0, 1; 0, 0])
        (cgMap.proj !![0, 1; 0, 0]) <
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p !![0, 1; 0, 0] !![0, 1; 0, 0]) := by
  intro p hp cgMap F2 H L
  have hcomm : Commute L testFaithfulState2.densityMatrix := by
    rw [commute_densityMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [L]
    · simp [L]
    · exact (hij rfl).elim
  refine ⟨⟨hcomm,
      vertical_bkm_real_orthogonal_to_kuboAction testFaithfulState2 H L hcomm,
      vertical_kuboPair_real_orthogonal_to_kuboAction testFaithfulState2 H L hcomm⟩,
    fun δρ => ?_,
    fun v => coarseGraining_bkm_monotone p cgMap F2 v,
    ⟨coarseGraining_ker_nested p cgMap F2, coarseGraining_gram_ker_nested p hp cgMap F2⟩,
    diagonalPinch_twoByTwo_witness⟩
  obtain ⟨Hc, Lc, hc, hdec, _, htr⟩ := tangent_vertical_horizontal_decomp testFaithfulState2 δρ
  exact ⟨Hc, Lc, hc, hdec, htr⟩

end FollowUp4Acceptance

-- ============================================================================
-- Section 10: Follow-up 5 (`EquivariantJetBundleFibration` & `DoubledCantorJetColimit`)
-- ============================================================================

section FollowUp5Acceptance

open InfoGeometry.Canonical

@[instance_reducible]
private def flipAction2 : MulAction (Multiplicative (ZMod 2)) (Fin 2) where
  smul g i := if g.toAdd = 0 then i else (if i = 0 then 1 else 0)
  one_smul i := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then i else if i = 0 then 1 else 0) = i
    rw [toAdd_one, ite_eq_left rfl]
  mul_smul g₁ g₂ i := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if g₁.toAdd + g₂.toAdd = 0 then i else if i = 0 then 1 else 0) =
      if g₁.toAdd = 0 then (if g₂.toAdd = 0 then i else if i = 0 then 1 else 0)
      else (if (if g₂.toAdd = 0 then i else if i = 0 then 1 else 0) = 0 then 1 else 0)
    rcases zmod2_cases g₁.toAdd with h1 | h1 <;>
      rcases zmod2_cases g₂.toAdd with h2 | h2
    · rw [h1, h2, add_zero, ite_eq_left rfl, ite_eq_left rfl]
    · rw [h1, h2, zero_add, ite_eq_right h10, ite_eq_left rfl]
    · rw [h1, h2, add_zero, ite_eq_right h10, ite_eq_left rfl, ite_eq_right h10]
    · have hadd : g₁.toAdd + g₂.toAdd = 0 := by rw [h1, h2]; rfl
      rw [hadd, ite_eq_left rfl, h1, h2, ite_eq_right h10]
      fin_cases i <;> rfl

attribute [local instance] flipAction2

theorem followup5_equivariant_jet_fibration_acceptance :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let hΓ : Γ * Γ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, Matrix.mul_apply, Fin.sum_univ_two]
    let F := kleinPinJetFibration (Fin 2) Γ hΓ
    (∀ (k : ℕ) (g : Multiplicative (ZMod 2)) (ξ : F.J k),
      F.projToBase k (g • ξ) = g • F.projToBase k ξ) ∧
    (∀ (g : Multiplicative (ZMod 2)) (s : F.HolonomicJetSection) (k : ℕ) (x : Fin 2),
      algCartanContactForm k (fun m y => ((F.actHolonomic g s).lift m y).2.2) x = 0) ∧
    (∀ (k : ℕ) (s : ∀ m, Fin 2 → AlgebraicJetFiber m ℝ) (x : Fin 2),
      algCartanContactForm k s x = 0 ↔ algJetStepProj k (s (k + 1) x) = s k x) ∧
    (∀ t : ℝ, cartanContact1Form (fun u => u ^ 2) (fun u => ![u ^ 2, 2 * u]) t = 0) := by
  intro Γ hΓ F
  refine ⟨fun k g ξ => F.projToBase_equivariant k g ξ,
    fun g s k x => kleinPin_holonomic_algCartanContactForm_eq_zero hΓ (F.actHolonomic g s) k x,
    fun k s x => algCartanContactForm_eq_zero_iff k s x,
    fun t => ?_⟩
  have hderiv : deriv (fun u : ℝ => u ^ 2) t = 2 * t := by simp
  unfold cartanContact1Form
  rw [hderiv]
  simp

theorem followup5_doubled_cantor_jet_colimit_acceptance :
    (∀ n : ℕ,
      (cantorChiralTriple (n + 1)).k = 2 ∧
      (cantorChiralTriple (n + 1)).N ≠ 0 ∧
      (cantorChiralTriple (n + 1)).N ^ 2 = 0) ∧
    (∀ n : ℕ, Function.Injective (cantorMatrixEmbed n)) ∧
    (∀ n m (h : n ≤ m), Function.Injective (cantorHoppingTower.toFunctor.map (CategoryTheory.homOfLE h))) ∧
    (∀ (c : CategoryTheory.Limits.Cocone cantorHoppingTower.toFunctor),
      CategoryTheory.Limits.IsColimit c →
      Nonempty (cantorHoppingColimit ≅ c.pt)) ∧
    (∀ (T : CantorJetTower ℝ) (c : CategoryTheory.Limits.Cocone T.toFunctor),
      CategoryTheory.Limits.IsColimit c →
      Nonempty (cantorUniqueInfinity T ≅ c.pt)) :=
  ⟨cantorChiralTriple_succ_drazin_exact,
   cantorMatrixEmbed_injective,
   fun _ _ h => cantorHoppingTower_map_injective h,
   fun _ hc => ⟨cantorHoppingColimit_universal hc⟩,
   fun T _ hc => cantorUniqueInfinity_universal_nonempty T hc⟩

end FollowUp5Acceptance

-- ============================================================================
-- Section 11: Follow-up 6 (`ProjectorChernWeilBianchi`,
--             `Canonical.CoarseGrainedOrbitFibration`, `SpectralJetRankWallExample`)
-- ============================================================================

section FollowUp6Acceptance

open InfoGeometry.Canonical.ProjectorChernWeilBianchi
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Physics.SpectralJetRankWallExample

theorem followup6_projector_chern_weil_bianchi_acceptance :
    (let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     let a : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
     let b : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 3, 0]
     let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 4, 0]
     let ab : Matrix (Fin 2) (Fin 2) ℝ := 0
     let bc : Matrix (Fin 2) (Fin 2) ℝ := 0
     let ca : Matrix (Fin 2) (Fin 2) ℝ := 0
     Matrix.trace (curvatureJet P a b c ab ca +
       curvatureJet P b c a bc ab + curvatureJet P c a b ca bc) = 0 ∧
     ((1 - P) * (1 - P) = 1 - P ∧ P * (1 - P) = 0 ∧ (1 - P) * P = 0) ∧
     (P * a * P = 0 ∧ (1 - P) * a * (1 - P) = 0 ∧ a = P * a * (1 - P) + (1 - P) * a * P) ∧
     (P * a * b * P = P * a * (1 - P) * b * P ∧ P * b * a * P = P * b * (1 - P) * a * P) ∧
     (curvature P a b = P * a * (1 - P) * b * P - P * b * (1 - P) * a * P ∧
       curvature P a b = oneillIntegrability P a b - oneillIntegrability P b a)) ∧
    (∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (D E H : Matrix (Fin 2) (Fin 2) ℝ →+ Matrix (Fin 2) (Fin 2) ℝ),
      Leibniz D → Leibniz E → Leibniz H → P * P = P →
      D (E P) = E (D P) → E (H P) = H (E P) → H (D P) = D (H P) →
      P * (D (curvature P (E P) (H P)) + E (curvature P (H P) (D P)) +
        H (curvature P (D P) (E P))) * P = 0) := by
  refine ⟨?_, fun P D E H hD hE hH hP hDE hEH hHD =>
    chern_weil_bianchi P D E H hD hE hH hP hDE hEH hHD⟩
  intro P a b c ab bc ca
  have hP : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have ha : a * P + P * a = a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, a]
  have hb : b * P + P * b = b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, b]
  have hc : c * P + P * c = c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, c]
  exact ⟨chern_weil_trace_bianchi P a b c ab bc ca hP ha hb hc,
    oneill_peirce_maurer_cartan_correspondence P a b hP ha hb⟩

theorem followup6_canonical_coarse_grained_orbit_acceptance :
    let B := InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric
      testFaithfulState2.eigenvalues (fun i : Fin 2 => Matrix.diagonal (Pi.single i (1 : ℝ)))
    let P_pinch : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear (Fin 2)
    let C : OrthogonalCoarseGraining (InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm testFaithfulState2.eigenvalues) :=
      { P := P_pinch
        idempotent := InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear_idem
        selfAdjoint := InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear_kubo_symm
          testFaithfulState2.eigenvalues }
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 3]
    (InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm testFaithfulState2.eigenvalues X X =
      InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm testFaithfulState2.eigenvalues (C.P X) (C.P X) +
        InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm testFaithfulState2.eigenvalues
          (C.vertical X) (C.vertical X)) ∧
    (∃ A L : Matrix (Fin 2) (Fin 2) ℝ,
      Commute (Matrix.diagonal testFaithfulState2.eigenvalues) L ∧
      X = (A * Matrix.diagonal testFaithfulState2.eigenvalues -
          Matrix.diagonal testFaithfulState2.eigenvalues * A) +
        kuboResponse testFaithfulState2 L ∧
      densityMetric testFaithfulState2
        (A * Matrix.diagonal testFaithfulState2.eigenvalues -
          Matrix.diagonal testFaithfulState2.eigenvalues * A)
        (kuboResponse testFaithfulState2 L) = 0) ∧
    (orbitGenerator testFaithfulState2.eigenvalues X)ᵀ =
      -(orbitGenerator testFaithfulState2.eigenvalues X) ∧
    (∀ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), B = B → S.ker ≤ (LinearMap.id.comp S).ker) := by
  intro B P_pinch C X
  have hXsym : Xᵀ = X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  exact ⟨C.pythagoras X,
    orbit_bkm_decomposition testFaithfulState2 X,
    orbit_generator_skew testFaithfulState2.eigenvalues X hXsym,
    fun S _ => nested_kernel S LinearMap.id⟩

theorem followup6_spectral_jet_rank_wall_acceptance :
    wallFamily.length 0 = 1 ∧
    wallFamily.length 2 = 3 ∧
    wallFamily.length (-1) = 3 ∧
    Module.finrank ℝ (LinearMap.range (InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.synthesis
      (K := ℝ) (W 0) InfoGeometry.Physics.SpectralJetRankWallExample.N)) = 1 ∧
    Module.finrank ℝ (LinearMap.range (InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.synthesis
      (K := ℝ) (W 2) InfoGeometry.Physics.SpectralJetRankWallExample.N)) = 3 ∧
    (∀ t : ℝ, wallFamily.length t % 2 = 1) ∧
    Disjoint (wallFamily.stratum 1) (wallFamily.stratum 3) ∧
    curvature (0 : M) 0 0 = 0 := by
  refine ⟨wall_length_zero, wall_length_nonzero 2 (by norm_num),
    wall_length_nonzero (-1) (by norm_num), ?_, ?_, parity_does_not_jump,
    wallFamily.strata_disjoint (by decide), constant_projector_curvature_zero 0⟩
  · have hr := wall_rank 0
    simp at hr
    exact hr
  · have hr := wall_rank 2
    simp at hr
    exact hr

end FollowUp6Acceptance

-- ============================================================================
-- Section 12: Follow-up 7 (`ONeillPeirceSubmersion`)
-- ============================================================================

section FollowUp7Acceptance

open InfoGeometry.Canonical.ONeillPeirceSubmersion

theorem followup7_oneill_peirce_submersion_acceptance :
    -- 1. Concrete Pauli 2x2 witness: A_O'Neill and F_P nonzero with HS squared norm 4
    (let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
     let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
     let A := pauliONeillSplit.oneillATensor X Y
     let F := pauliONeillSplit.grassmannCurvature X Y
     A ≠ 0 ∧ F ≠ 0 ∧ Matrix.trace (Aᴴ * A) = 4 ∧ Matrix.trace (Fᴴ * F) = 4) ∧
    -- 2. Rank-1 balanced O'Neill vs Grassmannian squared-norm equality
    (let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
     let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
     Matrix.trace ((pauliONeillSplit.oneillATensor X Y)ᴴ * pauliONeillSplit.oneillATensor X Y) =
       Matrix.trace ((pauliONeillSplit.grassmannCurvature X Y)ᴴ * pauliONeillSplit.grassmannCurvature X Y)) ∧
    -- 3. Strict positivity of O'Neill base sectional curvature for nonzero holonomy
    (let S : ONeillPeirceSplit ℝ (Fin 2) :=
       { P := !![1, 0; 0, 0]
         Q := !![0, 0; 0, 1]
         P_idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
         Q_idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
         P_add_Q := by ext i j; fin_cases i <;> fin_cases j <;> simp
         P_mul_Q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
         Q_mul_P := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
     let B : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
       fun U V => (Uᵀ * V).trace
     let Xr : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
     let Yr : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
     0 < oneillBaseSectionalCurvature S B 0 Xr Yr) := by
  refine ⟨oneill_pauli_witness_norms, ?_, ?_⟩
  · intro X Y
    have hX : Xᴴ = X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    have hY : Yᴴ = Y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
    have hαX : pauliONeillSplit.liftBlock X = rankOneOp ![0, 1] ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [HermitianONeillPeirceSplit.liftBlock, pauliONeillSplit, X, rankOneOp,
          Matrix.mul_apply, Fin.sum_univ_two]
    have hαY : pauliONeillSplit.liftBlock Y = rankOneOp ![0, Complex.I] ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [HermitianONeillPeirceSplit.liftBlock, pauliONeillSplit, Y, rankOneOp,
          Matrix.mul_apply, Fin.sum_univ_two]
    have hbal :
        vecInner ![0, (1 : ℂ)] ![0, 1] * vecInner ![0, Complex.I] ![0, Complex.I] *
            (vecInner ![1, (0 : ℂ)] ![1, 0] * vecInner ![1, (0 : ℂ)] ![1, 0]) =
          vecInner ![1, (0 : ℂ)] ![1, 0] * vecInner ![1, (0 : ℂ)] ![1, 0] *
            (vecInner ![0, (1 : ℂ)] ![0, Complex.I] * vecInner ![0, Complex.I] ![0, 1]) := by
      simp [vecInner, Fin.sum_univ_two]
    exact trace_oneillATensor_sq_eq_trace_grassmann_sq_of_rankOne_balanced
      pauliONeillSplit hX hY ![0, 1] ![1, 0] ![0, Complex.I] ![1, 0] hαX hαY hbal
  · intro S B Xr Yr
    have hB_pos : ∀ U : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ B U U ∧ (B U U = 0 → U = 0) := by
      intro U
      have hsq : B U U = ∑ i : Fin 2, ∑ j : Fin 2, (U i j) ^ 2 := by
        simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two]
        ring
      refine ⟨?_, fun h0 => ?_⟩
      · rw [hsq]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · rw [hsq] at h0
        have h00 : (U 0 0) ^ 2 + (U 0 1) ^ 2 + ((U 1 0) ^ 2 + (U 1 1) ^ 2) = 0 := by
          simpa [Fin.sum_univ_two, add_assoc] using h0
        have h00_0 : U 0 0 = 0 := sq_eq_zero_iff.mp (by
          linarith [sq_nonneg (U 0 0), sq_nonneg (U 0 1), sq_nonneg (U 1 0), sq_nonneg (U 1 1)])
        have h01_0 : U 0 1 = 0 := sq_eq_zero_iff.mp (by
          linarith [sq_nonneg (U 0 0), sq_nonneg (U 0 1), sq_nonneg (U 1 0), sq_nonneg (U 1 1)])
        have h10_0 : U 1 0 = 0 := sq_eq_zero_iff.mp (by
          linarith [sq_nonneg (U 0 0), sq_nonneg (U 0 1), sq_nonneg (U 1 0), sq_nonneg (U 1 1)])
        have h11_0 : U 1 1 = 0 := sq_eq_zero_iff.mp (by
          linarith [sq_nonneg (U 0 0), sq_nonneg (U 0 1), sq_nonneg (U 1 0), sq_nonneg (U 1 1)])
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00_0, h01_0, h10_0, h11_0]
    have hhol : S.oneillLiftHolonomy Xr Yr ≠ 0 := by
      intro h0
      have h11 := congr_fun (congr_fun h0 1) 1
      simp [ONeillPeirceSplit.oneillLiftHolonomy, S, Xr, Yr] at h11
    exact oneillBaseSectionalCurvature_pos_of_holonomy_ne_zero S B hB_pos hhol

end FollowUp7Acceptance

-- ============================================================================
-- Section 13: Follow-up 8 (`CoarseGrainedONeillPeirceBridge`)
-- ============================================================================

section FollowUp8Acceptance

open InfoGeometry.Canonical.ONeillPeirceSubmersion
open InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge

theorem followup8_coarse_grained_oneill_peirce_bridge_acceptance :
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let S := densityCentralizerONeillSplit p
     let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
     let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
     let LX := hermitianLiouvillian X
     let LY := hermitianLiouvillian Y
     LXᴴ = LX ∧
     LYᴴ = LY ∧
     (S.oneillATensor LX LY =
       S.liftBlock LX * (S.liftBlock LY)ᴴ - S.liftBlock LY * (S.liftBlock LX)ᴴ ∧
      S.grassmannCurvature LX LY =
       (S.liftBlock LY)ᴴ * S.liftBlock LX - (S.liftBlock LX)ᴴ * S.liftBlock LY) ∧
     (S.liftBlock LX (0, 1) (1, 1) = 1) ∧
     (S.liftBlock LX (0, 0) (1, 1) = 0) ∧
     (S.liftBlock LX (0, 1) (0, 1) = 0)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) := by
  refine ⟨?_, coarseGrainedONeill_matrix2_noncomm_witness⟩
  intro p S X Y LX LY
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> norm_num at hij
  have hX : Xᴴ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hY : Yᴴ = Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hdiag : S.liftBlock LX (0, 1) (1, 1) = 1 := by
    have h := liftBlock_adSuperOp_of_injective_diag_right hp X Fin.zero_ne_one
    simpa [X, S, LX] using h
  refine ⟨hermitianLiouvillian_herm hX, hermitianLiouvillian_herm hY,
    centralizer_orbit_oneill_duality p hX hY,
    hdiag,
    liftBlock_adSuperOp_of_injective_eq_zero_of_diag_or_offDiag hp X (Or.inl rfl),
    liftBlock_adSuperOp_of_injective_eq_zero_of_diag_or_offDiag hp X (Or.inr Fin.zero_ne_one)⟩

end FollowUp8Acceptance

-- ============================================================================
-- Section 14: Explicit `#print axioms` Audit on Key Exported & Acceptance Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Physics.DrazinCyclicModule.relAnnihilator_eq_span_X_pow_of_minOrder
#print axioms InfoGeometry.Physics.DrazinCyclicModule.simplicialThreeTensor_witness5_nonzero
#print axioms InfoGeometry.Physics.SpectralJetScheme.isLocalRing_jetAlgebra
#print axioms InfoGeometry.Physics.SpectralJetScheme.crtComplexJetAlgEquiv
#print axioms InfoGeometry.Physics.SynthesisUniversalQuotient.cyclic_scheme_synthesis_grassmannian_correspondence
#print axioms InfoGeometry.Physics.SynthesisUniversalQuotient.ker_bkm_gram_linear_eq_ker_synthesis
#print axioms InfoGeometry.Physics.SynthesisGrassmannianBundle.grassmannVecConnection_leibniz
#print axioms InfoGeometry.Physics.SynthesisGrassmannianBundle.witness_PS_PD_noncommuting
#print axioms InfoGeometry.Physics.ModularSynthesisSoldering.equivariant_bkmPullback_invariant
#print axioms InfoGeometry.Physics.ModularSynthesisSoldering.lie_intertwiner_of_hasDerivAt
#print axioms InfoGeometry.Physics.SynthesisBerezinianWeilBridge.kolmogorovGNSMap_denseRange
#print axioms InfoGeometry.Physics.SynthesisBerezinianWeilBridge.cyclic_spectral_scheme_synthesis_grassmannian_correspondence
#print axioms InfoGeometry.Canonical.weil_positivity_iff_scheme_trivial_involution
#print axioms InfoGeometry.Canonical.PlanarFatPointAlg.triangleDifferenceEval_eq_jetEval_add_smul
#print axioms InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects.trivalent_discrete_gauss_bonnet
#print axioms InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects.odd_cycle_z2_frustration
#print axioms InfoGeometry.Canonical.projected_chern_weil_bianchi
#print axioms InfoGeometry.Canonical.witnessJetFamily_nonzero_len3
#print axioms InfoGeometry.Physics.CoarseGrainedOrbitFibration.tangent_vertical_horizontal_decomp
#print axioms InfoGeometry.Physics.CoarseGrainedOrbitFibration.coarseGraining_bkm_monotone
#print axioms InfoGeometry.Canonical.kleinPinJetFibration
#print axioms InfoGeometry.Canonical.algCartanContactForm_eq_zero_iff
#print axioms InfoGeometry.Canonical.cantorUniqueInfinity_universal
#print axioms InfoGeometry.Canonical.cantorChiralTriple_succ_drazin_exact

-- Follow-up 6: ProjectorChernWeilBianchi, Canonical.CoarseGrainedOrbitFibration,
-- EquivariantSpectralJetBundleChernWeil, SpectralJetRankWallExample (Audit.lean coverage)
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.vertical
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.vertical_killed
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.decomposition
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.horizontal_vertical
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.vertical_horizontal
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.pythagoras
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.coarse_le_fine
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.coarse_eq_iff
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.OrthogonalCoarseGraining.pullback_monotonicity
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.nested_kernel
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitPart
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitGenerator
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbit_generator_skew
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizer_commutes
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbit_part_commutator
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.response_inverse
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverse_response
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric_response
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.densityMetric_nonnegative
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.density_orthogonal
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.horizontal_score_commutes
#print axioms InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbit_bkm_decomposition
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.degeneracy
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.degeneracy_mono
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.degeneracy_top
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.length
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.length_exact
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.length_le_iff
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.length_le_bound
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.stratum
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.stratum_zero
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.stratum_succ
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.strata_disjoint
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.stratum_cover
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.exact_at_stratum
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.rank_at_stratum
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.frameAt
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.grassmannAt
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.SpectralJetFamily.length_transport
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.degeneracy_closed
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.length_superlevel_open
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.successor_stratum_locally_closed
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ContinuousJetFrame
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ContinuousJetFrame.totalImage
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ContinuousJetFrame.trivialization
#print axioms InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ContinuousJetFrame.trivialization_over_base
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvature
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvature_skew
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvature_supported
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.tangent_move
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.tangent_move_complement
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.triple_compression_zero
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvatureJet
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.compressed_curvatureJet
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.chern_weil_bianchi_jet
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.Leibniz
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.derivative_tangent
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.derivative_curvature
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.chern_weil_bianchi
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.adjoint
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.adjoint_mul
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.adjoint_sub
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvature_covariant
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.adjoint_pow
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.adjoint_neg_lift
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_compress_left
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_odd_product
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_odd_product_right
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_curvatureJet
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.chern_weil_trace_bianchi
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_adjoint
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.trace_curvature_power_invariant
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.supertrace
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.supertrace_curvature_power_invariant
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.fixed_grading_supertrace_invariant
#print axioms InfoGeometry.Canonical.ProjectorChernWeilBianchi.oneill_peirce_maurer_cartan_correspondence
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.M
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.N
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.N2
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.E20
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.E21
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.E22
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.W
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.N_sq
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.N_cube
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.W_mul_N
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.W_mul_N_sq
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.seed_nonzero
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.second_nonzero
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.exact_at_zero
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.exact_away
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.wallFamily
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.wall_length_zero
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.wall_length_nonzero
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.wall_length
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.wall_rank
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.parity_does_not_jump
#print axioms InfoGeometry.Physics.SpectralJetRankWallExample.constant_projector_curvature_zero

-- Follow-up 7 & 8: ONeillPeirceSubmersion & CoarseGrainedONeillPeirceBridge
#print axioms InfoGeometry.Canonical.ONeillPeirceSubmersion.oneill_pauli_witness_norms
#print axioms InfoGeometry.Canonical.ONeillPeirceSubmersion.trace_oneillATensor_sq_eq_trace_grassmann_sq_of_rankOne_balanced
#print axioms InfoGeometry.Canonical.ONeillPeirceSubmersion.oneillBaseSectionalCurvature_pos_of_holonomy_ne_zero
#print axioms InfoGeometry.Canonical.ONeillPeirceSubmersion.HermitianONeillPeirceSplit.oneill_and_grassmann_factorization
#print axioms InfoGeometry.Canonical.ONeillPeirceSubmersion.HermitianONeillPeirceSplit.trace_oneillATensor_sq_sub_trace_grassmann_sq
#print axioms InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.densityCentralizerONeillSplit
#print axioms InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.hermitianLiouvillian_herm
#print axioms InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.centralizer_orbit_oneill_duality
#print axioms InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.liftBlock_adSuperOp_of_injective_eq_zero_of_diag_or_offDiag
#print axioms InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge.coarseGrainedONeill_matrix2_noncomm_witness

#print axioms r1_drazin_cyclic_and_local_jet_scheme_acceptance
#print axioms r2_cyclic_scheme_synthesis_grassmannian_acceptance
#print axioms r3_grassmannian_bundle_and_connection_acceptance
#print axioms r3_modular_soldering_equivariance_and_lie_acceptance
#print axioms r3_berezinian_gns_and_master_acceptance
#print axioms followup1_ps_pd_noncomm_and_weil_scheme_acceptance
#print axioms followup2_simplicial_nerve_acceptance
#print axioms followup3_planar_fat_point_acceptance
#print axioms followup3_discrete_gauss_bonnet_and_chiral_defects_acceptance
#print axioms followup4_chern_weil_wall_crossing_and_bianchi_acceptance
#print axioms followup4_coarse_grained_orbit_fibration_acceptance
#print axioms followup5_equivariant_jet_fibration_acceptance
#print axioms followup5_doubled_cantor_jet_colimit_acceptance
#print axioms followup6_projector_chern_weil_bianchi_acceptance
#print axioms followup6_canonical_coarse_grained_orbit_acceptance
#print axioms followup6_spectral_jet_rank_wall_acceptance
#print axioms followup7_oneill_peirce_submersion_acceptance
#print axioms followup8_coarse_grained_oneill_peirce_bridge_acceptance

end AxiomPrints

end CyclicSpectralSchemeSynthesisAcceptanceTests
