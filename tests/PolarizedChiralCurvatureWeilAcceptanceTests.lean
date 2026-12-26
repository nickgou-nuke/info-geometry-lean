/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Physics.PolarizedChiralCurvatureGram
import InfoGeometry.Physics.OperatorWeightedWeilPositivity
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
import InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
import InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge
import InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Canonical.FiveGeneralizationsSynthesis
import InfoGeometry.Canonical.ModularDrazinApplicationsBridge
import InfoGeometry.Canonical.GrandCanonicalSouriauMetric
import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance Tests: Polarized Chiral Curvature–Weil Positive Realization

Independent black-box acceptance, concrete instantiation, and axiom-audit suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over all 7
   new/updated modules (`ChiralHodgeDiracDrazinBerezinianBridge`, `ChiralHodgeDrazinBerezinianLocalIndex`,
   `ChiralHodgeDrazinBerezinianJetExample`, `PolarizedChiralCurvatureGram`,
   `OperatorWeightedWeilPositivity`, `KleinPinPolarizedWeilDescent`, and
   `PolarizedChiralCurvatureWeilBridge`).
2. Trap T16 non-commutativity witnesses (`Fin 2` over `ℝ`/`ℂ`, `Fin 4` over `ℝ`, `Fin 5` over `ℝ`)
   and Trap T17 constructive non-vacuity (`jordanEquivariantChiralFamily`, `jordanPolarizedFamily`,
   `jordanPolarizedPinFamily`).
3. Concrete verification of the 5D Jordan-Dirac witness (`[0, 0, 1, 0]`, `diag(1/5, 1/5, 1/5, 0)`,
   ordinary `2/5`, twisted `-2/5`, `jordan_collapsed_weil_nonneg`, `jordan_second_gram_positive`)
   and all 10 principal theorems across `PolarizedChiralCurvatureGram`,
   `OperatorWeightedWeilPositivity`, and `KleinPinPolarizedWeilDescent`.
4. Concrete instantiation of every cross-module bridge theorem in
   `InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge`, including
   `polarized_chiral_weil_seven_module_synthesis`.
5. Explicit `#print axioms` checks on key theorems and acceptance witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace PolarizedChiralCurvatureWeilAcceptanceTests

open Matrix
open scoped BigOperators Matrix ComplexOrder

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge,
    `InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex,
    `InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample,
    `InfoGeometry.Physics.PolarizedChiralCurvatureGram,
    `InfoGeometry.Physics.OperatorWeightedWeilPositivity,
    `InfoGeometry.Physics.KleinPinPolarizedWeilDescent,
    `InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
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
-- Section 2: Trap T16 Non-Commutativity & Trap T17 Non-Vacuity Witnesses
-- ============================================================================

section TrapT16T17Acceptance

open InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent

theorem t16_all_carriers_noncomm :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
    (d * δ ≠ δ * d) ∧
    (A * B ≠ B * A) :=
  ⟨bridge_noncomm_fin2_real,
   bridge_noncomm_fin2_complex,
   bridge_noncomm_fin4_real,
   d_delta_noncomm,
   A_B_noncomm⟩

theorem t17_constructive_families_nonvacuous :
    (jordanEquivariantChiralFamily.T () = triple) ∧
    (jordanPolarizedFamily.p () = jordanUniformDensity) ∧
    (InfoGeometry.Canonical.KleinPinMultiplierComparison.defect
      jordanPolarizedPinFamily.E.multiplier = 0) :=
  ⟨rfl, rfl, rfl⟩

end TrapT16T17Acceptance

-- ============================================================================
-- Section 3: Exact 5D Jordan-Dirac Witness & All 10 Principal Theorems
-- ============================================================================

section PrincipalTheoremsAnd5DWitness

open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent

/-- Exact 5D Jordan-Dirac witness acceptance: moments `[0, 0, 1, 0]`,
BKM Gram `diag(1/5, 1/5, 1/5, 0)`, ordinary form `2/5`, twisted Weil form `-2/5`,
collapsed reflected features nonnegative (`≥ 0`), and `jordan_second_gram_positive`. -/
theorem witness_5d_jordan_dirac_exact :
    ((fun j : Fin 4 => chiralCurvatureMoment triple A B j.1) = ![0, 0, 1, 0]) ∧
    (curvatureGram jordanUniformDensity triple A B Fin.val =
      Matrix.diagonal ![(1 / 5 : ℝ), 1 / 5, 1 / 5, 0]) ∧
    (gramForm jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec = 2 / 5) ∧
    (operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap jordanTestVec = -2 / 5) ∧
    (∀ w : Fin 2 → ℝ,
      0 ≤ operatorWeil jordanUniformDensity
        (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap w) ∧
    (0 ≤ operatorWeil jordanUniformDensity
        (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap ![1, -1]) ∧
    (0 < FiniteTomitaKuboMori.kuboPair jordanUniformDensity
      (chiralFeature triple A B 2) (chiralFeature triple A B 2)) :=
  ⟨jordan_signed_moments,
   jordan_bkm_gram_eq_diag,
   jordan_even_ordinary_gram_eq,
   jordan_even_operator_weil_eq,
   jordan_collapsed_weil_nonneg,
   jordan_collapsed_weil_nonneg ![1, -1],
   jordan_second_gram_positive jordanUniformDensity jordanUniformDensity_pos⟩

/-- Concrete acceptance of Principal Theorems 1–5 (`PolarizedChiralCurvatureGram`). -/
theorem principal_theorems_1_to_5_acceptance :
    -- 1. kubo_pair_drazin
    (FiniteTomitaKuboMori.kuboPair jordanUniformDensity
        (chiralFeature triple A B 0) (chiralFeature triple A B 2) =
      ∑ ij : FaithfulModularDrazin.Mode (Fin 5),
        FiniteTomitaKuboMori.flatten (chiralFeature triple A B 0) ij *
          ((FaithfulModularDrazin.rightWeight jordanUniformDensity *
            ((FaithfulModularDrazin.generatorDrazin jordanUniformDensity).inverse *
              (FaithfulModularDrazin.delta jordanUniformDensity - 1) +
            (FaithfulModularDrazin.generatorDrazin jordanUniformDensity).radical)) *ᵥ
              FiniteTomitaKuboMori.flatten (chiralFeature triple A B 2)) ij) ∧
    -- 2. gramForm_eq_matrix
    (gramForm jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec =
      ∑ i, ∑ j, jordanTestVec i * gram jordanUniformDensity jordanEvenFeatures i j *
        jordanTestVec j) ∧
    -- 3. gram_kernel
    (gramForm jordanUniformDensity jordanEvenFeatures ![0, 0] ![0, 0] = 0 ↔
      synthesis jordanEvenFeatures (![0, 0] : Fin 2 → ℝ) = 0) ∧
    -- 4. curvatureGram_swap
    (curvatureGram jordanUniformDensity triple B A (Fin.val : Fin 4 → ℕ) =
      curvatureGram jordanUniformDensity triple A B (Fin.val : Fin 4 → ℕ)) ∧
    -- 5. nonzero_moment_detected
    (0 < FiniteTomitaKuboMori.kuboPair jordanUniformDensity
      (chiralFeature triple A B 2) (chiralFeature triple A B 2)) :=
  ⟨kubo_pair_drazin jordanUniformDensity (chiralFeature triple A B 0) (chiralFeature triple A B 2),
   gramForm_eq_matrix jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec,
   gram_kernel jordanUniformDensity jordanUniformDensity_pos jordanEvenFeatures ![0, 0],
   curvatureGram_swap jordanUniformDensity triple A B Fin.val,
   nonzero_moment_detected jordanUniformDensity jordanUniformDensity_pos triple A B 2
     (by rw [graded_second_nonzero]; norm_num)⟩

private def testRhSelfDualSpectrum : Fin 2 → ℂ :=
  ![((1 / 2 : ℝ) : ℂ) + Complex.I, ((1 / 2 : ℝ) : ℂ) - Complex.I]

private lemma testRhSelfDualSpectrum_inj : Function.Injective testRhSelfDualSpectrum := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have him := congrArg Complex.im hij
    simp [testRhSelfDualSpectrum] at him
    norm_num at him
  · exfalso
    have him := congrArg Complex.im hij
    simp [testRhSelfDualSpectrum] at him
    norm_num at him
  · rfl

private lemma testRhSelfDualSpectrum_symm (i : Fin 2) :
    testRhSelfDualSpectrum i = 1 - star (testRhSelfDualSpectrum i) := by
  fin_cases i <;> apply Complex.ext <;> simp [testRhSelfDualSpectrum] <;> norm_num

/-- Concrete acceptance of Principal Theorems 6–10 (`OperatorWeightedWeilPositivity`
& `KleinPinPolarizedWeilDescent`). -/
theorem principal_theorems_6_to_10_acceptance :
    -- 6. operator_weil_positivity_iff_kernel
    ((∀ v : Fin 2 → ℝ, 0 ≤ operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap v) ↔
      ∀ v : Fin 2 → ℝ, synthesis jordanEvenFeatures (v - twist jordanSwap v) = 0) ∧
    -- 7. operator_weil_positivity_iff_features
    ((∀ v : Fin 2 → ℝ, 0 ≤ operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap v) ↔
      ∀ i : Fin 2, jordanEvenFeatures (jordanSwap i) = jordanEvenFeatures i) ∧
    -- 8. reflected_pair_negative (distinct even features produce strictly negative test)
    (operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap
      (basisVector 0 - basisVector (jordanSwap 0)) < 0) ∧
    -- 9. operator_critical_line_criterion on self-dual finite spectrum with σ = id
    ((∀ v : Fin 2 → ℝ, 0 ≤ operatorWeil jordanUniformDensity jordanEvenFeatures id v) ↔
      ∀ i : Fin 2, (testRhSelfDualSpectrum i).re = 1 / 2) ∧
    -- 10. PolarizedFamily.polarized_chiral_curvature_weil_positive_realization
    (let q0 : KleinGlobalBerezinianDescent.StrictFactor.BaseQuot (X := Unit) := Quotient.mk _ ()
     let j0 : Fin 2 → ℕ := fun _ => 2
     let arch0 : (Fin 2 → ℝ) → ℝ := fun v =>
       jordanPolarizedFamily.descendedWeil q0 j0 id v
     let pole0 : (Fin 2 → ℝ) → ℝ := fun _ => 0
     let test0 : (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ => 0
     (∀ v : Fin 2 → ℝ, 0 ≤ arch0 v + pole0 v + WeilPrimeDistribution.primeTerm (test0 v)) ↔
       ∀ i : Fin 2, (testRhSelfDualSpectrum i).re = 1 / 2) := by
  have h6 := operator_weil_positivity_iff_kernel jordanUniformDensity jordanUniformDensity_pos
    jordanEvenFeatures jordanSwap (fun i => by fin_cases i <;> rfl)
  have h7 := operator_weil_positivity_iff_features jordanUniformDensity jordanUniformDensity_pos
    jordanEvenFeatures jordanSwap (fun i => by fin_cases i <;> rfl)
  have hne01 : jordanEvenFeatures 0 ≠ jordanEvenFeatures (jordanSwap 0) := by
    intro heq
    have hdiag := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ =>
      FiniteTomitaKuboMori.kuboPair jordanUniformDensity M (jordanEvenFeatures 0)) heq
    have hk : FiniteTomitaKuboMori.kuboPair jordanUniformDensity
        (jordanEvenFeatures 0) (jordanEvenFeatures 0) = 1 / 5 := by
      have h00 := congrFun (congrFun jordan_bkm_gram_eq_diag 0) 0
      unfold curvatureGram InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram at h00
      simpa [jordanEvenFeatures] using h00
    have hk02 : FiniteTomitaKuboMori.kuboPair jordanUniformDensity
        (jordanEvenFeatures 1) (jordanEvenFeatures 0) = 0 := by
      have h20 := congrFun (congrFun jordan_bkm_gram_eq_diag 2) 0
      unfold curvatureGram InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram at h20
      simpa [jordanEvenFeatures] using h20
    change FiniteTomitaKuboMori.kuboPair jordanUniformDensity (jordanEvenFeatures 0) (jordanEvenFeatures 0) =
      FiniteTomitaKuboMori.kuboPair jordanUniformDensity (jordanEvenFeatures 1) (jordanEvenFeatures 0) at hdiag
    rw [hk, hk02] at hdiag
    norm_num at hdiag
  have h8 := reflected_pair_negative jordanUniformDensity jordanUniformDensity_pos
    jordanEvenFeatures jordanSwap (fun i => by fin_cases i <;> rfl) 0 hne01
  have h9 := operator_critical_line_criterion jordanUniformDensity jordanUniformDensity_pos
    jordanEvenFeatures id (fun _ => rfl) (fun _ h => (h rfl).elim)
    testRhSelfDualSpectrum testRhSelfDualSpectrum_inj testRhSelfDualSpectrum_symm
    id Function.surjective_id
  refine ⟨h6, h7, h8, h9, ?_⟩
  intro q0 j0 arch0 pole0 test0
  have hprime0 : ∀ v : Fin 2 → ℝ, WeilPrimeDistribution.primeTerm (test0 v) = 0 := by
    intro v
    unfold WeilPrimeDistribution.primeTerm WeilPrimeDistribution.primeKernel
    simp [test0]
  refine jordanPolarizedFamily.polarized_chiral_curvature_weil_positive_realization
    q0 j0 id (fun _ => rfl) (fun _ h => (h rfl).elim)
    testRhSelfDualSpectrum testRhSelfDualSpectrum_inj testRhSelfDualSpectrum_symm
    id Function.surjective_id test0 arch0 pole0 (fun v => by simp [arch0, pole0, hprime0 v])

end PrincipalTheoremsAnd5DWitness

-- ============================================================================
-- Section 4: Cross-Module Bridge Acceptance (`PolarizedChiralCurvatureWeilBridge`)
-- ============================================================================

section CrossModuleBridgeAcceptance

open InfoGeometry.Canonical
open InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent

private def accPrimeEnsemble : PrimeCavityEnsembleLegendre.CavityEnsemble where
  primes := {2, 3}
  prime_mem := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  nonempty := ⟨2, by simp⟩

private def accHQ1 : Matrix (Fin 1) (Fin 1) ℂ := 0
private def accW1 : Matrix (Fin 1) (Fin 1) ℂ := 1
private def accR1 : Matrix (Fin 1) (Fin 1) ℂ := ((-Complex.I)) • 1

private lemma accHQ1_herm : accHQ1.IsHermitian := by
  ext i j; simp [accHQ1]

private lemma accR1_cert :
    LivsicWignerSmithGramBridge.livsicEffPlus accHQ1 accW1 1 0 * accR1 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [LivsicWignerSmithGramBridge.livsicEffPlus, accHQ1, accW1, accR1]

private def accDualObs0 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if i = 2 ∧ j = 0 then 1 else 0

private lemma accDualObs0_unbiased :
    ∑ ij : Fin 5 × Fin 5,
      synthesis jordanEvenFeatures (![1, 0] : Fin 2 → ℝ) ij.1 ij.2 * accDualObs0 ij.1 ij.2 = 1 := by
  have hfeat0 : chiralFeature triple A B 0 = accDualObs0 := by
    unfold chiralFeature
    rw [curvature_W, pow_zero, mul_one, triple_Q]
    change Γ * W * Q = accDualObs0
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Γ, W, Q, accDualObs0, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  have hsyn : synthesis jordanEvenFeatures (![1, 0] : Fin 2 → ℝ) = accDualObs0 := by
    simp [synthesis, jordanEvenFeatures, Fin.sum_univ_two, hfeat0]
  rw [hsyn, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (2 : Fin 5)]
  · rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp [accDualObs0]
    · intro j _ hj; simp [accDualObs0, hj]
    · simp
  · intro i _ hi; simp [accDualObs0, hi]
  · simp

/-- Cluster 1 & 2 concrete acceptance: `toBismutTriple`, Peirce curvature sign
alignment, McKean–Singer / `matExprel` / `nilpotentTodd` / `nilpotentBernoulli` /
Hatano–Nelson, `synthesis_bkmKernel_cramer_rao`, and `grandCanonical_hessian_eq_kubo_diagonal_and_gram`. -/
theorem bridge_clusters_1_and_2_acceptance :
    ((toBismutTriple triple).Q = triple.Q ∧
      triple.peirceCurvature A B =
        -InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature triple.Q A B ∧
      curvatureGram jordanUniformDensity triple A B (Fin.val : Fin 4 → ℕ) =
        gram jordanUniformDensity (fun i : Fin 4 =>
          triple.Γ *
            InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature triple.Q A B *
            triple.N ^ i.1 * triple.Q)) ∧
    (Matrix.trace ((toBismutTriple triple).Γ *
        NormedSpace.exp ((-1 : ℝ) • (toBismutTriple triple).Δ)) =
      Matrix.trace (triple.Γ * triple.Q) ∧
      InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel ((-1 : ℝ) • triple.N) =
        InfoGeometry.Modular.nilpotentExprel ((-1 : ℝ) • triple.N) (toBismutTriple triple).k) ∧
    (0 < gramForm jordanUniformDensity jordanEvenFeatures ![1, 0] ![1, 0] ∧
      1 ≤ gramForm jordanUniformDensity jordanEvenFeatures ![1, 0] ![1, 0] *
        (∑ m : Fin 5 × Fin 5,
          (ModularDrazinApplicationsBridge.bkmKernel jordanUniformDensity jordanUniformDensity m)⁻¹ *
            (accDualObs0 m.1 m.2) ^ 2)) ∧
    (0 ≤ GrandCanonicalSouriauMetric.directionalHessian accPrimeEnsemble 1 0 1 0 ∧
      0 < GrandCanonicalSouriauMetric.directionalHessian accPrimeEnsemble 1 0 1 0) := by
  have hproj := toBismutTriple_projections triple
  have hcurv := chiralFeature_and_curvatureGram_bismut jordanUniformDensity triple A B (Fin.val : Fin 4 → ℕ)
  have hms := chiralTriple_mckean_singer_exprel_magnus triple (by decide : 1 ≤ triple.k) 1 1 Complex.I
  have hcr := synthesis_bkmKernel_cramer_rao jordanUniformDensity jordanUniformDensity_pos
    jordanEvenFeatures ![1, 0] accDualObs0 accDualObs0_unbiased
  have hadm : GrandCanonicalSouriauMetric.admissible accPrimeEnsemble 1 0 := by
    intro p hp
    simp only [accPrimeEnsemble, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      simp [GrandCanonicalSouriauMetric.effective]
  have hgc := grandCanonical_hessian_eq_kubo_diagonal_and_gram accPrimeEnsemble hadm 1 0
  have hslope2 : GrandCanonicalSouriauMetric.slope 2 1 0 ≠ 0 := by
    simp [GrandCanonicalSouriauMetric.slope, GrandCanonicalSouriauMetric.effective]
  have hgc_pos := hgc.2.2.2.2.2 2 (by simp [accPrimeEnsemble]) hslope2
  refine ⟨⟨hproj.2.2.2.1, peirceCurvature_eq_neg_bismutPeirceCurvature triple A B, hcurv.2⟩,
    ⟨hms.2.1, hms.2.2.2.1⟩,
    ⟨hcr.2.1, hcr.2.2.2⟩,
    ⟨hgc.2.2.2.2.1.2, hgc_pos.2⟩⟩

/-- Cluster 3 & 4 concrete acceptance + instantiation of the master theorem
`polarized_chiral_weil_seven_module_synthesis`. -/
theorem bridge_clusters_3_and_4_and_master_synthesis :
    -- Wigner-Smith passivity vs twisted Weil negativity
    (0 ≤ (∑ a : Fin 1, star ((1 : Fin 1 → ℂ) a) *
        ((LivsicWignerSmithGramBridge.wignerSmithMatrix accW1 accR1 1).mulVec (fun _ => 1)) a).re ∧
      operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap
        (basisVector 0 - basisVector (jordanSwap 0)) < 0) ∧
    -- Clifford orthogonal flow invariance at t = 0
    (curvatureGram (fun _ => (1 / 4 : ℝ)) triple
        (KleinEquivariantMaurerCartan.transport 1 A)
        (KleinEquivariantMaurerCartan.transport 1 B) (Fin.val : Fin 4 → ℕ) =
      curvatureGram (fun _ => (1 / 4 : ℝ)) triple A B (Fin.val : Fin 4 → ℕ)) ∧
    -- Pin anomaly cancellation
    (indexParity (α := Fin 1) (β := Fin 1) *
        KleinPinMultiplierComparison.defect jordanPolarizedPinFamily.E.multiplier = 0 ∧
      FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0 ∧
      CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0) ∧
    -- Master synthesis theorem output (structural witnesses + 5D witness + Weil + Pin)
    ((fun k : Fin 4 => chiralCurvatureMoment triple A B k.1) = ![0, 0, 1, 0] ∧
      curvatureGram jordanUniformDensity triple A B Fin.val =
        Matrix.diagonal ![(1 / 5 : ℝ), 1 / 5, 1 / 5, 0] ∧
      gramForm jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec = 2 / 5 ∧
      operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap jordanTestVec = -2 / 5 ∧
      (∀ w : Fin 2 → ℝ,
        0 ≤ operatorWeil jordanUniformDensity
          (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap w)) := by
  have hws := wignerSmith_vs_operatorWeil_positivity accHQ1_herm accW1 (by norm_num) 0 accR1_cert
    (fun _ => 1) jordanUniformDensity jordanUniformDensity_pos jordanEvenFeatures jordanTestVec
    jordanSwap (fun i => by fin_cases i <;> rfl)
  have hne01 : jordanEvenFeatures 0 ≠ jordanEvenFeatures (jordanSwap 0) := by
    intro heq
    have hdiag := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ =>
      FiniteTomitaKuboMori.kuboPair jordanUniformDensity M (jordanEvenFeatures 0)) heq
    have hk : FiniteTomitaKuboMori.kuboPair jordanUniformDensity
        (jordanEvenFeatures 0) (jordanEvenFeatures 0) = 1 / 5 := by
      have h00 := congrFun (congrFun jordan_bkm_gram_eq_diag 0) 0
      unfold curvatureGram InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram at h00
      simpa [jordanEvenFeatures] using h00
    have hk02 : FiniteTomitaKuboMori.kuboPair jordanUniformDensity
        (jordanEvenFeatures 1) (jordanEvenFeatures 0) = 0 := by
      have h20 := congrFun (congrFun jordan_bkm_gram_eq_diag 2) 0
      unfold curvatureGram InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram at h20
      simpa [jordanEvenFeatures] using h20
    change FiniteTomitaKuboMori.kuboPair jordanUniformDensity (jordanEvenFeatures 0) (jordanEvenFeatures 0) =
      FiniteTomitaKuboMori.kuboPair jordanUniformDensity (jordanEvenFeatures 1) (jordanEvenFeatures 0) at hdiag
    rw [hk, hk02] at hdiag
    norm_num at hdiag
  have hws_neg := hws.2.2 0 hne01
  have hadm : GrandCanonicalSouriauMetric.admissible accPrimeEnsemble 1 0 := by
    intro p hp
    simp only [accPrimeEnsemble, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      simp [GrandCanonicalSouriauMetric.effective]
  let q0 : KleinGlobalBerezinianDescent.StrictFactor.BaseQuot (X := Unit) := Quotient.mk _ ()
  let j0 : Fin 2 → ℕ := fun _ => 2
  let arch0 : (Fin 2 → ℝ) → ℝ := fun v => jordanPolarizedFamily.descendedWeil q0 j0 id v
  let pole0 : (Fin 2 → ℝ) → ℝ := fun _ => 0
  let test0 : (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ => 0
  have hprime0 : ∀ v : Fin 2 → ℝ, WeilPrimeDistribution.primeTerm (test0 v) = 0 := by
    intro v
    unfold WeilPrimeDistribution.primeTerm WeilPrimeDistribution.primeKernel
    simp [test0]
  have hm := polarized_chiral_weil_seven_module_synthesis
    1 1 Complex.I
    jordanPolarizedFamily q0 j0 id (fun _ => rfl) (fun _ h => (h rfl).elim)
    testRhSelfDualSpectrum testRhSelfDualSpectrum_inj testRhSelfDualSpectrum_symm
    id Function.surjective_id test0 arch0 pole0 (fun v => by simp [arch0, pole0, hprime0 v])
    jordanUniformDensity jordanUniformDensity_pos triple A B (Fin.val : Fin 4 → ℕ)
    (fun _ => chiralFeature triple A B 2)
    accPrimeEnsemble hadm 1 0
    accHQ1_herm accW1 (by norm_num) 0 accR1_cert (fun _ => 1)
  have hflow := curvatureGram_swap (fun _ : Fin 5 => (1 / 4 : ℝ)) triple A B (Fin.val : Fin 4 → ℕ)
  have htriv : KleinEquivariantMaurerCartan.transport (1 : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) A = A ∧
      KleinEquivariantMaurerCartan.transport (1 : (Matrix (Fin 5) (Fin 5) ℝ)ˣ) B = B := by
    simp [KleinEquivariantMaurerCartan.transport]
  have hpin := jordanPolarizedPinFamily_anomaly_zero
  refine ⟨⟨hws.1.2.1, hws_neg⟩, ?_, ⟨hpin.1, hpin.2.1, hpin.2.2⟩, hm.2.1⟩
  rw [htriv.1, htriv.2]

end CrossModuleBridgeAcceptance

-- ============================================================================
-- Section 5: Explicit `#print axioms` Checks
-- ============================================================================

section AxiomPrints

#print axioms t16_all_carriers_noncomm
#print axioms t17_constructive_families_nonvacuous
#print axioms witness_5d_jordan_dirac_exact
#print axioms principal_theorems_1_to_5_acceptance
#print axioms principal_theorems_6_to_10_acceptance
#print axioms bridge_clusters_1_and_2_acceptance
#print axioms bridge_clusters_3_and_4_and_master_synthesis
#print axioms InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge.polarized_chiral_weil_seven_module_synthesis

end AxiomPrints

end PolarizedChiralCurvatureWeilAcceptanceTests
