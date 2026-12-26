/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Canonical.FiveGeneralizationsSynthesis
import InfoGeometry.Canonical.GrandCanonicalSouriauMetric
import InfoGeometry.Canonical.ModularDrazinApplicationsBridge
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
import InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
import InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge
import InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance Tests: Unified Seven-Module Spectral–Souriau–Drazin–Birman–Krein–Bismut Theory

Independent black-box acceptance, concrete instantiation, and axiom-audit suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over all
   7 reference modules and all 3 new bridge modules.
2. R2 fix: concrete non-Hermitian dissipative cavity (`HQ = diag(1, 3)`, `W = !![1; 0]`, `ε = 2`)
   verifying `Im(z) ≤ 0` on active modes and `z.im = 0 ↔ Wᴴ *ᵥ u = 0` on dark modes.
3. Milestone 2 (`SpectralBirmanKreinLivsicErlangenBridge`): `witnessCliffordModular4` (non-scalar `H`),
   `witnessCliffordPQ_1_1_2`, `localFrobeniusOp_eulerFactor_as_relativeDet`,
   `livsicSMatrix_logDeriv_and_peirce_pencil_offset` on a concrete `1 × 1` dissipative cavity,
   and Lanes 1, 4 (`gradedAnomaly_iff_pinAnomalyClass`), and 5 (`multiPrime_relativeDet_eq_prod_M6_relativeDet`,
   `blockSignU`).
4. Milestone 3 (`SouriauDrazinExprelBismutBridge`): `grandCanonical_directionalHessian_zero_chem_bernoulli_todd`,
   `bkmKernel_diag_inv_eq_amari_kuboMori`, `matExprel_eq_nilpotentExprel`,
   `chiral_triple_nilpotent_magnus_supertrace`, `bismutPeirceCurvature_block_and_moment_laws`,
   and `hnChiralDiracDrazinTriple_heat_supertrace_index`.
5. Milestone 4 (`UnifiedSevenModuleTheoryBridge`): concrete instantiation of
   `unified_structural_witnesses` and `grand_unified_seven_module_master_theorem`, plus explicit
   Trap T16 non-commutativity witnesses over `ℝ` and `ℂ`.
6. Explicit `#print axioms` checks on key cross-module theorems and acceptance witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace SevenModuleTheoryAcceptanceTests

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
    `InfoGeometry.Analysis.SpectralErlangenResolventBerezinian,
    `InfoGeometry.Canonical.FiveGeneralizationsSynthesis,
    `InfoGeometry.Canonical.GrandCanonicalSouriauMetric,
    `InfoGeometry.Canonical.ModularDrazinApplicationsBridge,
    `InfoGeometry.Canonical.LivsicWignerSmithGramBridge,
    `InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian,
    `InfoGeometry.Physics.BismutQuillenExprelFamilyIndex,
    `InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge,
    `InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge,
    `InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge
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
-- Section 2: Trap T16 Non-Commutativity Checks (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Checks

theorem t16_noncomm_real_2x2 :
    InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommR1 *
        InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommR2 ≠
      InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommR2 *
        InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommR1 :=
  InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unified_noncomm_witness_real

theorem t16_noncomm_complex_2x2 :
    InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommC1 *
        InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommC2 ≠
      InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommC2 *
        InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unifiedNoncommC1 :=
  InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.unified_noncomm_witness_complex

theorem t16_noncomm_real_and_complex_bridge :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) :=
  ⟨InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.souriau_drazin_noncomm_witness_real,
   InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.souriau_drazin_noncomm_witness_complex⟩

end TrapT16Checks

-- ============================================================================
-- Section 3: R2 Concrete Non-Hermitian Dissipative Cavity Acceptance Tests
-- ============================================================================

section R2Acceptance

private def r2CavityHQ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3]
private def r2CouplingW : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]

private lemma r2CavityHQ_hermitian : r2CavityHQ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [r2CavityHQ]

/-- Concrete 2-mode open dissipative cavity (`HQ = diag(1, 3)`, `W = [1; 0]`, `ε = 2`):
    active mode `u₁ = (1, 0)` has eigenvalue `z₁ = 1 - 2i` with `Im(z₁) = -2 ≤ 0` and
    `Wᴴ *ᵥ u₁ ≠ 0`, while dark mode `u₂ = (0, 1)` has eigenvalue `z₂ = 3` with
    `Im(z₂) = 0 ↔ Wᴴ *ᵥ u₂ = 0`. -/
theorem r2_dissipative_cavity_active_and_dark_modes :
    let zActive : ℂ := 1 - 2 * Complex.I
    let uActive : Fin 2 → ℂ := ![1, 0]
    let zDark : ℂ := 3
    let uDark : Fin 2 → ℂ := ![0, 1]
    (zActive.im ≤ 0 ∧ (zActive.im = 0 ↔ r2CouplingWᴴ.mulVec uActive = 0) ∧
      zActive.im ≠ 0 ∧ r2CouplingWᴴ.mulVec uActive ≠ 0) ∧
    (zDark.im ≤ 0 ∧ (zDark.im = 0 ↔ r2CouplingWᴴ.mulVec uDark = 0) ∧
      zDark.im = 0 ∧ r2CouplingWᴴ.mulVec uDark = 0) := by
  intro zActive uActive zDark uDark
  have hε : (0 : ℝ) ≤ 2 := by norm_num
  have hε_pos : (0 : ℝ) < 2 := by norm_num
  have huAct_ne : uActive ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [uActive] at h
  have hWW : r2CouplingW * r2CouplingWᴴ = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [r2CouplingW, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have heigAct :
      (r2CavityHQ - (Complex.I * ((2 : ℝ) : ℂ)) • (r2CouplingW * r2CouplingWᴴ)).mulVec uActive =
        zActive • uActive := by
    rw [hWW]
    ext i
    fin_cases i
    · simp [r2CavityHQ, uActive, zActive, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [r2CavityHQ, uActive, zActive, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAct := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.dissipative_cavity_eigenvalue_im_nonpos
    r2CavityHQ_hermitian r2CouplingW hε huAct_ne heigAct
  have hzAct_im : zActive.im ≠ 0 := by
    simp [zActive]
  have hwAct_ne : r2CouplingWᴴ.mulVec uActive ≠ 0 := by
    intro hw0
    exact hzAct_im ((hAct.2 hε_pos).mpr hw0)
  have huDark_ne : uDark ≠ 0 := by
    intro h0
    have h := congrFun h0 1
    simp [uDark] at h
  have heigDark :
      (r2CavityHQ - (Complex.I * ((2 : ℝ) : ℂ)) • (r2CouplingW * r2CouplingWᴴ)).mulVec uDark =
        zDark • uDark := by
    rw [hWW]
    ext i
    fin_cases i <;>
      simp [r2CavityHQ, uDark, zDark, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hDark := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.dissipative_cavity_eigenvalue_im_nonpos
    r2CavityHQ_hermitian r2CouplingW hε huDark_ne heigDark
  have hzDark_im : zDark.im = 0 := by simp [zDark]
  have hwDark_zero : r2CouplingWᴴ.mulVec uDark = 0 := (hDark.2 hε_pos).mp hzDark_im
  exact ⟨⟨hAct.1, hAct.2 hε_pos, hzAct_im, hwAct_ne⟩,
    ⟨hDark.1, hDark.2 hε_pos, hzDark_im, hwDark_zero⟩⟩

end R2Acceptance

-- ============================================================================
-- Section 4: Milestone 2 Acceptance (`SpectralBirmanKreinLivsicErlangenBridge`)
-- ============================================================================

section Milestone2Acceptance

open InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge

/-- Concrete 1-mode Hermitian cavity for exact `livsicSMatrix_logDeriv_and_peirce_pencil_offset` check. -/
private def m2HQ1 : Matrix (Fin 1) (Fin 1) ℂ := 0
private def m2W1 : Matrix (Fin 1) (Fin 1) ℂ := 1
private def m2R1 (E : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := (((E : ℂ) + Complex.I)⁻¹) • 1

private lemma m2HQ1_hermitian : m2HQ1.IsHermitian := by
  ext i j; simp [m2HQ1]

private lemma m2R1_cert (E : ℝ) :
    InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus m2HQ1 m2W1 1 E * m2R1 E = 1 := by
  have hne : (E : ℂ) + Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  ext i j
  fin_cases i
  fin_cases j
  simp [InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus, m2HQ1, m2W1, m2R1]
  exact inv_mul_cancel₀ hne

/-- Milestone 2 structural, local Frobenius, Livšic log-derivative, and Lanes 1/4/5 acceptance. -/
theorem m2_clifford_witnesses_and_lanes :
    -- Constructive Clifford witnesses (T17)
    (witnessCliffordModular4.J * witnessCliffordModular4.J = -1 ∧
      witnessCliffordModular4.ε * witnessCliffordModular4.ε = 1 ∧
      (∀ c : ℝ, witnessCliffordModular4.H ≠ c • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    (witnessCliffordPQ_1_1_2.γ 0 * witnessCliffordPQ_1_1_2.γ 1 ≠
      witnessCliffordPQ_1_1_2.γ 1 * witnessCliffordPQ_1_1_2.γ 0) ∧
    -- Concrete 2x2 unit group representation Euler factor as Peirce relativeDet
    (let ρ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ := MonoidHom.id _
     let σ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
     let α := Complex.exp (-((Real.log (2 : ℝ) : ℂ) * (1 : ℂ)))
     (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ 2 1 σ).det =
       InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
         ((2 - 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
         (1 : Matrix (Fin 2) (Fin 2) ℂ)
         (σ : Matrix (Fin 2) (Fin 2) ℂ)
         ((2 - α⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 2) ∧
    -- Concrete 1x1 Livsic log-derivative and +Tr(Reff - 1) Peirce pencil offset
    (let S := fun E : ℝ =>
       InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix m2W1 (m2R1 E) 1
     let Qws := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix m2W1 (m2R1 0) 1
     let A : Matrix (Fin 1) (Fin 1) ℂ := ((0 : ℂ) - 1) • 1
     let B : Matrix (Fin 1) (Fin 1) ℂ := m2W1ᴴ
     let C : Matrix (Fin 1) (Fin 1) ℂ := (2 * Complex.I * (1 : ℂ)) • m2W1
     let D : Matrix (Fin 1) (Fin 1) ℂ := m2HQ1 - (Complex.I * (1 : ℂ)) • (m2W1 * m2W1ᴴ)
     deriv (fun E : ℝ => Matrix.det (S E)) 0 / Matrix.det (S 0) = Complex.I * Qws.trace ∧
      deriv (InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D) 0 /
          InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D 0 =
        (deriv (fun E : ℝ => Matrix.det (S E)) 0 / Matrix.det (S 0)) + ((S 0)ᴴ - 1).trace) ∧
    -- Lane 4 Pin anomaly equivalence (vanishing and non-vanishing)
    ((InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0 ↔
        InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0) ∧
      (InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 0 0 0 = 0 ↔
        InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 0 0 0 = 0)) ∧
    -- Lane 5 multi-prime Euler product and blockSignU chiral Peirce action
    (let P : Finset ℕ := {2, 3}
     let ρM : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ := MonoidHom.id _
     let frob : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun p => !![(p : ℂ), 1; 0, (p : ℂ)]
     let α : ℕ → ℂ := fun p => ((p : ℂ)⁻¹)
     Matrix.det ((5 : ℂ) • (1 : Matrix ((Fin 2 × P) ⊕ (Fin 2 × P)) ((Fin 2 × P) ⊕ (Fin 2 × P)) ℂ) -
         InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeCoupledH P ρM frob α 5) /
       Matrix.det ((5 : ℂ) • (1 : Matrix ((Fin 2 × P) ⊕ (Fin 2 × P)) ((Fin 2 × P) ⊕ (Fin 2 × P)) ℂ) -
         InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeDecoupledH P α 5) =
       ∏ p ∈ P,
         InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
           ((5 - 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
           (1 : Matrix (Fin 2) (Fin 2) ℂ) (frob p)
           ((5 - (α p)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 5) ∧
    (let U := InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU 1 1
     let B : Matrix (Fin 1) (Fin 1) ℂ := !![2]
     let C : Matrix (Fin 1) (Fin 1) ℂ := !![3]
     U * InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH 0 B C 0 * Uᴴ =
       InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH 0 (-B) (-C) 0) := by
  have hEuler := localFrobeniusOp_eulerFactor_as_relativeDet (MonoidHom.id (Matrix (Fin 2) (Fin 2) ℂ)ˣ) 2 1 1 2
  have hLiv := livsicSMatrix_logDeriv_and_peirce_pencil_offset m2HQ1_hermitian m2W1 1 0 m2R1 m2R1_cert
  have hLane4_0 := lane4_gradedAnomaly_iff_pinAnomalyClass 1 1 0 0
  have hLane4_1 := lane4_gradedAnomaly_iff_pinAnomalyClass 1 0 0 0
  have hα : ∀ p ∈ ({2, 3} : Finset ℕ), ((p : ℂ)⁻¹) ≠ 0 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hLane5_prod := lane5_multiPrime_relativeDet_eq_prod_M6_relativeDet
    ({2, 3} : Finset ℕ) (MonoidHom.id (Matrix (Fin 2) (Fin 2) ℂ))
    (fun p => !![(p : ℂ), 1; 0, (p : ℂ)]) (fun p => ((p : ℂ)⁻¹)) hα 5
  have hLane5_sign := (lane5_blockSignU_chiral_peirce_action
    (0 : Matrix (Fin 1) (Fin 1) ℂ) !![2] !![3] 0).2.2.2
  refine ⟨⟨witnessCliffordModular4.J_sq, witnessCliffordModular4.ε_sq,
      witnessCliffordModular4_H_nonscalar⟩,
    witnessCliffordPQ_1_1_2_noncomm,
    hEuler,
    ⟨hLiv.1.1.trans hLiv.1.2.1, hLiv.2⟩,
    ⟨hLane4_0, hLane4_1⟩,
    hLane5_prod,
    hLane5_sign⟩

/-- Milestone 2 Lane 1 acceptance (`lane1_cyclotomic_dirichlet_localFrobenius_relativeDet`
    and `lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse`). -/
theorem m2_lane1_acceptance
    (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ 1 = 1)
    (p : ℕ) (s z : ℂ) (σ : K ≃ₐ[ℚ] K)
    {d : ℕ} {qR : ℝ} (hqR : 1 < qR)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (qR : ℂ) • H) (f : Fin d → ℂ)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v) :
    let ρ := InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge.cyclotomic_dirichlet_1d_rep
      q K χ hχ1
    let α := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    let ρM : (K ≃ₐ[ℚ] K) →* Matrix (Fin 1) (Fin 1) ℂ :=
      (Units.coeHom (Matrix (Fin 1) (Fin 1) ℂ)).comp ρ
    (InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
        ((z - 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (ρM σ) ((z - α⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z =
      InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ p s σ) ∧
    (0 ≤ (star f ⬝ᵥ (H *ᵥ f)).re ∧ _root_.RiemannHypothesis) := by
  have h1 := lane1_cyclotomic_dirichlet_localFrobenius_relativeDet q K χ hχ1 p s z σ
  have h2 := lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse
    hqR H F hH hF f realization
  exact ⟨h1.2, h2.1, h2.2.1⟩

end Milestone2Acceptance

-- ============================================================================
-- Section 5: Milestone 3 Acceptance (`SouriauDrazinExprelBismutBridge`)
-- ============================================================================

section Milestone3Acceptance

open InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge

private def twoPrimeEnsemble :
    InfoGeometry.Canonical.PrimeCavityEnsembleLegendre.CavityEnsemble where
  primes := {2, 3}
  prime_mem := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  nonempty := ⟨2, by simp⟩

private def testProb2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private def nilp2 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, 0]

private lemma nilp2_sq {𝕜 : Type*} [Field 𝕜] : nilp2 𝕜 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilp2, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Milestone 3 concrete behavioral checks across M3, M4, M6, M7, and Lane 3. -/
theorem m3_souriau_drazin_exprel_bismut_hn :
    -- 1. Grand-canonical Bernoulli–Todd susceptibility at ν = 0, β = 1
    ((1 : ℝ) ^ 2 *
        InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian
          twoPrimeEnsemble 1 0 1 0 =
      ∑ p ∈ twoPrimeEnsemble.primes,
        InfoGeometry.Modular.dexpInv (1 * Real.log p) *
          InfoGeometry.Modular.todd (1 * Real.log p)) ∧
    -- 2. Diagonal BKM kernel inverse & Amari Kubo–Mori variations on p = ![1/3, 2/3]
    ((InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel testProb2 testProb2 (0, 0))⁻¹ =
        (testProb2 0)⁻¹ ∧
      HasDerivAt
        (fun t => 1 - testProb2 0 * 1 / (testProb2 0 + t * 1))
        ((1 : ℝ) ^ 2 *
          (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel
            testProb2 testProb2 (0, 0))⁻¹) 0) ∧
    -- 3. Nilpotent matExprel = nilpotentExprel over ℝ and ℂ
    (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel (nilp2 ℝ) =
        InfoGeometry.Modular.nilpotentExprel (nilp2 ℝ) 2 ∧
      InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel (nilp2 ℂ) =
        InfoGeometry.Modular.nilpotentExprel (nilp2 ℂ) 2) ∧
    -- 4. Chiral triple nilpotent Magnus–Drazin supertrace localization on witnessTriple3
    (let T := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ
     let N := (-1 : ℝ) • T.N_Δ
     InfoGeometry.Modular.nilpotentBernoulli N T.k * InfoGeometry.Modular.nilpotentExprel N T.k = 1 ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q)) ∧
    -- 5. Concrete Bismut–Peirce curvature & Peirce moment laws (det commutator = 1)
    (let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 0 0 1
     let B₁ : Matrix (Fin 1) (Fin 1) ℂ := !![1]
     let B₂ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
     let C₁ : Matrix (Fin 1) (Fin 1) ℂ := !![3]
     let C₂ : Matrix (Fin 1) (Fin 1) ℂ := !![5]
     let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH (0 : Matrix (Fin 1) (Fin 1) ℂ) B₁ C₁ 0
     InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Q H₁
         (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH (0 : Matrix (Fin 1) (Fin 1) ℂ) B₂ C₂ 0) =
       Matrix.fromBlocks 0 0 0 !![(1 : ℂ)] ∧
      Matrix.trace (H₁ * H₁) = 6) ∧
    -- 6. Hatano–Nelson exceptional-point ChiralDiracDrazinTriple (k = 2 even → 0, k = 3 odd → 1)
    (Matrix.trace ((hnChiralDiracDrazinTriple 2).Γ *
        NormedSpace.exp ((-1 : ℂ) • (hnChiralDiracDrazinTriple 2).Δ)) = 0 ∧
      Matrix.trace ((hnChiralDiracDrazinTriple 3).Γ *
        NormedSpace.exp ((-1 : ℂ) • (hnChiralDiracDrazinTriple 3).Δ)) = 1 ∧
      NormedSpace.exp ((-1 : ℂ) • (hnChiralDiracDrazinTriple 3).Δ) =
        InfoGeometry.Modular.nilpotentExp ((-1 : ℂ) • (hnChiralDiracDrazinTriple 3).Δ) 3) := by
  have hGC := grandCanonical_directionalHessian_zero_chem_bernoulli_todd
    twoPrimeEnsemble (by norm_num : (0 : ℝ) < 1)
  have hp0 : 0 < testProb2 0 := by simp [testProb2]
  have hBKM := bkmKernel_diag_inv_eq_amari_kuboMori testProb2 0 hp0 1
  have hExpR := matExprel_eq_nilpotentExprel (by decide : 1 ≤ 2) (nilp2_sq (𝕜 := ℝ))
  have hExpC := matExprel_eq_nilpotentExprel (by decide : 1 ≤ 2) (nilp2_sq (𝕜 := ℂ))
  have hMag := chiral_triple_nilpotent_magnus_supertrace
    (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ) (by decide) (1 : ℝ)
  have hBP := bismutPeirceCurvature_block_and_moment_laws
    (!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) !![(2 : ℂ)] !![(3 : ℂ)] !![(5 : ℂ)]
  have hCdiff : (!![(3 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) * !![(2 : ℂ)] - !![(5 : ℂ)] * !![(1 : ℂ)] =
      !![(1 : ℂ)] := by
    ext i j; simp; norm_num
  have hBP1 := hBP.1
  rw [hCdiff] at hBP1
  have hH1sq :
      Matrix.trace (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
          (0 : Matrix (Fin 1) (Fin 1) ℂ) !![(1 : ℂ)] !![(3 : ℂ)] 0 *
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
          (0 : Matrix (Fin 1) (Fin 1) ℂ) !![(1 : ℂ)] !![(3 : ℂ)] 0) = 6 := by
    have hdec0 : InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
        (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
      ext (i | i) (j | j) <;>
        simp [InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH, Matrix.fromBlocks]
    have hm := hBP.2.2.1
    rw [hdec0, Matrix.mul_zero, sub_zero] at hm
    rw [hm]
    simp [Matrix.trace]
    norm_num
  have hHN2 := hnChiralDiracDrazinTriple_heat_even 1 (1 : ℂ)
  have hHN3 := hnChiralDiracDrazinTriple_heat_odd 1 (1 : ℂ)
  have hHN3_idx := hnChiralDiracDrazinTriple_heat_supertrace_index 3 (1 : ℂ)
  refine ⟨hGC, ⟨hBKM.1, hBKM.2.2⟩, ⟨hExpR.1, hExpC.1⟩,
    ⟨hMag.2.1, hMag.2.2.2.2.1, hMag.2.2.2.2.2.1⟩,
    ⟨hBP1, hH1sq⟩,
    ⟨hHN2, hHN3, hHN3_idx.2.2.2.1⟩⟩

end Milestone3Acceptance

-- ============================================================================
-- Section 6: Milestone 4 Acceptance (`UnifiedSevenModuleTheoryBridge`)
-- ============================================================================

section Milestone4Acceptance

open InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge

/-- Unconditional concrete check of `unified_structural_witnesses` at `(m, t, s) = (1, 1, i)`. -/
theorem m4_unified_structural_witnesses_concrete :
    (unifiedNoncommR1 * unifiedNoncommR2 ≠ unifiedNoncommR2 * unifiedNoncommR1) ∧
      (unifiedNoncommC1 * unifiedNoncommC2 ≠ unifiedNoncommC2 * unifiedNoncommC1) ∧
      (∀ c : ℝ,
        InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.H ≠
          c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      (InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0 *
          InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 ≠
        InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 *
          InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0) ∧
      (Matrix.trace
          ((InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple 2).Γ *
            NormedSpace.exp ((-Complex.I) •
              (InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple 2).Δ)) = 0 ∧
        Matrix.trace
          ((InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple 3).Γ *
            NormedSpace.exp ((-Complex.I) •
              (InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple 3).Δ)) = 1) := by
  have hw := unified_structural_witnesses 1 1 Complex.I
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2.1⟩

private def testTriple4 :
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin 4) ℝ where
  d := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  δ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]
  Γ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  D_D := 0
  k := 3
  d_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  delta_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  Γ_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  Γ_anti_d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  Γ_anti_delta := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  Γ_anti_D_D := by simp
  comm_D_D := by simp
  reflexive_D_D := by simp
  nilpotent_radical := by
    simp only [mul_zero, sub_zero, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_three, Matrix.mul_apply, Fin.sum_univ_four]

/-- Concrete instantiation of `grand_unified_seven_module_master_theorem` fixing all
    finite-dimensional, cavity, thermodynamic, nilpotent, and Hatano–Nelson witnesses
    while preserving the genuine conditional RH spectral-realization hypotheses. -/
theorem m4_grand_unified_master_instantiation
    {dH : ℕ} {qR : ℝ} (hqR : 1 < qR)
    (Hmetric F : Matrix (Fin dH) (Fin dH) ℂ) (hHmetric : Hmetric.PosDef)
    (hF : Fᴴ * Hmetric * F = (qR : ℂ) • Hmetric) (fvec : Fin dH → ℂ)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin dH → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v) :
    (unifiedNoncommR1 * unifiedNoncommR2 ≠ unifiedNoncommR2 * unifiedNoncommR1) ∧
      (unifiedNoncommC1 * unifiedNoncommC2 ≠ unifiedNoncommC2 * unifiedNoncommC1) ∧
      _root_.RiemannHypothesis ∧
      (deriv (fun E : ℝ => Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
          m2W1 (m2R1 E) 1)) 0 /
        Matrix.det (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix
          m2W1 (m2R1 0) 1) =
        Complex.I * (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix
          m2W1 (m2R1 0) 1).trace) ∧
      (InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity
          twoPrimeEnsemble 1 =
        ∑ p ∈ twoPrimeEnsemble.primes,
          InfoGeometry.Modular.dexpInv (1 * Real.log p) *
            InfoGeometry.Modular.todd (1 * Real.log p)) ∧
      (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel (nilp2 ℂ) =
        InfoGeometry.Modular.nilpotentExprel (nilp2 ℂ) 2) := by
  let Ξ : ℂ → ℂ := fun ζ =>
    (ζ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (m2HQ1 - (Complex.I * (1 : ℂ)) • (m2W1 * m2W1ᴴ))).det
  have hspec : ∀ ζ : ℂ, Ξ ζ = (1 : ℂ) *
      (ζ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (m2HQ1 - (Complex.I * (1 : ℂ)) • (m2W1 * m2W1ᴴ))).det := fun ζ => (one_mul _).symm
  have hzero : Ξ (-Complex.I) = 0 := by
    simp [Ξ, m2HQ1, m2W1]
  have hsupp : ∀ μ ∈ (0 : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum).support,
      (0 : ℝ) ≤ μ ∧ μ ≤ 1 := by
    intro μ hμ; simp at hμ
  have hrank : InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank
      (0 : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) = 0 := by
    simp [InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank]
  have hprob : ∀ i : Fin 2, 0 < testProb2 i := by
    intro i; fin_cases i <;> simp [testProb2]
  have hsum : ∑ i : Fin 2, testProb2 i = 1 := by
    simp [testProb2, Fin.sum_univ_two]; norm_num
  let vCR : Fin 2 × Fin 2 → ℝ := fun m => if m = (0, 0) then 1 else 0
  have hunb : ∑ m : Fin 2 × Fin 2, vCR m * vCR m = 1 := by
    rw [Fintype.sum_prod_type]
    simp [vCR]
  let Xmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hmat_unb : ∑ ij : Fin 2 × Fin 2, Xmat ij.1 ij.2 * Xmat ij.1 ij.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp [Xmat]
  let ρ : Multiplicative (ZMod 2) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
  have hm := grand_unified_seven_module_master_theorem
    ρ (by decide : 1 ≤ 2)
    (1 : ℂ) (1 : Multiplicative (ZMod 2)) (2 : ℂ)
    fvec hqR Hmetric F hHmetric hF realization
    m2HQ1_hermitian m2W1
    (by norm_num : (0 : ℝ) ≤ 1) 0 m2R1
    m2R1_cert (fun _ => 1)
    Ξ 1 one_ne_zero hspec hzero
    0 !![(1 : ℂ)] !![(3 : ℂ)] 0
    (0 : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum) 0 1 (by norm_num) hsupp hrank
    id (fun _ => 1) (fun x => hasDerivAt_id x) continuous_const
    twoPrimeEnsemble (by norm_num : (0 : ℝ) < 1)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
    hprob hprob hsum hsum vCR vCR hunb Xmat Xmat hmat_unb
    (by decide : 1 ≤ 2) (nilp2_sq (𝕜 := ℂ))
    testTriple4 (by decide : 2 ≤ testTriple4.k)
    !![(1 : ℂ)] !![(2 : ℂ)] 1 1 1 1 Complex.I
  exact ⟨hm.1.1, hm.1.2.1, hm.2.1.2.2.2.2, hm.2.2.1.2.2.2.1, hm.2.2.2.2.1.2.1, hm.2.2.2.2.2.1⟩

end Milestone4Acceptance

-- ============================================================================
-- Section 7: Explicit `#print axioms` Audit on Key Cross-Module Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Canonical.LivsicWignerSmithGramBridge.dissipative_cavity_eigenvalue_im_nonpos
#print axioms InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.localFrobeniusOp_eulerFactor_as_relativeDet
#print axioms InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge.livsicSMatrix_logDeriv_and_peirce_pencil_offset
#print axioms InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.grandCanonical_directionalHessian_zero_chem_bernoulli_todd
#print axioms InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.chiral_triple_nilpotent_magnus_supertrace
#print axioms InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_supertrace_index
#print axioms InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge.grand_unified_seven_module_master_theorem

#print axioms r2_dissipative_cavity_active_and_dark_modes
#print axioms m2_clifford_witnesses_and_lanes
#print axioms m3_souriau_drazin_exprel_bismut_hn
#print axioms m4_unified_structural_witnesses_concrete
#print axioms m4_grand_unified_master_instantiation

end AxiomPrints

end SevenModuleTheoryAcceptanceTests
