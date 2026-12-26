/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
import InfoGeometry.Physics.ArithmeticModularNormalizationBridge
import InfoGeometry.Physics.MellinPrimeJetSynthesis
import InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance & Axiom-Audit Tests: Arithmetic Explicit Formula & Mellin Spectral Scheme Separation

Independent black-box acceptance and regression suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over all
   4 Milestone A5 modules (`ArithmeticExplicitFormulaNormalization`,
   `ArithmeticModularNormalizationBridge`, `MellinPrimeJetSynthesis`,
   `MellinSpectralSchemeSeparationBridge`).
2. Trap T16 non-commutativity witnesses over `ℝ` and `ℂ`, plus non-commuting BKM normalization.
3. Confluent Hermite/Vandermonde jet scheme probes (`spectralJetIdeal_crt_equiv`,
   `hermiteJetMap_ker_eq_span`, `spectralSchemeJetEquiv`) on multiplicities `k = ![2, 1]`.
4. Finite-cutoff Mellin packet synthesis, reflection parity (`primeCoefficient_reflection`),
   and asymptotic scheme separation (`concrete_mellin_jet_separation_witness`,
   `arithmetic_explicit_formula_modular_susceptibility`).
5. Explicit `#print axioms` checks over all 27 declarations from
   `ArithmeticExplicitFormulaNormalization-Lean4.zip/verification/Audit.lean` and all key
   Section 7 declarations of `MellinSpectralSchemeSeparationBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace ArithmeticExplicitFormulaMellinTests

open Matrix
open Polynomial
open scoped BigOperators

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization,
    `InfoGeometry.Physics.ArithmeticModularNormalizationBridge,
    `InfoGeometry.Physics.MellinPrimeJetSynthesis,
    `InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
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
    logInfo m!"A5_AUDITED_MODULE_COUNT {targets[i]!}: {c}"
  logInfo m!"ARITHMETIC_EXPLICIT_FORMULA_MELLIN_TOTAL_AUDIT_COUNT: {totalCount}"
  logInfo m!"ARITHMETIC_EXPLICIT_FORMULA_MELLIN_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Witnesses

private def nilpUpperR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     0, 0]

private def nilpLowerR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0;
     1, 0]

theorem t16_noncomm_real_2x2 :
    nilpUpperR * nilpLowerR ≠ nilpLowerR * nilpUpperR := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [nilpUpperR, nilpLowerR, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t16_noncomm_complex_2x2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.matrix_noncommutativity_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Normalization & Multiplicity Scaling Acceptance Probes
-- ============================================================================

section NormalizationProbes

open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.ArithmeticModularNormalizationBridge

private def normDensity2 : KuboMoriBogoliubov.FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 4, 3 / 4]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by simp [Fin.sum_univ_two]; norm_num

private def noncommObsA : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 2;
     0, 3]

private def noncommObsB : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1;
     1, 0]

/-- Concrete non-commuting observable normalization probe: `noncommObsA * noncommObsB ≠
    noncommObsB * noncommObsA`, `normalize_multiplicity` scales `realBKM` to `5`,
    and `witnessOddTestRealization` + `positive_correction_masks_odd` hold non-vacuously. -/
theorem probe_normalize_multiplicity_and_witness :
    noncommObsA * noncommObsB ≠ noncommObsB * noncommObsA ∧
      (∃ c : ℝ, 0 < c ∧ realBKM normDensity2 ((c : ℂ) • noncommObsA) ((c : ℂ) • noncommObsA) = 5) ∧
      witnessOddTestRealization.correction () 0 = 0 ∧
      (∃ energy correction : ℝ, 0 < energy ∧ 0 ≤ -energy + correction) := by
  have hnc : noncommObsA * noncommObsB ≠ noncommObsB * noncommObsA := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [noncommObsA, noncommObsB, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hne : noncommObsA ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [noncommObsA] at h00
  exact ⟨hnc,
    normalize_multiplicity normDensity2 noncommObsA hne 5 (by norm_num),
    rfl,
    positive_correction_masks_odd⟩

private def diagEmbed2 : (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := Matrix.diagonal v
  map_add' _ _ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' _ _ := by ext i j; by_cases h : i = j <;> simp [h]

private def swapFin2 (i : Fin 2) : Fin 2 := 1 - i

/-- Concrete contrapositive check of `arithmetic_explicit_formula_modular_susceptibility`:
    on an off-critical mirror pair `ρ = ![1/3 + 14i, 2/3 + 14i]` with `OddTestRealization`
    constructed via `ofNonpositive` (zero correction), global Weil positivity is refuted. -/
theorem probe_off_critical_refutes_odd_weil_positivity :
    let T := spectralReflection swapFin2
    let Weil : (Fin 2 → ℂ) → ℝ := fun v => (hermitianBKM normDensity2 (diagEmbed2 v) (diagEmbed2 (T v))).re
    ¬ (∀ v : Fin 2 → ℂ, 0 ≤ Weil v) := by
  intro T Weil hWeil
  let ρ : Fin 2 → ℂ := ![(1 / 3 : ℂ) + 14 * Complex.I, (2 / 3 : ℂ) + 14 * Complex.I]
  let S : Unit → (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun _ => diagEmbed2
  have hs : Function.Involutive swapFin2 := fun i => by fin_cases i <;> rfl
  have hr : ∀ i : Fin 2, ρ (swapFin2 i) = criticalMirror (ρ i) := by
    intro i
    fin_cases i
    · apply Complex.ext
      · simp [ρ, swapFin2, criticalMirror]; norm_num
      · simp [ρ, swapFin2, criticalMirror]
    · apply Complex.ext
      · simp [ρ, swapFin2, criticalMirror]; norm_num
      · simp [ρ, swapFin2, criticalMirror]
  have hi : Function.Injective ρ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have hre := congrArg Complex.re hij
      simp [ρ] at hre
      norm_num at hre
    · have hre := congrArg Complex.re hij
      simp [ρ] at hre
      norm_num at hre
    · rfl
  have ht : FamilyTransverse S T := by
    intro v hv
    have hv0 := hv ()
    ext i
    have hii := congr_fun (congr_fun hv0 i) i
    simpa [S, diagEmbed2] using hii
  let E : OddTestRealization T S (fun _ => realBKM normDensity2) Weil :=
    ofNonpositive T S (fun _ => realBKM normDensity2) Weil id (fun _ _ => 0)
      (fun _ g => by simp [Weil, S, twisted, hermitian_re])
      (fun _ u hu => ⟨u, rfl, by dsimp [S]; rw [hu, map_neg], le_rfl⟩)
  have hhalf := arithmetic_explicit_formula_modular_susceptibility
    swapFin2 hs ρ hr hi (fun _ => normDensity2) S ht Weil E hWeil 0
  simp [ρ] at hhalf

end NormalizationProbes

-- ============================================================================
-- Section 4: Confluent Hermite Jet Scheme & Mellin Packet Separation Probes
-- ============================================================================

section ConfluentJetAndMellinProbes

open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.MellinPrimeJetSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge

/-- Confluent 2-node Hermite/Vandermonde jet probe with multiplicities `k = ![2, 1]`
    at distinct nodes `ρ = ![0, 1]` (total dimension `3`):
    - `X^2` lies in the order-2 jet kernel at `0` (`(X - 0)^2`) but is nonzero at node `1`;
    - `X^2 * (X - 1)` lies in `LinearMap.ker (hermiteJetMap ρ k)` and vanishes in the
      quotient via `hermiteJetMap_ker_eq_span` and `spectralSchemeJetEquiv`. -/
theorem probe_confluent_hermite_jet_scheme_k21 :
    let ρ : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
    let k : Fin 2 → ℕ := ![2, 1]
    let p_not_in_ker : Polynomial ℂ := Polynomial.X ^ 2
    let p_in_ker : Polynomial ℂ := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1)
    hermiteJetMap ρ k p_not_in_ker 0 ⟨0, by simp [k]⟩ = 0 ∧
      hermiteJetMap ρ k p_not_in_ker 0 ⟨1, by simp [k]⟩ = 0 ∧
      hermiteJetMap ρ k p_not_in_ker 1 ⟨0, by simp [k]⟩ = 1 ∧
      hermiteJetMap ρ k p_not_in_ker ≠ 0 ∧
      p_in_ker ∈ LinearMap.ker (hermiteJetMap ρ k) ∧
      p_in_ker ∈ Ideal.span {∏ i : Fin 2, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} := by
  intro ρ k p_not_in_ker p_in_ker
  have hi : Function.Injective ρ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp [ρ] at hab
    · simp [ρ] at hab
    · rfl
  have h00 : hermiteJetMap ρ k p_not_in_ker 0 ⟨0, by simp [k]⟩ = 0 := by
    simp [hermiteJetMap, localJetMap, ρ, p_not_in_ker]
  have h01 : hermiteJetMap ρ k p_not_in_ker 0 ⟨1, by simp [k]⟩ = 0 := by
    simp [hermiteJetMap, localJetMap, ρ, p_not_in_ker]
  have h10 : hermiteJetMap ρ k p_not_in_ker 1 ⟨0, by simp [k]⟩ = 1 := by
    simp [hermiteJetMap, localJetMap, ρ, p_not_in_ker, add_sq, Polynomial.coeff_X_pow]
  have hne : hermiteJetMap ρ k p_not_in_ker ≠ 0 := by
    intro hzero
    have hval := congrFun (congrFun hzero 1) ⟨0, by simp [k]⟩
    rw [h10] at hval
    exact one_ne_zero hval
  have hprod : (∏ i : Fin 2, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)) = p_in_ker := by
    rw [Fin.prod_univ_two]
    simp [ρ, k, p_in_ker, pow_one]
  have hspan : p_in_ker ∈ Ideal.span {∏ i : Fin 2, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} := by
    rw [hprod]
    exact Ideal.subset_span rfl
  have hker : p_in_ker ∈ LinearMap.ker (hermiteJetMap ρ k) := by
    rw [hermiteJetMap_ker_eq_span ρ hi k]
    exact hspan
  exact ⟨h00, h01, h10, hne, hker, hspan⟩

/-- Concrete Mellin packet reflection parity and nilpotent cutoff stability on `2×2` matrices. -/
theorem probe_mellin_packet_reflection_and_cutoff_stability
    (Γ Ω Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Fin 2 → ℂ) :
    let s : Finset (ℕ × ℕ) := {(2, 1), (3, 2)}
    let N : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1; 0, 0]
    let k : Fin 2 → ℕ := fun _ => 2
    let r : Fin 2 → ℕ := fun _ => 3
    primeCoefficient s (1 - ρ 0) 1 = -primeCoefficient s (ρ 0) 1 ∧
      packetSynthesis s ρ Γ Ω N Q (fun i => k i + r i) =
        packetSynthesis s ρ Γ Ω N Q k := by
  intro s N k r
  have href := primeCoefficient_reflection s (ρ 0) 1
  rw [pow_one, neg_one_mul] at href
  have hnil : ∀ i : Fin 2, (N i) ^ (k i) = 0 := by
    intro i
    change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0
    rw [sq]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨href, packet_cutoff_stable s ρ Γ Ω N Q k r hnil⟩

/-- Non-vacuous check of `concrete_mellin_jet_separation_witness`. -/
theorem probe_concrete_mellin_jet_separation :
    ∃ (ρ : Fin 2 → ℂ) (hi : Function.Injective ρ)
      (k : Fin 2 → ℕ) (hk : ∀ i, 1 ≤ k i)
      (σ : Fin 2 → Fin 2) (hkσ : ∀ i, k (σ i) = k i)
      (s : ℕ → Finset (ℕ × ℕ))
      (Γ Ω Nop Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      Function.Involutive σ ∧
      (∀ i, ρ (σ i) = criticalMirror (ρ i)) ∧
      (∀ i, (Nop i) ^ (k i) = 0) ∧
      AsymptoticTransverse
        (schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k)
        (schemeReflection ρ hi k hk σ hkσ) ∧
      ((⨅ N : ℕ, LinearMap.ker (mellinPacketMap s ρ Γ Ω Nop Q k N)) ⊓
        LinearMap.range (LinearMap.id - spectralReflection σ) = ⊥) :=
  concrete_mellin_jet_separation_witness

end ConfluentJetAndMellinProbes

-- ============================================================================
-- Section 5: Explicit `#print axioms` Checks
-- ============================================================================

section AxiomPrints

-- ----------------------------------------------------------------------------
-- 5.1: ALL 27 declarations from ArithmeticExplicitFormulaNormalization-Lean4.zip/verification/Audit.lean
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.difference_odd
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.OddTestRealization
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.odd_energy_nonpos
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.odd_observation_zero
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.ofNonpositive
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.invariant_family_obstruction
#print axioms InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization.positive_correction_masks_odd
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.convolutionSquare
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.arithmeticValue
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.ofArithmeticFormula
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.positive_scale_for_weight
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.real_rescale_energy
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.normalize_multiplicity
#print axioms InfoGeometry.Physics.ArithmeticModularNormalizationBridge.arithmetic_explicit_formula_modular_susceptibility
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialKernel
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialDerivative
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.kernel_hasDerivAt
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialDerivative_succ
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialCoefficient
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.coefficient_zero
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.kernel_reflection
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.coefficient_reflection
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.primeCoefficient
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.primeCoefficient_reflection
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.packetSynthesis
#print axioms InfoGeometry.Physics.MellinPrimeJetSynthesis.packet_cutoff_stable

-- ----------------------------------------------------------------------------
-- 5.2: Key Section 7 Bridge Declarations in MellinSpectralSchemeSeparationBridge
-- ----------------------------------------------------------------------------
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.spectralJetIdeal_crt_equiv
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.hermiteJetMap_ker_eq_span
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.spectralSchemeJetEquiv
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.asymptoticTransverse_iff_iInf_ker_inf_range
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.asymptoticTransverse_iff_familyTransverse
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.asymptoticTransverse_mellinPacket_of_scheme
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.mellin_spectral_scheme_separation
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.concrete_mellin_jet_separation_witness
#print axioms InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge.matrix_noncommutativity_witness

-- ----------------------------------------------------------------------------
-- 5.3: Black-Box Acceptance Theorems Defined in This Test Suite
-- ----------------------------------------------------------------------------
#print axioms t16_noncomm_real_2x2
#print axioms t16_noncomm_complex_2x2
#print axioms probe_normalize_multiplicity_and_witness
#print axioms probe_off_critical_refutes_odd_weil_positivity
#print axioms probe_confluent_hermite_jet_scheme_k21
#print axioms probe_mellin_packet_reflection_and_cutoff_stability
#print axioms probe_concrete_mellin_jet_separation

end AxiomPrints

end ArithmeticExplicitFormulaMellinTests
