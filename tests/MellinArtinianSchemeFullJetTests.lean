/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance & Axiom-Audit Tests: Mellin Artinian Scheme Full-Jet Separation

Independent acceptance and regression suite for Milestone M4 verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over
   `InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge` and
   `InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge`.
2. Trap T16 non-commutativity witnesses over `Matrix (Fin 2) (Fin 2) ℂ` and
   `Matrix (Fin 4) (Fin 4) ℂ`.
3. Black-box acceptance probes exercising:
   - `artinianSpectralSchemeAlgEquiv.map_mul` (`ε^2 = 0` nilpotent algebra multiplication)
     and `artinianSpectralSchemeAlgEquiv_coord_eq`,
   - `fullJetPacketSynthesis_eq_mul_mellinJet`,
   - `primeCoefficient_two_one_or_two_ne_zero`,
   - `unconditional_block_separated_full_jet_separation`,
   - `finite_stage_full_jet_separation`,
   - `full_jet_mellin_spectral_scheme_separation`,
   - `real_symmetric_shared_channel_obstruction`,
   - `concrete_k22_full_jet_separation_witness` (both `schemeMellinSampling` failure and
     `fullSchemeMellinSampling` success on `k = ![2, 2]`).
4. Explicit `#print axioms` checks on all key exported M4 declarations.
-/

set_option autoImplicit false

noncomputable section

namespace MellinArtinianSchemeFullJetTests

open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.MellinPrimeJetSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.ArithmeticModularNormalizationBridge
open InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
open InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge
open KuboMoriBogoliubov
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
    `InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge,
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
    logInfo m!"M4_AUDITED_MODULE_COUNT {targets[i]!}: {c}"
  logInfo m!"MELLIN_ARTINIAN_SCHEME_FULL_JET_TOTAL_AUDIT_COUNT: {totalCount}"
  logInfo m!"MELLIN_ARTINIAN_SCHEME_FULL_JET_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_noncomm_2x2_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix2_noncommutativity_witness

theorem t16_noncomm_4x4_complex :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  matrix4_noncommutativity_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Acceptance Probes for Artinian AlgEquiv, Full-Jet & Separation
-- ============================================================================

section AcceptanceProbes

private theorem rho01_inj : Function.Injective ![(0 : ℂ), (1 : ℂ)] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; simp at hab
  · exfalso; simp at hab
  · rfl

/-- Acceptance probe for `artinianSpectralSchemeAlgEquiv.map_mul` (`ε^2 = 0` nilpotent
algebra relation at `k = ![2, 2]`) and `artinianSpectralSchemeAlgEquiv_coord_eq`. -/
theorem probe_artinian_scheme_alg_equiv_nilpotent :
    let ρ : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
    let k : Fin 2 → ℕ := ![2, 2]
    let hk : ∀ i, 1 ≤ k i := fun i => by fin_cases i <;> simp [k]
    let I := Ideal.span {∏ i : Fin 2, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}
    let qX : Polynomial ℂ ⧸ I := Ideal.Quotient.mk I Polynomial.X
    let Φ := artinianSpectralSchemeAlgEquiv ρ rho01_inj k
    Φ (qX * qX) = Φ qX * Φ qX ∧
    (Φ (qX * qX)) 0 = 0 ∧
    (Φ qX) 0 = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) Polynomial.X ∧
    (∀ q, truncatedJetCoord (k 0) (Φ q 0) =
      spectralSchemeJetEquiv ρ rho01_inj k hk q 0) := by
  dsimp only
  let ρ : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
  let k : Fin 2 → ℕ := ![2, 2]
  let hk : ∀ i, 1 ≤ k i := fun i => by fin_cases i <;> simp [k]
  let I := Ideal.span {∏ i : Fin 2, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}
  let qX : Polynomial ℂ ⧸ I := Ideal.Quotient.mk I Polynomial.X
  let Φ := artinianSpectralSchemeAlgEquiv ρ rho01_inj k
  have hmul : Φ (qX * qX) = Φ qX * Φ qX := Φ.map_mul qX qX
  have hqX0 :
      (Φ qX) 0 =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) Polynomial.X := by
    change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2})
      (Polynomial.X.comp (Polynomial.X + Polynomial.C (0 : ℂ))) = _
    simp
  have hsq0_aux :
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) Polynomial.X) *
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}) Polynomial.X) =
      (0 : TruncatedJetAlgebra 2) := by
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hsq0 : (Φ (qX * qX)) 0 = 0 := by
    rw [hmul]
    change (Φ qX) 0 * (Φ qX) 0 = 0
    rw [hqX0]
    exact hsq0_aux
  refine ⟨hmul, hsq0, hqX0, fun q =>
    artinianSpectralSchemeAlgEquiv_coord_eq ρ rho01_inj k hk q 0⟩

/-- Acceptance probe for `fullJetPacketSynthesis_eq_mul_mellinJet` and
`primeCoefficient_two_one_or_two_ne_zero`. -/
theorem probe_full_jet_packet_synthesis_and_two_prime_power
    {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (s : Finset (ℕ × ℕ)) (ρ : ι → ℂ) (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (k : ι → ℕ) (hn : ∀ i, (Nop i) ^ (k i) = 0)
    (v : ∀ i : ι, Fin (k i) → ℂ) (z : ℂ) :
    (fullJetPacketSynthesis s ρ Γ Ω Nop Q k v =
      ∑ i : ι,
        Γ i * Ω i *
          (∑ j : Fin (k i), v i j • (Nop i) ^ j.val) *
          (∑ m : Fin (k i), primeCoefficient s (ρ i) m.val • (Nop i) ^ m.val) *
          Q i) ∧
    (primeCoefficient {(2, 1)} z 0 ≠ 0 ∨ primeCoefficient {(2, 2)} z 0 ≠ 0) :=
  ⟨fullJetPacketSynthesis_eq_mul_mellinJet s ρ Γ Ω Nop Q k hn v,
   primeCoefficient_two_one_or_two_ne_zero z⟩

/-- Acceptance probe exercising `unconditional_block_separated_full_jet_separation` and
`finite_stage_full_jet_separation` at finite cutoff `N₀ = 2`. -/
theorem probe_unconditional_and_finite_stage_separation
    {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N ∈ Finset.range 2, primeCoefficient (s N) (ρ i) 0 ≠ 0) :
    AsymptoticTransverse
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (schemeReflection ρ hi k hk σ hkσ) ∧
    ((⨅ N ∈ Finset.range 2,
        LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) := by
  have huncond := unconditional_block_separated_full_jet_separation s ρ hi k hk σ hkσ Γ Ω Nop Q
    hlin (fun i => let ⟨N, _, hN⟩ := hcov i; ⟨N, hN⟩)
  have hfin := finite_stage_full_jet_separation 2 s ρ hi k hk σ hkσ Γ Ω Nop Q hlin hcov
  exact ⟨huncond.1, hfin.2⟩

/-- Acceptance probe exercising `full_jet_mellin_spectral_scheme_separation` under
`OddTestRealization` + Weil positivity `0 ≤ Weil g`. -/
theorem probe_conditional_weil_full_jet_separation
    {ι n Test : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hs : Function.Involutive σ) (hkσ : ∀ i, k (σ i) = k i)
    (hr : ∀ i, ρ (σ i) = criticalMirror (ρ i))
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N : ℕ, primeCoefficient (s N) (ρ i) 0 ≠ 0)
    (density : ∀ _N : ℕ, FaithfulDensityState n)
    (Weil : Test → ℝ)
    (E : OddTestRealization (schemeReflection ρ hi k hk σ hkσ)
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (fun N => realBKM (density N)) Weil)
    (hWeil : ∀ g, 0 ≤ Weil g) :
    ((⨅ N : ℕ, LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) ∧
    (∀ i, (ρ i).re = 1/2) :=
  full_jet_mellin_spectral_scheme_separation s ρ hi k hk σ hs hkσ hr Γ Ω Nop Q hlin hcov
    density Weil E hWeil

private theorem rho_zero_sub_inj : Function.Injective ![(0 : ℂ), 1 - (0 : ℂ)] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; simp at hab
  · exfalso; simp at hab
  · rfl

/-- Acceptance probe exercising `real_symmetric_shared_channel_obstruction` and
`concrete_k22_full_jet_separation_witness` (contrasting `schemeMellinSampling` failure
against `fullSchemeMellinSampling` success on `k = ![2, 2]`). -/
theorem probe_shared_channel_obstruction_and_k22_contrast
    {m : Type*} [Fintype m] [DecidableEq m]
    (s : ℕ → Finset (ℕ × ℕ)) (Γ₀ Ω₀ N₀ Q₀ : Matrix m m ℂ) :
    let k : Fin 2 → ℕ := ![2, 2]
    let hk : ∀ i, 1 ≤ k i := fun i => by fin_cases i <;> simp [k]
    let hkσ : ∀ i, k (Equiv.swap 0 1 i) = k i := fun i => by fin_cases i <;> rfl
    (¬ AsymptoticTransverse
      (schemeMellinSampling s ![(0 : ℂ), 1 - (0 : ℂ)] rho_zero_sub_inj k hk
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1))
      (schemeReflection ![(0 : ℂ), 1 - (0 : ℂ)] rho_zero_sub_inj k hk (Equiv.swap 0 1) hkσ)) ∧
    (∃ (ρ : Fin 2 → ℂ) (hi : Function.Injective ρ)
      (k' : Fin 2 → ℕ) (hk' : ∀ i, 1 ≤ k' i)
      (σ' : Fin 2 → Fin 2) (hkσ' : ∀ i, k' (σ' i) = k' i)
      (s' : ℕ → Finset (ℕ × ℕ))
      (Γ Ω Nop Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      k' = ![2, 2] ∧
      (∀ i, Nop i ≠ 0 ∧ (Nop i) ^ (k' i) = 0) ∧
      (∃ w ∈ LinearMap.range (LinearMap.id - schemeReflection ρ hi k' hk' σ' hkσ'),
        w ≠ 0 ∧ ∀ N : ℕ, schemeMellinSampling s' ρ hi k' hk' Γ Ω Nop Q k' N w = 0) ∧
      AsymptoticTransverse
        (fullSchemeMellinSampling s' ρ hi k' hk' Γ Ω Nop Q)
        (schemeReflection ρ hi k' hk' σ' hkσ') ∧
      ((⨅ N : ℕ, LinearMap.ker (fullSchemeMellinSampling s' ρ hi k' hk' Γ Ω Nop Q N)) ⊓
        LinearMap.range (LinearMap.id - schemeReflection ρ hi k' hk' σ' hkσ') = ⊥)) := by
  dsimp only
  let k : Fin 2 → ℕ := ![2, 2]
  let hk : ∀ i, 1 ≤ k i := fun i => by fin_cases i <;> simp [k]
  let hkσ : ∀ i, k (Equiv.swap 0 1 i) = k i := fun i => by fin_cases i <;> rfl
  have hobs := real_symmetric_shared_channel_obstruction s 0 (by norm_num) k hk hkσ Γ₀ Ω₀ N₀ Q₀
  have hnot :
      ¬ AsymptoticTransverse
        (schemeMellinSampling s ![(0 : ℂ), 1 - (0 : ℂ)] rho_zero_sub_inj k hk
          (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1))
        (schemeReflection ![(0 : ℂ), 1 - (0 : ℂ)] rho_zero_sub_inj k hk (Equiv.swap 0 1) hkσ) := by
    simpa only [Complex.ofReal_zero] using hobs.2.2.1
  obtain ⟨ρ, hi, k', hk', σ', hkσ', s', Γ, Ω, Nop, Q, _, hk_eq, _, _, _, _, _, hnil, hfail, ht, hinf⟩ :=
    concrete_k22_full_jet_separation_witness
  exact ⟨hnot, ⟨ρ, hi, k', hk', σ', hkσ', s', Γ, Ω, Nop, Q, hk_eq, hnil, hfail, ht, hinf⟩⟩

end AcceptanceProbes

-- ============================================================================
-- Section 4: Explicit `#print axioms` Checks for Key Exported M4 Declarations
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.localJetAlgEquiv
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.spectralJetIdeal_crt_algEquiv
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.artinianSpectralSchemeAlgEquiv
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.truncatedJetCoord
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.artinianSpectralSchemeAlgEquiv_coord_eq
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.artinianSpectralSchemeAlgEquiv_eq_mk_sum
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.cauchyJetCoeff
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.fullJetPacketSynthesis
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.fullJetPacketSynthesis_eq_mul_mellinJet
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.fullSchemeMellinSampling
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.primeCoefficient_two_one_or_two_ne_zero
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.unconditional_block_separated_full_jet_separation
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.finite_stage_full_jet_separation
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.full_jet_mellin_spectral_scheme_separation
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.real_symmetric_shared_channel_obstruction
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.concrete_k22_full_jet_separation_witness
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.matrix2_noncommutativity_witness
#print axioms InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge.matrix4_noncommutativity_witness
#print axioms t16_noncomm_2x2_complex
#print axioms t16_noncomm_4x4_complex
#print axioms probe_artinian_scheme_alg_equiv_nilpotent
#print axioms probe_full_jet_packet_synthesis_and_two_prime_power
#print axioms probe_unconditional_and_finite_stage_separation
#print axioms probe_conditional_weil_full_jet_separation
#print axioms probe_shared_channel_obstruction_and_k22_contrast

end AxiomPrints

end MellinArtinianSchemeFullJetTests

end
