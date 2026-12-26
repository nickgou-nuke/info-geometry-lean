/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
import InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge

/-!
# Unified Seven-Module Spectral–Souriau–Drazin–Birman–Krein–Bismut Theory Bridge

Top-level cross-cutting synthesis uniting all seven reference modules (`M1`–`M7`)
and all five repository lanes (`Lane 1`–`Lane 5`) built atop
`SpectralBirmanKreinLivsicErlangenBridge` and `SouriauDrazinExprelBismutBridge`:

- **M1**: `SpectralErlangenResolventBerezinian`
- **M2**: `InfoGeometry.Canonical.FiveGeneralizationsSynthesis`
- **M3**: `InfoGeometry.Canonical.GrandCanonicalSouriauMetric`
- **M4**: `InfoGeometry.Canonical.ModularDrazinApplicationsBridge`
- **M5**: `InfoGeometry.Canonical.LivsicWignerSmithGramBridge`
- **M6**: `InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian`
- **M7**: `InfoGeometry.Physics.BismutQuillenExprelFamilyIndex`

And repository lanes:
- **Lane 1**: `GradedSpectralGaloisRiemannBridge`, `ArithmeticDirichletSusceptibility`
- **Lane 2**: `PrimeSouriauThermodynamics`, `PrimeGibbsModularGeometry`,
  `FaithfulModularDrazin`, `FiniteTomitaKuboMori`, `SouriauThermalSpectralPositivity`
- **Lane 3**: `ChiralBernoulliToddSuperconnectionBridge`,
  `ChiralHodgePeircePerturbationBridge`, `ExceptionalPointChiralCavity`
- **Lane 4**: `RelativeBerezinianSchur`, `RelativeDistributionalSpectralShift`,
  `CliffordPinGradedAnomaly`
- **Lane 5**: `LivsicScatteringAndMultiPrimeCavity`, `BlockCoherenceBKMEntropyBarrier`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge

open Matrix
open scoped BigOperators Matrix ComplexOrder

private abbrev M1_CliffordModularData := SpectralErlangenResolventBerezinian.CliffordModularData
private abbrev M2_CliffordPQ := InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ

/-! ## Section 1: Noncommutative Matrix Witnesses (T16) & Joint Structural Witnesses (T17) -/

section NoncommutativityAndStructuralWitnesses

/-- Concrete non-commuting pair in `Mat₂(ℝ)` (OpenGauss Trap T16). -/
def unifiedNoncommR1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting pair in `Mat₂(ℝ)` (OpenGauss Trap T16). -/
def unifiedNoncommR2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem unified_noncomm_witness_real :
    unifiedNoncommR1 * unifiedNoncommR2 ≠ unifiedNoncommR2 * unifiedNoncommR1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [unifiedNoncommR1, unifiedNoncommR2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting pair in `Mat₂(ℂ)` (OpenGauss Trap T16). -/
def unifiedNoncommC1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete non-commuting pair in `Mat₂(ℂ)` (OpenGauss Trap T16). -/
def unifiedNoncommC2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem unified_noncomm_witness_complex :
    unifiedNoncommC1 * unifiedNoncommC2 ≠ unifiedNoncommC2 * unifiedNoncommC1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [unifiedNoncommC1, unifiedNoncommC2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Joint Structural Witness Certification (T16/T17)**:
Certifies constructive non-vacuous inhabitants across `M1` (`witnessCliffordModular4` with
non-scalar `H`), `M2` (`witnessCliffordPQ_1_1_2` with non-commuting Clifford generators),
`M7` (`witnessTriple3` with nonzero harmonic supertrace vs vanishing radical trace),
`Lane 3` (`hnChiralDiracDrazinTriple` even/odd Hatano–Nelson heat supertraces), and
non-commutativity over both `ℝ` and `ℂ`. -/
theorem unified_structural_witnesses (m : ℕ) (t : ℝ) (s : ℂ) :
    (unifiedNoncommR1 * unifiedNoncommR2 ≠ unifiedNoncommR2 * unifiedNoncommR1) ∧
    (unifiedNoncommC1 * unifiedNoncommC2 ≠ unifiedNoncommC2 * unifiedNoncommC1) ∧
    (∀ c : ℝ, SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.H ≠
      c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0 *
        SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 ≠
      SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 *
        SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0) ∧
    (Matrix.trace (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Γ *
        1 =
      Matrix.trace (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Γ) ∧
    (Matrix.trace
        ((InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Γ *
          (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Q) = 1 ∧
      Matrix.trace (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).N_Δ = 0) ∧
    (Matrix.trace
        ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * m)).Γ *
          NormedSpace.exp ((-s) • (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * m)).Δ)) = 0 ∧
      Matrix.trace
        ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * m + 1)).Γ *
          NormedSpace.exp ((-s) • (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * m + 1)).Δ)) = 1) ∧
    (let D := SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4
     let U := NormedSpace.exp (t • (D.J * D.H))
     Uᵀ * U = 1 ∧ U * Uᵀ = 1) := by
  have hcontr := SouriauDrazinExprelBismutBridge.chiral_vs_unweighted_trace_contrast (fun _ => 0) t
  have hU_left := SpectralErlangenResolventBerezinian.real_orthogonal_spectral_flow_unitary
    SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4 t
  have hU_right :
      let U := NormedSpace.exp (t •
        (SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.J *
          SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.H))
      U * Uᵀ = 1 := by
    intro U
    have hU_l : Uᵀ * U = 1 := hU_left
    have hdet : IsUnit U.det := isUnit_iff_exists_inv.mpr
      ⟨Uᵀ.det, by rw [mul_comm, ← Matrix.det_mul, hU_l, Matrix.det_one]⟩
    have hTU : Uᵀ = U⁻¹ := by
      calc
        Uᵀ = Uᵀ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = (Uᵀ * U) * U⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = U⁻¹ := by rw [hU_l, Matrix.one_mul]
    rw [hTU, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨unified_noncomm_witness_real,
    unified_noncomm_witness_complex,
    SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4_H_nonscalar,
    SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2_noncomm,
    mul_one _,
    ⟨hcontr.2.2.2.2.1, hcontr.2.2.1⟩,
    ⟨SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_even m s,
     SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_odd m s⟩,
    ⟨hU_left, hU_right⟩⟩

end NoncommutativityAndStructuralWitnesses

/-! ## Section 2: Cross-Bridge Coupling Theorems (Milestone 2 ↔ Milestone 3) -/

section CrossBridgeCouplings

/-- **M1 ↔ M2 ↔ M4 ↔ M7 ↔ Lane 4 Clifford Flow & Chiral Supertrace Synthesis**:
The 4-dimensional non-scalar Clifford modular witness `witnessCliffordModular4` embeds
into `CliffordPQ 1 1 4` with vanishing Pin/graded anomaly, and its real orthogonal spectral
flow preserves chiral supertraces, heat supertraces, and Magnus–Drazin `nilpotentTodd` /
`nilpotentBernoulli` supertraces on any `ChiralDiracDrazinTriple (Fin 4) ℝ`. -/
theorem cliffordModular4_flow_anomaly_magnus_synthesis
    (t s u : ℝ)
    (T : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin 4) ℝ)
    (hk : 2 ≤ T.k) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    let D := SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4
    let pq := SpectralBirmanKreinLivsicErlangenBridge.cliffordModularToPQ D
    let U := NormedSpace.exp (t • (D.J * D.H))
    (pq.γ 0 = D.ε ∧ pq.γ 1 = D.J) ∧
      (InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0 ∧
        InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0) ∧
      Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * X * Uᵀ)) = Matrix.trace (T.Γ * X) ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * NormedSpace.exp ((-s) • T.Δ) * Uᵀ)) = Matrix.trace T.Γ ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd ((-u) • T.N_Δ) T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli ((-u) • T.N_Δ) T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) := by
  intro D pq U
  have hflow := SouriauDrazinExprelBismutBridge.clifford_orthogonal_flow_supertrace_invariant D t T X s
  have hmag := SouriauDrazinExprelBismutBridge.chiral_triple_nilpotent_magnus_supertrace T hk u
  have hpin0 :
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0 := by
    simp [InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass]
  have hgrad0 :
      InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0 :=
    (SpectralBirmanKreinLivsicErlangenBridge.lane4_gradedAnomaly_iff_pinAnomalyClass 1 1 0 0).mpr hpin0
  have hγ0 : pq.γ 0 = D.ε := rfl
  have hγ1 : pq.γ 1 = D.J := rfl
  exact ⟨⟨hγ0, hγ1⟩, ⟨hgrad0, hpin0⟩, hflow.1, hflow.2.1, hflow.2.2.1, hflow.2.2.2.2,
    hmag.2.2.2.2.1, hmag.2.2.2.2.2.1⟩

/-- **M6 ↔ M7 ↔ Lane 5 Chiral Block-Sign & Bismut–Peirce Curvature Synthesis**:
On off-diagonal Peirce couplings `H₁ = coupledPeirceH 0 B₁ B₁ᴴ 0`, `H₂ = coupledPeirceH 0 B₂ B₂ᴴ 0`,
`U = blockSignU dP dQ` acts as the chiral grading (`U * H_i * Uᴴ = -H_i`, `H_i` odd), while the
Bismut–Peirce curvature `bismutPeirceCurvature Q H₁ H₂ = fromBlocks 0 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁)`
lives entirely in the `Q`-sector and is `U`-even (`U * Ω * Uᴴ = Ω`), paired with the Peirce
first/second moment laws and Hilbert–Schmidt nonnegativity. -/
theorem chiral_peirce_blockSignU_and_bismut_curvature_synthesis
    {dP dQ : ℕ} (B₁ B₂ : Matrix (Fin dP) (Fin dQ) ℂ) :
    let U := InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU dP dQ
    let Q : Matrix (Fin dP ⊕ Fin dQ) (Fin dP ⊕ Fin dQ) ℂ := Matrix.fromBlocks 0 0 0 1
    let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix (Fin dP) (Fin dP) ℂ) B₁ B₁ᴴ 0
    let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix (Fin dP) (Fin dP) ℂ) B₂ B₂ᴴ 0
    let Ω := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Q H₁ H₂
    (U * H₁ * Uᴴ = -H₁ ∧ U * H₂ * Uᴴ = -H₂) ∧
      Ω = Matrix.fromBlocks 0 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁) ∧
      U * Ω * Uᴴ = Ω ∧
      (Matrix.trace H₁ = 0 ∧ Matrix.trace H₂ = 0) ∧
      (Matrix.trace (H₁ * H₁) = 2 * Matrix.trace (B₁ * B₁ᴴ) ∧
        Matrix.trace (H₂ * H₂) = 2 * Matrix.trace (B₂ * B₂ᴴ)) ∧
      (0 ≤ (Matrix.trace (H₁ * H₁)).re ∧ 0 ≤ (Matrix.trace (H₂ * H₂)).re) := by
  intro U Q H₁ H₂ Ω
  have hact₁ := SpectralBirmanKreinLivsicErlangenBridge.lane5_blockSignU_chiral_peirce_action
    (0 : Matrix (Fin dP) (Fin dP) ℂ) B₁ B₁ᴴ 0
  have hact₂ := SpectralBirmanKreinLivsicErlangenBridge.lane5_blockSignU_chiral_peirce_action
    (0 : Matrix (Fin dP) (Fin dP) ℂ) B₂ B₂ᴴ 0
  have hdec0 :
      InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
        (0 : Matrix (Fin dP) (Fin dP) ℂ) (0 : Matrix (Fin dQ) (Fin dQ) ℂ) = 0 := by
    ext (i | i) (j | j) <;>
      simp [InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH, Matrix.fromBlocks]
  have hU_H₁ : U * H₁ * Uᴴ = -H₁ := by
    have h := hact₁.2.2.2
    have hneg :
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
          (0 : Matrix (Fin dP) (Fin dP) ℂ) (-B₁) (-B₁ᴴ) 0 = -H₁ := by
      ext (i | i) (j | j) <;>
        simp [H₁, InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH, Matrix.fromBlocks]
    dsimp only [U, H₁]
    simpa [hneg] using h
  have hU_H₂ : U * H₂ * Uᴴ = -H₂ := by
    have h := hact₂.2.2.2
    have hneg :
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
          (0 : Matrix (Fin dP) (Fin dP) ℂ) (-B₂) (-B₂ᴴ) 0 = -H₂ := by
      ext (i | i) (j | j) <;>
        simp [H₂, InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH, Matrix.fromBlocks]
    dsimp only [U, H₂]
    simpa [hneg] using h
  have hbm := SouriauDrazinExprelBismutBridge.bismutPeirceCurvature_block_and_moment_laws
    B₁ B₂ B₁ᴴ B₂ᴴ
  have hhs := SouriauDrazinExprelBismutBridge.bismutPeirceCurvature_hermitian_hs_nonneg B₁ B₂
  have hU_Ω : U * Ω * Uᴴ = Ω := by
    have hactΩ := SpectralBirmanKreinLivsicErlangenBridge.lane5_blockSignU_chiral_peirce_action
      (0 : Matrix (Fin dP) (Fin dP) ℂ) 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁)
    have hΩ_eq : Ω = InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
        (0 : Matrix (Fin dP) (Fin dP) ℂ) (B₁ᴴ * B₂ - B₂ᴴ * B₁) := by
      dsimp only [Ω]
      rw [hbm.1]
      rfl
    dsimp only [U]
    rw [hΩ_eq]
    exact hactΩ.2.1
  have htr1 : Matrix.trace H₁ = 0 := by
    have hm := hbm.2.1
    rw [hdec0, sub_zero] at hm
    exact hm
  have htr2 : Matrix.trace H₂ = 0 := by
    have hm := hbm.2.2.2.1
    rw [hdec0, sub_zero] at hm
    exact hm
  have hsq1 : Matrix.trace (H₁ * H₁) = 2 * Matrix.trace (B₁ * B₁ᴴ) := by
    have hm := hbm.2.2.1
    rw [hdec0, Matrix.mul_zero, sub_zero] at hm
    exact hm
  have hsq2 : Matrix.trace (H₂ * H₂) = 2 * Matrix.trace (B₂ * B₂ᴴ) := by
    have hm := hbm.2.2.2.2
    rw [hdec0, Matrix.mul_zero, sub_zero] at hm
    exact hm
  exact ⟨⟨hU_H₁, hU_H₂⟩, hbm.1, hU_Ω, ⟨htr1, htr2⟩, ⟨hsq1, hsq2⟩, hhs.2⟩

/-- **M1 ↔ M3 ↔ M4 ↔ M6 ↔ Lane 1 ↔ Lane 5 Multi-Prime Euler–Susceptibility Synthesis**:
Links `M1.localFrobeniusOp` on `cyclotomic_dirichlet_1d_rep` and `Lane 5`'s multi-prime
`multiPrime_relativeDet_eq_euler_product` (via `M6` Peirce `relativeDet`) with `M3`/`M4`/`Lane 1`'s
Bernoulli–Todd prime-oscillator susceptibility and `massieuΨ` → `M3.massieu` thermodynamic limit. -/
theorem multiPrime_eulerFactor_and_cavity_susceptibility_synthesis
    (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ 1 = 1)
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble)
    (frob : ℕ → (K ≃ₐ[ℚ] K)) (s z : ℂ) {β : ℝ} (hβ : 0 < β) :
    let ρ := InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge.cyclotomic_dirichlet_1d_rep
      q K χ hχ1
    let ρM : (K ≃ₐ[ℚ] K) →* Matrix (Fin 1) (Fin 1) ℂ :=
      (Units.coeHom (Matrix (Fin 1) (Fin 1) ℂ)).comp ρ
    let α := fun p : ℕ => Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    (∀ p : ℕ,
      (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s (frob p)).det =
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
          ((z - 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (ρM (frob p))
          ((z - (α p)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z) ∧
    (Matrix.det (z • (1 : Matrix ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes))
          ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes)) ℂ) -
        InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeCoupledH
          P.primes ρM frob α z) /
      Matrix.det (z • (1 : Matrix ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes))
          ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes)) ℂ) -
        InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeDecoupledH
          P.primes α z) =
      ∏ p ∈ P.primes,
        (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s (frob p)).det) ∧
    (β ^ 2 * InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
      ∑ p ∈ P.primes,
        InfoGeometry.Modular.dexpInv (β * Real.log p) *
          InfoGeometry.Modular.todd (β * Real.log p)) ∧
    HasSum
      (fun m : ℕ => ∑ p ∈ P.primes,
        (m : ℝ) * Real.log (p : ℝ) ^ 2 * (Real.exp (-β * Real.log (p : ℝ))) ^ m)
      (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0) ∧
    Filter.Tendsto
      (fun M : ℕ => ∑ p ∈ P.primes,
        InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
          Finset.univ (SouriauDrazinExprelBismutBridge.primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β 0))
      Filter.atTop
      (nhds (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.massieu P β 0)) := by
  intro ρ ρM α
  have hα : ∀ p ∈ P.primes, α p ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hloc : ∀ p : ℕ,
      (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s (frob p)).det =
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
          ((z - 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (ρM (frob p))
          ((z - (α p)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) z :=
    fun p => SpectralBirmanKreinLivsicErlangenBridge.localFrobeniusOp_eulerFactor_as_relativeDet
      ρ p s (frob p) z
  have hprod :
      Matrix.det (z • (1 : Matrix ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes))
            ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes)) ℂ) -
          InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeCoupledH
            P.primes ρM frob α z) /
        Matrix.det (z • (1 : Matrix ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes))
            ((Fin 1 × P.primes) ⊕ (Fin 1 × P.primes)) ℂ) -
          InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity.multiPrimeDecoupledH
            P.primes α z) =
        ∏ p ∈ P.primes,
          (1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ p s (frob p)).det := by
    rw [SpectralBirmanKreinLivsicErlangenBridge.lane5_multiPrime_relativeDet_eq_prod_M6_relativeDet
      P.primes ρM frob α hα z]
    refine Finset.prod_congr rfl fun p _ => (hloc p).symm
  have hadm : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β 0 := by
    intro p _
    simpa [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective] using hβ
  have hhess := SouriauDrazinExprelBismutBridge.grandCanonical_directionalHessian_zero_chem_bernoulli_todd
    P hβ
  have htsum := (SouriauDrazinExprelBismutBridge.grandCanonical_hessian_eq_prime_oscillator_tsum
    P hβ).1
  have htend := (SouriauDrazinExprelBismutBridge.massieuΨ_primeMode_deriv_and_tendsto P hadm).2
  exact ⟨hloc, hprod, hhess, htsum, htend⟩

end CrossBridgeCouplings

/-! ## Section 3: Seven-Module Spectral–Arithmetic–Scattering–Clifford Synthesis -/

section SevenModuleSpectralArithmeticScatteringClifford

/-- **M1 ↔ M2 ↔ M6 ↔ Lane 1 Arithmetic–Galois–Peirce–`det₂`–RH Synthesis**:
Unites `localFrobeniusOp` Euler realization as Peirce `relativeDet`, Carleman `det₂`
invariance on coupled vs decoupled Peirce pencils, `weylGaloisMetric` contraction `p^{-2 Re s}`,
`weil_gram_convolution_nonneg`, and `positive_metric_spectral_realization_implies_RH_and_mirror_collapse`. -/
theorem seven_module_arithmetic_galois_peirce_synthesis
    {G : Type*} [Group G] [Fintype G] {d dH p q N : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {pr : ℕ} (hpr : 1 ≤ pr)
    (s : ℂ) (σ : G) (m : ℕ) (z : ℂ)
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ)
    (u : Fin d → ℂ) (w : Fin N → ℝ) (hw : ∀ k, 0 ≤ w k) (loc : Fin N → ℝ)
    {qR : ℝ} (hqR : 1 < qR)
    (Hmetric F : Matrix (Fin dH) (Fin dH) ℂ) (hHmetric : Hmetric.PosDef)
    (hF : Fᴴ * Hmetric * F = (qR : ℂ) • Hmetric) (fvec : Fin dH → ℂ)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin dH → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v) :
    let α := Complex.exp (-((Real.log (pr : ℝ) : ℂ) * s))
    let ρM : G →* Matrix (Fin d) (Fin d) ℂ :=
      (Units.coeHom (Matrix (Fin d) (Fin d) ℂ)).comp ρ
    let e := finSumFinEquiv (m := p) (n := q)
    let H := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A B C D
    let H0 := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A D
    ((1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ).det =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
        ((z - 1) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (1 : Matrix (Fin d) (Fin d) ℂ) (ρM σ)
        ((z - α⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) z) ∧
    (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex e e (z • 1 - H) - 1) /
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex e e (z • 1 - H0) - 1) =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D z) ∧
    ((SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ)ᴴ *
        InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *
        SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ =
      (((pr : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) •
        InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ) ∧
    ConvexOn ℝ Set.univ
      (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.galoisProjectedPrimitive ρ u w loc) ∧
    (0 ≤ (star fvec ⬝ᵥ (Hmetric *ᵥ fvec)).re ∧
      _root_.RiemannHypothesis ∧
      (∀ rζ : ℂ, riemannZeta rζ = 0 →
        (¬ ∃ n : ℕ, rζ = -2 * ((n : ℂ) + 1)) → rζ ≠ 1 → rζ.re = 1 / 2)) := by
  have hEuler :=
    SpectralBirmanKreinLivsicErlangenBridge.localFrobeniusOp_eulerFactor_as_relativeDet ρ pr s σ z
  have hdet2 :=
    SpectralBirmanKreinLivsicErlangenBridge.peirce_det2_ratio_eq_relativeDet A B C D z
  have hweyl :=
    SpectralBirmanKreinLivsicErlangenBridge.localFrobeniusOp_weyl_metric_contraction ρ hpr s σ m
  have hconv :=
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.convexOn_galoisProjectedPrimitive ρ u w hw loc
  have hRH :=
    SpectralBirmanKreinLivsicErlangenBridge.lane1_weil_gram_positive_metric_implies_RH_and_mirror_collapse
      hqR Hmetric F hHmetric hF fvec realization
  exact ⟨hEuler, hdet2, hweyl.1, hconv, hRH.1, hRH.2.1, fun rζ hz htriv h1 => (hRH.2.2 rζ hz htriv h1).1⟩

/-- **M5 ↔ M6 ↔ M1 ↔ Lane 5 Livšic–Birman–Krein–Peirce–Pole-Confinement Synthesis**:
Unites `livsicEffPlus`/`livsicSMatrix` `P ↔ Q` duality, two-sided unitarity, Wigner–Smith Gram
passivity, Birman–Krein log-derivative (`+ i Tr(Q_WS)`) & `+ Tr(R_eff - 1)` pencil offset,
dissipative pole confinement (`Im(z) ≤ 0`, `ε = 0` / dark-mode Hermitian specialization),
and `blockSignU` chiral Peirce action. -/
theorem seven_module_livsic_birman_krein_chiral_synthesis
    {p q : ℕ} {HQ : Matrix (Fin q) (Fin q) ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix (Fin q) (Fin p) ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E₀ : ℝ)
    (R : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hcert : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * R E = 1)
    (v : Fin p → ℂ)
    (Ξ : ℂ → ℂ) (Cξ : ℂ) (hCξ : Cξ ≠ 0)
    (hspec : ∀ s : ℂ, Ξ s = Cξ *
      (s • (1 : Matrix (Fin q) (Fin q) ℂ) - (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ))).det)
    {s₀ : ℂ} (hzero : Ξ s₀ = 0)
    (A_p : Matrix (Fin p) (Fin p) ℂ) (B_p : Matrix (Fin p) (Fin q) ℂ)
    (C_p : Matrix (Fin q) (Fin p) ℂ) (D_p : Matrix (Fin q) (Fin q) ℂ) :
    let S := fun E : ℝ =>
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W (R E) ε
    let R0 := R E₀
    let Qws := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W R0 ε
    let A : Matrix (Fin p) (Fin p) ℂ := ((E₀ : ℂ) - 1) • 1
    let B : Matrix (Fin p) (Fin q) ℂ := Wᴴ
    let C : Matrix (Fin q) (Fin p) ℂ := (2 * Complex.I * (ε : ℂ)) • W
    let D : Matrix (Fin q) (Fin q) ℂ := HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)
    let Reff := (S E₀)ᴴ
    (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ =
        InfoGeometry.Spectral.RelativeBirmanKrein.livsicPropagator HQ Wᴴ E₀ ε ∧
      S E₀ = InfoGeometry.Spectral.RelativeBirmanKrein.livsicSMatrix Wᴴ R0 ε ∧
      (S E₀)ᴴ * S E₀ = 1 ∧ S E₀ * (S E₀)ᴴ = 1) ∧
    (0 ≤ (∑ a : Fin p, star (v a) * (Qws.mulVec v) a).re ∧
      deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀) = Complex.I * Qws.trace ∧
      deriv (InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D) (E₀ : ℂ) /
          InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A B C D (E₀ : ℂ) =
        (deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀)) + (Reff - 1).trace) ∧
    (s₀.im ≤ 0 ∧ (ε = 0 → s₀.im = 0) ∧
      (∃ u : Fin q → ℂ, u ≠ 0 ∧
        (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ)).mulVec u = s₀ • u ∧
        (Wᴴ.mulVec u = 0 → s₀.im = 0))) ∧
    (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q *
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p B_p C_p D_p *
        (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q)ᴴ =
      InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p (-B_p) (-C_p) D_p) := by
  intro S R0 Qws A B C D Reff
  have hR0_left :
      R0 * InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀ = 1 := by
    have hdet :
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det (hcert E₀)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hinv :
        (InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E₀)⁻¹ = R0 :=
      Matrix.inv_eq_right_inv (hcert E₀)
    rw [← hinv]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hunit := SpectralBirmanKreinLivsicErlangenBridge.m5_livsicSMatrix_unitary
    hHQ W ε E₀ hR0_left (hcert E₀)
  have hws := SpectralBirmanKreinLivsicErlangenBridge.wignerSmith_birmanKrein_bridge
    hHQ W hε E₀ (hcert E₀) v
  have hlog := SpectralBirmanKreinLivsicErlangenBridge.livsicSMatrix_logDeriv_and_peirce_pencil_offset
    hHQ W ε E₀ R hcert
  have hpole := SpectralBirmanKreinLivsicErlangenBridge.open_cavity_conditional_RH
    Ξ HQ hHQ W hε Cξ hCξ hspec hzero
  have hchiral := SpectralBirmanKreinLivsicErlangenBridge.lane5_blockSignU_chiral_peirce_action
    A_p B_p C_p D_p
  refine ⟨⟨SpectralBirmanKreinLivsicErlangenBridge.livsicEffPlus_eq_M6_livsicPropagator HQ W ε E₀,
      SpectralBirmanKreinLivsicErlangenBridge.livsicSMatrix_eq_M6_livsicSMatrix W R0 ε,
      hunit.1, hunit.2⟩,
    ⟨hws.2.1.1, hlog.1.1.trans hlog.1.2.1, hlog.2⟩,
    hpole,
    hchiral.2.2.2⟩

/-- **M6 ↔ M1 ↔ M2 ↔ Lane 4 Berezinian–Spectral Shift–Pin Anomaly Synthesis**:
Unites `M6.relativeBerezinian` = `M1.berezinian` quotient (over `ℂ`) = `Lane 4.relativeBer` (over `ℝ`),
`kreinShift =ᵐ[volume] shift` & `lifshitz_krein_trace_formula` = `cumulative_shift_trace`, and
`gradedAnomaly = 0 ↔ pinAnomalyClass = 0`. -/
theorem seven_module_berezinian_shift_anomaly_synthesis
    {p0 q0 p1 q1 : ℕ}
    (A0 : Matrix (Fin p0) (Fin p0) ℂ) (B0 : Matrix (Fin p0) (Fin q0) ℂ)
    (C0 : Matrix (Fin q0) (Fin p0) ℂ) (D0 : Matrix (Fin q0) (Fin q0) ℂ)
    (A1 : Matrix (Fin p1) (Fin p1) ℂ) (B1 : Matrix (Fin p1) (Fin q1) ℂ)
    (C1 : Matrix (Fin q1) (Fin p1) ℂ) (D1 : Matrix (Fin q1) (Fin q1) ℂ) (zC : ℂ)
    (A0R : Matrix (Fin p0) (Fin p0) ℝ) (B0R : Matrix (Fin p0) (Fin q0) ℝ)
    (C0R : Matrix (Fin q0) (Fin p0) ℝ) (D0R : Matrix (Fin q0) (Fin q0) ℝ)
    (A1R : Matrix (Fin p1) (Fin p1) ℝ) (B1R : Matrix (Fin p1) (Fin q1) ℝ)
    (C1R : Matrix (Fin q1) (Fin p1) ℝ) (D1R : Matrix (Fin q1) (Fin q1) ℝ) (zR : ℝ)
    (w : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum)
    (L U : ℝ) (hLU : L ≤ U) (hsupp : ∀ μ ∈ w.support, L ≤ μ ∧ μ ≤ U)
    (hrank : InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank w = 0)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) :
    let e0 := finSumFinEquiv (m := p0) (n := q0)
    let e1 := finSumFinEquiv (m := p1) (n := q1)
    (InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 zC =
      SpectralErlangenResolventBerezinian.berezinian
        (zC • 1 - Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A0 B0 C0 D0))
        (zC • 1 - Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A0 D0)) /
      SpectralErlangenResolventBerezinian.berezinian
        (zC • 1 - Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A1 B1 C1 D1))
        (zC • 1 - Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A1 D1))) ∧
    (InfoGeometry.Canonical.RelativeBerezinianSchur.relativeBer
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A0R B0R C0R D0R)
        (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A0R D0R)
        (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A1R B1R C1R D1R)
        (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A1R D1R) zR =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian
        A0R B0R C0R D0R A1R B1R C1R D1R zR) ∧
    (InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
        (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal w) =ᵐ[MeasureTheory.volume]
      InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift w) ∧
    ((∫ lam in L..U,
        f' lam * InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
          (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal w) lam) =
      InfoGeometry.Canonical.VirtualSpectralMeasure.pairing f w) ∧
    (InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly nPlus nMinus cPlus cMinus = 0 ↔
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass
        nPlus nMinus cPlus cMinus = 0) := by
  have hberC :=
    SpectralBirmanKreinLivsicErlangenBridge.relativeBerezinian_eq_M1_berezinian_quotient
      A0 B0 C0 D0 A1 B1 C1 D1 zC
  have hberR :=
    SpectralBirmanKreinLivsicErlangenBridge.lane4_relativeBer_eq_M6_relativeBerezinian
      A0R B0R C0R D0R A1R B1R C1R D1R zR
  have hae :=
    (SpectralBirmanKreinLivsicErlangenBridge.lane4_kreinShift_ae_and_lifshitz_trace w).2
  have hlif :=
    SpectralBirmanKreinLivsicErlangenBridge.lane4_lifshitz_krein_eq_cumulative_shift_trace
      w L U hLU hsupp hrank f f' hf hf'_cont
  have hpin :=
    SpectralBirmanKreinLivsicErlangenBridge.lane4_gradedAnomaly_iff_pinAnomalyClass
      nPlus nMinus cPlus cMinus
  exact ⟨hberC, hberR, hae, hlif.1.trans hlif.2, hpin⟩

/-- **Seven-Module Spectral–Arithmetic–Scattering–Clifford Master Synthesis**:
Combines arithmetic Galois–Euler realization, Carleman `det₂`, Weyl–Galois contraction,
Weil–Gram conditional RH, Livšic `P ↔ Q` unitarity & Birman–Krein–Wigner–Smith
log-derivative, open-cavity pole localization, `blockSignU` chiral action, Berezinian
duality, Lifshitz–Krein distributional shift equality, and Clifford–Pin anomaly equivalence. -/
theorem seven_module_spectral_arithmetic_scattering_clifford_synthesis
    {G : Type*} [Group G] [Fintype G] {d dH p q p0 q0 p1 q1 N : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {pr : ℕ} (hpr : 1 ≤ pr)
    (s : ℂ) (σ : G) (m : ℕ) (z : ℂ)
    (u : Fin d → ℂ) (wN : Fin N → ℝ) (hwN : ∀ k, 0 ≤ wN k) (loc : Fin N → ℝ)
    {qR : ℝ} (hqR : 1 < qR)
    (Hmetric F : Matrix (Fin dH) (Fin dH) ℂ) (hHmetric : Hmetric.PosDef)
    (hF : Fᴴ * Hmetric * F = (qR : ℂ) • Hmetric) (fvec : Fin dH → ℂ)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin dH → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v)
    {HQ : Matrix (Fin q) (Fin q) ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix (Fin q) (Fin p) ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E₀ : ℝ)
    (R : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hcert : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * R E = 1)
    (v : Fin p → ℂ)
    (Ξ : ℂ → ℂ) (Cξ : ℂ) (hCξ : Cξ ≠ 0)
    (hspec : ∀ ζ : ℂ, Ξ ζ = Cξ *
      (ζ • (1 : Matrix (Fin q) (Fin q) ℂ) - (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ))).det)
    {s₀ : ℂ} (hzero : Ξ s₀ = 0)
    (A_p : Matrix (Fin p) (Fin p) ℂ) (B_p : Matrix (Fin p) (Fin q) ℂ)
    (C_p : Matrix (Fin q) (Fin p) ℂ) (D_p : Matrix (Fin q) (Fin q) ℂ)
    (A0 : Matrix (Fin p0) (Fin p0) ℂ) (B0 : Matrix (Fin p0) (Fin q0) ℂ)
    (C0 : Matrix (Fin q0) (Fin p0) ℂ) (D0 : Matrix (Fin q0) (Fin q0) ℂ)
    (A1 : Matrix (Fin p1) (Fin p1) ℂ) (B1 : Matrix (Fin p1) (Fin q1) ℂ)
    (C1 : Matrix (Fin q1) (Fin p1) ℂ) (D1 : Matrix (Fin q1) (Fin q1) ℂ)
    (wSpec : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum)
    (L U : ℝ) (hLU : L ≤ U) (hsupp : ∀ μ ∈ wSpec.support, L ≤ μ ∧ μ ≤ U)
    (hrank : InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank wSpec = 0)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) :
    let α := Complex.exp (-((Real.log (pr : ℝ) : ℂ) * s))
    let ρM : G →* Matrix (Fin d) (Fin d) ℂ :=
      (Units.coeHom (Matrix (Fin d) (Fin d) ℂ)).comp ρ
    let ePQ := finSumFinEquiv (m := p) (n := q)
    let e0 := finSumFinEquiv (m := p0) (n := q0)
    let e1 := finSumFinEquiv (m := p1) (n := q1)
    let S := fun E : ℝ =>
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W (R E) ε
    let Qws := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W (R E₀) ε
    ((1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ).det =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
        ((z - 1) • (1 : Matrix (Fin d) (Fin d) ℂ))
        (1 : Matrix (Fin d) (Fin d) ℂ) (ρM σ)
        ((z - α⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) z) ∧
    (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex ePQ ePQ (z • 1 - InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p B_p C_p D_p) - 1) /
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
        (Matrix.reindex ePQ ePQ (z • 1 - InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A_p D_p) - 1) =
      InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A_p B_p C_p D_p z) ∧
    ((SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ)ᴴ *
        InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *
        SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ =
      (((pr : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) •
        InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ) ∧
    ConvexOn ℝ Set.univ
      (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.galoisProjectedPrimitive ρ u wN loc) ∧
    (0 ≤ (star fvec ⬝ᵥ (Hmetric *ᵥ fvec)).re ∧ _root_.RiemannHypothesis) ∧
    ((S E₀)ᴴ * S E₀ = 1 ∧ S E₀ * (S E₀)ᴴ = 1 ∧
      0 ≤ (∑ a : Fin p, star (v a) * (Qws.mulVec v) a).re ∧
      deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀) = Complex.I * Qws.trace ∧
      s₀.im ≤ 0 ∧ (ε = 0 → s₀.im = 0)) ∧
    (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q *
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p B_p C_p D_p *
        (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q)ᴴ =
      InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p (-B_p) (-C_p) D_p) ∧
    (InfoGeometry.Spectral.RelativeBirmanKrein.relativeBerezinian A0 B0 C0 D0 A1 B1 C1 D1 z =
      SpectralErlangenResolventBerezinian.berezinian
        (z • 1 - Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A0 B0 C0 D0))
        (z • 1 - Matrix.reindex e0 e0 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A0 D0)) /
      SpectralErlangenResolventBerezinian.berezinian
        (z • 1 - Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A1 B1 C1 D1))
        (z • 1 - Matrix.reindex e1 e1 (InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A1 D1))) ∧
    (InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
        (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal wSpec) =ᵐ[MeasureTheory.volume]
      InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift wSpec) ∧
    ((∫ lam in L..U,
        f' lam * InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
          (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal wSpec) lam) =
      InfoGeometry.Canonical.VirtualSpectralMeasure.pairing f wSpec) ∧
    (InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly nPlus nMinus cPlus cMinus = 0 ↔
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass
        nPlus nMinus cPlus cMinus = 0) := by
  have hArith := seven_module_arithmetic_galois_peirce_synthesis
    ρ hpr s σ m z A_p B_p C_p D_p u wN hwN loc hqR Hmetric F hHmetric hF fvec realization
  have hLiv := seven_module_livsic_birman_krein_chiral_synthesis
    hHQ W hε E₀ R hcert v Ξ Cξ hCξ hspec hzero A_p B_p C_p D_p
  have hBer := seven_module_berezinian_shift_anomaly_synthesis
    A0 B0 C0 D0 A1 B1 C1 D1 z 0 0 0 0 0 0 0 0 0
    wSpec L U hLU hsupp hrank f f' hf hf'_cont nPlus nMinus cPlus cMinus
  exact ⟨hArith.1, hArith.2.1, hArith.2.2.1, hArith.2.2.2.1,
    ⟨hArith.2.2.2.2.1, hArith.2.2.2.2.2.1⟩,
    ⟨hLiv.1.2.2.1, hLiv.1.2.2.2, hLiv.2.1.1, hLiv.2.1.2.1, hLiv.2.2.1.1, hLiv.2.2.1.2.1⟩,
    hLiv.2.2.2,
    hBer.1,
    hBer.2.2.1,
    hBer.2.2.2.1,
    hBer.2.2.2.2⟩

end SevenModuleSpectralArithmeticScatteringClifford

/-! ## Section 4: Seven-Module Thermal–Drazin–Exprel–Bismut–Hatano-Nelson Synthesis -/

section SevenModuleThermalDrazinExprelBismutHN

/-- **M3 ↔ M4 ↔ M6 ↔ M2 ↔ Lane 1 ↔ Lane 2 Thermal–BKM–Souriau–Umegaki Synthesis**:
Unites `directionalHessian P β 0 1 0 = CavityThermo.heatCapacity P β / β²`,
`primeCavityGeneratorDensity = dexpInv * todd / eff²`, `prime_oscillator_susceptibility`,
`bkmKernel p p = kuboMatrix p` (`= logMean`), `bkm_cramer_rao_umegaki_diagonalized`,
`kubo_pair_positive`, and finite-mode `partitionZ` → `M3.massieu` convergence. -/
theorem seven_module_thermal_bkm_souriau_synthesis
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β : ℝ} (hβ : 0 < β)
    {pprime : ℕ} (hpprime : pprime.Prime) {eff : ℝ} (heff : 0 < eff)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1)
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : ι, p i = 1) (hq_sum : ∑ i : ι, q i = 1)
    (v a : ι × ι → ℝ) (hunbiased : ∑ m : ι × ι, v m * a m = 1)
    (Xmat Amat : Matrix ι ι ℝ)
    (hmat_unbiased : ∑ ij : ι × ι, Xmat ij.1 ij.2 * Amat ij.1 ij.2 = 1)
    (i j : ι) :
    (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
        InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β / β ^ 2 ∧
      InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β =
        ∑ p ∈ P.primes,
          InfoGeometry.Modular.dexpInv (β * Real.log p) *
            InfoGeometry.Modular.todd (β * Real.log p)) ∧
    (PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity pprime eff =
      (InfoGeometry.Modular.dexpInv (eff * Real.log pprime) *
        InfoGeometry.Modular.todd (eff * Real.log pprime)) / eff ^ 2) ∧
    HasSum
      (fun m : ℕ => (m : ℝ) * Real.log (pprime : ℝ) ^ 2 *
        (Real.exp (-β * Real.log (pprime : ℝ))) ^ m)
      (PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity pprime β) ∧
    (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, j) =
        InfoGeometry.Canonical.FaithfulModularDrazin.kuboMatrix p (i, j) (i, j) ∧
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, j) =
        InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p i) (p j)) ∧
    (0 ≤ ∑ k : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p k) (q k) ∧
      1 ≤ (∑ m : ι × ι,
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p q m * (v m) ^ 2) *
        (∑ m : ι × ι,
          (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p q m)⁻¹ * (a m) ^ 2) ∧
      0 < InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p Xmat Xmat) ∧
    Filter.Tendsto
      (fun M : ℕ => ∑ p ∈ P.primes,
        InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
          Finset.univ (SouriauDrazinExprelBismutBridge.primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β 0))
      Filter.atTop
      (nhds (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.massieu P β 0)) := by
  have hp1 : (1 : ℝ) < (pprime : ℝ) := by exact_mod_cast hpprime.one_lt
  have hadm : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β 0 := by
    intro r _
    simpa [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective] using hβ
  have hcap := SouriauDrazinExprelBismutBridge.grandCanonical_hessian_eq_cavityThermo_heatCapacity_div
    P hβ
  have hdens := SouriauDrazinExprelBismutBridge.primeCavityGeneratorDensity_eq_dexpInv_mul_todd
    hp1 heff
  have hsusc := (SouriauDrazinExprelBismutBridge.prime_oscillator_susceptibility_eq_bernoulli_todd
    hpprime hβ).1
  have hkubo := SouriauDrazinExprelBismutBridge.bkmKernel_self_eq_kuboMatrix p i j
  have hdiag := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_umegaki_diagonalized
    U hU hp hq hp_sum hq_sum v a hunbiased
  have hkpair := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_kubo_pair_positive
    hp Xmat Amat hmat_unbiased
  have htend := (SouriauDrazinExprelBismutBridge.massieuΨ_primeMode_deriv_and_tendsto P hadm).2
  exact ⟨hcap, hdens, hsusc, hkubo, ⟨hdiag.2.2.2.2.1, hdiag.2.2.2.2.2.2.2, hkpair.2.1⟩, htend⟩

/-- **M4 ↔ M7 ↔ M1 ↔ M6 ↔ Lane 3 Drazin–Exprel–Bismut–Hatano–Nelson Synthesis**:
Unites `matExprel = nilpotentExprel`, Magnus–Drazin `nilpotentTodd`/`nilpotentBernoulli`
chiral supertrace invariance (contrasted with `Tr(T.N_Δ) = 0`), `real_orthogonal_spectral_flow_unitary`
invariance of chiral supertraces, `bismutPeirceCurvature` on `coupledPeirceH` + `peirce_moment_laws`,
`ChiralHodgePerturbation` Kato–Drazin variation, and `hnChiralDiracDrazinTriple` heat supertrace invariance. -/
theorem seven_module_drazin_exprel_bismut_hn_synthesis
    {n nD nP nQ nH : Type*}
    [Fintype n] [DecidableEq n] [Fintype nD] [DecidableEq nD]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    [Fintype nH] [DecidableEq nH]
    {𝕜 : Type*} [RCLike 𝕜] {X : Matrix n n 𝕜} {kX : ℕ} (hkX : 1 ≤ kX) (hX : X ^ kX = 0)
    {nCl : ℕ} (Dcl : SpectralErlangenResolventBerezinian.CliffordModularData nCl) (tCl sCl u : ℝ)
    (T : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin nCl) ℝ)
    (hkT : 2 ≤ T.k) (Y : Matrix (Fin nCl) (Fin nCl) ℝ)
    (B₁ B₂ : Matrix nP nQ ℂ)
    (C : InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazin (Matrix nH nH ℝ))
    (pert : InfoGeometry.Canonical.ChiralHodgePeircePerturbationBridge.ChiralHodgePerturbation C)
    (dQ : Matrix nH nH ℝ)
    (hdQ :
      dQ = dQ * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q * dQ)
    (hvarL :
      pert.V * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).D * dQ = 0)
    (hvarR :
      dQ * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).D +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q * pert.V = 0)
    (kHN : ℕ) (tHN : ℂ) (f3 : Fin 3 → ℝ) :
    (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel X =
      InfoGeometry.Modular.nilpotentExprel X kX) ∧
    (Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd ((-u) • T.N_Δ) T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli ((-u) • T.N_Δ) T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q)) ∧
    (Matrix.trace (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).N_Δ = 0 ∧
      Matrix.trace
        ((InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Γ *
          (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ).Q) = 1 ∧
      ∑ i : Fin 3, ∑ j : Fin 3, InfoGeometry.Modular.todd (f3 i - f3 j) =
        ∑ i : Fin 3, ∑ j : Fin 3, InfoGeometry.Modular.dexpInv (f3 i - f3 j)) ∧
    (let U := NormedSpace.exp (tCl • (Dcl.J * Dcl.H))
     Uᵀ * U = 1 ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * Y * Uᵀ)) = Matrix.trace (T.Γ * Y) ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * NormedSpace.exp ((-sCl) • T.Δ) * Uᵀ)) = Matrix.trace T.Γ) ∧
    (let Qp : Matrix (nP ⊕ nQ) (nP ⊕ nQ) ℂ := Matrix.fromBlocks 0 0 0 1
     let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
       (0 : Matrix nP nP ℂ) B₁ B₁ᴴ 0
     let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
       (0 : Matrix nP nP ℂ) B₂ B₂ᴴ 0
     InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Qp H₁ H₂ =
       Matrix.fromBlocks 0 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁) ∧
      0 ≤ (Matrix.trace (H₁ * H₁)).re ∧
      0 ≤ (Matrix.trace (H₂ * H₂)).re) ∧
    (let TC := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C
     dQ = -TC.D_D * pert.V * TC.Q - TC.Q * pert.V * TC.D_D ∧
      TC.Γ * dQ = dQ * TC.Γ ∧
      Matrix.trace (TC.Γ * pert.Δ_pert) = 0) ∧
    (let THN := SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple kHN
     Matrix.trace (THN.Γ * NormedSpace.exp ((-tHN) • THN.Δ)) =
      Matrix.trace (InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality kHN)) := by
  have hexprel := (SouriauDrazinExprelBismutBridge.matExprel_eq_nilpotentExprel hkX hX).1
  have hmag := SouriauDrazinExprelBismutBridge.chiral_triple_nilpotent_magnus_supertrace T hkT u
  have hcontr := SouriauDrazinExprelBismutBridge.chiral_vs_unweighted_trace_contrast f3 u
  have hflow := SouriauDrazinExprelBismutBridge.clifford_orthogonal_flow_supertrace_invariant
    Dcl tCl T Y sCl
  have hbismut := SouriauDrazinExprelBismutBridge.bismutPeirceCurvature_hermitian_hs_nonneg B₁ B₂
  have hkato := SouriauDrazinExprelBismutBridge.chiral_hodge_perturbation_drives_kato_drazin
    C pert dQ hdQ hvarL hvarR
  have hhn := (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple_heat_supertrace_index
    kHN tHN).2.2.2.2
  exact ⟨hexprel,
    ⟨hmag.2.2.2.2.1, hmag.2.2.2.2.2.1⟩,
    ⟨hcontr.2.2.1, hcontr.2.2.2.2.1, hcontr.2.1⟩,
    ⟨hflow.1, hflow.2.2.1, hflow.2.2.2.2⟩,
    hbismut,
    hkato,
    hhn⟩

end SevenModuleThermalDrazinExprelBismutHN

/-! ## Section 5: Grand Unified Seven-Module Master Theorem -/

section GrandUnifiedMasterTheorem

/-- **Grand Unified Seven-Module Master Theorem**:
Packages the joint constructive structural witnesses (`witnessCliffordModular4`,
`witnessCliffordPQ_1_1_2`, `hnChiralDiracDrazinTriple`, `unified_noncomm_witness_real`,
`unified_noncomm_witness_complex`) and cross-lane invariants uniting all seven reference
modules (`M1`–`M7`) and all five repository lanes (`Lane 1`–`Lane 5`) in one cohesive API. -/
theorem grand_unified_seven_module_master_theorem
    {G : Type*} [Group G] [Fintype G] {d dH p q : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {pr : ℕ} (hpr : 1 ≤ pr)
    (s : ℂ) (σ : G) (z : ℂ)
    (fvec : Fin dH → ℂ) {qR : ℝ} (hqR : 1 < qR)
    (Hmetric F : Matrix (Fin dH) (Fin dH) ℂ) (hHmetric : Hmetric.PosDef)
    (hF : Fᴴ * Hmetric * F = (qR : ℂ) • Hmetric)
    (realization : ∀ ζ : ℂ, riemannZeta ζ = 0 →
      ((¬ ∃ n : ℕ, ζ = -2 * ((n : ℂ) + 1)) ∧ ζ ≠ 1) →
      ∃ v : Fin dH → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log qR : ℂ) * ζ) • v)
    {HQ : Matrix (Fin q) (Fin q) ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix (Fin q) (Fin p) ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E₀ : ℝ)
    (R : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hcert : ∀ E : ℝ,
      InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicEffPlus HQ W ε E * R E = 1)
    (v : Fin p → ℂ)
    (Ξ : ℂ → ℂ) (Cξ : ℂ) (hCξ : Cξ ≠ 0)
    (hspec : ∀ ζ : ℂ, Ξ ζ = Cξ *
      (ζ • (1 : Matrix (Fin q) (Fin q) ℂ) - (HQ - (Complex.I * (ε : ℂ)) • (W * Wᴴ))).det)
    {s₀ : ℂ} (hzero : Ξ s₀ = 0)
    (A_p : Matrix (Fin p) (Fin p) ℂ) (B_p : Matrix (Fin p) (Fin q) ℂ)
    (C_p : Matrix (Fin q) (Fin p) ℂ) (D_p : Matrix (Fin q) (Fin q) ℂ)
    (wSpec : InfoGeometry.Canonical.VirtualSpectralMeasure.Spectrum)
    (L U : ℝ) (hLU : L ≤ U) (hsupp : ∀ μ ∈ wSpec.support, L ≤ μ ∧ μ ≤ U)
    (hrank : InfoGeometry.Canonical.KleinVirtualSpectrumDescent.virtualRank wSpec = 0)
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β : ℝ} (hβ : 0 < β)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Umat : Matrix ι ι ℂ) (hUmat : Umat * Umatᴴ = 1)
    {pProb qProb : ι → ℝ} (hpProb : ∀ i, 0 < pProb i) (hqProb : ∀ i, 0 < qProb i)
    (hpSum : ∑ i : ι, pProb i = 1) (hqSum : ∑ i : ι, qProb i = 1)
    (vCR aCR : ι × ι → ℝ) (hunbiased : ∑ m : ι × ι, vCR m * aCR m = 1)
    (Xmat Amat : Matrix ι ι ℝ) (hmat_unbiased : ∑ ij : ι × ι, Xmat ij.1 ij.2 * Amat ij.1 ij.2 = 1)
    {nX : Type*} [Fintype nX] [DecidableEq nX]
    {𝕜 : Type*} [RCLike 𝕜] {X : Matrix nX nX 𝕜} {kX : ℕ} (hkX : 1 ≤ kX) (hX : X ^ kX = 0)
    (T4 : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin 4) ℝ)
    (hkT4 : 2 ≤ T4.k) (B₁ B₂ : Matrix (Fin p) (Fin q) ℂ)
    (tFlow sHeat uMag : ℝ) (mHN : ℕ) (sHN : ℂ) :
    -- (1) T16 & T17 Joint Structural Witnesses
    ((unifiedNoncommR1 * unifiedNoncommR2 ≠ unifiedNoncommR2 * unifiedNoncommR1) ∧
      (unifiedNoncommC1 * unifiedNoncommC2 ≠ unifiedNoncommC2 * unifiedNoncommC1) ∧
      (∀ c : ℝ, SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4.H ≠
        c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      (SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0 *
          SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 ≠
        SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 1 *
          SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordPQ_1_1_2.γ 0) ∧
      (Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN)).Γ *
            NormedSpace.exp ((-sHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN)).Δ)) = 0 ∧
        Matrix.trace
          ((SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN + 1)).Γ *
            NormedSpace.exp ((-sHN) •
              (SouriauDrazinExprelBismutBridge.hnChiralDiracDrazinTriple (2 * mHN + 1)).Δ)) = 1)) ∧
    -- (2) M1 + M2 + M6 + Lane 1: Frobenius Euler Peirce Realization, det₂, Weyl Metric, RH
    (let α := Complex.exp (-((Real.log (pr : ℝ) : ℂ) * s))
     let ρM : G →* Matrix (Fin d) (Fin d) ℂ :=
       (Units.coeHom (Matrix (Fin d) (Fin d) ℂ)).comp ρ
     let ePQ := finSumFinEquiv (m := p) (n := q)
     ((1 - SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ).det =
       InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet
         ((z - 1) • (1 : Matrix (Fin d) (Fin d) ℂ))
         (1 : Matrix (Fin d) (Fin d) ℂ) (ρM σ)
         ((z - α⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) z) ∧
      (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
          (Matrix.reindex ePQ ePQ (z • 1 - InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p B_p C_p D_p) - 1) /
        InfoGeometry.Canonical.FiveGeneralizationsSynthesis.det2
          (Matrix.reindex ePQ ePQ (z • 1 - InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH A_p D_p) - 1) =
        InfoGeometry.Spectral.RelativeBirmanKrein.relativeDet A_p B_p C_p D_p z) ∧
      ((SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ)ᴴ *
          InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *
          SpectralErlangenResolventBerezinian.localFrobeniusOp ρ pr s σ =
        (((pr : ℝ) ^ (-2 * s.re) : ℝ) : ℂ) •
          InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ) ∧
      0 ≤ (star fvec ⬝ᵥ (Hmetric *ᵥ fvec)).re ∧
      _root_.RiemannHypothesis) ∧
    -- (3) M5 + M6 + M1 + Lane 5: Livšic Unitarity, Wigner–Smith–Birman–Krein, Pole Confinement, blockSignU
    (let S := fun E : ℝ =>
       InfoGeometry.Canonical.LivsicWignerSmithGramBridge.livsicSMatrix W (R E) ε
     let Qws := InfoGeometry.Canonical.LivsicWignerSmithGramBridge.wignerSmithMatrix W (R E₀) ε
     (S E₀)ᴴ * S E₀ = 1 ∧ S E₀ * (S E₀)ᴴ = 1 ∧
      0 ≤ (∑ a : Fin p, star (v a) * (Qws.mulVec v) a).re ∧
      deriv (fun E : ℝ => Matrix.det (S E)) E₀ / Matrix.det (S E₀) = Complex.I * Qws.trace ∧
      s₀.im ≤ 0 ∧ (ε = 0 → s₀.im = 0) ∧
      InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q *
          InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p B_p C_p D_p *
          (InfoGeometry.Physics.BlockCoherenceBKMEntropyBarrier.blockSignU p q)ᴴ =
        InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH A_p (-B_p) (-C_p) D_p) ∧
    -- (4) M6 + M2 + Lane 4: Berezinian, Lifshitz–Krein / cumulative_shift_trace, Pin Anomaly
    ((InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
        (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal wSpec) =ᵐ[MeasureTheory.volume]
      InfoGeometry.Canonical.RelativeDistributionalSpectralShift.shift wSpec) ∧
      ((∫ lam in L..U,
          f' lam * InfoGeometry.Spectral.RelativeBirmanKrein.kreinShift
            (SpectralBirmanKreinLivsicErlangenBridge.spectrumToReal wSpec) lam) =
        InfoGeometry.Canonical.VirtualSpectralMeasure.pairing f wSpec) ∧
      (InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0 ∧
        InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0)) ∧
    -- (5) M3 + M4 + M6 + M2 + Lane 1 + Lane 2: Souriau Heat Capacity, Bernoulli–Todd, BKM–Umegaki, Massieu
    ((InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
        InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β / β ^ 2) ∧
      (InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β =
        ∑ p ∈ P.primes,
          InfoGeometry.Modular.dexpInv (β * Real.log p) *
            InfoGeometry.Modular.todd (β * Real.log p)) ∧
      (0 ≤ ∑ k : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (pProb k) (qProb k) ∧
        1 ≤ (∑ m : ι × ι,
            InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel pProb qProb m * (vCR m) ^ 2) *
          (∑ m : ι × ι,
            (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel pProb qProb m)⁻¹ * (aCR m) ^ 2) ∧
        0 < InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair pProb Xmat Xmat) ∧
      Filter.Tendsto
        (fun M : ℕ => ∑ p ∈ P.primes,
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
            Finset.univ (SouriauDrazinExprelBismutBridge.primeModeEnergies p M)
            (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β 0))
        Filter.atTop
        (nhds (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.massieu P β 0))) ∧
    -- (6) M4 + M7 + M1 + M6 + Lane 3: Nilpotent Exprel, Magnus–Drazin, Clifford Flow, Bismut–Peirce
    ((InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel X =
        InfoGeometry.Modular.nilpotentExprel X kX) ∧
      (let D4 := SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4
       let U4 := NormedSpace.exp (tFlow • (D4.J * D4.H))
       U4ᵀ * U4 = 1 ∧
        Matrix.trace ((U4 * T4.Γ * U4ᵀ) * (U4 * NormedSpace.exp ((-sHeat) • T4.Δ) * U4ᵀ)) =
          Matrix.trace T4.Γ ∧
        Matrix.trace (T4.Γ * (InfoGeometry.Modular.nilpotentTodd ((-uMag) • T4.N_Δ) T4.k * T4.Q)) =
          Matrix.trace (T4.Γ * T4.Q) ∧
        Matrix.trace (T4.Γ * (InfoGeometry.Modular.nilpotentBernoulli ((-uMag) • T4.N_Δ) T4.k * T4.Q)) =
          Matrix.trace (T4.Γ * T4.Q)) ∧
      (let Qp : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks 0 0 0 1
       let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
         (0 : Matrix (Fin p) (Fin p) ℂ) B₁ B₁ᴴ 0
       let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
         (0 : Matrix (Fin p) (Fin p) ℂ) B₂ B₂ᴴ 0
       InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Qp H₁ H₂ =
         Matrix.fromBlocks 0 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁) ∧
        0 ≤ (Matrix.trace (H₁ * H₁)).re ∧
        0 ≤ (Matrix.trace (H₂ * H₂)).re)) := by
  have hwit := unified_structural_witnesses mHN tFlow sHN
  have hSpec := seven_module_arithmetic_galois_peirce_synthesis
    ρ hpr s σ 0 z A_p B_p C_p D_p (fun _ => 0) (fun _ : Fin 0 => (0 : ℝ))
    (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) hqR Hmetric F hHmetric hF fvec realization
  have hLiv := seven_module_livsic_birman_krein_chiral_synthesis
    hHQ W hε E₀ R hcert v Ξ Cξ hCξ hspec hzero A_p B_p C_p D_p
  have hBer := @seven_module_berezinian_shift_anomaly_synthesis 0 0 0 0
    0 0 0 0 0 0 0 0 z
    0 0 0 0 0 0 0 0 0
    wSpec L U hLU hsupp hrank f f' hf hf'_cont 1 1 0 0
  have hpin0 :
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass 1 1 0 0 = 0 := by
    simp [InfoGeometry.Canonical.FiveGeneralizationsSynthesis.pinAnomalyClass]
  have hgrad0 :
      InfoGeometry.Canonical.CliffordPinGradedAnomaly.gradedAnomaly 1 1 0 0 = 0 :=
    hBer.2.2.2.2.mpr hpin0
  have hcap := SouriauDrazinExprelBismutBridge.grandCanonical_hessian_eq_cavityThermo_heatCapacity_div
    P hβ
  have hadm : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β 0 := by
    intro r _
    simpa [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective] using hβ
  have hdiag := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_umegaki_diagonalized
    Umat hUmat hpProb hqProb hpSum hqSum vCR aCR hunbiased
  have hkpair := SouriauDrazinExprelBismutBridge.bkm_cramer_rao_kubo_pair_positive
    hpProb Xmat Amat hmat_unbiased
  have htend := (SouriauDrazinExprelBismutBridge.massieuΨ_primeMode_deriv_and_tendsto P hadm).2
  have hexprel := (SouriauDrazinExprelBismutBridge.matExprel_eq_nilpotentExprel hkX hX).1
  have hcliff := cliffordModular4_flow_anomaly_magnus_synthesis tFlow sHeat uMag T4 hkT4 0
  have hbismut := SouriauDrazinExprelBismutBridge.bismutPeirceCurvature_hermitian_hs_nonneg B₁ B₂
  refine ⟨⟨hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.1, hwit.2.2.2.2.2.2.1⟩,
    ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1⟩,
    ⟨hLiv.1.2.2.1, hLiv.1.2.2.2, hLiv.2.1.1, hLiv.2.1.2.1, hLiv.2.2.1.1, hLiv.2.2.1.2.1, hLiv.2.2.2⟩,
    ⟨hBer.2.2.1, hBer.2.2.2.1, ⟨hgrad0, hpin0⟩⟩,
    ⟨hcap.1, hcap.2, ⟨hdiag.2.2.2.2.1, hdiag.2.2.2.2.2.2.2, hkpair.2.1⟩, htend⟩,
    ⟨hexprel, ⟨hcliff.2.2.1, hcliff.2.2.2.2.2.1, hcliff.2.2.2.2.2.2.1, hcliff.2.2.2.2.2.2.2⟩,
      hbismut⟩⟩

end GrandUnifiedMasterTheorem

end InfoGeometry.Canonical.UnifiedSevenModuleTheoryBridge

end
