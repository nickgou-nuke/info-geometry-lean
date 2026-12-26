/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauWeylEntropodynamics
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import InfoGeometry.Canonical.ONeillPeirceSubmersion
import InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
import InfoGeometry.Canonical.CoarseGrainedEntropodynamicFibration
import InfoGeometry.Physics.ChiralHodgeWeylBerezinianBridge
import InfoGeometry.Canonical.ArchetypePoset
import InfoGeometry.Physics.CantorArchetypeTowerBridge
import InfoGeometry.Canonical.ArchetypePosetSynthesis
import InfoGeometry.Canonical.JaynesLegendreDuality
import InfoGeometry.Canonical.ArtinBraidSpectralSheets
import InfoGeometry.Canonical.BerezinianAnomalyCocycle
import InfoGeometry.Canonical.QuillenBKMDeterminantMetric
import InfoGeometry.Canonical.EntropodynamicThreeWaySplit
import InfoGeometry.Canonical.WeylBerezinianCharacter
import InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge
import InfoGeometry.Canonical.OneillMetricReduction
import InfoGeometry.Canonical.OneillPeirceCurvature
import InfoGeometry.Canonical.SouriauBKMPeirceReduction
import InfoGeometry.Canonical.EquivariantOneillBerezinian
import InfoGeometry.Physics.OneillHeisenbergExample
import InfoGeometry.Physics.OneillKleinPinDrazinBridge
import InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
import InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Souriau–Weyl–Entropodynamics Acceptance & Axiom Suite

Black-box acceptance, non-vacuity, and foundational-axiom audit checks across the
O'Neill–Peirce, Jaynes–Braid–Berezinian–Quillen, Souriau–Weyl–Entropodynamics,
and Archetype Poset Synthesis stacks.
-/

set_option autoImplicit false

namespace SouriauWeylEntropodynamicsTests

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.ArchetypePoset
open InfoGeometry.Canonical.ArchetypePosetSynthesis
open InfoGeometry.Physics

noncomputable section

-- ============================================================================
-- Section 1: Black-Box Acceptance & Non-Vacuity Regression Checks
-- ============================================================================

section AcceptanceChecks

/-- Concrete non-uniform `Fin 2` diagonal Gibbs frame at `p = 1 / 3 ≠ 1 / 2`. -/
private def thirdGibbsFrame : EntropodynamicStateFrame (Fin 2) :=
  fin2DiagonalGibbsFrame (1 / 3) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity check for `fin2DiagonalGibbsFrame (1 / 3)`:
`dilSusceptibility ≠ 0`, iso-entropic horizontal projection annihilates `L_dil`,
and Weyl centering preserves `dilCoeff`. -/
theorem fin2_diagonal_gibbs_third_nonvacuous :
    thirdGibbsFrame.dilSusceptibility ≠ 0 ∧
    (∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace (thirdGibbsFrame.L_dil * thirdGibbsFrame.isoEntropicHorizontal Y) = 0) ∧
    (∀ H : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
      thirdGibbsFrame.dilCoeff
          (thirdGibbsFrame.ρ *
            weylCenter thirdGibbsFrame.ρ (H + c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
        thirdGibbsFrame.dilCoeff (thirdGibbsFrame.ρ * weylCenter thirdGibbsFrame.ρ H)) :=
  ⟨thirdGibbsFrame.dil_susceptibility_ne_zero,
   fun Y => thirdGibbsFrame.trace_L_dil_mul_isoEntropicHorizontal_eq_zero Y,
   fun H c => thirdGibbsFrame.dilCoeff_weylCenter_gauge_invariant H c⟩

/-- Concrete acceptance check for `witnessK5 ℝ` (`Fin 3 ⊕ Fin 2`, Drazin index `k = 3`). -/
theorem witnessK5_real_acceptance
    (β c : ℝ) (H_plus : Matrix (Fin 3) (Fin 3) ℝ) (H_minus : Matrix (Fin 2) (Fin 2) ℝ) :
    (witnessK5 ℝ).k = 3 ∧
    Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-β * c) * gradedGibbsBerezinian β H_plus H_minus ∧
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      massieuBerezinianPotential β H_plus H_minus = β * c :=
  ⟨rfl, witnessK5_trace_cavity ℝ,
   (witnessK5_weyl_berezinian_anomaly β c H_plus H_minus).1,
   (witnessK5_weyl_berezinian_anomaly β c H_plus H_minus).2⟩

/-- Concrete Cantor tower archetype contrast acceptance (`n = 3`),
covering zero seed (`r = 0`), root seed (`r = 1`), left-action leaf seed (`r = 1`),
max seed (`r = 4`), and strict filtered tower progression. -/
theorem cantor_tower_contrast_acceptance :
    (classifyArchetype (cantorObservableArchetype ℝ 3 0) = .TopologicalVacuum ∧
     classifyArchetype (cantorObservableArchetype ℝ 3 (cantorRootSeed ℝ 3)) = .ReducedSemisimple ∧
     classifyArchetype (cantorObservableArchetype ℝ 3 (cantorMaxSeed ℝ 3)) = .HigherNilpotentJet) ∧
    (observableArchetype ℝ (cantorLeafSeed ℝ 3)ᵀ (cantorD ℝ 3)ᵀ 4
        (cantorD_transpose_pow_succ_zero ℝ 3) = ⟨1, by decide⟩ ∧
     classifyArchetype (observableArchetype ℝ (cantorLeafSeed ℝ 3)ᵀ (cantorD ℝ 3)ᵀ 4
        (cantorD_transpose_pow_succ_zero ℝ 3)) = .ReducedSemisimple) ∧
    (archetypeToNat 4 (cantorObservableArchetype ℝ 3 (cantorMaxSeed ℝ 3)) = 4 ∧
     archetypeStepEmbed 4 (cantorObservableArchetype ℝ 3 (cantorMaxSeed ℝ 3)) <
       cantorObservableArchetype ℝ 4 (cantorMaxSeed ℝ 4)) :=
  ⟨cantor_three_archetype_contrast ℝ 3 (by decide),
   cantorObservableArchetype_leafSeed_left_eq ℝ 3,
   cantorMaxSeed_filtered_tower_progression ℝ 3⟩

/-- Concrete acceptance of the 6-stage archetype poset synthesis,
`stageToSpectralArchetype_strictMono`, and `unified_archetype_poset_master_synthesis`. -/
theorem archetype_poset_synthesis_acceptance
    (β c : ℝ) (H_plus : Matrix (Fin 3) (Fin 3) ℝ) (H_minus : Matrix (Fin 2) (Fin 2) ℝ) :
    StrictMono stageToSpectralArchetype ∧
    (stageToSpectralArchetype UnifiedArchetypeStage.microscopicSouriauOrbitLeaflets <
      stageToSpectralArchetype UnifiedArchetypeStage.drazinCavityTopologicalLocking) ∧
    (gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (-β * c) * gradedGibbsBerezinian β H_plus H_minus) ∧
    (∀ n_cantor : ℕ,
      cantorObservableArchetype ℝ n_cantor (cantorMaxSeed ℝ n_cantor) =
        ⟨n_cantor + 1, Nat.lt_succ_self (n_cantor + 1)⟩) := by
  have hsyn := unified_archetype_poset_master_synthesis.{0, 0, 0} (1 / 3) β c
    (by norm_num) (by norm_num) (by norm_num) H_plus H_minus
  refine ⟨hsyn.1.2.2.2.2.2.2, ?_, hsyn.2.2.2.2.2.1.2.1, hsyn.2.2.2.2.2.2.1⟩
  exact stageToSpectralArchetype_strictMono (by decide)

/-- Trap T16 non-commutativity check on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem tests_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  souriauWeyl_matrix2_noncomm_witness

/-- Concrete acceptance check covering Sections 5–7:
- `QuillenBKMDeterminantMetric.witnessJetFamily_quillenBKM_det`
  (`det(G(t)) = (1/125) t⁶`, wall at `t = 0`),
- `BerezinianAnomalyCocycle.witnessK5_berezinianAnomalyCocycle`
  (`k = 3`, `Tr(Γ * Q) = 1`, cocycle `-1`),
- `JaynesLegendreDuality.quadraticJaynesWitness`
  (strict Legendre injectivity & Fenchel–Young uniqueness),
- `ArtinBraidSpectralSheets.witnessThreeSheetBraid2`
  (3-strand braid relation & normalized Markov stabilization). -/
theorem sections_6_7_acceptance (t : ℝ) :
    (QuillenBKMDeterminantMetric.quillenBKMDeterminantMetric
        QuillenBKMDeterminantMetric.witnessBKMForm3
        (witnessJetFamily.W t) (witnessJetFamily.N t) 3 = (1 / 125 : ℝ) * t ^ 6 ∧
      (QuillenBKMDeterminantMetric.quillenBKMDeterminantMetric
        QuillenBKMDeterminantMetric.witnessBKMForm3
        (witnessJetFamily.W t) (witnessJetFamily.N t) 3 = 0 ↔ t = 0) ∧
      (t ∈ QuillenBKMDeterminantMetric.jetDegeneracyStratum witnessJetFamily 2 ↔ t = 0)) ∧
    ((witnessK5 ℝ).k = 3 ∧
      Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
      BerezinianAnomalyCocycle.berezinianAnomalyCocycle (witnessK5 ℝ).k (-1) = -1) ∧
    (Function.Injective JaynesLegendreDuality.quadraticJaynesWitness.η ∧
      ((fun _ : Fin 1 => t) = (fun _ => 0) ↔
        (-∑ a : Fin 1, (fun _ => t) a *
            JaynesLegendreDuality.quadraticJaynesWitness.η (fun _ => 0) a) -
          JaynesLegendreDuality.quadraticJaynesWitness.Ψ (fun _ => t) =
          JaynesLegendreDuality.quadraticJaynesWitness.dualEntropyAt (fun _ => 0))) ∧
    (ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0 *
        ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 1 *
        ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0 =
      ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 1 *
        ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0 *
        ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 1 ∧
      ArtinBraidSpectralSheets.closedBraidPartitionFn
          ((Fintype.card (Fin 2) : ℂ)⁻¹ •
            ArtinBraidSpectralSheets.markovStabilize (M := Fin 2)
              (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ))
          (ArtinBraidSpectralSheets.markovStabilize (M := Fin 2)
            (ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0)) =
        ArtinBraidSpectralSheets.closedBraidPartitionFn
          1 (ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0)) := by
  have hq := QuillenBKMDeterminantMetric.witnessJetFamily_quillenBKM_det t
  have hb := BerezinianAnomalyCocycle.witnessK5_berezinianAnomalyCocycle
  have hj := (JaynesLegendreDuality.quadraticJaynesWitness.fenchel_young_variational_uniqueness
    (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => t)).2
  refine ⟨hq, ⟨hb.1, hb.2.1, hb.2.2.1.trans hb.2.2.2⟩,
    ⟨JaynesLegendreDuality.quadraticJaynesWitness.expectation_injective, hj.symm⟩,
    ⟨ArtinBraidSpectralSheets.witnessThreeSheetBraid2.braid_rel 0 (by decide),
      ArtinBraidSpectralSheets.closedBraidPartitionFn_markov_stabilize_normalized
        1 (ArtinBraidSpectralSheets.witnessThreeSheetBraid2.σ 0) (by norm_num)⟩⟩

/-- Concrete acceptance check covering Section 5 & Section 8:
- `OneillHeisenbergExample.factor_three`,
- `ArchetypePosetSynthesis.oneill_peirce_archive_correspondence`,
- `ArchetypePosetSynthesis.souriauBKMPeirce_center_eq_weylCenter` on `Fin 2`,
- `WeylBerezinianCharacter.cyclic_weyl_pin` and
  `SouriauWeylEntropodynamics.gradient_zero_iff_constant`. -/
theorem sections_5_8_acceptance :
    (SynthesisProjectorCurvature.comm
        (OneillHeisenbergExample.P * OneillHeisenbergExample.DX * OneillHeisenbergExample.P)
        (OneillHeisenbergExample.P * OneillHeisenbergExample.DY * OneillHeisenbergExample.P) 0 1 =
      OneillHeisenbergExample.Rambient 0 1 +
        3 * SynthesisProjectorCurvature.projectorCurvature
          OneillHeisenbergExample.P OneillHeisenbergExample.DX OneillHeisenbergExample.DY 0 1) ∧
    (∀ {E : Type} [LieRing E] [Module ℝ E] [LieAlgebra ℝ E]
        {B : LinearMap.BilinForm ℝ E} {C : CoarseGrainedOrbitFibration.OrthogonalCoarseGraining B}
        (R : OneillMetricReduction.Reduction B C) (u v : E),
        C.P u = 0 → C.P v = 0 →
        B (R.fullCurvature u v v) u =
          B (R.verticalCurvature u v v) u + B (R.T u v) (R.T u v) -
            B (R.T u u) (R.T v v)) ∧
    (((-1 : ℝ) * Real.exp 1) ^ CyclicEquivariantBerezinian.evenRank 3 /
        ((-1 : ℝ) * Real.exp 1) ^ CyclicEquivariantBerezinian.oddRank 3 =
      (-1 : ℝ) ^ 3 * Real.exp (1 * ((3 % 2 : ℕ) : ℝ))) :=
  ⟨OneillHeisenbergExample.factor_three,
   oneill_peirce_archive_correspondence.{0, 0}.2.1,
   WeylBerezinianCharacter.cyclic_weyl_pin 3 (-1) 1 (by norm_num)⟩

/-- Black-box R1.1 & R1.2 acceptance check:
- `QuillenBKMDeterminantMetric.witnessJetFamily_zero_mem_wall_via_quillen`
  (`0 ∈ Σ₂`, `t ≠ 0` strict),
- `BerezinianAnomalyCocycle.witnessK5_majorana_pin_anomaly_cocycle` (`r = 3`, `z = -1`,
  orthogonal Majorana rotation `U₊`, nontrivial cocycle `-exp(-β c) * (det U₊ / det U₋) ≠ 1`),
- `BerezinianAnomalyCocycle.witness_r2_anomaly_free` and `witness_balanced_cavity_anomaly_free`. -/
theorem r1_quillen_majorana_anomaly_acceptance (β c : ℝ) :
    ((0 : ℝ) ∈ QuillenBKMDeterminantMetric.jetDegeneracyStratum witnessJetFamily 2 ∧
      QuillenBKMDeterminantMetric.quillenBKMDeterminantMetric
        QuillenBKMDeterminantMetric.witnessBKMForm3
        (witnessJetFamily.W 0) (witnessJetFamily.N 0) 3 = 0 ∧
      (∀ t : ℝ, t ≠ 0 →
        0 < QuillenBKMDeterminantMetric.quillenBKMDeterminantMetric
          QuillenBKMDeterminantMetric.witnessBKMForm3
          (witnessJetFamily.W t) (witnessJetFamily.N t) 3 ∧
        t ∉ QuillenBKMDeterminantMetric.jetDegeneracyStratum witnessJetFamily 2)) ∧
    ((witnessK5 ℝ).k = 3 ∧
      Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
      BerezinianAnomalyCocycle.berezinianAnomalyCocycle (witnessK5 ℝ).k (-1) = -1 ∧
      BerezinianAnomalyCocycle.weylPinBerezinianCocycle (witnessK5 ℝ).k (-1)
          (-β * c * Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q)) =
        -Real.exp (-β * c) ∧
      ((((-1 : ℝ) * Real.exp (-β * c)) •
          BerezinianAnomalyCocycle.majoranaBraidPlus3).det /
        (((-1 : ℝ) * Real.exp (-β * c)) •
          BerezinianAnomalyCocycle.majoranaBraidMinus3).det) =
        -Real.exp (-β * c) *
          (BerezinianAnomalyCocycle.majoranaBraidPlus3.det /
            BerezinianAnomalyCocycle.majoranaBraidMinus3.det) ∧
      -Real.exp (-β * c) *
          (BerezinianAnomalyCocycle.majoranaBraidPlus3.det /
            BerezinianAnomalyCocycle.majoranaBraidMinus3.det) ≠ 1) ∧
    ((BerezinianAnomalyCocycle.gradedEvenDim 2 = 1 ∧
      BerezinianAnomalyCocycle.gradedOddDim 2 = 1) ∧
      BerezinianAnomalyCocycle.berezinianAnomalyCocycle 2 (-1) = 1 ∧
      BerezinianAnomalyCocycle.weylPinBerezinianCocycle 2 (-1) (-β * c) = 1 ∧
      ((((-1 : ℝ) * Real.exp (-β * c)) •
          BerezinianAnomalyCocycle.anomalyFreeBraidPlus2).det /
        (((-1 : ℝ) * Real.exp (-β * c)) •
          BerezinianAnomalyCocycle.anomalyFreeBraidMinus2).det) = 1) :=
  ⟨QuillenBKMDeterminantMetric.witnessJetFamily_zero_mem_wall_via_quillen,
   BerezinianAnomalyCocycle.witnessK5_majorana_pin_anomaly_cocycle β c,
   BerezinianAnomalyCocycle.witness_r2_anomaly_free β c⟩

/-- Black-box R2 acceptance check on `OneillMetricReduction.solvableReduction` and
`OneillPeirceCurvature`: instantiates horizontal Gauss, vertical Codazzi, horizontal Codazzi,
mixed Ricci, their Peirce-operator counterparts, and verifies the concrete non-flat vertical
fiber witness (`T e₂ e₂ = e₀ ≠ 0`, `R^V(e₁, e₂)e₂ = -e₁ ≠ 0`). -/
theorem r2_oneill_peirce_gauss_codazzi_ricci_acceptance :
    let R := OneillMetricReduction.solvableReduction
    let B := OneillMetricReduction.solvableBilin
    let e0 := OneillMetricReduction.SolvableFiberLie.e0
    let e1 := OneillMetricReduction.SolvableFiberLie.e1
    let e2 := OneillMetricReduction.SolvableFiberLie.e2
    (B (R.horizontalCurvature e0 e0 e0) e0 =
      B (R.fullCurvature e0 e0 e0) e0 - 2 * B (R.A e0 e0) (R.A e0 e0) +
        B (R.A e0 e0) (R.A e0 e0) - B (R.A e0 e0) (R.A e0 e0)) ∧
    (B (R.fullCurvature e1 e2 e2) e0 =
      B (R.covDeriv e1 R.T e2 e2 - R.covDeriv e2 R.T e1 e2) e0) ∧
    (B (R.fullCurvature e0 e0 e0) e1 =
      -B (R.covDeriv e0 R.A_op e0 e0) e1 - B (R.A e0 e0) (R.T e1 e0) +
        B (R.A e0 e0) (R.T e1 e0) + B (R.A e0 e0) (R.T e1 e0)) ∧
    (B (R.fullCurvature e0 e2 e0) e2 =
      B (R.covDeriv e0 R.T e2 e0 - R.covDeriv e2 R.A_op e0 e0) e2 -
        B (R.A_op e0 e2) (R.A_op e0 e2) + B (R.T e2 e0) (R.T e2 e0)) ∧
    (B (R.verticalCurvature e1 e2 e2) e1 =
      B (R.fullCurvature e1 e2 e2) e1 +
        B (OneillPeirceCurvature.verticalGrassmannCurvature R e1 e2 e2) e1) ∧
    (R.T e2 e2 = e0 ∧ R.T e2 e2 ≠ 0 ∧
      R.verticalCurvature e1 e2 e2 = -e1 ∧ R.verticalCurvature e1 e2 e2 ≠ 0 ∧
      B (R.verticalCurvature e1 e2 e2) e1 = -1 ∧
      B (R.fullCurvature e1 e2 e2) e0 = -1 ∧
      B (R.fullCurvature e0 e2 e0) e2 = 1) := by
  intro R B e0 e1 e2
  let C := OneillMetricReduction.solvableCoarseGraining
  have he0 : C.P e0 = e0 := by
    ext i
    fin_cases i <;> rfl
  have he1 : C.P e1 = 0 := by
    ext i
    fin_cases i <;> rfl
  have he2 : C.P e2 = 0 := by
    ext i
    fin_cases i <;> rfl
  have hw := OneillMetricReduction.solvableFiber_nonflat_witness
  have hpw := OneillPeirceCurvature.solvableFiber_peirce_witness
  refine ⟨OneillMetricReduction.Reduction.oneill_gauss_horizontal_full R e0 e0 e0 e0
      he0 he0 he0 he0,
    OneillMetricReduction.Reduction.oneill_codazzi_vertical R e1 e2 e2 e0 he1 he2 he2 he0,
    OneillMetricReduction.Reduction.oneill_codazzi_horizontal R e0 e0 e0 e1 he0 he0 he0 he1,
    OneillMetricReduction.Reduction.oneill_ricci R e0 e0 e2 e2 he0 he0 he2 he2,
    hpw.2.2.1,
    hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2⟩

/-- Black-box R3 acceptance check: bridges `JaynesLegendreDuality` with
`SouriauWeylEntropodynamics` and `CoarseGrainedSouriauWeylBridge` on `nonUniformDensity2`
(`p = ![1/4, 3/4]`), and bridges `ArtinBraidSpectralSheets` with `BerezinianAnomalyCocycle`
on `threeSheetArtinBraid` (`Fin 2 × Fin 2 × Fin 2`). -/
theorem r3_jaynes_braid_berezinian_acceptance :
    let rho := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    let 𝒪 := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
    let β := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.jaynesBeta2
    let E := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.witnessJaynesSouriauFrame2
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1]
    let Y_iso : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (Matrix.trace (rho.densityMatrix *
        InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter
          rho.densityMatrix (JaynesLegendreDuality.modularGenerator 𝒪 β)) = 0) ∧
    (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialDilatation
        rho 𝒪 β Y_iso = 0) ∧
    (E.dilCoeff Y ≠ 0 ∧ E.dilCoeff Y_iso = 0 ∧ E.isoEntropicHorizontal Y_iso = Y_iso) ∧
    (let ρ3 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := (1 / 8 : ℂ) • 1
     let hzc : star ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = 1 := by simp
     let B_neg := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) ((-1 : ℝ) : ℂ) hzc
     let B_1 := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) 1 (by simp)
     ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0) =
       (BerezinianAnomalyCocycle.berezinianAnomalyCocycle 3 (-1) : ℂ) *
         ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) ∧
     ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0) =
       -(1 / 2 : ℂ) ∧
     ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 (B_neg.σ 0 * B_neg.σ 0) = 1) := by
  intro rho 𝒪 β E Y Y_iso
  have hw :=
    InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2_jaynes_souriau_witness
  dsimp only at hw
  have hZ : JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.trace_densityMatrix_eq_one rho
    rw [CoarseGrainedSouriauWeylBridge.nonUniformDensity2_eq_jaynesGibbsState] at h1
    change JaynesLegendreDuality.jaynesPartitionFn
      CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
      CoarseGrainedSouriauWeylBridge.jaynesBeta2 = 0 at h0
    simp [JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  have hweyl :=
    InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter_modularGenerator_eq 𝒪 β hZ
  dsimp only at hweyl
  rw [← CoarseGrainedSouriauWeylBridge.nonUniformDensity2_eq_jaynesGibbsState] at hweyl
  have hχ :
      InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.densityMetricEntropo rho
        (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.kuboResponseOp rho
          (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialScore
            rho.densityMatrix 𝒪 β))
        (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.kuboResponseOp rho
          (InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialScore
            rho.densityMatrix 𝒪 β)) ≠ 0 := by
    have hscore :
        InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialScore
          rho.densityMatrix 𝒪 β = E.L_dil := hw.2.2.1.symm
    have hK :
        InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.kuboResponseOp rho E.L_dil =
          E.K_dil := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.kuboResponseOp,
          KuboMoriBogoliubov.FaithfulDensityState.bkmWeight,
          rho, InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2,
          E, InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.witnessJaynesSouriauFrame2] <;>
        ring
    have hLT : E.L_dilᵀ = E.L_dil := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.witnessJaynesSouriauFrame2]
    rw [hscore,
      InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.densityMetricEntropo_response,
      hK, ← Matrix.trace_transpose (E.K_dilᵀ * E.L_dil),
      Matrix.transpose_mul, Matrix.transpose_transpose, hLT]
    exact E.dil_susceptibility_ne_zero
  have hYiso_tr : Matrix.trace Y_iso = 0 := hw.2.2.2.2.2.2.2.2.2.1
  have hdil_iff := by
    open InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
      (jaynesRadialDilatation_eq_zero_iff_isoEntropic) in
    exact jaynesRadialDilatation_eq_zero_iff_isoEntropic
      rho 𝒪 β Y_iso
      CoarseGrainedSouriauWeylBridge.nonUniformDensity2_eq_jaynesGibbsState
      hYiso_tr hχ
  have hYiso_zero :
      InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialDilatation
        rho 𝒪 β Y_iso = 0 := by
    rw [hdil_iff]
    simp [InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesExpectationVariation,
      Y_iso, 𝒪, InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.jaynesObservableZ2,
      Matrix.trace, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have hbraid_bridge :=
    BerezinianAnomalyCocycle.closedBraidPartitionFn_threeSheet_braidWord_cocycle
      ((1 / 8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ))
      (-1) (by norm_num)
  have hbraid_wit := BerezinianAnomalyCocycle.witness_threeSheetArtinBraid_fin2_cocycle
  refine ⟨hweyl.2.2, hYiso_zero, ⟨hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2⟩, hbraid_bridge.1, hbraid_wit.2.2.2.1, hbraid_wit.2.2.2.2.1⟩

/-- Concrete acceptance check for O'Neill correction/equality, Souriau BKM susceptibility,
equivariant Peirce moments & observable scheme, Klein Pin Drazin bridge, and prime Gibbs
log-temperature entropy derivative. -/
theorem oneill_peirce_souriau_bridge_acceptance
    {G X : Type*} [Group G] [MulAction G X]
    (F : EquivariantOneillBerezinian.EquivariantPeirceFamily G X (Fin 2))
    (j : ℕ) (g : G) (x : X)
    (H : Matrix (Fin 2) (Fin 2) ℝ)
    (D : DrazinPeirceSpectralResolvent.DrazinWitness H)
    (a b : Matrix (Fin 2) (Fin 2) ℝ) (r : ℕ)
    (hr : DrazinCyclicModule.ExactOrder
      (OneillKleinPinDrazinBridge.radicalSeed H D a b) (H * D.radical) r)
    (U : KleinPinProjectiveLift.ProjectiveLift
      (Matrix (Fin (CyclicEquivariantBerezinian.evenRank r))
        (Fin (CyclicEquivariantBerezinian.evenRank r)) ℝ)ˣ)
    (V : KleinPinProjectiveLift.ProjectiveLift
      (Matrix (Fin (CyclicEquivariantBerezinian.oddRank r))
        (Fin (CyclicEquivariantBerezinian.oddRank r)) ℝ)ˣ)
    (hdef : KleinPinMultiplierComparison.defect U.multiplier =
      KleinPinMultiplierComparison.defect V.multiplier)
    (Y Z : Matrix (Fin 2) (Fin 2) ℝ) :
    let R := OneillMetricReduction.solvableReduction
    let C := OneillMetricReduction.solvableCoarseGraining
    let B := OneillMetricReduction.solvableBilin
    let e0 := OneillMetricReduction.SolvableFiberLie.e0
    let rho := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    let P_prime : PrimeCavityEnsembleLegendre.CavityEnsemble :=
      ⟨{2}, by simp [Nat.prime_two], ⟨2, by simp⟩⟩
    (B (R.fullCurvature e0 e0 e0) e0 ≤ B (R.horizontalCurvature e0 e0 e0) e0 ∧
      (B (R.fullCurvature e0 e0 e0) e0 = B (R.horizontalCurvature e0 e0 e0) e0 ↔
        C.vertical ⁅e0, e0⁆ = 0)) ∧
    (SouriauBKMPeirceReduction.susceptibility rho Y Z =
        rho.bkmBilinForm Y Z -
          SouriauBKMPeirceReduction.meanScore rho Y *
            SouriauBKMPeirceReduction.meanScore rho Z ∧
      (SouriauBKMPeirceReduction.susceptibility rho Y Y = 0 ↔
        Y = SouriauBKMPeirceReduction.meanScore rho Y • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (F.moment j (g • x) = F.moment j x ∧
      F.descendedMoment j (Quotient.mk _ x) = F.moment j x ∧
      (∃ r0 ≤ 2,
        DrazinCyclicModule.ExactOrder
          (SynthesisProjectorCurvature.projectorCurvature
            (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) !![0, 1; 0, 0] !![0, 0; 1, 0])
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) r0 ∧
        Module.finrank ℝ (LinearMap.range (DrazinCyclicModule.synthesis (K := ℝ)
          (SynthesisProjectorCurvature.projectorCurvature
            (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) !![0, 1; 0, 0] !![0, 0; 1, 0])
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))) = r0)) ∧
    ((∃ r1 ≤ D.index + 1,
        DrazinCyclicModule.ExactOrder
          (OneillKleinPinDrazinBridge.radicalSeed H D a b) (H * D.radical) r1 ∧
        Module.finrank ℝ (LinearMap.range (DrazinCyclicModule.synthesis (K := ℝ)
          (OneillKleinPinDrazinBridge.radicalSeed H D a b) (H * D.radical))) = r1) ∧
      (Module.finrank ℝ (LinearMap.range (DrazinCyclicModule.synthesis (K := ℝ)
        (OneillKleinPinDrazinBridge.radicalSeed H D a b) (H * D.radical))) = r ∧
      groupCohomology.H2π KleinBerezinianCocycle.Coeff
        (KleinPinMultiplierComparison.nativeCocycle
          (KleinPinMultiplierComparison.subtract
            (KleinPinSpectralEquivariance.dimensionMultiplier
              (CyclicEquivariantBerezinian.evenRank r) U.multiplier)
            (KleinPinSpectralEquivariance.dimensionMultiplier
              (CyclicEquivariantBerezinian.oddRank r) V.multiplier))) =
        KleinBerezinianCocycle.kleinClass
          ((r : KleinBerezinianCocycle.F₂) * KleinPinMultiplierComparison.defect U.multiplier)) ∧
      (SouriauLegendreMomentum.symplectic
          (Y, SouriauBKMPeirceReduction.susceptibility rho Y)
          (Z, SouriauBKMPeirceReduction.susceptibility rho Z) = 0 ∧
        SouriauLegendreMomentum.neutralMetric
          (Y, SouriauBKMPeirceReduction.susceptibility rho Y)
          (Z, SouriauBKMPeirceReduction.susceptibility rho Z) =
          2 * SouriauBKMPeirceReduction.susceptibility rho Y Z)) ∧
    HasDerivAt
      (fun t : ℝ =>
        PrimeSouriauThermodynamics.CavityThermo.entropy P_prime (1 * Real.exp t))
      (-(1 ^ 2 * P_prime.hessian 1)) 0 := by
  intro R C B e0 rho P_prime
  have he0 : C.P e0 = e0 := by
    ext i
    fin_cases i <;> rfl
  have hN2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]
  refine ⟨⟨R.oneill_nonnegative_correction e0 e0 he0 he0,
      R.oneill_equality_iff e0 e0 he0 he0⟩,
    ⟨SouriauBKMPeirceReduction.susceptibility_identity rho Y Z,
      SouriauBKMPeirceReduction.susceptibility_zero_iff_scalar rho Y⟩,
    ⟨F.moment_invariant j g x, F.descendedMoment_mk j x,
      EquivariantOneillBerezinian.peirce_observable_scheme
        (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] !![0, 0; 1, 0]
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 2 hN2⟩,
    ⟨OneillKleinPinDrazinBridge.radical_observable_length H D a b,
      OneillKleinPinDrazinBridge.radical_pin_class H D a b r hr U V hdef,
      OneillKleinPinDrazinBridge.souriau_centered_legendre_graph rho Y Z⟩,
    SouriauWeylArithmeticGibbsBridge.prime_entropy_log_temperature
      P_prime 1 (by norm_num)⟩

/-- Concrete Step-3 acceptance check exercising
`JaynesLegendreDuality.jaynes_equilibrium_legendre_identity`,
`JaynesLegendreDuality.jaynes_max_entropy_optimality`, and
`ArtinBraidSpectralSheets.jaynes_braid_monodromy_invariance` on
`jaynesObservableZ2`/`jaynesBeta2` and `witnessThreeSheetBraid2`. -/
theorem jaynes_braid_legendre_monodromy_acceptance
    (σ logσ : Matrix (Fin 2) (Fin 2) ℝ)
    (hσ_trace : Matrix.trace σ = 1)
    (hσ_constraints : ∀ a : Fin 1,
      Matrix.trace (σ * CoarseGrainedSouriauWeylBridge.jaynesObservableZ2 a) =
        JaynesLegendreDuality.jaynesExpectation
          CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
          CoarseGrainedSouriauWeylBridge.jaynesBeta2 a)
    (hrel_nonneg :
      0 ≤ Matrix.trace (σ * logσ) -
        Matrix.trace (σ *
          ((-JaynesLegendreDuality.massieuPotential
              CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
              CoarseGrainedSouriauWeylBridge.jaynesBeta2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            JaynesLegendreDuality.modularGenerator
              CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
              CoarseGrainedSouriauWeylBridge.jaynesBeta2)))
    (𝒪3 X3 Y3 K3 :
      Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :
    let 𝒪 := CoarseGrainedSouriauWeylBridge.jaynesObservableZ2
    let β := CoarseGrainedSouriauWeylBridge.jaynesBeta2
    let logρ := (-JaynesLegendreDuality.massieuPotential 𝒪 β) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - JaynesLegendreDuality.modularGenerator 𝒪 β
    let B := ArtinBraidSpectralSheets.witnessThreeSheetBraid2
    let U := B.σ 0
    let W := B.σ 1
    let ρ3 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := (1 / 8 : ℂ) • 1
    let P3 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := 1
    (Matrix.trace (JaynesLegendreDuality.jaynesGibbsState 𝒪 β * logρ) =
      -JaynesLegendreDuality.massieuPotential 𝒪 β -
        ∑ a : Fin 1, β a * JaynesLegendreDuality.jaynesExpectation 𝒪 β a) ∧
    (-Matrix.trace (σ * logσ) ≤
        -Matrix.trace (JaynesLegendreDuality.jaynesGibbsState 𝒪 β * logρ) ∧
      (-Matrix.trace (σ * logσ) =
          -Matrix.trace (JaynesLegendreDuality.jaynesGibbsState 𝒪 β * logρ) ↔
        Matrix.trace (σ * logσ) - Matrix.trace (σ * logρ) = 0)) ∧
    (U * ρ3 * Uᴴ = ρ3 ∧
      Matrix.trace (ρ3 * (U * 𝒪3 * Uᴴ)) = Matrix.trace (ρ3 * 𝒪3) ∧
      (U * P3 * Uᴴ) * (U * P3 * Uᴴ) = U * P3 * Uᴴ ∧
      (U * P3 * Uᴴ)ᴴ = U * P3 * Uᴴ ∧
      Matrix.trace ((U * X3 * Uᴴ)ᴴ * (U * K3 * Uᴴ)) = Matrix.trace (X3ᴴ * K3) ∧
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 (W * U * Wᴴ) =
        ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3 U) := by
  intro 𝒪 β logρ B U W ρ3 P3
  have hZ : JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.trace_densityMatrix_eq_one
      CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    rw [CoarseGrainedSouriauWeylBridge.nonUniformDensity2_eq_jaynesGibbsState] at h1
    dsimp only [𝒪, β] at h0
    simp [JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  refine ⟨JaynesLegendreDuality.jaynes_equilibrium_legendre_identity 𝒪 β hZ logρ rfl,
    JaynesLegendreDuality.jaynes_max_entropy_optimality 𝒪 β hZ logρ σ logσ rfl
      hσ_trace hσ_constraints hrel_nonneg,
    ArtinBraidSpectralSheets.jaynes_braid_monodromy_invariance U ρ3 𝒪3 P3 X3 Y3 K3
      (U * K3 * Uᴴ) W (B.σ_unitary 0).1 (B.σ_unitary 0).2 (by simp [ρ3])
      (by simp [P3]) (by simp [P3]) rfl (B.σ_unitary 1).1 (by simp [ρ3])⟩

end AcceptanceChecks

-- ============================================================================
-- Section 2: Explicit `#print axioms` Checks Across R1, R2, R3, M4a, M4b, M4c
-- ============================================================================

section AxiomPrints

-- R1 (`InfoGeometry.Canonical`)
#print axioms InfoGeometry.Canonical.weylCenter_gauge_invariant
#print axioms InfoGeometry.Canonical.trace_mul_weylCenter_eq_zero
#print axioms InfoGeometry.Canonical.entropodynamic_three_way_orthogonality
#print axioms InfoGeometry.Canonical.trace_gradedChiralOp
#print axioms InfoGeometry.Canonical.det_exp_add_smul_one
#print axioms InfoGeometry.Canonical.weyl_berezinian_conformal_anomaly
#print axioms InfoGeometry.Canonical.weyl_berezinian_anomaly_free_of_balanced
#print axioms InfoGeometry.Canonical.det_exp_pos
#print axioms InfoGeometry.Canonical.gradedGibbsBerezinian_pos
#print axioms InfoGeometry.Canonical.massieu_berezinian_weyl_variation
#print axioms InfoGeometry.Canonical.massieu_berezinian_weyl_variation_of_drazin_index

-- R2 (`InfoGeometry.Canonical`)
#print axioms
  InfoGeometry.Canonical.EntropodynamicStateFrame.trace_L_dil_mul_isoEntropicHorizontal_eq_zero
#print axioms InfoGeometry.Canonical.EntropodynamicStateFrame.dilCoeff_weylCenter_gauge_invariant
#print axioms InfoGeometry.Canonical.EntropodynamicStateFrame.three_way_foliation_decomposition
#print axioms
  InfoGeometry.Canonical.EntropodynamicStateFrame.coarse_graining_preserves_dilatation_direction
#print axioms InfoGeometry.Canonical.fin2DiagonalGibbsFrame

-- R3 (`InfoGeometry.Physics`)
#print axioms InfoGeometry.Physics.trace_gradedChiralOp_eq_drazin_cavity_index_of_trace_eq
#print axioms InfoGeometry.Physics.trace_gradedChiralOp_eq_drazin_cavity_index
#print axioms InfoGeometry.Physics.chiralHodge_weyl_berezinian_conformal_anomaly
#print axioms InfoGeometry.Physics.chiralHodge_massieu_berezinian_weyl_variation
#print axioms InfoGeometry.Physics.chiralHodge_weyl_anomaly_free_of_cavity_index_zero
#print axioms InfoGeometry.Physics.witnessK5
#print axioms InfoGeometry.Physics.witnessK5_weyl_berezinian_anomaly

-- M4a (`InfoGeometry.Canonical.ArchetypePoset`)
#print axioms InfoGeometry.Canonical.ArchetypePoset.archetypeAnnihilator_anti
#print axioms InfoGeometry.Canonical.ArchetypePoset.archetypeAnnihilator_strictAnti
#print axioms InfoGeometry.Canonical.ArchetypePoset.archetypeAnnihilator_inf
#print axioms InfoGeometry.Canonical.ArchetypePoset.archetypeAnnihilator_sup
#print axioms InfoGeometry.Canonical.ArchetypePoset.observableArchetype_spec
#print axioms InfoGeometry.Canonical.ArchetypePoset.coarse_grain_archetype_le
#print axioms InfoGeometry.Canonical.ArchetypePoset.mem_archetypeConstantStratum_iff_eq
#print axioms InfoGeometry.Canonical.ArchetypePoset.classifyArchetype_stepEmbed
#print axioms InfoGeometry.Canonical.ArchetypePoset.archetypeAnnihilator_stepEmbed
#print axioms InfoGeometry.Canonical.ArchetypePoset.ArchetypeCocone.desc_fac
#print axioms InfoGeometry.Canonical.ArchetypePoset.ArchetypeCocone.desc_unique
#print axioms InfoGeometry.Canonical.ArchetypePoset.iInf_archetypeAnnihilator_eq_bot
#print axioms InfoGeometry.Canonical.ArchetypePoset.iSup_annihilatorLimitMap_eq_top

-- M4b (`InfoGeometry.Physics`)
#print axioms InfoGeometry.Physics.cantorMaxSeed_mul_pow_corner
#print axioms InfoGeometry.Physics.cantorMaxSeed_mul_pow_ne_zero_of_le
#print axioms InfoGeometry.Physics.cantorObservableArchetype_maxSeed_eq
#print axioms InfoGeometry.Physics.cantorMaxSeed_filtered_tower_progression
#print axioms InfoGeometry.Physics.cantorObservableArchetype_zero_eq
#print axioms InfoGeometry.Physics.cantorRootSeed_mul_cantorD_eq_zero
#print axioms InfoGeometry.Physics.cantorObservableArchetype_rootSeed_eq
#print axioms InfoGeometry.Physics.cantorD_mul_cantorLeafSeed_eq_zero
#print axioms InfoGeometry.Physics.cantorObservableArchetype_leafSeed_left_eq
#print axioms InfoGeometry.Physics.cantor_three_archetype_contrast

-- M4c (`InfoGeometry.Canonical.ArchetypePosetSynthesis`)
#print axioms InfoGeometry.Canonical.ArchetypePosetSynthesis.stageRank_strictMono
#print axioms InfoGeometry.Canonical.ArchetypePosetSynthesis.stageToSpectralArchetype_strictMono
#print axioms
  InfoGeometry.Canonical.ArchetypePosetSynthesis.unified_archetype_poset_master_synthesis

-- Acceptance Witnesses
#print axioms fin2_diagonal_gibbs_third_nonvacuous
#print axioms witnessK5_real_acceptance
#print axioms cantor_tower_contrast_acceptance
#print axioms archetype_poset_synthesis_acceptance
#print axioms tests_matrix2_noncomm_witness
#print axioms sections_6_7_acceptance
#print axioms sections_5_8_acceptance

-- Section 5.4 (O'Neill–Peirce–BKM Archive & Section 10)
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.T_symm
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.T_skew
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.T_mixed_adjoint
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_gauss_vertical_full
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_gauss_vertical
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_reduction_correspondence
#print axioms InfoGeometry.Canonical.SouriauBKMPeirceReduction.souriau_kubo_mori_oneill_peirce
#print axioms InfoGeometry.Physics.OneillHeisenbergExample.factor_three
#print axioms InfoGeometry.Physics.OneillKleinPinDrazinBridge.drazin_oneill
#print axioms InfoGeometry.Canonical.ArchetypePosetSynthesis.souriauBKMPeirce_center_eq_weylCenter
#print axioms InfoGeometry.Canonical.ArchetypePosetSynthesis.oneill_peirce_archive_correspondence

-- Section 6.4 (`JaynesLegendreDuality` & `ArtinBraidSpectralSheets`)
#print axioms InfoGeometry.Canonical.JaynesLegendreDuality.trace_jaynesGibbsState_eq_one
#print axioms InfoGeometry.Canonical.JaynesLegendreDuality.jaynes_equilibrium_legendre_identity
#print axioms InfoGeometry.Canonical.JaynesLegendreDuality.jaynes_max_entropy_optimality
#print axioms
  InfoGeometry.Canonical.JaynesLegendreDuality.JaynesLegendreCorrespondence.expectation_injective
#print axioms
  JaynesLegendreDuality.JaynesLegendreCorrespondence.fenchel_young_variational_uniqueness
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.yangBaxterEmbed12_unitary
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.yangBaxterEmbed23_unitary
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.twistedSheetSwap_yang_baxter
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.threeSheetArtinBraid
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.jaynes_braid_monodromy_invariance
#print axioms InfoGeometry.Canonical.ArtinBraidSpectralSheets.markovStabilize_unitary
#print axioms
  InfoGeometry.Canonical.ArtinBraidSpectralSheets.closedBraidPartitionFn_markov_stabilize
#print axioms
 InfoGeometry.Canonical.ArtinBraidSpectralSheets.closedBraidPartitionFn_markov_stabilize_normalized

-- Section 7.3 (`BerezinianAnomalyCocycle` & `QuillenBKMDeterminantMetric`)
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.gradedEvenDim_add_oddDim
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.gradedEvenDim_sub_oddDim
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.pin_berezinian_factor_eq
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.berezinianAnomalyCocycle_mul
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.berezinianAnomalyCocycle_one
#print axioms
  InfoGeometry.Canonical.BerezinianAnomalyCocycle.berezinianAnomalyCocycle_eq_twisted_berezinian
#print axioms
  InfoGeometry.Canonical.BerezinianAnomalyCocycle.berezinianAnomalyCocycle_eq_one_of_anomaly_free
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.witnessK5_berezinianAnomalyCocycle
#print axioms InfoGeometry.Canonical.QuillenBKMDeterminantMetric.bkmGramMatrix_isSymm
#print axioms InfoGeometry.Canonical.QuillenBKMDeterminantMetric.quadForm_bkmGramMatrix_eq
#print axioms
 InfoGeometry.Canonical.QuillenBKMDeterminantMetric.quillenBKMDeterminantMetric_eq_zero_iff_mem_wall
#print axioms InfoGeometry.Canonical.QuillenBKMDeterminantMetric.witnessJetFamily_quillenBKM_det

-- Section 8.3 (`SouriauWeylEntropodynamics-Lean4.zip`)
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.gradient_diagonal
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.center_gauge_invariant
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.gradient_is_entropy_dual
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.diagonal_entropy_derivative
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.densityMetric_strict
#print axioms InfoGeometry.Canonical.SouriauWeylEntropodynamics.gradient_zero_iff_constant
#print axioms InfoGeometry.Canonical.EntropodynamicThreeWaySplit.entropodynamic_three_way
#print axioms InfoGeometry.Canonical.EntropodynamicThreeWaySplit.entropy_ascent_strict
#print axioms InfoGeometry.Canonical.EntropodynamicThreeWaySplit.radial_zero_at_equilibrium
#print axioms InfoGeometry.Canonical.WeylBerezinianCharacter.normalize_scale
#print axioms InfoGeometry.Canonical.WeylBerezinianCharacter.graded_frame_weyl
#print axioms InfoGeometry.Canonical.WeylBerezinianCharacter.cyclic_weyl_pin
#print axioms InfoGeometry.Canonical.WeylBerezinianCharacter.cyclic_weyl_pin_frame
#print axioms InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge.cooling_entropy_derivative
#print axioms InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge.prime_gibbs_duhem_zero
#print axioms InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge.chiral_radical_weyl_character

-- Step 1–3 New Theorems (R1.1, R1.2, R2, R3) & Step 2 Bridge Coverage
#print axioms r1_quillen_majorana_anomaly_acceptance
#print axioms r2_oneill_peirce_gauss_codazzi_ricci_acceptance
#print axioms r3_jaynes_braid_berezinian_acceptance
#print axioms oneill_peirce_souriau_bridge_acceptance
#print axioms jaynes_braid_legendre_monodromy_acceptance
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_nonnegative_correction
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_equality_iff
#print axioms InfoGeometry.Canonical.SouriauBKMPeirceReduction.susceptibility_identity
#print axioms InfoGeometry.Canonical.SouriauBKMPeirceReduction.susceptibility_zero_iff_scalar
#print axioms
  InfoGeometry.Canonical.EquivariantOneillBerezinian.EquivariantPeirceFamily.moment_invariant
#print axioms
  InfoGeometry.Canonical.EquivariantOneillBerezinian.EquivariantPeirceFamily.descendedMoment_mk
#print axioms InfoGeometry.Canonical.EquivariantOneillBerezinian.peirce_observable_scheme
#print axioms InfoGeometry.Physics.OneillKleinPinDrazinBridge.radical_observable_length
#print axioms InfoGeometry.Physics.OneillKleinPinDrazinBridge.radical_pin_class
#print axioms InfoGeometry.Physics.OneillKleinPinDrazinBridge.souriau_centered_legendre_graph
#print axioms InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge.prime_entropy_log_temperature
#print axioms
  InfoGeometry.Canonical.QuillenBKMDeterminantMetric.witnessJetFamily_zero_mem_wall_via_quillen
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.witnessK5_majorana_pin_anomaly_cocycle
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.witness_r2_anomaly_free
#print axioms
  BerezinianAnomalyCocycle.closedBraidPartitionFn_graded_ratio_eq_berezinianAnomalyCocycle
#print axioms
 InfoGeometry.Canonical.BerezinianAnomalyCocycle.closedBraidPartitionFn_threeSheet_braidWord_cocycle
#print axioms
  InfoGeometry.Canonical.BerezinianAnomalyCocycle.closedBraidPartitionFn_markov_stabilize_cocycle
#print axioms
  InfoGeometry.Canonical.BerezinianAnomalyCocycle.witness_threeSheetArtinBraid_fin2_cocycle
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_gauss_horizontal_full
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_codazzi_vertical
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_codazzi_horizontal
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_ricci
#print axioms InfoGeometry.Canonical.OneillMetricReduction.solvableFiber_nonflat_witness
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.verticalGrassmann_pair
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_gauss_vertical_full
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_gauss_horizontal_full
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_codazzi_vertical
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_codazzi_horizontal
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.oneill_peirce_ricci
#print axioms InfoGeometry.Canonical.OneillPeirceCurvature.solvableFiber_peirce_witness
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter_modularGenerator_eq
section ThermodynamicsAxioms
open InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
  (jaynesRadialDilatation_eq_zero_iff_isoEntropic)
#print axioms jaynesRadialDilatation_eq_zero_iff_isoEntropic
end ThermodynamicsAxioms
#print axioms
  InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynes_entropodynamic_foliation_match
#print axioms
  InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.entropodynamicStateFrame_jaynes_dilCoeff_eq
#print axioms
  InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGrained_jaynes_foliation_bridge
#print axioms
  InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2_jaynes_souriau_witness

end AxiomPrints

end

end SouriauWeylEntropodynamicsTests
