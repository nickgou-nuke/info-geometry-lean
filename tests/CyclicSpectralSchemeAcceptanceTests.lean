/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.DrazinCyclicModule
import InfoGeometry.Canonical.SpectralJetScheme
import InfoGeometry.Canonical.SynthesisQuotientGeometry
import InfoGeometry.Canonical.SynthesisProjectorCurvature
import InfoGeometry.Canonical.CyclicEquivariantBerezinian
import InfoGeometry.Canonical.EquivariantSpectralSchemeChernWeilDescent
import InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance Tests: Cyclic Spectral Scheme, Synthesis, Grassmannian Curvature, and Klein–Pin Berezinian

Covers:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over all 7 target modules:
   - `InfoGeometry.Canonical.DrazinCyclicModule`
   - `InfoGeometry.Canonical.SpectralJetScheme`
   - `InfoGeometry.Canonical.SynthesisQuotientGeometry`
   - `InfoGeometry.Canonical.SynthesisProjectorCurvature`
   - `InfoGeometry.Canonical.CyclicEquivariantBerezinian`
   - `InfoGeometry.Canonical.EquivariantSpectralSchemeChernWeilDescent`
   - `InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge`
2. Trap T16 non-commutativity witnesses (`2×2`, `3×3`, `5×5`) and non-vacuity checks.
3. R1.1 Master cyclic correspondence (`r = 0` boundary, `ExactOrder` existence/uniqueness,
   annihilator divisibility, minimal coefficient injectivity, and Physics reconciliation).
4. R1.2 Grothendieck spectral schemes (`Spec`, nonreduced nilpotents for `r > 1`, `finrank = r`,
   shifted schemes, and `GrassmannPoint` / Krylov range realization).
5. R1.3 Kubo–Mori quantization & quotient metric (`cyclicBKM_kernel`, `jetBKM_pos`,
   `quotientMetric_pos`, symmetry invariance, and exact `5×5` BKM Gram `I₃ / 5`).
6. R1.4 Grassmannian projector curvature (`SynthesisCertificate`, `projector_range`, `gram_psd`,
   `projector_curvature_peirce`, `curvature_is_compression_defect`, concrete `2×2` nonzero trace
   witness `trace = -1`, and `CertifiedGramPseudoinverse` reconciliation).
7. R1.5 Klein–Pin symmetry & Berezinian anomaly (`jetSchemeReflection`, chiral `+,-,+` signs,
   `pin_sign_length_factor`, `cyclic_index_parity`, and `r = 3` vs `r = 2` Pin parity contrast).
8. R1.6 & Section 9 correspondence (`witnessZMod2EquivFamily` jumping strata `r = 1` vs `r = 3`,
   `G`-equivariant stratum invariance, projected covariant commutator curvature, gauge-invariant
   and skew-symmetric Chern–Weil power traces, and full instantiation of
   `equivariant_spectral_scheme_jet_bundle_chern_weil_correspondence`).
-/

set_option autoImplicit false

noncomputable section

namespace CyclicSpectralSchemeAcceptanceTests

open Matrix Polynomial AlgebraicGeometry CategoryTheory
open scoped BigOperators Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.DrazinCyclicModule
open InfoGeometry.Canonical.SpectralJetScheme
open InfoGeometry.Canonical.SynthesisQuotientGeometry
open InfoGeometry.Canonical.SynthesisProjectorCurvature
open InfoGeometry.Canonical.CyclicEquivariantBerezinian
open InfoGeometry.Canonical.EquivariantSpectralSchemeChernWeilDescent
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinPinSpectralEquivariance
open InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open KuboMoriBogoliubov groupCohomology

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Canonical.DrazinCyclicModule,
    `InfoGeometry.Canonical.SpectralJetScheme,
    `InfoGeometry.Canonical.SynthesisQuotientGeometry,
    `InfoGeometry.Canonical.SynthesisProjectorCurvature,
    `InfoGeometry.Canonical.CyclicEquivariantBerezinian,
    `InfoGeometry.Canonical.EquivariantSpectralSchemeChernWeilDescent,
    `InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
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
-- Section 2: Trap T16 Non-Commutativity & Non-Vacuity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_noncomm_2x2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_noncommutative_witness

theorem t16_noncomm_2x2_bridge :
    A₂ * B₂ ≠ B₂ * A₂ :=
  witness2_projector_curvature_nonzero.2.1

theorem t16_noncomm_3x3_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨witnessN3, witnessW3 1, witness3_noncomm⟩

theorem t16_noncomm_5x5_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N, E20, ?_⟩
  intro h
  have h10 := congrFun (congrFun h 1) 0
  norm_num [InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N, E20,
    InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.W,
    Matrix.mul_apply, Fin.sum_univ_succ] at h10

theorem t17_inhabited_canonical_instances :
    Nonempty (SynthesisCertificate (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    Nonempty (EquivariantSpectralJetFamily Unit Unit ℝ (Fin 1)) ∧
    Nonempty (ProjectedConnectionData Unit ℝ (Fin 1) Unit) ∧
    Nonempty (EquivariantChiralJetBundle DiscreteKleinBase Unit (Fin 3)) :=
  ⟨⟨default⟩, ⟨default⟩, ⟨default⟩, ⟨kleinGroupChiralJetBundleWitness⟩⟩

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1.1 Master Cyclic Correspondence
-- ============================================================================

section CyclicCorrespondenceTests

theorem r1_1_zero_seed_boundary (N : Matrix (Fin 2) (Fin 2) ℝ) :
    ExactOrder (0 : Matrix (Fin 2) (Fin 2) ℝ) N 0 ∧
    annihilator (K := ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) N = ⊤ := by
  have hord : ExactOrder (0 : Matrix (Fin 2) (Fin 2) ℝ) N 0 :=
    ⟨by simp, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  refine ⟨hord, ?_⟩
  ext p
  rw [mem_annihilator, annihilator_divisibility _ N 0 hord p]
  simp

theorem r1_1_five_dim_order_and_injectivity :
    ExactOrder (1 : Matrix (Fin 5) (Fin 5) ℝ)
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3 ∧
    ExactOrder E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3 ∧
    ExactOrder E22 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 1 ∧
    Function.Injective (fun v : Fin 3 → ℝ =>
      synthesis E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N
        (coefficientPolynomial 3 v)) :=
  ⟨witness5_drazin_order_one_N,
   witness5_E20_exactOrder,
   witness5_E22_exactOrder,
   minimal_coefficients_injective E20
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder⟩

theorem r1_1_order_uniqueness_and_physics_reconciliation
    (W N : Matrix (Fin 5) (Fin 5) ℝ) (r s : ℕ)
    (hr : ExactOrder W N r) (hs : ExactOrder W N s)
    (hW : W ≠ 0) (hnil : W * N ^ 5 = 0) :
    r = s ∧
    synthesis (K := ℝ) W N = InfoGeometry.Physics.DrazinCyclicModule.polyEval W N ∧
    r = InfoGeometry.Physics.DrazinCyclicModule.minAnnihilatingOrder W N 5 hW hnil := by
  have hrs : r = s := exactOrder_unique W N hr hs
  have hmin : r = InfoGeometry.Physics.DrazinCyclicModule.minAnnihilatingOrder W N 5 hW hnil :=
    (exactOrder_iff_minAnnihilatingOrder W N 5 hW hnil r).mp hr
  exact ⟨hrs, rfl, hmin⟩

end CyclicCorrespondenceTests

-- ============================================================================
-- Section 4: R1.2 Grothendieck Spectral Schemes
-- ============================================================================

section SpectralJetSchemeTests

theorem r1_2_scheme_nonreduced_and_finrank :
    (∃ x : JetAlgebra ℝ 3, x ≠ 0 ∧ IsNilpotent x) ∧
    Module.finrank ℝ (JetAlgebra ℝ 3) = 3 ∧
    Module.finrank ℝ (JetAlgebra ℝ 0) = 0 ∧
    Module.finrank ℝ (LinearMap.range
      (synthesis (K := ℝ) E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N)) = 3 :=
  ⟨has_nonzero_nilpotent ℝ 3 (by omega),
   jetAlgebra_finrank ℝ 3,
   jetAlgebra_finrank ℝ 0,
   cyclicRange_finrank E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
     witness5_E20_exactOrder⟩

def r1_2_shifted_scheme_check : Scheme := shiftedJetScheme ℂ (2 : ℂ) 3

def r1_2_grassmann_point_check :
    GrassmannPoint (K := ℝ) (A := Matrix (Fin 5) (Fin 5) ℝ) 3 :=
  grassmannPoint E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
    witness5_E20_exactOrder

theorem r1_2_shifted_synthesis_and_krylov_equiv (lambda : ℝ) (p : Polynomial ℝ) :
    (synthesis E20 (InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N +
        algebraMap ℝ (Matrix (Fin 5) (Fin 5) ℝ) lambda) p = 0 ↔
      (X ^ 3 : Polynomial ℝ) ∣ p.comp (X + C lambda)) ∧
    LinearMap.range (InfoGeometry.Physics.SpectralJetScheme.krylovSynthesis E20
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3) =
      LinearMap.range (synthesis (K := ℝ) E20
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N) :=
  ⟨shifted_synthesis_zero_iff E20
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N lambda 3
      witness5_E20_exactOrder p,
   physics_range_krylovSynthesis_eq_canonical E20
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3 (by omega)
      witness5_E20_exactOrder.1⟩

end SpectralJetSchemeTests

-- ============================================================================
-- Section 5: R1.3 Kubo–Mori Quantization & Quotient Metric
-- ============================================================================

section QuotientMetricTests

theorem r1_3_faithful_bkm_and_exact_five_dim_gram :
    (cyclicBKM uniformDensity5 E20
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N).ker =
      (jetIdeal ℝ 3).restrictScalars ℝ ∧
    0 < jetBKM uniformDensity5 E20
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
        witness5_E20_exactOrder (jetCoordinate ℝ 3) (jetCoordinate ℝ 3) ∧
    (∀ i j : Fin 3,
      jetBKM uniformDensity5 E20
          InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
          witness5_E20_exactOrder
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (i : ℕ)))
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (j : ℕ))) =
        if i = j then (1 / 5 : ℝ) else 0) :=
  ⟨cyclicBKM_kernel uniformDensity5 E20
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder,
   jetBKM_pos uniformDensity5 E20
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
      witness5_E20_exactOrder (jetCoordinate ℝ 3) (coordinate_ne_zero ℝ 3 (by omega)),
   witness5_bkm_gram_eq_one_fifth⟩

theorem r1_3_quotient_metric_and_gram_bridge (v : Polynomial ℝ)
    (hv : (synthesis (K := ℝ) E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N).ker.mkQ v ≠ 0)
    (i j : Fin 3) :
    0 < quotientMetric uniformDensity5.bkmBilinForm
        (synthesis (K := ℝ) E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N)
        ((synthesis (K := ℝ) E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N).ker.mkQ v)
        ((synthesis (K := ℝ) E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N).ker.mkQ v) ∧
    jetBKM uniformDensity5 E20 InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
        witness5_E20_exactOrder
        (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (i : ℕ)))
        (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (j : ℕ))) =
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram
        uniformDensity5.eigenvalues
        (fun m : Fin 3 => E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ (m : ℕ)) i j :=
  ⟨quotientMetric_pos uniformDensity5.bkmBilinForm uniformDensity5.bkmBilinForm_pos _ _ hv,
   jetBKM_monomial_eq_gram uniformDensity5 E20
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N 3
      witness5_E20_exactOrder i j⟩

end QuotientMetricTests

-- ============================================================================
-- Section 6: R1.4 Grassmannian Projector Curvature & Peirce Identities
-- ============================================================================

section ProjectorCurvatureTests

theorem r1_4_certificate_projector_and_gram {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    {A : Matrix m r ℝ}
    (C : InfoGeometry.Physics.SynthesisGrassmannianBundle.CertifiedGramPseudoinverse A) :
    let cert := certifiedGramPseudoinverse_to_synthesisCertificate C
    observableProjector A cert * observableProjector A cert = observableProjector A cert ∧
    (observableProjector A cert)ᵀ = observableProjector A cert ∧
    observableProjector A cert * A = A ∧
    LinearMap.range (observableProjector A cert).mulVecLin = LinearMap.range A.mulVecLin ∧
    (Aᵀ * A).PosSemidef ∧
    observableProjector A cert = C.observableProjector := by
  intro cert
  exact ⟨projector_idempotent A cert,
    projector_selfAdjoint A cert,
    projector_reproduces A cert,
    projector_range A cert,
    gram_psd A,
    certifiedGramPseudoinverse_to_synthesisCertificate_projector C⟩

theorem r1_4_peirce_curvature_witness_and_tangent_law :
    P₂ * P₂ = P₂ ∧
    P₂ * SynthesisProjectorCurvature.comm A₂ P₂ * P₂ = 0 ∧
    projectorCurvature P₂ A₂ B₂ = P₂ * B₂ * (1 - P₂) * A₂ * P₂ - P₂ * A₂ * (1 - P₂) * B₂ * P₂ ∧
    projectorCurvature P₂ A₂ B₂ =
      SynthesisProjectorCurvature.comm (P₂ * A₂ * P₂) (P₂ * B₂ * P₂) -
        P₂ * SynthesisProjectorCurvature.comm A₂ B₂ * P₂ ∧
    projectorCurvature P₂ A₂ B₂ = !![-1, 0; 0, 0] ∧
    (projectorCurvature P₂ A₂ B₂).trace = -1 := by
  have hP := witness2_projector_curvature_nonzero.1
  have htan : P₂ * SynthesisProjectorCurvature.comm A₂ P₂ * P₂ = 0 :=
    tangent_diagonal_zero P₂ (SynthesisProjectorCurvature.comm A₂ P₂) hP (comm_tangent P₂ A₂ hP)
  exact ⟨hP, htan,
    witness2_projector_curvature_nonzero.2.2.1,
    witness2_projector_curvature_nonzero.2.2.2.1,
    witness2_projector_curvature_nonzero.2.2.2.2.1,
    witness2_projector_curvature_nonzero.2.2.2.2.2.2.1⟩

end ProjectorCurvatureTests

-- ============================================================================
-- Section 7: R1.5 Klein–Pin Symmetry & Berezinian Anomaly
-- ============================================================================

section KleinPinBerezinianTests

theorem r1_5_scheme_reflection_and_cyclic_grades :
    jetReflection ℝ 3 (jetCoordinate ℝ 3) = -jetCoordinate ℝ 3 ∧
    Function.Involutive (jetReflection ℝ 3) ∧
    evenRank 3 + oddRank 3 = 3 ∧
    evenRank 3 - oddRank 3 = 1 ∧
    Fintype.card {j : Fin 3 // j.val % 2 = 0} = 2 ∧
    Fintype.card {j : Fin 3 // j.val % 2 = 1} = 1 ∧
    (-1 : ℝ) ^ evenRank 3 / (-1 : ℝ) ^ oddRank 3 = (-1 : ℝ) ^ 3 :=
  ⟨jetReflection_coordinate (K := ℝ) 3,
   jetReflection_involutive (K := ℝ) 3,
   cyclic_grade_rank_sum 3,
   cyclic_index 3,
   even_indices_card 3,
   odd_indices_card 3,
   pin_sign_length_factor 3 (-1) (by norm_num)⟩

theorem r1_5_chiral_signs_correspondence_and_pin_contrast :
    curvatureSeed InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
      InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B = E20 ∧
    (InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ *
        (E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 0) *
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ =
      E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 0 ∧
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ *
        (E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 1) *
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ =
      -(E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 1) ∧
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ *
        (E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 2) *
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.Γ =
      E20 * InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.N ^ 2) ∧
    (∃ r ≤ InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.k,
      ∃ hr : ExactOrder (curvatureSeed
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B)
        InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.N r,
        Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (curvatureSeed
          InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
          InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
          InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B)
          InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple.N)) = r ∧
        ∀ v : JetAlgebra ℝ r, v ≠ 0 →
          0 < jetBKM uniformDensity5 _ _ r hr v v) ∧
    kleinClass (indexParity (α := Fin (evenRank 3)) (β := Fin (oddRank 3)) *
      defect (canonical (1 : F₂))) ≠ 0 ∧
    kleinClass (indexParity (α := Fin (evenRank 2)) (β := Fin (oddRank 2)) *
      defect (canonical (1 : F₂))) = 0 :=
  ⟨witness5_curvatureSeed_eq_W,
   ⟨witness5_chiral_reflection.2.2.1,
    witness5_chiral_reflection.2.2.2.1,
    witness5_chiral_reflection.2.2.2.2⟩,
   chiral_cyclic_correspondence
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.triple
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.A
     InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample.B
     uniformDensity5,
   witness5_pin_parity_contrast.2.2.2.2.1,
   witness5_pin_parity_contrast.2.2.2.2.2.2.2.2⟩

end KleinPinBerezinianTests

-- ============================================================================
-- Section 8: R1.6 & Section 9 Correspondence
-- ============================================================================

section Section9CorrespondenceTests

theorem r1_6_zmod2_jumping_strata_and_orbit_invariance
    (g : Multiplicative (ZMod 2)) (s : ZMod 2) :
    (⟨0, s⟩ : Z2SpectralBase) ∈
      witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum 1 ∧
    (⟨1, s⟩ : Z2SpectralBase) ∈
      witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum 3 ∧
    (g • (⟨1, s⟩ : Z2SpectralBase) ∈
      witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum 3) ∧
    Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (witnessZMod2EquivFamily.W (g • ⟨1, s⟩))
      (witnessZMod2EquivFamily.N (g • ⟨1, s⟩)))) = 3 := by
  have h0 := witnessZMod2EquivFamily_at_zero_len1 s
  have h1 := witnessZMod2EquivFamily_nonzero_len3 1 one_ne_zero s
  have hg := (witnessZMod2EquivFamily.constantLengthStratum_invariant g ⟨1, s⟩ 3).mpr h1
  have hfin : Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (witnessZMod2EquivFamily.W (g • ⟨1, s⟩))
      (witnessZMod2EquivFamily.N (g • ⟨1, s⟩)))) = 3 :=
    witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum_finrank hg
  exact ⟨h0, h1, hg, hfin⟩

theorem r1_6_covariant_curvature_and_chern_weil_traces
    (v U U_inv : Matrix (Fin 2) (Fin 2) ℝ) (hUU : U_inv * U = 1) (m : ℕ) :
    covariantCurvature P₂ A₂ B₂ (P₂ * v) = projectorCurvature P₂ A₂ B₂ * v ∧
    chernWeilPowerTrace 1 P₂ (SynthesisProjectorCurvature.comm A₂ P₂)
        (SynthesisProjectorCurvature.comm B₂ P₂) = -1 ∧
    chernWeilPowerTrace m (U * P₂ * U_inv)
        (U * SynthesisProjectorCurvature.comm A₂ P₂ * U_inv)
        (U * SynthesisProjectorCurvature.comm B₂ P₂ * U_inv) =
      chernWeilPowerTrace m P₂ (SynthesisProjectorCurvature.comm A₂ P₂)
        (SynthesisProjectorCurvature.comm B₂ P₂) ∧
    chernWeilPowerTrace m P₂ (SynthesisProjectorCurvature.comm A₂ P₂)
        (SynthesisProjectorCurvature.comm B₂ P₂) =
      (-1 : ℝ) ^ m * chernWeilPowerTrace m P₂ (SynthesisProjectorCurvature.comm B₂ P₂)
        (SynthesisProjectorCurvature.comm A₂ P₂) ∧
    chernWeilPowerTrace (m + 1) P₂ (SynthesisProjectorCurvature.comm P₂ P₂)
        (SynthesisProjectorCurvature.comm B₂ P₂) = 0 := by
  have hP := witness2_projector_curvature_nonzero.1
  refine ⟨covariant_commutator_eq_projectorCurvature P₂ A₂ B₂ v hP,
    witness2_projector_curvature_trace_nonzero.2,
    chernWeilPowerTrace_gauge_invariant m P₂ _ _ U U_inv hUU,
    chernWeilPowerTrace_skew_odd m P₂ _ _,
    chernWeilPowerTrace_vanishes_of_comm m P₂ P₂ B₂ (Or.inl rfl)⟩

private def testProjConn3 : ProjectedConnectionData Unit ℝ (Fin 3) DiscreteKleinBase where
  P _ := 1
  P_idem _ := by simp
  dP _ _ := 0
  dP_tangent _ _ := by simp

private def uniformDensity3 : FaithfulDensityState (Fin 3) where
  eigenvalues _ := (1 / 3 : ℝ)
  p_pos _ := by norm_num
  p_sum := by norm_num

private theorem witness_defect_zero :
    ((kleinGroupChiralJetBundleWitness.r : F₂) *
      defect kleinGroupChiralJetBundleWitness.E.multiplier) = 0 := by
  have hd : defect kleinGroupChiralJetBundleWitness.E.multiplier = 0 := by
    unfold defect ProjectiveLift.multiplier
    change (0 : F₂) + 0 - 0 = 0
    simp
  rw [hd, mul_zero]

private theorem witness_hcont :
    ∀ i j, ContinuousOn
      (kleinGroupChiralJetBundleWitness.atlas.transition
        (kleinGroupChiralJetBundleWitness.strictFactor witness_defect_zero) i j)
      (kleinGroupChiralJetBundleWitness.atlas.baseSet i ∩
        kleinGroupChiralJetBundleWitness.atlas.baseSet j) := by
  intro i j
  obtain rfl : i = () := rfl
  obtain rfl : j = () := rfl
  have hfn :
      kleinGroupChiralJetBundleWitness.atlas.transition
        (kleinGroupChiralJetBundleWitness.strictFactor witness_defect_zero) () () =
      fun _ => (1 : ℝ) := by
    ext y
    exact kleinGroupChiralJetBundleWitness.atlas.transition_self _ () y (Set.mem_univ y)
  rw [hfn]
  exact continuousOn_const

theorem r1_6_section9_master_instantiation (x : DiscreteKleinBase) (g : KleinGroup)
    (v A L : Matrix (Fin 3) (Fin 3) ℝ) (m : ℕ) :
    (ExactOrder (kleinGroupChiralJetBundleWitness.family.W x)
        (kleinGroupChiralJetBundleWitness.family.N x) 3 ∧
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
        (kleinGroupChiralJetBundleWitness.family.W x)
        (kleinGroupChiralJetBundleWitness.family.N x))) = 3) ∧
    (∀ p : JetAlgebra ℝ 3, p ≠ 0 →
      0 < jetBKM uniformDensity3 (kleinGroupChiralJetBundleWitness.family.W x)
        (kleinGroupChiralJetBundleWitness.family.N x) 3
        (kleinGroupChiralJetBundleWitness.exactOrder_at x) p p) ∧
    (covariantCurvature (testProjConn3.P x) A L (testProjConn3.P x * v) =
        projectorCurvature (testProjConn3.P x) A L * v ∧
      chernWeilPowerTrace m
          (1 * testProjConn3.P x * 1) (1 * testProjConn3.dP () x * 1) (1 * testProjConn3.dP () x * 1) =
        chernWeilPowerTrace m (testProjConn3.P x) (testProjConn3.dP () x) (testProjConn3.dP () x)) ∧
    (g • x ∈ kleinGroupChiralJetBundleWitness.family.toSpectralJetFamily.constantLengthStratum 3 ∧
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
        (kleinGroupChiralJetBundleWitness.family.W (g • x))
        (kleinGroupChiralJetBundleWitness.family.N (g • x)))) =
        Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
          (kleinGroupChiralJetBundleWitness.family.W x)
          (kleinGroupChiralJetBundleWitness.family.N x)))) ∧
    (H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (evenRank 3) kleinGroupChiralJetBundleWitness.E.multiplier)
        (dimensionMultiplier (oddRank 3) kleinGroupChiralJetBundleWitness.O.multiplier))) =
      kleinClass ((3 : F₂) * defect kleinGroupChiralJetBundleWitness.E.multiplier) ∧
      ∀ i j y s,
        (kleinGroupChiralJetBundleWitness.descendedCore witness_defect_zero witness_hcont).coordChange
            i j y s =
          kleinGroupChiralJetBundleWitness.atlas.transition
            (kleinGroupChiralJetBundleWitness.strictFactor witness_defect_zero) i j y * s) :=
  equivariant_spectral_scheme_jet_bundle_chern_weil_correspondence
    kleinGroupChiralJetBundleWitness uniformDensity3 testProjConn3 witness_defect_zero
    witness_hcont x v A L () () 1 1 (by simp) m g

end Section9CorrespondenceTests

end CyclicSpectralSchemeAcceptanceTests
