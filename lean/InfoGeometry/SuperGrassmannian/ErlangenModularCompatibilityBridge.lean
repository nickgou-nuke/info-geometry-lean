/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Physics.ParaKahlerAmariSouriauSynthesis
import InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erlangen & Modular-Geometry Compatibility Bridge

Connects the repository's actual Lean 4 owners for the Erlangen / modular-geometry
picture without wrappers, axioms, or surrogate fields:

1. **Berezinian Potential Conjugation Invariance (`berezinianRatio_body_conj`,
   `negLogBerezinian_body_conj`)**:
   Links `OrthosymplecticSupermatrixBerezinian.berezinianRatio` and the modular
   Berezinian potential `negLogBerezinian M Dinv := -Real.log (berezinianRatio M Dinv)`
   to inner conjugation `g * M * ginv` on the even/body sector.
2. **Orbit-Equivariant 5-Grading of the Nambu–Tripotent Carrier
   (`conjugateFrame_grade0_tripotentEmbed`, `conjugateFrame_gradeP2_tripotentEmbed`)**:
   Links `TripotentFrameHomogeneousOrbit.conjugateFrame` (orbit equivalent to `Aˣ / H`)
   to `NuclearBlockNambuTripotentFlow.tripotentEmbed`, proving that `grade0` containment
   and `gradeP2` vanishing (`H ≠ P₀`) are preserved across the entire homogeneous orbit.
3. **Unified Compatibility Theorem (`erlangen_modular_compatibility_bridge`)**:
   Composes:
   - the `Aˣ / H` homogeneous orbit (`TripotentFrameHomogeneousOrbit`),
   - the Berezinian modular potential (`OrthosymplecticSupermatrixBerezinian`),
   - the Para-Kähler QGT / Amari / Souriau synthesis (`ParaKahlerAmariSouriauSynthesis`), and
   - the KKS symplectic + Onsager metric + `im(P_core)` metriplectic flow
     (`NuclearBlockNambuTripotentFlow` / `RealPhaseSouriauMetriplectic`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge

open scoped Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Physics.ParaKahlerAmariSouriauSynthesis
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.Canonical.AmariSouriauThermodynamicGauge
open InfoGeometry.Canonical.ArnoldCohenBCFWBridge
open InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Canonical.Drazin

-- ============================================================================
-- Section 1: Berezinian Modular Potential & Conjugation Invariance
-- ============================================================================

section BerezinianModularPotential

/-- Modular Berezinian potential `Φ₀(M) = -ln Ber(M)` on the even-invertible locus. -/
def negLogBerezinian {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) : ℝ :=
  -Real.log (berezinianRatio M Dinv)

/-- Conjugating an even `OSpMat` by an invertible even `OSpMat` preserves `berezinianRatio`. -/
theorem berezinianRatio_body_conj {n b : ℕ} {g ginv M : OSpMat n b ℝ}
    (hg : IsEvenSuperMat g) (hginv : IsEvenSuperMat ginv) (hM : IsEvenSuperMat M)
    (h11 : g.toBlocks₁₁ * ginv.toBlocks₁₁ = 1)
    (h22 : g.toBlocks₂₂ * ginv.toBlocks₂₂ = 1)
    (Dinv DinvConj : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio (g * M * ginv) DinvConj = berezinianRatio M Dinv := by
  have hgM_blocks : g * M =
      Matrix.fromBlocks (g.toBlocks₁₁ * M.toBlocks₁₁) 0 0 (g.toBlocks₂₂ * M.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g, ← Matrix.fromBlocks_toBlocks M]
    rw [hg.1, hg.2, hM.1, hM.2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hconj_blocks : g * M * ginv =
      Matrix.fromBlocks ((g.toBlocks₁₁ * M.toBlocks₁₁) * ginv.toBlocks₁₁) 0 0
        ((g.toBlocks₂₂ * M.toBlocks₂₂) * ginv.toBlocks₂₂) := by
    rw [hgM_blocks]
    conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks ginv]
    rw [hginv.1, hginv.2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hconj_even : IsEvenSuperMat (g * M * ginv) := by
    rw [hconj_blocks]
    exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  have hdet11 : ((g.toBlocks₁₁ * M.toBlocks₁₁) * ginv.toBlocks₁₁).det = M.toBlocks₁₁.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (g.toBlocks₁₁.det) (M.toBlocks₁₁.det),
      mul_assoc, ← Matrix.det_mul, h11, Matrix.det_one, mul_one]
  have hdet22 : ((g.toBlocks₂₂ * M.toBlocks₂₂) * ginv.toBlocks₂₂).det = M.toBlocks₂₂.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (g.toBlocks₂₂.det) (M.toBlocks₂₂.det),
      mul_assoc, ← Matrix.det_mul, h22, Matrix.det_one, mul_one]
  rw [berezinianRatio_body_eq hconj_even DinvConj, berezinianRatio_body_eq hM Dinv,
    hconj_blocks, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, hdet11, hdet22]

/-- The modular Berezinian potential `-ln Ber(M)` is invariant under even `H`-conjugation. -/
theorem negLogBerezinian_body_conj {n b : ℕ} {g ginv M : OSpMat n b ℝ}
    (hg : IsEvenSuperMat g) (hginv : IsEvenSuperMat ginv) (hM : IsEvenSuperMat M)
    (h11 : g.toBlocks₁₁ * ginv.toBlocks₁₁ = 1)
    (h22 : g.toBlocks₂₂ * ginv.toBlocks₂₂ = 1)
    (Dinv DinvConj : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    negLogBerezinian (g * M * ginv) DinvConj = negLogBerezinian M Dinv := by
  unfold negLogBerezinian
  rw [berezinianRatio_body_conj hg hginv hM h11 h22 Dinv DinvConj]

end BerezinianModularPotential

-- ============================================================================
-- Section 2: Orbit-Equivariant 5-Grading of the Nambu–Tripotent Carrier
-- ============================================================================

section OrbitTripotentCompatibility

variable {m : Type*} [Fintype m] [DecidableEq m]

local instance tripotentUnitAction :
    MulAction (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ
      (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :=
  InfoGeometry.Canonical.IdempotentOrbitContracts.unitConjugation

local instance tripotentUnitSMul :
    SMul (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ
      (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :=
  tripotentUnitAction.toSMul

/-- Along the entire `Aˣ / H` homogeneous orbit of `tripFrame m`, the conjugated Nambu
embedding stays in `grade0` of the conjugated `TripotentFrame`. -/
theorem conjugateFrame_grade0_tripotentEmbed
    (g : (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ)
    (X : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (hX : X ∈ Set.range (tripotentEmbed (m := m))) :
    (conjugateFrame g (tripFrame m)).grade0 (g • X) = g • X := by
  rcases hX with ⟨Y, rfl⟩
  rw [conjugateFrame_grade0, tripFrame_grade0_tripotentEmbed]

/-- Along the entire `Aˣ / H` homogeneous orbit of `tripFrame m`, the conjugated Nambu
embedding has zero `gradeP2` component (`H ∈ grade0` never collapses into `P₀ ∈ gradeP2`). -/
theorem conjugateFrame_gradeP2_tripotentEmbed
    (g : (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ)
    (Y : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (hY : Y ∈ Set.range (tripotentEmbed (m := m))) :
    (conjugateFrame g (tripFrame m)).gradeP2 (g • Y) = 0 := by
  rcases hY with ⟨Z, rfl⟩
  rw [conjugateFrame_gradeP2, tripFrame_gradeP2_tripotentEmbed]
  change (g : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) * 0 *
      (↑(g⁻¹) : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) = 0
  simp

end OrbitTripotentCompatibility

-- ============================================================================
-- Section 3: Unified Erlangen & Modular-Geometry Compatibility Theorem
-- ============================================================================

section UnifiedCompatibility

local instance instTripFrameConjSMul {A : Type*} [Ring A] :
    SMul Aˣ (TripotentFrame A) :=
  (TripotentFrameHomogeneousOrbit.conjugationAction (A := A)).toSMul

local instance instTripMatConjAction {m : Type*} [Fintype m] [DecidableEq m] :
    MulAction (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ
      (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :=
  InfoGeometry.Canonical.IdempotentOrbitContracts.unitConjugation

local instance instTripMatConjSMul {m : Type*} [Fintype m] [DecidableEq m] :
    SMul (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ
      (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) :=
  instTripMatConjAction.toSMul

/-- **Erlangen & Modular-Geometry Compatibility Bridge**:
Simultaneously certifies:
1. Homogeneous space transitivity of the `TripotentFrame` orbit `Aˣ / H` and
   orbit-equivariant `grade0` / `gradeP2` separation for the Nambu embedding;
2. Conjugation invariance of the Berezinian modular potential `-ln Ber(M)`;
3. Para-Kähler QGT / Amari potential / Souriau metriplectic synthesis;
4. KKS skewness + Jacobi, Onsager positivity, modular surprisal Casimir conservation,
   and `im(P_core)` confinement of the nuclear metriplectic flow. -/
theorem erlangen_modular_compatibility_bridge
    -- (1) Orbit & Nambu-Tripotent data
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (g_orb : (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ)
    (X_nambu : Matrix (Fin 2 × m) (Fin 2 × m) ℝ)
    -- (2) Berezinian data
    {n b : ℕ} {g_osp ginv_osp M_osp : OSpMat n b ℝ}
    (hg_osp : IsEvenSuperMat g_osp) (hginv_osp : IsEvenSuperMat ginv_osp)
    (hM_osp : IsEvenSuperMat M_osp)
    (h11 : g_osp.toBlocks₁₁ * ginv_osp.toBlocks₁₁ = 1)
    (h22 : g_osp.toBlocks₂₂ * ginv_osp.toBlocks₂₂ = 1)
    (Dinv DinvConj : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    -- (3) Para-Kähler / Amari / Souriau data
    {g_alg : Type*} [LieRing g_alg] [LieAlgebra ℝ g_alg]
    (metri : ParaKahlerMetriplecticSystem ℝ g_alg)
    (dH X_pk Y_pk : g_alg)
    {Θ V : Type*} [AddCommGroup V]
    (amari : DuallyFlatAmariSystem Θ V) (θ : Θ)
    -- (4) Nuclear im(P_core) metriplectic flow data
    {α : Type*} [Fintype α]
    (A A_D : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    {k_draz : ℕ} (hDrazin : IsDrazinInverse A A_D k_draz)
    (H_core : observables (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ))
    (L_raw : α → Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (K_flow : ℝ → Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)
    (t : ℝ)
    (hK_sa : IsSelfAdjoint (K_flow t))
    (hJK : Commute (J_phase : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ) (K_flow t)) :
    let F := tripFrame m
    let H_rep := tripotentEmbed X_nambu
    let J : Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ := J_phase
    let P_core := IsDrazinInverse.projection A A_D
    let Q_rad := IsDrazinInverse.complementaryProjection A A_D
    let L_core : α → Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ :=
      fun i => drazinCoreProject P_core (L_raw i)
    let field := gibbsMetriplecticField (K_flow t) (generator J (H_core : Matrix _ _ ℝ)) L_core
    -- (C1) Homogeneous orbit & orbit-equivariant 5-grading
    (InfoGeometry.Core.IsHomogeneousSpace
        (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ
        (MulAction.orbit (Matrix (Fin 2 × TripIdx m) (Fin 2 × TripIdx m) ℝ)ˣ F) ∧
      (conjugateFrame g_orb F).grade0 (g_orb • H_rep) = g_orb • H_rep ∧
      (conjugateFrame g_orb F).gradeP2 (g_orb • H_rep) = 0) ∧
    -- (C2) Berezinian modular potential conjugation invariance
    negLogBerezinian (g_osp * M_osp * ginv_osp) DinvConj = negLogBerezinian M_osp Dinv ∧
    -- (C3) Para-Kähler / Amari / Souriau synthesis
    ((amari.divergence θ θ = 0 ∧ amari.potential θ = Real.log (amari.logBridge.Q θ)) ∧
     (metri.souriauState.kksSymplecticForm dH dH = 0 ∧
      metri.metriplectic dH dH = metri.fisherMetric.cov dH dH) ∧
     (metri.paraDatum.paraBerryTwoForm Y_pk X_pk = -metri.paraDatum.paraBerryTwoForm X_pk Y_pk ∧
      (paraQGT metri.paraDatum X_pk Y_pk).re =
        metri.fisherMetric.cov X_pk (metri.fundamentalSymmetry Y_pk))) ∧
    -- (C4) Nuclear im(P_core) KKS + Onsager + modular surprisal + zero-leakage flow
    ((∀ X Y : observables J,
        gibbsSouriauForm (K_flow t) J J_phase_star X Y =
          -gibbsSouriauForm (K_flow t) J J_phase_star Y X) ∧
     (∀ X : observables J, 0 ≤ gibbsOnsagerForm (K_flow t) J L_core X X) ∧
     gibbsSouriauForm (K_flow t) J J_phase_star
       (surprisalObservable (K_flow t) J hK_sa hJK) H_core = 0 ∧
     (Q_rad * (P_core * field * P_core) = 0 ∧ (P_core * field * P_core) * Q_rad = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨orbit_isHomogeneousSpace (tripFrame m), ?_, ?_⟩
    · exact conjugateFrame_grade0_tripotentEmbed g_orb _ ⟨_, rfl⟩
    · exact conjugateFrame_gradeP2_tripotentEmbed g_orb _ ⟨_, rfl⟩
  · exact negLogBerezinian_body_conj hg_osp hginv_osp hM_osp h11 h22 Dinv DinvConj
  · refine ⟨⟨DuallyFlatAmariSystem.divergence_diagonal amari θ,
        DuallyFlatAmariSystem.potential_eq_log_Q amari θ⟩,
      ⟨ParaKahlerMetriplecticSystem.first_law_reversible_null metri dH,
        ParaKahlerMetriplecticSystem.metriplectic_diagonal_eq_fisher metri dH⟩,
      ParaKahlerMetriplecticSystem.paraBerry_skew metri X_pk Y_pk,
      ParaKahlerMetriplecticSystem.paraQGT_re_eq_fisher_fundamentalSymmetry metri X_pk Y_pk⟩
  · refine ⟨fun X Y => gibbsSouriauForm_skew (K_flow t) J_phase J_phase_star X Y,
      fun X => gibbsOnsagerForm_nonneg (K_flow t) J_phase _ hK_sa X,
      gibbsSouriauForm_surprisal (K_flow t) J_phase J_phase_star hK_sa hJK H_core, ?_⟩
    have hQP : IsDrazinInverse.complementaryProjection A A_D * IsDrazinInverse.projection A A_D = 0 :=
      IsDrazinInverse.complementaryProjection_mul_projection hDrazin
    have hPQ : IsDrazinInverse.projection A A_D * IsDrazinInverse.complementaryProjection A A_D = 0 :=
      IsDrazinInverse.projection_mul_complementaryProjection hDrazin
    constructor
    · simp only [← Matrix.mul_assoc, hQP, Matrix.zero_mul]
    · simp only [Matrix.mul_assoc, hPQ, Matrix.mul_zero]

end UnifiedCompatibility

#print axioms InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge.negLogBerezinian_body_conj
#print axioms InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge.conjugateFrame_grade0_tripotentEmbed
#print axioms InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge.erlangen_modular_compatibility_bridge

end InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge
