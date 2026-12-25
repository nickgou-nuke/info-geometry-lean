/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ChiralBag2SCColorBreaking
import InfoGeometry.Canonical.ChiralBagMeissnerBirefringence

/-!
# Chiral Bag / 2SC Gluon-Liquid Soliton Synthesis & Epistemic Boundary

Synthesizes the finite-dimensional Lie-algebraic symmetry breaking (`su(3)_c → su(2)_c`,
`3 + 5 = 8` gluon split, and non-Abelian `su(2)_c` self-interaction) with the spherical
cavity log-determinant Meissner boundary and Chern–Simons / `μ₅` chiral circular
birefringence into a single kernel-checked synthesis module.

## Overview

1. **4-Stage Acyclic Epistemic Poset (`ChiralBagEpistemicStage`)**:
   Orders the mathematical layers from kernel-closed algebraic and effective-dispersion
   theorems (`algebraicSU3To2SCColorBreaking ≺ cavityLogDetMeissnerBoundary ≺
   effectiveChernSimonsBirefringence`) up to the explicitly unformalized open physics debt
   (`nonPerturbativeQCDPathIntegralDebt`).
2. **Concrete Parameter Regimes (`ChiralBagSolitonParameters`)**:
   Provides constructive inhabitants `canonicalChiralBagSolitonParameters`
   (`mg = 1, kappa = 3, epsR = 1, epsT = 1`, unstable helical window) and
   `stabilizedChiralBagSolitonParameters` (`mg = 2, kappa = 1, epsR = 1, epsT = 1`,
   Meissner-stabilized regime), proving `chiral_bag_regime_strict_separation`.
3. **Unified R2 + R3 Synthesis (`chiral_bag_2sc_gluon_soliton_unified_theorem`)**:
   Combines the `3 + 5 = 8` diquark color-breaking decomposition, unbroken `su(2)_c`
   brackets, log-det cavity blow-up, normal flux expulsion, helicity eigenvalue splitting,
   distinct phase velocities, and exact instability/stabilization dichotomy.

## Epistemic Boundary

#### BUCKET 1: CLOSED FINITE & ANALYTIC THEOREMS
- All Lie-algebraic identities on `su (Fin 3)`, `StructureConstants.f 0 1 2 = 2`,
  the `3 + 5 = 8` stabilizer/broken partition, the `PosDefCone 3` determinant formula,
  `-Real.log det → +∞` asymptotics, `2 × 2` helicity eigenvalue algebra, and the
  epistemic poset acyclicity and closure-boundary theorems are kernel-checked in native
  Lean 4 / Mathlib.

#### BUCKET 2: CONDITIONAL EFFECTIVE-THEORY THEOREMS
- Normal flux expulsion (`radialNormalVec ⬝ᵥ B = 0`) holds under bounded cavity field
  energy in the anisotropic permeability tensor `cavityMetric epsR epsT` (`epsT > 0`).
- Chiral circular birefringence (`ω₊² - ω₋² = 2 κ k ≠ 0`), distinct phase velocities,
  and the helical-instability / Meissner-stabilization threshold (`κ² > 4 m_g²` vs.
  `κ² ≤ 4 m_g²`) hold under the effective Chern–Simons dispersion operator
  `dispersionMatrix k mg kappa` for explicit `ChiralBagSolitonParameters`.

#### BUCKET 3: OPEN CLOSURE DEBT
- Derivation of the effective parameters `(mg, kappa, epsR, epsT)`, bag radius, and
  2SC diquark gap magnitude from a full non-perturbative 4D QCD path integral is NOT
  formalized here and is explicitly tracked at `nonPerturbativeQCDPathIntegralDebt`
  (`isKernelClosed .nonPerturbativeQCDPathIntegralDebt = false`).
-/

noncomputable section

namespace InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis

open InfoGeometry.Algebra
open InfoGeometry.Algebra.GellMann
open InfoGeometry.Algebra.StructureConstants
open InfoGeometry.Physics.GellMannSU3
open InfoGeometry.Physics.QCDColorCARAnyonBridge
open InfoGeometry.Canonical.QutritGellMannCasimir
open InfoGeometry.Superalgebra.GurseyGunaydin1973_1974
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
open InfoGeometry.Canonical.ChiralBag2SCColorBreaking
open InfoGeometry.Canonical.ChiralBagMeissnerBirefringence
open scoped Matrix COct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ===========================================================================
    Section 1: 4-Stage Epistemic Boundary Poset
    =========================================================================== -/

/-- Four-stage epistemic poset separating kernel-closed algebraic and effective
dispersion theorems from the unformalized non-perturbative 4D QCD path integral. -/
inductive ChiralBagEpistemicStage : Type
  | algebraicSU3To2SCColorBreaking
  | cavityLogDetMeissnerBoundary
  | effectiveChernSimonsBirefringence
  | nonPerturbativeQCDPathIntegralDebt
  deriving DecidableEq, Repr

namespace ChiralBagEpistemicStage

/-- Topological rank embedding into `ℕ`. -/
def rank : ChiralBagEpistemicStage → ℕ
  | .algebraicSU3To2SCColorBreaking => 0
  | .cavityLogDetMeissnerBoundary => 1
  | .effectiveChernSimonsBirefringence => 2
  | .nonPerturbativeQCDPathIntegralDebt => 3

/-- `rank` is injective. -/
theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

instance instLinearOrderChiralBagEpistemicStage :
    LinearOrder ChiralBagEpistemicStage :=
  LinearOrder.lift' rank rank_injective

/-- Direct cover relation `s₁ ≺ s₂` in the 4-stage epistemic poset. -/
def causalEdge : ChiralBagEpistemicStage → ChiralBagEpistemicStage → Prop
  | a, b => rank b = rank a + 1

/-- Boolean predicate marking whether a stage is closed in the Lean kernel (`rank ≤ 2`)
versus explicitly open non-perturbative QCD path-integral debt (`rank = 3`). -/
def isKernelClosed : ChiralBagEpistemicStage → Bool
  | .algebraicSU3To2SCColorBreaking => true
  | .cavityLogDetMeissnerBoundary => true
  | .effectiveChernSimonsBirefringence => true
  | .nonPerturbativeQCDPathIntegralDebt => false

/-- Every direct causal edge strictly increases `rank`. -/
theorem causal_edge_strict_rank {a b : ChiralBagEpistemicStage}
    (h : causalEdge a b) : rank a < rank b := by
  unfold causalEdge at h
  omega

/-- Every transitive path of causal edges strictly increases `rank`. -/
theorem trans_gen_strict_rank {a b : ChiralBagEpistemicStage}
    (h : Relation.TransGen causalEdge a b) : rank a < rank b := by
  induction h with
  | single hab => exact causal_edge_strict_rank hab
  | tail _ hbc ih =>
      have hlt := causal_edge_strict_rank hbc
      omega

/-- **Poset Acyclicity Theorem**: `causalEdge` has no directed cycles. -/
theorem causal_edge_acyclic (a : ChiralBagEpistemicStage) :
    ¬ Relation.TransGen causalEdge a a := by
  intro h
  have hlt := trans_gen_strict_rank h
  exact Nat.lt_irrefl (rank a) hlt

/-- Complete 4-stage causal chain from algebraic 2SC breaking to open QCD debt. -/
theorem causal_edge_chain :
    causalEdge .algebraicSU3To2SCColorBreaking .cavityLogDetMeissnerBoundary ∧
    causalEdge .cavityLogDetMeissnerBoundary .effectiveChernSimonsBirefringence ∧
    causalEdge .effectiveChernSimonsBirefringence .nonPerturbativeQCDPathIntegralDebt := by
  unfold causalEdge
  decide

/-- The non-perturbative 4D QCD path-integral stage is explicitly not kernel-closed,
while the three algebraic/dispersion stages are kernel-closed. -/
theorem non_perturbative_path_integral_not_closed :
    isKernelClosed .nonPerturbativeQCDPathIntegralDebt = false ∧
    isKernelClosed .algebraicSU3To2SCColorBreaking = true ∧
    isKernelClosed .cavityLogDetMeissnerBoundary = true ∧
    isKernelClosed .effectiveChernSimonsBirefringence = true := by
  decide

end ChiralBagEpistemicStage

/-! ===========================================================================
    Section 2: Constructive Parameter Regimes & Strict Regime Separation
    =========================================================================== -/

/-- Effective physical parameters `(m_g, κ, ε_r, ε_t)` for a chiral-bag / 2SC
gluon-liquid soliton configuration. -/
structure ChiralBagSolitonParameters where
  /-- Effective gluon Meissner mass scale `m_g ≥ 0`. -/
  mg : ℝ
  /-- Effective Chern–Simons / chiral chemical potential coupling `κ ≠ 0`. -/
  kappa : ℝ
  /-- Radial cavity permeability `ε_r > 0`. -/
  epsR : ℝ
  /-- Tangential cavity permeability `ε_t > 0`. -/
  epsT : ℝ
  /-- Nonnegativity of the gluon mass scale. -/
  hmg : 0 ≤ mg
  /-- Non-vanishing chiral coupling guaranteeing birefringence. -/
  hκ : kappa ≠ 0
  /-- Positivity of radial permeability inside `PosDefCone 3`. -/
  hR : 0 < epsR
  /-- Positivity of tangential permeability inside `PosDefCone 3`. -/
  hT : 0 < epsT

/-- Canonical unstable-regime parameter witness (`m_g = 1, κ = 3, ε_r = 1, ε_t = 1`),
satisfying `κ² = 9 > 4 = 4 m_g²`. -/
def canonicalChiralBagSolitonParameters : ChiralBagSolitonParameters where
  mg := 1
  kappa := 3
  epsR := 1
  epsT := 1
  hmg := by norm_num
  hκ := by norm_num
  hR := by norm_num
  hT := by norm_num

/-- Canonical Meissner-stabilized parameter witness (`m_g = 2, κ = 1, ε_r = 1, ε_t = 1`),
satisfying `κ² = 1 ≤ 16 = 4 m_g²`. -/
def stabilizedChiralBagSolitonParameters : ChiralBagSolitonParameters where
  mg := 2
  kappa := 1
  epsR := 1
  epsT := 1
  hmg := by norm_num
  hκ := by norm_num
  hR := by norm_num
  hT := by norm_num

/-- **Strict Regime Separation Theorem**:
Across `canonicalChiralBagSolitonParameters` (`m_g = 1, κ = 3`) and
`stabilizedChiralBagSolitonParameters` (`m_g = 2, κ = 1`), the underlying algebraic
`su(3)_c → su(2)_c` (`3 + 5 = 8`) carrier and `PosDefCone 3` cavity determinant framework
remain invariant, while the dispersion spectrum strictly separates:
1. `canonicalChiralBagSolitonParameters` admits an unstable positive-wavevector mode
   `k > 0` with `omegaMinusSq < 0` (explicitly at `k = 3 / 2`, `omegaMinusSq = -5 / 4 < 0`);
2. `stabilizedChiralBagSolitonParameters` is globally stable (`0 ≤ omegaPlusSq` and
   `0 ≤ omegaMinusSq` for all `k : ℝ`). -/
theorem chiral_bag_regime_strict_separation :
    (∃ k : ℝ, 0 < k ∧
      omegaMinusSq k canonicalChiralBagSolitonParameters.mg
        canonicalChiralBagSolitonParameters.kappa < 0) ∧
    (∀ k : ℝ,
      0 ≤ omegaPlusSq k stabilizedChiralBagSolitonParameters.mg
        stabilizedChiralBagSolitonParameters.kappa ∧
      0 ≤ omegaMinusSq k stabilizedChiralBagSolitonParameters.mg
        stabilizedChiralBagSolitonParameters.kappa) ∧
    Module.finrank ℝ su2ColorStabilizer = 3 ∧
    unbrokenIndices.card + brokenIndices.card = Fintype.card (Fin 8) ∧
    (cavityPosDefCone canonicalChiralBagSolitonParameters.epsR
      canonicalChiralBagSolitonParameters.epsT
      canonicalChiralBagSolitonParameters.hR
      canonicalChiralBagSolitonParameters.hT).mat.det = 1 ∧
    (cavityPosDefCone stabilizedChiralBagSolitonParameters.epsR
      stabilizedChiralBagSolitonParameters.epsT
      stabilizedChiralBagSolitonParameters.hR
      stabilizedChiralBagSolitonParameters.hT).mat.det = 1 := by
  have hUnstab :
      ∃ k : ℝ, 0 < k ∧
        omegaMinusSq k canonicalChiralBagSolitonParameters.mg
          canonicalChiralBagSolitonParameters.kappa < 0 := by
    refine ⟨3 / 2, by norm_num, ?_⟩
    unfold canonicalChiralBagSolitonParameters omegaMinusSq omegaSq
    norm_num
  have hStab :
      ∀ k : ℝ,
        0 ≤ omegaPlusSq k stabilizedChiralBagSolitonParameters.mg
          stabilizedChiralBagSolitonParameters.kappa ∧
        0 ≤ omegaMinusSq k stabilizedChiralBagSolitonParameters.mg
          stabilizedChiralBagSolitonParameters.kappa := by
    intro k
    refine meissner_mass_stabilizes_chiral_instability k
      stabilizedChiralBagSolitonParameters.mg
      stabilizedChiralBagSolitonParameters.kappa ?_
    unfold stabilizedChiralBagSolitonParameters
    norm_num
  have hDetCan :
      (cavityPosDefCone canonicalChiralBagSolitonParameters.epsR
        canonicalChiralBagSolitonParameters.epsT
        canonicalChiralBagSolitonParameters.hR
        canonicalChiralBagSolitonParameters.hT).mat.det = 1 := by
    rw [cavity_pos_def_cone_det]
    unfold canonicalChiralBagSolitonParameters
    norm_num
  have hDetStab :
      (cavityPosDefCone stabilizedChiralBagSolitonParameters.epsR
        stabilizedChiralBagSolitonParameters.epsT
        stabilizedChiralBagSolitonParameters.hR
        stabilizedChiralBagSolitonParameters.hT).mat.det = 1 := by
    rw [cavity_pos_def_cone_det]
    unfold stabilizedChiralBagSolitonParameters
    norm_num
  exact ⟨hUnstab, hStab, su2_color_stabilizer_eq_span.2.2,
    two_sc_three_plus_five_split.2.2.1, hDetCan, hDetStab⟩

/-! ===========================================================================
    Section 3: Unified Chiral-Bag / 2SC Gluon-Liquid Soliton Theorem (R1–R3)
    =========================================================================== -/

/-- **Unified Chiral-Bag / 2SC Color-Superconducting Gluon-Liquid Soliton Theorem**:
Under explicit algebraic 2SC color-3 diquark breaking and effective cavity/dispersion
hypotheses `(p : ChiralBagSolitonParameters)`, nonzero wavevector `hk : k ≠ 0`, and
bounded cavity magnetic energy `hB`:
1. **Epistemic Boundary**: The 4-stage poset is acyclic with the three algebraic/dispersion
   stages kernel-closed and `nonPerturbativeQCDPathIntegralDebt` explicitly unclosed;
2. **2SC `su(3)_c → su(2)_c` Split (`3 + 5 = 8`)**: `diquarkAction T.val diquarkEps3 = 0`
   iff `T.val *ᵥ color3Vec = 0`, `unbrokenIndices` (`{0, 1, 2}`) spans the 3-dimensional
   stabilizer `su2ColorStabilizer`, `brokenIndices` (`{3, 4, 5, 6, 7}`) carries nonzero
   Gramian weights summing to the `16 / 3` Casimir entry, and `COct.u1 * COct.u2 = COct.u3Star`;
3. **Unbroken Non-Abelian Self-Interaction**: `⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 ≠ 0`
   and `StructureConstants.f 0 1 2 = 2 ≠ 0` (bridged to `gl1 * gl2 - gl2 * gl1`);
4. **Spherical Cavity Log-Det Meissner Boundary & Flux Expulsion**: `cavityPosDefCone` has
   determinant `p.epsR * p.epsT ^ 2`, the log-det barrier diverges to `+∞` as `epsR → 0+`,
   bounded cavity energy forces `radialNormalVec ⬝ᵥ B = 0` and `tangentialFluxProj *ᵥ B = B`,
   and `normalFluxProj` embeds into the Peirce vortex-mass / `invS` parity cut;
5. **Chiral Circular Birefringence & Instability/Stabilization Dichotomy**:
   `dispersionMatrix k p.mg p.kappa` has exact helicity eigenvalues `omegaPlusSq` and
   `omegaMinusSq`, strict splitting `2 * p.kappa * k ≠ 0`, distinct squared phase velocities,
   and obeys the exact threshold dichotomy between the unstable helical window
   (`p.kappa ^ 2 > 4 * p.mg ^ 2`) and global Meissner stabilization
   (`p.kappa ^ 2 ≤ 4 * p.mg ^ 2`). -/
theorem chiral_bag_2sc_gluon_soliton_unified_theorem
    (p : ChiralBagSolitonParameters) (k : ℝ) (hk : k ≠ 0)
    (B : Fin 3 → ℝ) (hB : ∃ M : ℝ, ∀ epsR > 0, cavityFieldEnergy epsR p.epsT B ≤ M) :
    -- (1) Epistemic poset & open QCD path-integral boundary
    ((∀ s : ChiralBagEpistemicStage,
        ¬ Relation.TransGen ChiralBagEpistemicStage.causalEdge s s) ∧
      ChiralBagEpistemicStage.isKernelClosed .nonPerturbativeQCDPathIntegralDebt = false) ∧
    -- (2) R2.1: 2SC 3 + 5 = 8 color breaking & gluon mass spectrum
    ((∀ a : Fin 8,
        (diquarkAction (gellMann a).val diquarkEps3 = 0 ↔ a ∈ unbrokenIndices) ∧
        (diquarkAction (gellMann a).val diquarkEps3 ≠ 0 ↔ a ∈ brokenIndices)) ∧
      Module.finrank ℝ su2ColorStabilizer = 3 ∧
      unbrokenIndices.card = 3 ∧
      brokenIndices.card = 5 ∧
      unbrokenIndices.card + brokenIndices.card = Fintype.card (Fin 8) ∧
      (∑ a : Fin 8, gluonMassSqEntry a a) = (16 / 3 : ℝ) ∧
      COct.u1 * COct.u2 = COct.u3Star) ∧
    -- (3) R2.2: Non-Abelian su(2)_c gluon self-interaction
    (⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 ∧
      ⁅gellMann1, gellMann2⁆ ≠ 0 ∧
      StructureConstants.f 0 1 2 = 2 ∧
      StructureConstants.f 0 1 2 ≠ 0 ∧
      gl1 * gl2 - gl2 * gl1 = (2 * Complex.I) • gl3) ∧
    -- (4) R3.1: Spherical cavity log-det barrier & normal flux expulsion
    ((cavityPosDefCone p.epsR p.epsT p.hR p.hT).mat.det = p.epsR * p.epsT ^ 2 ∧
      Filter.Tendsto (fun epsR : ℝ => -Real.log (epsR * p.epsT ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      (radialNormalVec ⬝ᵥ B = 0 ∧ B 0 = 0 ∧ tangentialFluxProj.mulVec B = B) ∧
      invS normalFluxProj * invS normalFluxProj = 1) ∧
    -- (5) R3.2: Chiral circular birefringence & instability/Meissner dichotomy
    ((dispersionMatrix k p.mg p.kappa *ᵥ helicityVec 1 =
        (omegaPlusSq k p.mg p.kappa : ℂ) • helicityVec 1 ∧
      dispersionMatrix k p.mg p.kappa *ᵥ helicityVec (-1) =
        (omegaMinusSq k p.mg p.kappa : ℂ) • helicityVec (-1)) ∧
      (dispersionMatrix k p.mg p.kappa).det =
        ((omegaPlusSq k p.mg p.kappa * omegaMinusSq k p.mg p.kappa : ℝ) : ℂ) ∧
      omegaPlusSq k p.mg p.kappa - omegaMinusSq k p.mg p.kappa = 2 * p.kappa * k ∧
      omegaPlusSq k p.mg p.kappa ≠ omegaMinusSq k p.mg p.kappa ∧
      phaseVelSq (omegaPlusSq k p.mg p.kappa) k ≠
        phaseVelSq (omegaMinusSq k p.mg p.kappa) k ∧
      (p.kappa ^ 2 > 4 * p.mg ^ 2 →
        (∃ k0 : ℝ, omegaMinusSq k0 p.mg p.kappa < 0) ∧
        (omegaMinusSq k p.mg p.kappa < 0 ↔
          (p.kappa - Real.sqrt (p.kappa ^ 2 - 4 * p.mg ^ 2)) / 2 < k ∧
            k < (p.kappa + Real.sqrt (p.kappa ^ 2 - 4 * p.mg ^ 2)) / 2)) ∧
      (p.kappa ^ 2 ≤ 4 * p.mg ^ 2 →
        0 ≤ omegaPlusSq k p.mg p.kappa ∧ 0 ≤ omegaMinusSq k p.mg p.kappa)) := by
  have hSplit := two_sc_three_plus_five_split
  have hComm := su2_unbroken_commutator_witness
  have hFlux := normal_flux_expulsion_from_bounded_energy p.epsT p.hT B hB
  have hPeirce := chiral_bag_peirce_vortex_cut
  have hEig := dispersion_matrix_helicity_eigenvalues k p.mg p.kappa
  have hBiref := birefringent_splitting_ne_zero k p.mg p.kappa hk p.hκ
  have hVel := distinct_phase_velocities_sq k p.mg p.kappa hk p.hκ
  refine ⟨⟨ChiralBagEpistemicStage.causal_edge_acyclic,
      ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed.1⟩,
    ⟨fun a => ⟨(gell_mann_annihilates_diquark_iff a).1, gell_mann_breaks_diquark_iff a⟩,
      su2_color_stabilizer_eq_span.2.2, hSplit.1, hSplit.2.1, hSplit.2.2.1,
      gluon_mass_sq_trace_eq_casimir.1, COct.split_cross_products.1⟩,
    ⟨hComm.1, hComm.2.1, hComm.2.2.1, hComm.2.2.2.1, hComm.2.2.2.2.2.2⟩,
    ⟨cavity_pos_def_cone_det p.epsR p.epsT p.hR p.hT,
      cavity_barrier_blowup_as_normal_permeability_zero p.epsT p.hT,
      hFlux, hPeirce.2.2.1⟩,
    ⟨hEig, dispersion_matrix_det_eq_prod k p.mg p.kappa,
      birefringent_splitting_eq k p.mg p.kappa, hBiref.2, hVel.2,
      fun hdisc => ⟨⟨p.kappa / 2, by
        unfold omegaMinusSq omegaSq
        linarith [hdisc]⟩,
        helical_instability_window_massive k p.mg p.kappa hdisc⟩,
      fun hstab => meissner_mass_stabilizes_chiral_instability k p.mg p.kappa hstab⟩⟩

end InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis

end noncomputable section
