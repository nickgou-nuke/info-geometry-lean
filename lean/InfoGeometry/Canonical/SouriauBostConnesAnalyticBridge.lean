/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.SouriauBostConnesTransition
import InfoGeometry.Canonical.SouriauBostConnesAnalytic
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
import InfoGeometry.Canonical.CantorProjectiveLimitCategoricalIsoTopCat
import InfoGeometry.Canonical.FilteredDirectInverseColimit
import InfoGeometry.Canonical.FilteredDirectInverseDualLimitBridge
import InfoGeometry.Canonical.FilteredDirectInverseColimitReadback
import InfoGeometry.Canonical.AnalyticLimit
import InfoGeometry.Canonical.TensorTowerColimit
import InfoGeometry.Canonical.ErlangenColimitResolution
import InfoGeometry.Algebra.BostConnesAnalytic
import InfoGeometry.Categorical.FibonacciBraidedCategory

/-!
# Souriau–Bost–Connes Categorical Dual-Limit & Eightfold Closure Bridge

Promotes the native categorical inductive-colimit / projective-limit UHF tower
(`uhfDiagDirectSystem`, `finiteZeroTempState_isDualInverseFamily`,
`souriau_bost_connes_analytic_categorical_and_euler_product_synthesis`,
`cuntzPrefixToFibCat`, `souriau_bost_connes_complete_eightfold_closure_synthesis`)
into active `lean/` without modifying the staged `SouriauBostConnesAnalytic` surface.
-/

noncomputable section

namespace InfoGeometry.Canonical.SouriauBostConnesAnalytic

open CategoryTheory CategoryTheory.Limits
open FilteredColimit FilteredColimit.InductiveCocone FilteredColimit.Native
open FilteredColimit.DualLimitBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.SouriauBostConnesTransition
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
open InfoGeometry.Canonical.CantorProjectiveLimitCategoricalIsoTopCat
open InfoGeometry.Canonical.AnalyticLimit
open InfoGeometry.Arithmetic.PrimeBitWittenIndex

/-- Iterated prefix restriction map `BitWord n → BitWord m` for `m ≤ n`. -/
def bitWordPrefixLe {m n : ℕ} (hmn : m ≤ n) (w : BitWord n) : BitWord m :=
  fun i => w (Fin.castLE hmn i)

@[simp] theorem bitWordPrefixLe_refl (n : ℕ) (w : BitWord n) :
    bitWordPrefixLe (le_refl n) w = w := by
  funext i
  rfl

@[simp] theorem bitWordPrefixLe_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (w : BitWord k) :
    bitWordPrefixLe hmn (bitWordPrefixLe hnk w) = bitWordPrefixLe (le_trans hmn hnk) w := by
  funext i
  rfl

@[simp] theorem bitWordPrefixLe_finiteVacuumWord {m n : ℕ} (hmn : m ≤ n) :
    bitWordPrefixLe hmn (finiteVacuumWord n) = finiteVacuumWord m := by
  funext i
  rfl

/-- Pullback linear embedding `DiagAlg m →ₗ[ℂ] DiagAlg n` for `m ≤ n`. -/
def diagEmbedLe {m n : ℕ} (hmn : m ≤ n) : DiagAlg m →ₗ[ℂ] DiagAlg n where
  toFun f := f ∘ bitWordPrefixLe hmn
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Native `DirectInductiveSystem ℂ ℕ DiagAlg` for the UHF diagonal algebra tower. -/
def uhfDiagDirectSystem : DirectInductiveSystem ℂ ℕ DiagAlg :=
  DirectInductiveSystem.mk
    (fun hmn => diagEmbedLe hmn)
    (fun _ => by
      ext f w
      rfl)
    (fun _ _ => by
      ext f w
      rfl)

/-- `finiteZeroTempState` is a compatible inverse family in the contravariant dual system of
`uhfDiagDirectSystem`. -/
theorem finiteZeroTempState_isDualInverseFamily :
    IsDualInverseFamily (sys := uhfDiagDirectSystem) finiteZeroTempState := by
  intro m n hmn
  refine LinearMap.ext (fun f => ?_)
  change finiteZeroTempState n (f ∘ bitWordPrefixLe hmn) = finiteZeroTempState m f
  dsimp [finiteZeroTempState]
  rw [bitWordPrefixLe_finiteVacuumWord hmn]

/-- **Theorem (`souriau_bost_connes_analytic_categorical_and_euler_product_synthesis`)**:
1. **TopCat Projective Limit Vacuum Projection**: Projecting `cantorVacuumBoundary` through the
   categorical `TopCat` limit isomorphism `prefixBoundaryLimitIso` to stage `n` yields `finiteVacuumWord n`,
2. **Projective Dual Limit = Inductive Colimit = Cylinder Vacuum Readout**: Both the projective
   dual limit lift `dualInverseFamilyToProjectiveLimit` and the inductive colimit descent
   `dualInverseFamilyColimitMap` of `finiteZeroTempState` evaluate on any stage observable
   `f : DiagAlg n` to `colimitZeroTempState n f = finiteZeroTempState n f`,
3. **Bost–Connes Infinite Euler Product & Möbius Cutoff Identity**: For every finite prime register
   `P : PrimeRegister` and inverse temperature `1 < β`, `finiteMobiusInverseZeta P β = finiteInverseZeta P β`,
   `infinitePrimeEulerProduct β = riemannZeta (β : ℂ)`, and
   `infiniteInverseZeta β = (riemannZeta (β : ℂ))⁻¹`. -/
theorem souriau_bost_connes_analytic_categorical_and_euler_product_synthesis
    (n : ℕ) (f : DiagAlg n) (P : PrimeRegister) {β : ℝ} (hβ : 1 < β) :
    (prefixBoundaryLimitIso.hom ≫ limit.π prefixDiagram (Opposite.op n)).hom
        cantorVacuumBoundary = finiteVacuumWord n ∧
    dualInverseFamilyToProjectiveLimitStageFunctional (sys := uhfDiagDirectSystem)
        finiteZeroTempState finiteZeroTempState_isDualInverseFamily n f =
      colimitZeroTempState n f ∧
    (dualInverseFamilyColimitMap (sys := uhfDiagDirectSystem)
        finiteZeroTempState finiteZeroTempState_isDualInverseFamily).hom
        ((colimit.ι (moduleDiagram uhfDiagDirectSystem) n).hom f) =
      colimitZeroTempState n f ∧
    finiteMobiusInverseZeta P β = finiteInverseZeta P β ∧
    infinitePrimeEulerProduct β = riemannZeta (β : ℂ) ∧
    infiniteInverseZeta β = (riemannZeta (β : ℂ))⁻¹ := by
  have htop :
      (prefixBoundaryLimitIso.hom ≫ limit.π prefixDiagram (Opposite.op n)).hom
        cantorVacuumBoundary = finiteVacuumWord n := by
    rw [prefixBoundaryLimitIso_hom_comp n]
    funext i
    rfl
  have hproj :
      dualInverseFamilyToProjectiveLimitStageFunctional (sys := uhfDiagDirectSystem)
          finiteZeroTempState finiteZeroTempState_isDualInverseFamily n f =
        colimitZeroTempState n f := by
    rw [dualInverseFamilyToProjectiveLimit_stage
      (sys := uhfDiagDirectSystem) finiteZeroTempState finiteZeroTempState_isDualInverseFamily n f]
    exact (phase_space_shattering_to_cantor_boundary n f).symm
  have hcolim :
      (dualInverseFamilyColimitMap (sys := uhfDiagDirectSystem)
          finiteZeroTempState finiteZeroTempState_isDualInverseFamily).hom
          ((colimit.ι (moduleDiagram uhfDiagDirectSystem) n).hom f) =
        colimitZeroTempState n f := by
    rw [dualInverseFamilyColimitMap_stage
      (sys := uhfDiagDirectSystem) finiteZeroTempState finiteZeroTempState_isDualInverseFamily n f]
    exact (phase_space_shattering_to_cantor_boundary n f).symm
  exact ⟨htop, hproj, hcolim,
         finiteMobiusInverseZeta_eq_finiteInverseZeta P β,
         infinitePrimeEulerProduct_eq_riemannZeta hβ,
         infiniteInverseZeta_eq_inverse_riemannZeta hβ⟩

open InfoGeometry.Algebra.BostConnesAnalytic
open InfoGeometry.Categorical.FibonacciFusionCategoryData
open InfoGeometry.Categorical.FibonacciHomSpace
open InfoGeometry.Categorical.FibonacciBraidedCategory
open InfoGeometry.Canonical.ConcreteHilbertCommutation

/-- **Finite Primon Partition Ground-State Freezing (`finite_primon_partition_tendsto_one_atTop`)**:
For any finite prime cutoff `bulk : BulkState`, as $\beta \to \infty$, each prime Boltzmann factor
`p^{-β}` tends to `0`, so the finite Euler product `∏ p ∈ bulk.primes, (1 - (p : ℝ) ^ (-β))⁻¹`
converges to the frozen ground-state vacuum partition `1`. -/
theorem finite_primon_partition_tendsto_one_atTop (bulk : BulkState) :
    Filter.Tendsto
      (fun β : ℝ => ∏ p ∈ bulk.primes, (1 - (p : ℝ) ^ (-β))⁻¹)
      Filter.atTop (nhds 1) := by
  have hprod :
      Filter.Tendsto
        (fun β : ℝ => ∏ p ∈ bulk.primes, (1 - (p : ℝ) ^ (-β))⁻¹)
        Filter.atTop (nhds (∏ _p ∈ bulk.primes, (1 : ℝ))) := by
    refine tendsto_finsetProd bulk.primes ?_
    intro p hp
    have hp1 : 1 < p := (bulk.prime_mem p hp).one_lt
    have h0 : Filter.Tendsto (fun β : ℝ => (p : ℝ) ^ (-β)) Filter.atTop (nhds 0) :=
      boltzmann_factor_tendsto_zero p hp1
    have hsub : Filter.Tendsto (fun β : ℝ => 1 - (p : ℝ) ^ (-β)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    simpa using hsub.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simpa using hprod

/-- Number of excited (`true`) bits in a stage-`n` binary cylinder prefix `w : BitWord n`. -/
def excitedBitCount (n : ℕ) (w : BitWord n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => w i = true)).card

@[simp] theorem excitedBitCount_finiteVacuumWord (n : ℕ) :
    excitedBitCount n (finiteVacuumWord n) = 0 := by
  simp [excitedBitCount, finiteVacuumWord]

/-- Stage-`n` Cuntz cylinder prefix readout into the skeletal Fibonacci fusion category `FibCat`,
assigning 1 copy of the vacuum object `𝟙` plus `excitedBitCount n w` copies of the Fibonacci anyon `τ`. -/
noncomputable def cuntzPrefixToFibCat (n : ℕ) (w : BitWord n) : FibCat :=
  Finsupp.single FibSimple.unit 1 +
    Finsupp.single FibSimple.tau (excitedBitCount n w)

/-- On the stage-`n` all-zero vacuum word `finiteVacuumWord n`, `cuntzPrefixToFibCat` evaluates
identically to the monoidal unit `fibTensorUnit` of the Fibonacci fusion category, and commutes
with all prefix restrictions `bitWordPrefixLe hmn` and the Cantor boundary projection
`boundaryPrefix n cantorVacuumBoundary`. -/
theorem cuntzPrefixToFibCat_vacuum_eq_fibTensorUnit
    {m n : ℕ} (hmn : m ≤ n) :
    cuntzPrefixToFibCat n (finiteVacuumWord n) = fibTensorUnit ∧
    cuntzPrefixToFibCat m (bitWordPrefixLe hmn (finiteVacuumWord n)) = fibTensorUnit ∧
    cuntzPrefixToFibCat n (boundaryPrefix n cantorVacuumBoundary) = fibTensorUnit := by
  have hvac : ∀ k : ℕ, cuntzPrefixToFibCat k (finiteVacuumWord k) = fibTensorUnit := by
    intro k
    simp [cuntzPrefixToFibCat, fibTensorUnit]
  have hbound : boundaryPrefix n cantorVacuumBoundary = finiteVacuumWord n := by
    funext i
    rfl
  exact ⟨hvac n, by rw [bitWordPrefixLe_finiteVacuumWord hmn]; exact hvac m,
    by rw [hbound]; exact hvac n⟩

/-- **Complete 8-Pillar Souriau–Bost–Connes Analytic, Categorical, & Colimit Closure Synthesis
(`souriau_bost_connes_complete_eightfold_closure_synthesis`)**: -/
theorem souriau_bost_connes_complete_eightfold_closure_synthesis
    {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (bulk : BulkState)
    {m n : ℕ} (hmn : m ≤ n) (f : DiagAlg n) (P : PrimeRegister) {β : ℝ} (hβ : 1 < β)
    (k : ℕ) (primes : Fin k → ℕ) (hpos : ∀ j, 0 < primes j)
    (hmono : ∀ j₁ j₂, j₁.val < j₂.val → primes j₁ < primes j₂) (i : Fin k) :
    (infinitePrimeEulerProduct β = riemannZeta (β : ℂ) ∧
     infiniteInverseZeta β = (riemannZeta (β : ℂ))⁻¹ ∧
     finiteMobiusInverseZeta P β = finiteInverseZeta P β) ∧
    ((S_left_lp_clm (E := E)).comp (K_lp_clm (E := E)) =
       (K_lp_clm (E := E)).comp (S_left_lp_clm (E := E))) ∧
    (Filter.Tendsto (fun β' : ℝ => realKMSWeight k primes β' i)
       Filter.atTop (nhds (if i.val = 0 then 1 else 0)) ∧
     Filter.Tendsto
       (fun β' : ℝ => ∏ p ∈ bulk.primes, (1 - (p : ℝ) ^ (-β'))⁻¹)
       Filter.atTop (nhds 1)) ∧
    ((prefixBoundaryLimitIso.hom ≫ limit.π prefixDiagram (Opposite.op n)).hom
       cantorVacuumBoundary = finiteVacuumWord n ∧
     dualInverseFamilyToProjectiveLimitStageFunctional (sys := uhfDiagDirectSystem)
         finiteZeroTempState finiteZeroTempState_isDualInverseFamily n f =
       colimitZeroTempState n f ∧
     (dualInverseFamilyColimitMap (sys := uhfDiagDirectSystem)
         finiteZeroTempState finiteZeroTempState_isDualInverseFamily).hom
         ((colimit.ι (moduleDiagram uhfDiagDirectSystem) n).hom f) =
       colimitZeroTempState n f) ∧
    (cuntzPrefixToFibCat n (finiteVacuumWord n) = fibTensorUnit ∧
     cuntzPrefixToFibCat m (bitWordPrefixLe hmn (finiteVacuumWord n)) = fibTensorUnit ∧
     cuntzPrefixToFibCat n (boundaryPrefix n cantorVacuumBoundary) = fibTensorUnit) ∧
    VerifiedTransitionMatrix bulk := by
  have hSynth := souriau_bost_connes_analytic_categorical_and_euler_product_synthesis n f P hβ
  exact ⟨⟨hSynth.2.2.2.2.1, hSynth.2.2.2.2.2, hSynth.2.2.2.1⟩,
    S_left_lp_clm_commutes_K_lp_clm (E := E),
    ⟨ground_state_limit k primes hpos hmono i,
     finite_primon_partition_tendsto_one_atTop bulk⟩,
    ⟨hSynth.1, hSynth.2.1, hSynth.2.2.1⟩,
    cuntzPrefixToFibCat_vacuum_eq_fibTensorUnit hmn,
    verifiedTransitionMatrix bulk⟩

end InfoGeometry.Canonical.SouriauBostConnesAnalytic
