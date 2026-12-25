/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Thermo.RealPhaseSouriauMetriplectic
import InfoGeometry.Canonical.SouriauKKSForm

/-!
# Functor `FiveGraded → SouriauParaQGT` and Momentum-Map / Para-QGT Compatibility

This module constructs the categorical bridge from realized 5-graded superalgebras
carrying Gibbs/phase data (`FiveGradedGibbsObj`) to the Souriau Para-Kähler QGT
category (`SouriauParaQGTObj`):

1. **`SouriauParaQGTObj` & `SouriauParaQGTHom`**:
   Objects bundle a finite index type `ι` (`[Fintype ι] [DecidableEq ι] [Nonempty ι]`),
   Gibbs exponent `K` (`IsSelfAdjoint K`), internal phase `J` (`star J = -J`,
   `Commute J K`), dissipation channels `L : α → Matrix ι ι ℝ`, together with the
   induced `gibbsFlowParaKahler K J hJ L`, `noetherDual (density K)`, and
   `modularSurprisal K (massieu K)`.
   Morphisms are unital, trace-preserving, star-preserving algebra equivalences
   `φ : Matrix ι₁ ι₁ ℝ ≃ₐ[ℝ] Matrix ι₂ ι₂ ℝ` mapping `K₁ ↦ K₂`, `J₁ ↦ J₂`, and
   preserving `gibbsOnsagerForm`; preservation of `partition`, `massieu`, `density`,
   `modularSurprisal`, `gibbsSouriauForm`, and `paraQGT` is derived from `NormedSpace.map_exp`.

2. **`FiveGradedGibbsObj` & `fiveGradedToSouriauParaQGT`**:
   `FiveGradedGibbsObj` couples a `FiveGradedObj ℝ` with a `ThreeSectorRealization`
   in `GLThreeSector pPlus pZero pMinus ℝ` and a Gibbs/phase datum `(K, J, L)` whose
   generators lie in the realized image of `graded.sub`. Morphisms combine
   `FiveGradedHom` with a compatible unital trace-preserving intertwiner on the
   ambient three-sector matrix algebra, yielding the functor
   `fiveGradedToSouriauParaQGT : FiveGradedGibbsObj ⥤ SouriauParaQGTObj`.

3. **Naturality, Vanishing, and Supertrace Split Theorems**:
   - `momentumMap_pullback_naturality`
   - `modularSurprisal_paraQGT_vanishing`
   - `supertrace_g0_vs_gp2_split_compat`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge

open CategoryTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.Algebra
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo
open InfoGeometry.Thermo.RealMatrixGibbs

/-! ## Section 1: Observable Transport & Category `SouriauParaQGTObj` -/

section ObservableTransport

/-- Transport of phase observables `observables J₁ →ₗ[ℝ] observables J₂` along a
star-preserving algebra equivalence `φ` mapping `J₁ ↦ J₂`. -/
def mapObservable
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {J₁ : Matrix ι₁ ι₁ ℝ} {J₂ : Matrix ι₂ ι₂ ℝ}
    (φ : Matrix ι₁ ι₁ ℝ ≃ₐ[ℝ] Matrix ι₂ ι₂ ℝ)
    (hstar : ∀ A : Matrix ι₁ ι₁ ℝ, φ (star A) = star (φ A))
    (hJ : φ J₁ = J₂) :
    observables J₁ →ₗ[ℝ] observables J₂ where
  toFun A :=
    ⟨φ (A : Matrix ι₁ ι₁ ℝ),
      (mem_observables_iff J₂ _).mpr
        ⟨by
          rw [← hstar, ((mem_observables_iff J₁ _).mp A.2).1],
         by
          have hcomm : Commute J₁ (A : Matrix ι₁ ι₁ ℝ) :=
            ((mem_observables_iff J₁ _).mp A.2).2
          rw [← hJ]
          exact hcomm.map φ⟩⟩
  map_add' A B := by
    apply Subtype.ext
    exact φ.map_add _ _
  map_smul' r A := by
    apply Subtype.ext
    exact map_smul φ r _

@[simp]
lemma mapObservable_coe
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {J₁ : Matrix ι₁ ι₁ ℝ} {J₂ : Matrix ι₂ ι₂ ℝ}
    (φ : Matrix ι₁ ι₁ ℝ ≃ₐ[ℝ] Matrix ι₂ ι₂ ℝ)
    (hstar : ∀ A : Matrix ι₁ ι₁ ℝ, φ (star A) = star (φ A))
    (hJ : φ J₁ = J₂) (A : observables J₁) :
    ((mapObservable φ hstar hJ A : observables J₂) : Matrix ι₂ ι₂ ℝ) =
      φ (A : Matrix ι₁ ι₁ ℝ) := rfl

lemma mapObservable_phaseBracket
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {J₁ : Matrix ι₁ ι₁ ℝ} {J₂ : Matrix ι₂ ι₂ ℝ}
    (φ : Matrix ι₁ ι₁ ℝ ≃ₐ[ℝ] Matrix ι₂ ι₂ ℝ)
    (hstar : ∀ A : Matrix ι₁ ι₁ ℝ, φ (star A) = star (φ A))
    (hJ : φ J₁ = J₂) (A B : observables J₁) :
    φ (phaseBracket J₁ (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₁ ℝ)) =
      phaseBracket J₂
        ((mapObservable φ hstar hJ A : observables J₂) : Matrix ι₂ ι₂ ℝ)
        ((mapObservable φ hstar hJ B : observables J₂) : Matrix ι₂ ι₂ ℝ) := by
  simp only [phaseBracket, mapObservable_coe, map_neg, map_mul, map_sub, hJ]

lemma mapObservable_surprisal
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {K₁ J₁ : Matrix ι₁ ι₁ ℝ} {K₂ J₂ : Matrix ι₂ ι₂ ℝ}
    (hK₁ : IsSelfAdjoint K₁) (hJK₁ : Commute J₁ K₁)
    (hK₂ : IsSelfAdjoint K₂) (hJK₂ : Commute J₂ K₂)
    (φ : Matrix ι₁ ι₁ ℝ ≃ₐ[ℝ] Matrix ι₂ ι₂ ℝ)
    (hstar : ∀ A : Matrix ι₁ ι₁ ℝ, φ (star A) = star (φ A))
    (hK : φ K₁ = K₂) (hJ : φ J₁ = J₂)
    (hmass : RealMatrixGibbs.massieu K₂ = RealMatrixGibbs.massieu K₁) :
    mapObservable φ hstar hJ (surprisalObservable K₁ J₁ hK₁ hJK₁) =
      surprisalObservable K₂ J₂ hK₂ hJK₂ := by
  apply Subtype.ext
  rw [mapObservable_coe, surprisalObservable_val, surprisalObservable_val,
    surprisal_eq_massieu_smul_one_sub K₁ hK₁,
    surprisal_eq_massieu_smul_one_sub K₂ hK₂,
    map_sub, map_smul, map_one, hK, hmass]

end ObservableTransport

/-- Object of the real Souriau Para-Kähler QGT category, bundling the finite-dimensional
matrix carrier `Matrix ι ι ℝ`, Gibbs exponent `K`, internal phase `J`, dissipation channels `L`,
and the induced `gibbsFlowParaKahler`, `noetherDual (density K)`, and
`modularSurprisal K (massieu K)`. -/
structure SouriauParaQGTObj where
  ι : Type
  [fintypeIdx : Fintype ι]
  [decEqIdx : DecidableEq ι]
  [nonemptyIdx : Nonempty ι]
  K : Matrix ι ι ℝ
  hK : IsSelfAdjoint K
  J : Matrix ι ι ℝ
  hJ : star J = -J
  hJK : Commute J K
  α : Type
  [fintypeChan : Fintype α]
  L : α → Matrix ι ι ℝ

attribute [instance] SouriauParaQGTObj.fintypeIdx SouriauParaQGTObj.decEqIdx
  SouriauParaQGTObj.nonemptyIdx SouriauParaQGTObj.fintypeChan

namespace SouriauParaQGTObj

/-- The induced Para-Kähler datum `gibbsFlowParaKahler K J hJ L`. -/
def paraDatum (X : SouriauParaQGTObj) :
    ParaKahlerDatum ℝ (observables X.J × observables X.J) :=
  gibbsFlowParaKahler X.K X.J X.hJ X.L

/-- The induced Souriau Noether dual functional `noetherDual (density K)`. -/
def noetherFunctional (X : SouriauParaQGTObj) : Matrix X.ι X.ι ℝ →ₗ[ℝ] ℝ :=
  noetherDual (RealMatrixGibbs.density X.K)

/-- The induced modular surprisal `modularSurprisal K (massieu K)`. -/
def modSurprisal (X : SouriauParaQGTObj) : Matrix X.ι X.ι ℝ :=
  modularSurprisal X.K (RealMatrixGibbs.massieu X.K)

end SouriauParaQGTObj

/-- Unital, trace-preserving, star-preserving algebra equivalence between two
`SouriauParaQGTObj` carriers intertwining `K`, `J`, and `gibbsOnsagerForm`. -/
structure SouriauParaQGTHom (X₁ X₂ : SouriauParaQGTObj) where
  toAlgEquiv : Matrix X₁.ι X₁.ι ℝ ≃ₐ[ℝ] Matrix X₂.ι X₂.ι ℝ
  map_trace : ∀ A : Matrix X₁.ι X₁.ι ℝ, Matrix.trace (toAlgEquiv A) = Matrix.trace A
  map_star : ∀ A : Matrix X₁.ι X₁.ι ℝ, toAlgEquiv (star A) = star (toAlgEquiv A)
  map_K : toAlgEquiv X₁.K = X₂.K
  map_J : toAlgEquiv X₁.J = X₂.J
  map_onsager : ∀ A B : observables X₁.J,
    gibbsOnsagerForm X₂.K X₂.J X₂.L
      (mapObservable toAlgEquiv map_star map_J A)
      (mapObservable toAlgEquiv map_star map_J B) =
    gibbsOnsagerForm X₁.K X₁.J X₁.L A B

namespace SouriauParaQGTHom

@[ext]
theorem ext {X₁ X₂ : SouriauParaQGTObj} {f g : SouriauParaQGTHom X₁ X₂}
    (h : f.toAlgEquiv = g.toAlgEquiv) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Mapped observable linear map induced by `f : SouriauParaQGTHom X₁ X₂`. -/
def mapObs {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂) :
    observables X₁.J →ₗ[ℝ] observables X₂.J :=
  mapObservable f.toAlgEquiv f.map_star f.map_J

@[simp]
lemma mapObs_coe {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂)
    (A : observables X₁.J) :
    ((f.mapObs A : observables X₂.J) : Matrix X₂.ι X₂.ι ℝ) =
      f.toAlgEquiv (A : Matrix X₁.ι X₁.ι ℝ) := rfl

/-- Any `SouriauParaQGTHom` commutes with `NormedSpace.exp` by finite-dimensional continuity. -/
theorem map_exp {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂)
    (A : Matrix X₁.ι X₁.ι ℝ) :
    f.toAlgEquiv (NormedSpace.exp A) = NormedSpace.exp (f.toAlgEquiv A) := by
  let _ : NormedAlgebra ℚ (Matrix X₁.ι X₁.ι ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix X₁.ι X₁.ι ℝ)
  let _ : NormedAlgebra ℚ (Matrix X₂.ι X₂.ι ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix X₂.ι X₂.ι ℝ)
  have hcont : Continuous (f.toAlgEquiv : Matrix X₁.ι X₁.ι ℝ → Matrix X₂.ι X₂.ι ℝ) :=
    f.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact NormedSpace.map_exp f.toAlgEquiv hcont A

/-- Trace-preserving unital equivalences preserve the Gibbs partition function. -/
theorem map_partition {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂) :
    RealMatrixGibbs.partition X₂.K = RealMatrixGibbs.partition X₁.K := by
  unfold RealMatrixGibbs.partition
  rw [← f.map_K, ← f.map_exp X₁.K, f.map_trace]

/-- Trace-preserving unital equivalences preserve the Massieu potential. -/
theorem map_massieu {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂) :
    RealMatrixGibbs.massieu X₂.K = RealMatrixGibbs.massieu X₁.K := by
  unfold RealMatrixGibbs.massieu
  rw [f.map_partition]

/-- Trace-preserving unital equivalences intertwine the normalized Gibbs density. -/
theorem map_density {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂) :
    f.toAlgEquiv (RealMatrixGibbs.density X₁.K) = RealMatrixGibbs.density X₂.K := by
  unfold RealMatrixGibbs.density
  rw [map_smul, f.map_exp, f.map_K, f.map_partition]

/-- Trace-preserving unital equivalences intertwine the modular surprisal operator. -/
theorem map_modularSurprisal {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂) :
    f.toAlgEquiv X₁.modSurprisal = X₂.modSurprisal := by
  change f.toAlgEquiv (modularSurprisal X₁.K (RealMatrixGibbs.massieu X₁.K)) =
    modularSurprisal X₂.K (RealMatrixGibbs.massieu X₂.K)
  unfold modularSurprisal
  rw [map_sub, map_smul, map_one, f.map_K, f.map_massieu]

/-- Every `SouriauParaQGTHom` preserves the Gibbs Souriau KKS 2-form. -/
theorem map_souriau {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂)
    (A B : observables X₁.J) :
    gibbsSouriauForm X₂.K X₂.J X₂.hJ (f.mapObs A) (f.mapObs B) =
      gibbsSouriauForm X₁.K X₁.J X₁.hJ A B := by
  rw [gibbsSouriauForm_apply, gibbsSouriauForm_apply, ← f.map_density]
  dsimp only [mapObs]
  rw [← mapObservable_phaseBracket f.toAlgEquiv f.map_star f.map_J A B,
    ← map_mul, f.map_trace]

/-- Every `SouriauParaQGTHom` preserves the soldered Para-QGT tensor. -/
theorem map_paraQGT {X₁ X₂ : SouriauParaQGTObj} (f : SouriauParaQGTHom X₁ X₂)
    (A B : observables X₁.J) :
    paraQGT X₂.paraDatum (solder (f.mapObs A)) (solder (f.mapObs B)) =
      paraQGT X₁.paraDatum (solder A) (solder B) := by
  have h1 := solder_paraQGT (gibbsOnsagerBilin X₁.K X₁.J X₁.L)
    (gibbsSouriauBilin X₁.K X₁.J X₁.hJ)
    (gibbsOnsagerForm_symm X₁.K X₁.J X₁.L X₁.hK)
    (gibbsSouriauForm_skew X₁.K X₁.J X₁.hJ) A B
  have h2 := solder_paraQGT (gibbsOnsagerBilin X₂.K X₂.J X₂.L)
    (gibbsSouriauBilin X₂.K X₂.J X₂.hJ)
    (gibbsOnsagerForm_symm X₂.K X₂.J X₂.L X₂.hK)
    (gibbsSouriauForm_skew X₂.K X₂.J X₂.hJ) (f.mapObs A) (f.mapObs B)
  change paraQGT (gibbsFlowParaKahler X₂.K X₂.J X₂.hJ X₂.L)
      (solder (f.mapObs A)) (solder (f.mapObs B)) =
    paraQGT (gibbsFlowParaKahler X₁.K X₁.J X₁.hJ X₁.L)
      (solder A) (solder B)
  cases hq1 : paraQGT (gibbsFlowParaKahler X₁.K X₁.J X₁.hJ X₁.L) (solder A) (solder B) with
  | mk re1 ep1 =>
    cases hq2 : paraQGT (gibbsFlowParaKahler X₂.K X₂.J X₂.hJ X₂.L)
        (solder (f.mapObs A)) (solder (f.mapObs B)) with
    | mk re2 ep2 =>
      unfold gibbsFlowParaKahler at hq1 hq2
      rw [hq1] at h1
      rw [hq2] at h2
      dsimp at h1 h2
      have hre : re2 = re1 := by
        rw [h2.1, h1.1]
        exact f.map_onsager A B
      have hep : ep2 = ep1 := by
        rw [h2.2, h1.2]
        simpa only [gibbsSouriauForm_apply, mapObs_coe] using f.map_souriau A B
      rw [hre, hep]

/-- Identity morphism in `SouriauParaQGTObj`. -/
def id (X : SouriauParaQGTObj) : SouriauParaQGTHom X X where
  toAlgEquiv := AlgEquiv.refl
  map_trace := fun _ => rfl
  map_star := fun _ => rfl
  map_K := rfl
  map_J := rfl
  map_onsager := fun _ _ => rfl

/-- Composition of morphisms in `SouriauParaQGTObj`. -/
def comp {X₁ X₂ X₃ : SouriauParaQGTObj}
    (f : SouriauParaQGTHom X₁ X₂) (g : SouriauParaQGTHom X₂ X₃) :
    SouriauParaQGTHom X₁ X₃ where
  toAlgEquiv := f.toAlgEquiv.trans g.toAlgEquiv
  map_trace := fun A => by
    rw [AlgEquiv.trans_apply, g.map_trace, f.map_trace]
  map_star := fun A => by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star]
  map_K := by
    rw [AlgEquiv.trans_apply, f.map_K, g.map_K]
  map_J := by
    rw [AlgEquiv.trans_apply, f.map_J, g.map_J]
  map_onsager := fun A B => by
    have hA : mapObservable (f.toAlgEquiv.trans g.toAlgEquiv)
        (fun M => by rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star])
        (by rw [AlgEquiv.trans_apply, f.map_J, g.map_J]) A =
        g.mapObs (f.mapObs A) := by
      apply Subtype.ext
      rw [mapObservable_coe, mapObs_coe, mapObs_coe, AlgEquiv.trans_apply]
    have hB : mapObservable (f.toAlgEquiv.trans g.toAlgEquiv)
        (fun M => by rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star])
        (by rw [AlgEquiv.trans_apply, f.map_J, g.map_J]) B =
        g.mapObs (f.mapObs B) := by
      apply Subtype.ext
      rw [mapObservable_coe, mapObs_coe, mapObs_coe, AlgEquiv.trans_apply]
    rw [hA, hB]
    exact (g.map_onsager (f.mapObs A) (f.mapObs B)).trans (f.map_onsager A B)

end SouriauParaQGTHom

/-- Native Mathlib `CategoryTheory.Category` instance for `SouriauParaQGTObj`. -/
instance instCategorySouriauParaQGTObj :
    CategoryTheory.Category.{0, 1} SouriauParaQGTObj where
  Hom X₁ X₂ := SouriauParaQGTHom X₁ X₂
  id X := SouriauParaQGTHom.id X
  comp f g := SouriauParaQGTHom.comp f g
  id_comp _ := by
    apply SouriauParaQGTHom.ext
    ext A
    rfl
  comp_id _ := by
    apply SouriauParaQGTHom.ext
    ext A
    rfl
  assoc _ _ _ := by
    apply SouriauParaQGTHom.ext
    ext A
    rfl

/-! ## Section 2: `FiveGradedGibbsObj`, `FiveGradedGibbsHom`, & Functor -/

/-- A 5-graded real superalgebra realized inside `GLThreeSector pPlus pZero pMinus ℝ`
equipped with a compatible Gibbs exponent `K`, internal phase `J`, and dissipation
channels `L` lying in the realized image of `graded.sub`. -/
structure FiveGradedGibbsObj where
  pPlus : ℕ
  pZero : ℕ
  pMinus : ℕ
  [nonemptySector : Nonempty (ThreeSectorIdx pPlus pZero pMinus)]
  graded : FiveGradedObj.{0, 0} ℝ
  realization : ThreeSectorRealization graded pPlus pZero pMinus
  K : GLThreeSector pPlus pZero pMinus ℝ
  hK : IsSelfAdjoint K
  hK_mem : ∃ K₀ ∈ graded.sub, realization.hom.toNonUnitalAlgHom K₀ = K
  J : GLThreeSector pPlus pZero pMinus ℝ
  hJ : star J = -J
  hJ_mem : ∃ J₀ ∈ graded.sub, realization.hom.toNonUnitalAlgHom J₀ = J
  hJK : Commute J K
  α : Type
  [fintypeChan : Fintype α]
  L : α → GLThreeSector pPlus pZero pMinus ℝ
  hL_mem : ∀ i, ∃ L₀ ∈ graded.sub, realization.hom.toNonUnitalAlgHom L₀ = L i

attribute [instance] FiveGradedGibbsObj.nonemptySector FiveGradedGibbsObj.fintypeChan

/-- Morphism of `FiveGradedGibbsObj`, combining a `FiveGradedHom` with a unital,
trace-preserving, star-preserving algebra equivalence on the ambient three-sector
matrix algebras that commutes with the realizations and intertwines `(K, J, L)`. -/
structure FiveGradedGibbsHom (X₁ X₂ : FiveGradedGibbsObj) where
  gradedHom : X₁.graded ⟶ X₂.graded
  sectorEquiv :
    GLThreeSector X₁.pPlus X₁.pZero X₁.pMinus ℝ ≃ₐ[ℝ]
      GLThreeSector X₂.pPlus X₂.pZero X₂.pMinus ℝ
  comm_realization : ∀ x ∈ X₁.graded.sub,
    sectorEquiv (X₁.realization.hom.toNonUnitalAlgHom x) =
      X₂.realization.hom.toNonUnitalAlgHom (gradedHom.toNonUnitalAlgHom x)
  map_trace : ∀ A : GLThreeSector X₁.pPlus X₁.pZero X₁.pMinus ℝ,
    Matrix.trace (sectorEquiv A) = Matrix.trace A
  map_star : ∀ A : GLThreeSector X₁.pPlus X₁.pZero X₁.pMinus ℝ,
    sectorEquiv (star A) = star (sectorEquiv A)
  map_K : sectorEquiv X₁.K = X₂.K
  map_J : sectorEquiv X₁.J = X₂.J
  map_onsager : ∀ A B : observables X₁.J,
    gibbsOnsagerForm X₂.K X₂.J X₂.L
      (mapObservable sectorEquiv map_star map_J A)
      (mapObservable sectorEquiv map_star map_J B) =
    gibbsOnsagerForm X₁.K X₁.J X₁.L A B

namespace FiveGradedGibbsHom

@[ext]
theorem ext {X₁ X₂ : FiveGradedGibbsObj} {f g : FiveGradedGibbsHom X₁ X₂}
    (h1 : f.gradedHom = g.gradedHom) (h2 : f.sectorEquiv = g.sectorEquiv) : f = g := by
  cases f
  cases g
  simp only at h1 h2
  subst h1 h2
  rfl

/-- Identity morphism in `FiveGradedGibbsObj`. -/
def id (X : FiveGradedGibbsObj) : FiveGradedGibbsHom X X where
  gradedHom := 𝟙 X.graded
  sectorEquiv := AlgEquiv.refl
  comm_realization := fun _ _ => rfl
  map_trace := fun _ => rfl
  map_star := fun _ => rfl
  map_K := rfl
  map_J := rfl
  map_onsager := fun _ _ => rfl

/-- Composition of morphisms in `FiveGradedGibbsObj`. -/
def comp {X₁ X₂ X₃ : FiveGradedGibbsObj}
    (f : FiveGradedGibbsHom X₁ X₂) (g : FiveGradedGibbsHom X₂ X₃) :
    FiveGradedGibbsHom X₁ X₃ where
  gradedHom := f.gradedHom ≫ g.gradedHom
  sectorEquiv := f.sectorEquiv.trans g.sectorEquiv
  comm_realization := fun x hx => by
    rw [AlgEquiv.trans_apply]
    change g.sectorEquiv (f.sectorEquiv (X₁.realization.hom.toNonUnitalAlgHom x)) =
      X₃.realization.hom.toNonUnitalAlgHom
        (g.gradedHom.toNonUnitalAlgHom (f.gradedHom.toNonUnitalAlgHom x))
    rw [f.comm_realization x hx, g.comm_realization _ (f.gradedHom.map_sub hx)]
  map_trace := fun A => by
    rw [AlgEquiv.trans_apply, g.map_trace, f.map_trace]
  map_star := fun A => by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star]
  map_K := by
    rw [AlgEquiv.trans_apply, f.map_K, g.map_K]
  map_J := by
    rw [AlgEquiv.trans_apply, f.map_J, g.map_J]
  map_onsager := fun A B => by
    have hA : mapObservable (f.sectorEquiv.trans g.sectorEquiv)
        (fun M => by rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star])
        (by rw [AlgEquiv.trans_apply, f.map_J, g.map_J]) A =
        mapObservable g.sectorEquiv g.map_star g.map_J
          (mapObservable f.sectorEquiv f.map_star f.map_J A) := by
      apply Subtype.ext
      rw [mapObservable_coe, mapObservable_coe, mapObservable_coe, AlgEquiv.trans_apply]
    have hB : mapObservable (f.sectorEquiv.trans g.sectorEquiv)
        (fun M => by rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, f.map_star, g.map_star])
        (by rw [AlgEquiv.trans_apply, f.map_J, g.map_J]) B =
        mapObservable g.sectorEquiv g.map_star g.map_J
          (mapObservable f.sectorEquiv f.map_star f.map_J B) := by
      apply Subtype.ext
      rw [mapObservable_coe, mapObservable_coe, mapObservable_coe, AlgEquiv.trans_apply]
    rw [hA, hB]
    exact (g.map_onsager _ _).trans (f.map_onsager A B)

end FiveGradedGibbsHom

/-- Native Mathlib `CategoryTheory.Category` instance for `FiveGradedGibbsObj`. -/
instance instCategoryFiveGradedGibbsObj :
    CategoryTheory.Category.{0, 1} FiveGradedGibbsObj where
  Hom X₁ X₂ := FiveGradedGibbsHom X₁ X₂
  id X := FiveGradedGibbsHom.id X
  comp f g := FiveGradedGibbsHom.comp f g
  id_comp _ := by
    apply FiveGradedGibbsHom.ext
    · exact Category.id_comp _
    · ext A; rfl
  comp_id _ := by
    apply FiveGradedGibbsHom.ext
    · exact Category.comp_id _
    · ext A; rfl
  assoc _ _ _ := by
    apply FiveGradedGibbsHom.ext
    · exact Category.assoc _ _ _
    · ext A; rfl

/-- The functor `FiveGradedGibbsObj ⥤ SouriauParaQGTObj` sending each realized 5-graded
Gibbs system to its `SouriauParaQGTObj` with `gibbsFlowParaKahler` and `paraQGT` readout. -/
def fiveGradedToSouriauParaQGT : FiveGradedGibbsObj ⥤ SouriauParaQGTObj where
  obj X :=
    { ι := ThreeSectorIdx X.pPlus X.pZero X.pMinus
      K := X.K
      hK := X.hK
      J := X.J
      hJ := X.hJ
      hJK := X.hJK
      α := X.α
      L := X.L }
  map f :=
    { toAlgEquiv := f.sectorEquiv
      map_trace := f.map_trace
      map_star := f.map_star
      map_K := f.map_K
      map_J := f.map_J
      map_onsager := f.map_onsager }
  map_id _ := by
    apply SouriauParaQGTHom.ext
    rfl
  map_comp _ _ := by
    apply SouriauParaQGTHom.ext
    rfl

/-! ### Concrete `so(5,5)` Witness Inhabitant -/

private lemma so55Z_grade_isSelfAdjoint : IsSelfAdjoint so55Z_grade := by
  change so55Z_gradeᵀ = so55Z_grade
  rw [so55Z_grade, Z_grade_eq_block3, block3_transpose]
  simp [Matrix.transpose_one, Matrix.transpose_neg]

private lemma so55R_chiral_isSelfAdjoint : IsSelfAdjoint so55R_chiral := by
  change so55R_chiralᵀ = so55R_chiral
  rw [so55R_chiral, block3_transpose]
  refine congrArg (fun M => block3 0 0 0 0 M 0 0 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma so55J3_star_eq_neg : star so55J3 = -so55J3 := by
  change so55J3ᵀ = -so55J3
  rw [so55J3, lorRot12_emb, so55LorentzEmbed, block3_transpose, block3_neg]
  have hrot : lorRot12ᵀ = -lorRot12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lorRot12]
  simp [hrot]

/-- Concrete physical `FiveGradedGibbsObj` built on the parabolic 5-graded Lie algebra
`so(5,5)` (`(4|2|4)`), with `K = so55Z_grade`, internal phase `J = so55J3`, and
dissipation channel `L = ![so55R_chiral]`. -/
def so55GibbsObj : FiveGradedGibbsObj where
  pPlus := 4
  pZero := 2
  pMinus := 4
  nonemptySector := ⟨Sum.inl 0⟩
  graded := so55Obj
  realization := so55Realization
  K := so55Z_grade
  hK := so55Z_grade_isSelfAdjoint
  hK_mem := ⟨so55Z_grade, so55Z_grade_mem, rfl⟩
  J := so55J3
  hJ := so55J3_star_eq_neg
  hJ_mem := ⟨so55J3, so55LorentzEmbed_mem lorRot12, rfl⟩
  hJK := sub_eq_zero.mp so55_J3_Z_grade_comm
  α := Fin 1
  L := fun _ => so55R_chiral
  hL_mem := fun _ => ⟨so55R_chiral, so55R_chiral_mem, rfl⟩

/-- Concrete `SouriauParaQGTObj` image of `so55GibbsObj` under `fiveGradedToSouriauParaQGT`. -/
def so55SouriauParaQGTObj : SouriauParaQGTObj :=
  fiveGradedToSouriauParaQGT.obj so55GibbsObj

/-- Concrete `FiveGradedGibbsHom` witness on `so55GibbsObj`. -/
def witnessFiveGradedGibbsHom : FiveGradedGibbsHom so55GibbsObj so55GibbsObj :=
  FiveGradedGibbsHom.id so55GibbsObj

/-- Concrete `SouriauParaQGTHom` witness on `so55SouriauParaQGTObj`. -/
def witnessSouriauParaQGTHom :
    SouriauParaQGTHom so55SouriauParaQGTObj so55SouriauParaQGTObj :=
  fiveGradedToSouriauParaQGT.map witnessFiveGradedGibbsHom

instance : Inhabited FiveGradedGibbsObj where
  default := so55GibbsObj

instance : Inhabited SouriauParaQGTObj where
  default := so55SouriauParaQGTObj

/-! ## Section 3: Momentum-Map Naturality, Modular Surprisal Vanishing, & Supertrace Split -/

section NaturalityAndInvariants

/-- Conjugation algebra equivalence `X ↦ U * X * U⁻¹` for an invertible matrix `U`. -/
def conjAlgEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : Matrix.det U ≠ 0) :
    Matrix ι ι ℝ ≃ₐ[ℝ] Matrix ι ι ℝ where
  toFun X := U * X * U⁻¹
  invFun Y := U⁻¹ * Y * U
  left_inv X := by
    have hUU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
    calc
      U⁻¹ * (U * X * U⁻¹) * U = (U⁻¹ * U) * X * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU)
    calc
      U * (U⁻¹ * Y * U) * U⁻¹ = (U * U⁻¹) * Y * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    have hUU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
    calc
      U * (X * Y) * U⁻¹ = U * X * Y * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * X * (1 * Y) * U⁻¹ := by rw [Matrix.one_mul]
      _ = U * X * ((U⁻¹ * U) * Y) * U⁻¹ := by rw [hUU]
      _ = (U * X * U⁻¹) * (U * Y * U⁻¹) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU)
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]

/-- Conjugation pullback via `LinearMap.dualMap` and `noetherCharge_conj_equivariant`:
pulling `noetherDual ρ` back along `conjAlgEquiv U hU` matches `noetherDual (U⁻¹ * ρ * U)`,
and pulling `noetherDual (U * ρ * U⁻¹)` back along `conjAlgEquiv U hU` recovers `noetherDual ρ`. -/
theorem noetherDual_conj_pullback {ι : Type} [Fintype ι] [DecidableEq ι]
    (U ρ X : Matrix ι ι ℝ) (hU : Matrix.det U ≠ 0) :
    LinearMap.dualMap (conjAlgEquiv U hU).toLinearMap (noetherDual ρ) X =
      noetherDual (U⁻¹ * ρ * U) X ∧
    LinearMap.dualMap (conjAlgEquiv U hU).toLinearMap (noetherDual (U * ρ * U⁻¹)) X =
      noetherDual ρ X ∧
    noetherCharge (U * ρ * U⁻¹) X = noetherCharge ρ (U⁻¹ * X * U) := by
  have hinvU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
  have h1 : LinearMap.dualMap (conjAlgEquiv U hU).toLinearMap (noetherDual ρ) X =
      noetherDual (U⁻¹ * ρ * U) X := by
    change noetherCharge ρ (U * X * U⁻¹) = noetherCharge (U⁻¹ * ρ * U) X
    unfold noetherCharge
    calc
      Matrix.trace (ρ * (U * X * U⁻¹))
        = Matrix.trace ((ρ * U * X) * U⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U⁻¹ * (ρ * U * X)) := Matrix.trace_mul_comm (ρ * U * X) U⁻¹
      _ = Matrix.trace ((U⁻¹ * ρ * U) * X) := by simp only [Matrix.mul_assoc]
  have h2 : LinearMap.dualMap (conjAlgEquiv U hU).toLinearMap (noetherDual (U * ρ * U⁻¹)) X =
      noetherDual ρ X := by
    change noetherCharge (U * ρ * U⁻¹) (U * X * U⁻¹) = noetherCharge ρ X
    rw [noetherCharge_conj_equivariant U ρ (U * X * U⁻¹)]
    have hconj : U⁻¹ * (U * X * U⁻¹) * U = X := by
      calc
        U⁻¹ * (U * X * U⁻¹) * U = (U⁻¹ * U) * X * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hinvU, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
  have h3 := noetherCharge_conj_equivariant U ρ X
  exact ⟨h1, h2, h3⟩

/-- **Momentum-Map Pullback Naturality**:
For any `f : SouriauParaQGTHom X₁ X₂`, the dual pullback `LinearMap.dualMap f.toAlgEquiv.toLinearMap`
identifies `noetherDual (density X₂.K)` with `noetherDual (density X₁.K)`, intertwines
`matrixKKS`, respects `noetherCharge_conj_equivariant` for any conjugation `U`, and
intertwines `gibbsFlow_readout_eq_paraQGT`. -/
theorem momentumMap_pullback_naturality {X₁ X₂ : SouriauParaQGTObj}
    (f : SouriauParaQGTHom X₁ X₂) :
    (LinearMap.dualMap f.toAlgEquiv.toLinearMap X₂.noetherFunctional = X₁.noetherFunctional) ∧
    (∀ A B : Matrix X₁.ι X₁.ι ℝ,
      matrixKKS
          (LinearMap.dualMap f.toAlgEquiv.toLinearMap
            (noetherDual (RealMatrixGibbs.density X₂.K))) A B =
        matrixKKS (noetherDual (RealMatrixGibbs.density X₁.K)) A B ∧
      matrixKKS X₂.noetherFunctional (f.toAlgEquiv A) (f.toAlgEquiv B) =
        matrixKKS X₁.noetherFunctional A B) ∧
    (∀ (U ρ X : Matrix X₁.ι X₁.ι ℝ),
      noetherCharge (U * ρ * U⁻¹) X = noetherCharge ρ (U⁻¹ * X * U)) ∧
    (∀ H O : observables X₁.J,
      Matrix.trace ((f.mapObs O : Matrix X₂.ι X₂.ι ℝ) *
        gibbsMetriplecticField X₂.K
          (generator X₂.J (f.mapObs H : Matrix X₂.ι X₂.ι ℝ)) X₂.L) =
      Matrix.trace ((O : Matrix X₁.ι X₁.ι ℝ) *
        gibbsMetriplecticField X₁.K
          (generator X₁.J (H : Matrix X₁.ι X₁.ι ℝ)) X₁.L) ∧
      Matrix.trace ((f.mapObs O : Matrix X₂.ι X₂.ι ℝ) *
        gibbsMetriplecticField X₂.K
          (generator X₂.J (f.mapObs H : Matrix X₂.ι X₂.ι ℝ)) X₂.L) =
      (paraQGT X₁.paraDatum (solder O) (solder H)).ep +
        (paraQGT X₁.paraDatum (solder O)
          (solder (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK))).re) := by
  have hdual : LinearMap.dualMap f.toAlgEquiv.toLinearMap X₂.noetherFunctional =
      X₁.noetherFunctional := by
    ext A
    change noetherCharge (RealMatrixGibbs.density X₂.K) (f.toAlgEquiv A) =
      noetherCharge (RealMatrixGibbs.density X₁.K) A
    unfold noetherCharge
    rw [← f.map_density, ← map_mul, f.map_trace]
  refine ⟨hdual, ?_, ?_, ?_⟩
  · intro A B
    have hkks_dual :
        matrixKKS
            (LinearMap.dualMap f.toAlgEquiv.toLinearMap
              (noetherDual (RealMatrixGibbs.density X₂.K))) A B =
          matrixKKS (noetherDual (RealMatrixGibbs.density X₁.K)) A B := by
      unfold matrixKKS
      change (LinearMap.dualMap f.toAlgEquiv.toLinearMap X₂.noetherFunctional) (A * B - B * A) =
        X₁.noetherFunctional (A * B - B * A)
      rw [hdual]
    have hkks_push :
        matrixKKS X₂.noetherFunctional (f.toAlgEquiv A) (f.toAlgEquiv B) =
          matrixKKS X₁.noetherFunctional A B := by
      unfold matrixKKS
      rw [← map_mul, ← map_mul, ← map_sub]
      exact LinearMap.congr_fun hdual (A * B - B * A)
    exact ⟨hkks_dual, hkks_push⟩
  · intro U ρ X
    exact noetherCharge_conj_equivariant U ρ X
  · intro H O
    have hread1 := gibbsFlow_readout_eq_paraQGT
      X₁.K X₁.J X₁.hJ X₁.L X₁.hK X₁.hJK H O
    have hread2 := gibbsFlow_readout_eq_paraQGT
      X₂.K X₂.J X₂.hJ X₂.L X₂.hK X₂.hJK (f.mapObs H) (f.mapObs O)
    have hsurp : f.mapObs (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK) =
        surprisalObservable X₂.K X₂.J X₂.hK X₂.hJK :=
      mapObservable_surprisal X₁.hK X₁.hJK X₂.hK X₂.hJK
        f.toAlgEquiv f.map_star f.map_K f.map_J f.map_massieu
    have hqH : paraQGT X₂.paraDatum (solder (f.mapObs O)) (solder (f.mapObs H)) =
        paraQGT X₁.paraDatum (solder O) (solder H) :=
      f.map_paraQGT O H
    have hqS : paraQGT X₂.paraDatum (solder (f.mapObs O))
          (solder (surprisalObservable X₂.K X₂.J X₂.hK X₂.hJK)) =
        paraQGT X₁.paraDatum (solder O)
          (solder (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK)) := by
      rw [← hsurp]
      exact f.map_paraQGT O (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK)
    change Matrix.trace ((f.mapObs O : Matrix X₂.ι X₂.ι ℝ) *
        gibbsMetriplecticField X₂.K (generator X₂.J (f.mapObs H : Matrix X₂.ι X₂.ι ℝ)) X₂.L) =
      (paraQGT X₂.paraDatum (solder (f.mapObs O)) (solder (f.mapObs H))).ep +
        (paraQGT X₂.paraDatum (solder (f.mapObs O))
          (solder (surprisalObservable X₂.K X₂.J X₂.hK X₂.hJK))).re at hread2
    change Matrix.trace ((O : Matrix X₁.ι X₁.ι ℝ) *
        gibbsMetriplecticField X₁.K (generator X₁.J (H : Matrix X₁.ι X₁.ι ℝ)) X₁.L) =
      (paraQGT X₁.paraDatum (solder O) (solder H)).ep +
        (paraQGT X₁.paraDatum (solder O)
          (solder (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK))).re at hread1
    have h_eq : Matrix.trace ((f.mapObs O : Matrix X₂.ι X₂.ι ℝ) *
        gibbsMetriplecticField X₂.K (generator X₂.J (f.mapObs H : Matrix X₂.ι X₂.ι ℝ)) X₂.L) =
        (paraQGT X₁.paraDatum (solder O) (solder H)).ep +
          (paraQGT X₁.paraDatum (solder O)
            (solder (surprisalObservable X₁.K X₁.J X₁.hK X₁.hJK))).re := by
      rw [hread2, hqH, hqS]
    exact ⟨h_eq.trans hread1.symm, h_eq⟩

/-- **Modular Surprisal Para-QGT Vanishing**:
On any `X : SouriauParaQGTObj`, `X.modSurprisal = modularSurprisal X.K (massieu X.K)`
vanishes under `matrixKKS (noetherDual (density X.K))`, the split Para-Berry part `.ep` of
`paraQGT X.paraDatum` vanishes on `surprisalObservable`, and the `.re` part supplies the
exact Onsager dissipative term in `gibbsFlow_readout_eq_paraQGT`. -/
theorem modularSurprisal_paraQGT_vanishing (X : SouriauParaQGTObj)
    (A H : observables X.J) :
    (∀ B : Matrix X.ι X.ι ℝ, matrixKKS X.noetherFunctional X.modSurprisal B = 0) ∧
    ((paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0) ∧
    ((paraQGT X.paraDatum
      (solder (surprisalObservable X.K X.J X.hK X.hJK)) (solder A)).ep = 0) ∧
    ((paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).re =
      gibbsOnsagerForm X.K X.J X.L A (surprisalObservable X.K X.J X.hK X.hJK)) ∧
    RealMatrixGibbs.surprisal X.K = -X.modSurprisal ∧
    (Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K (generator X.J (H : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT X.paraDatum (solder A) (solder H)).ep +
        (paraQGT X.paraDatum (solder A)
          (solder (surprisalObservable X.K X.J X.hK X.hJK))).re) ∧
    (Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K
        (generator X.J (surprisalObservable X.K X.J X.hK X.hJK : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT X.paraDatum (solder A)
        (solder (surprisalObservable X.K X.J X.hK X.hJK))).re) := by
  have hkks : ∀ B : Matrix X.ι X.ι ℝ, matrixKKS X.noetherFunctional X.modSurprisal B = 0 :=
    fun B => realMatrixGibbs_kks_modularSurprisal_eq_zero X.K B (RealMatrixGibbs.massieu X.K)
  have hQ := solder_paraQGT (gibbsOnsagerBilin X.K X.J X.L)
    (gibbsSouriauBilin X.K X.J X.hJ)
    (gibbsOnsagerForm_symm X.K X.J X.L X.hK)
    (gibbsSouriauForm_skew X.K X.J X.hJ) A
    (surprisalObservable X.K X.J X.hK X.hJK)
  have hQrev := solder_paraQGT (gibbsOnsagerBilin X.K X.J X.L)
    (gibbsSouriauBilin X.K X.J X.hJ)
    (gibbsOnsagerForm_symm X.K X.J X.L X.hK)
    (gibbsSouriauForm_skew X.K X.J X.hJ)
    (surprisalObservable X.K X.J X.hK X.hJK) A
  have hsour : gibbsSouriauForm X.K X.J X.hJ
      (surprisalObservable X.K X.J X.hK X.hJK) A = 0 :=
    gibbsSouriauForm_surprisal X.K X.J X.hJ X.hK X.hJK A
  have hep1 : (paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0 := by
    change (paraQGT (gibbsFlowParaKahler X.K X.J X.hJ X.L) (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0
    unfold gibbsFlowParaKahler
    rw [hQ.2, gibbsSouriauBilin_apply, gibbsSouriauForm_skew, hsour, neg_zero]
  have hep2 : (paraQGT X.paraDatum
      (solder (surprisalObservable X.K X.J X.hK X.hJK)) (solder A)).ep = 0 := by
    change (paraQGT (gibbsFlowParaKahler X.K X.J X.hJ X.L)
      (solder (surprisalObservable X.K X.J X.hK X.hJK)) (solder A)).ep = 0
    unfold gibbsFlowParaKahler
    rw [hQrev.2, gibbsSouriauBilin_apply, hsour]
  have hre : (paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).re =
      gibbsOnsagerForm X.K X.J X.L A (surprisalObservable X.K X.J X.hK X.hJK) := by
    change (paraQGT (gibbsFlowParaKahler X.K X.J X.hJ X.L) (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).re = _
    unfold gibbsFlowParaKahler
    rw [hQ.1, gibbsOnsagerBilin_apply]
  have hsurp_neg : RealMatrixGibbs.surprisal X.K = -X.modSurprisal :=
    realMatrixGibbs_surprisal_eq_neg_modularSurprisal X.K X.hK
  have hread := gibbsFlow_readout_eq_paraQGT X.K X.J X.hJ X.L X.hK X.hJK H A
  have hread_surp := gibbsFlow_readout_eq_paraQGT X.K X.J X.hJ X.L X.hK X.hJK
    (surprisalObservable X.K X.J X.hK X.hJK) A
  have hread_surp' : Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K
        (generator X.J (surprisalObservable X.K X.J X.hK X.hJK : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT X.paraDatum (solder A)
        (solder (surprisalObservable X.K X.J X.hK X.hJK))).re := by
    change Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K
        (generator X.J (surprisalObservable X.K X.J X.hK X.hJK : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT (gibbsFlowParaKahler X.K X.J X.hJ X.L) (solder A)
        (solder (surprisalObservable X.K X.J X.hK X.hJK))).re
    rw [hread_surp]
    have hep1' : (paraQGT (gibbsFlowParaKahler X.K X.J X.hJ X.L) (solder A)
        (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0 := hep1
    rw [hep1', zero_add]
  exact ⟨hkks, hep1, hep2, hre, hsurp_neg, hread, hread_surp'⟩

private lemma commute_gamma5_of_grade0 {pPlus pZero pMinus : ℕ}
    (X : GLThreeSector pPlus pZero pMinus ℝ)
    (hX : X ∈ grade0Submodule pPlus pZero pMinus ℝ) :
    Commute X (Gamma5 pPlus pZero pMinus ℝ) := by
  have hp : parityCond (threeSectorFrame pPlus pZero pMinus ℝ) false X := by
    have h0 := parityCond_grade0 (threeSectorFrame pPlus pZero pMinus ℝ) X
    change (threeSectorFrame pPlus pZero pMinus ℝ).grade0 X = X at hX
    rw [hX] at h0
    exact h0
  unfold parityCond at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  have hGsq : (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5 *
      (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5 = 1 :=
    (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5_sq
  unfold Commute SemiconjBy Gamma5
  calc
    X * (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5
      = (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5 *
          ((threeSectorFrame pPlus pZero pMinus ℝ).Gamma5 * X *
            (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5) := by
          rw [← mul_assoc (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5,
            ← mul_assoc (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5, hGsq, one_mul]
    _ = (threeSectorFrame pPlus pZero pMinus ℝ).Gamma5 * X := by rw [hp]

/-- **`g₀` vs `g₊₂` Supertrace Split Compatibility**:
Connects the non-degenerate `g₀` Cartan Gram matrix (`sl41_cartan_supertrace_values`:
`diag(4, 4, -4)`, `det = -64 ≠ 0`) and the nilpotent `g₊₂` zero-supertrace ideal
(`gradeP2_supertrace_mul_eq_zero`) to `fiveGradedToSouriauParaQGT.obj G`:
1. On `sl(4|1)`, the `g₀` Cartan pairing is non-degenerate (`det = -64 ≠ 0`);
2. On the three-sector carrier of `fiveGradedToSouriauParaQGT.obj G`, any product of
   `gradeP2` elements vanishes identically and has zero supertrace & zero `superNoetherCharge`;
3. Whenever `G.K` lies in `grade0Submodule`, `G.K` commutes with `Γ₅` and the modular
   surprisal of `fiveGradedToSouriauParaQGT.obj G` vanishes under both `matrixKKS` with
   `noetherDual (density G.K)` and `superNoetherDual Γ₅ (density G.K)`. -/
theorem supertrace_g0_vs_gp2_split_compat (G : FiveGradedGibbsObj)
    (hK0 : G.K ∈ grade0Submodule G.pPlus G.pZero G.pMinus ℝ) :
    (sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] ∧
      Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧
      Matrix.det sl41CartanGramMatrix ≠ 0) ∧
    (∀ A B : GLThreeSector G.pPlus G.pZero G.pMinus ℝ,
      supertraceThreeSector
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 A *
         (threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 B) = 0 ∧
      superNoetherCharge (Gamma5 G.pPlus G.pZero G.pMinus ℝ)
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 A)
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 B) = 0) ∧
    (∀ H : GLThreeSector G.pPlus G.pZero G.pMinus ℝ,
      matrixKKS (fiveGradedToSouriauParaQGT.obj G).noetherFunctional
        (fiveGradedToSouriauParaQGT.obj G).modSurprisal H = 0 ∧
      matrixKKS
        (superNoetherDual (Gamma5 G.pPlus G.pZero G.pMinus ℝ)
          (RealMatrixGibbs.density G.K))
        (fiveGradedToSouriauParaQGT.obj G).modSurprisal H = 0) := by
  have hsl := sl41_cartan_supertrace_values
  have hKΓ : Commute G.K (Gamma5 G.pPlus G.pZero G.pMinus ℝ) :=
    commute_gamma5_of_grade0 G.K hK0
  have hρK : Commute (RealMatrixGibbs.density G.K) G.K :=
    realMatrixGibbs_density_commute G.K
  refine ⟨⟨hsl.2.2.2.2.2.2.1, hsl.2.2.2.2.2.2.2.1, hsl.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro A B
    have hst := gradeP2_supertrace_mul_eq_zero A B
    refine ⟨hst, ?_⟩
    rw [superNoetherCharge_eq_supertraceThreeSector]
    exact hst
  · intro H
    refine ⟨realMatrixGibbs_kks_modularSurprisal_eq_zero G.K H (RealMatrixGibbs.massieu G.K), ?_⟩
    exact superKKS_modularSurprisal_eq_zero_of_commute
      (Gamma5 G.pPlus G.pZero G.pMinus ℝ) (RealMatrixGibbs.density G.K)
      G.K H (RealMatrixGibbs.massieu G.K) hρK hKΓ

end NaturalityAndInvariants

/-! ## Section 4: Explicit Non-Commutativity Witness & Axiom Audit -/

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem matrix_fin2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_noncommutative ℝ

/-- Explicit non-commutativity witness on `GLThreeSector 1 1 1 ℝ` (Trap T16). -/
theorem glThreeSector_real_noncommutative :
    ∃ A B : GLThreeSector 1 1 1 ℝ, A * B ≠ B * A :=
  glThreeSector_noncommutative ℝ

#print axioms fiveGradedToSouriauParaQGT
#print axioms momentumMap_pullback_naturality
#print axioms modularSurprisal_paraQGT_vanishing
#print axioms supertrace_g0_vs_gp2_split_compat
#print axioms matrix_fin2_real_noncommutative

end InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge
