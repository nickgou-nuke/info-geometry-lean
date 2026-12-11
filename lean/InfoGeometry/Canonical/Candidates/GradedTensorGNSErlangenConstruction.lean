/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
import InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenBase
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenHeadTail
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenPushforwards
import InfoGeometry.Canonical.FilteredGNSVacuumState
import InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
import InfoGeometry.Canonical.Cl11LeftRightDoubleBridge
import InfoGeometry.Canonical.SplitCliffordHeadMorita
import InfoGeometry.Canonical.TensorColimitExpectation
import InfoGeometry.Clifford.Cl11GradedTensorUntwist
import InfoGeometry.Clifford.Cl11GradedTensorMorita
import InfoGeometry.OperatorAlgebra.SymmetryInvariants

/-!
# Unified Graded-Tensor, Head–Tail Bimodule, GNS Colimit, and Groupoid Erlangen Construction

Naturality, `OperatorIntertwiner` factorization, head–tail bimodule compatibility, and
Trap T16 non-commutativity witnesses synthesized on top of:
- `InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenBase`
- `InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenHeadTail`
- `InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenPushforwards`
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

namespace InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction

open CategoryTheory CategoryTheory.Limits
open scoped ComplexOrder InnerProductSpace Matrix TensorProduct
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.GradedMatrixMorita
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Clifford.Cl11GradedTensorUntwist
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
open InfoGeometry.Canonical.Cl11LeftRightDoubleBridge
open InfoGeometry.Canonical.SplitCliffordHeadMorita
open InfoGeometry.Canonical.TensorColimitExpectation
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.CuntzMatrixRingColimitHestenesBridge
open InfoGeometry.Canonical.CuntzMatrixRingModuleComparisonBridge
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.Cl11CuntzCoherentIndexTopologicalBridge
open InfoGeometry.Canonical.Cl11FiniteNormalizedTraceState
open InfoGeometry.Canonical.Cl11FiniteTraceGNSAction
open InfoGeometry.Canonical.Cl11KleinFourAdjointRepresentation
open InfoGeometry.Canonical.Cl11TraceGNSColimitBridge
open InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge
open InfoGeometry.Cosmology.Cl11ParabolicVacuumQuotientBridge
open InfoGeometry.Canonical.FilteredIsometricHilbertCompletion
open InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
open InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertColimit
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open CStarStateColimit.Native.FilteredGNSCofinalTail
open CStarStateColimit.Native.FilteredGNSTailRepresentation
open CStarStateColimit.Native.FilteredGNSTailStarRepresentation
open CStarStateColimit.Native.FilteredGNSGlobalStageRepresentation
open CStarStateColimit.Native.FilteredGNSGlobalRepresentationCompatibility
open CStarStateColimit.Native.FilteredStarAlgebraDirectLimit
open CStarStateColimit.Native.FilteredGNSAlgebraicColimitRepresentation
open CStarStateColimit.Native.FilteredGNSRepresentedCStarClosure
open CStarStateColimit.Native.FilteredGNSVacuumReadback
open CStarStateColimit.Native.FilteredGNSVacuumState
open InfoGeometry.Prequantum.GNSBridge.AbstractGNSState
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.OperatorAlgebra.PositiveLinearMapGNSVacuum
open FiniteHestenesHilbertSchmidtStandardForm

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## 7. Stage-transition & `OperatorIntertwiner` naturality -/

section NaturalityAndIntertwiners

universe u
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)

/-- Stage-transition naturality of `gnsColimitStageErlangenDatum`: the `Erlangen20Datum`
representation intertwines `sys.map hij` strictly. -/
theorem gnsColimitStageErlangenDatum_transition
    {i j : I} (hij : i ≤ j) (a : Stage i) :
    (gnsColimitStageErlangenDatum Stage sys ω j).representation (sys.map hij a) =
      (gnsColimitStageErlangenDatum Stage sys ω i).representation a := by
  ext v
  change globalStageRepresentationStarAlgHom Stage sys ω j (sys.map hij a) v =
    globalStageRepresentationStarAlgHom Stage sys ω i a v
  rw [globalStageRepresentation_transition Stage sys ω hij a]

/-- Stage-transition naturality of the global stage `StarRingHom`s. -/
theorem globalStageStarRingHom_transition {i j : I} (hij : i ≤ j) :
    (globalStageStarRingHom Stage sys ω j).comp (stageTransitionStarRingHom Stage sys hij) =
      globalStageStarRingHom Stage sys ω i := by
  apply StarRingHom.ext
  intro a
  exact globalStageRepresentation_transition Stage sys ω hij a

/-- Stage-transition naturality of both `ActionGroupoid` and `PartialIsometryGroupoid`
pushforward functors into `B(GNSHilbertColimit Stage sys ω)`. -/
theorem globalStageGroupoidMap_transition {i j : I} (hij : i ≤ j) :
    (stageTransitionUnitaryGroupoidMap Stage sys hij ⋙
        globalStageUnitaryGroupoidMap Stage sys ω j =
      globalStageUnitaryGroupoidMap Stage sys ω i) ∧
    (stageTransitionPartialIsometryGroupoidMap Stage sys hij ⋙
        globalStagePartialIsometryGroupoidMap Stage sys ω j =
      globalStagePartialIsometryGroupoidMap Stage sys ω i) := by
  refine ⟨?_, ?_⟩
  · rw [stageTransitionUnitaryGroupoidMap, globalStageUnitaryGroupoidMap,
      globalStageUnitaryGroupoidMap, ← unitaryActionGroupoidMap_comp,
      globalStageStarRingHom_transition]
  · rw [stageTransitionPartialIsometryGroupoidMap, globalStagePartialIsometryGroupoidMap,
      globalStagePartialIsometryGroupoidMap, ← partialIsometryGroupoidMap_comp,
      globalStageStarRingHom_transition]

/-- Stage-transition compatibility of the state readouts and `RingCat` colimit
comparison (`systemRingColimitToGNSHilbertOp`). -/
theorem gnsStageState_and_ringColimit_transition
    {i j : I} (hij : i ≤ j) (a : Stage i) :
    ((ω.state j).functional (sys.map hij a) = (ω.state i).functional a) ∧
    ((systemRingColimitToGNSHilbertOp Stage sys ω).hom
        ((colimit.ι (ringDiagramOfSystem Stage sys) j).hom (sys.map hij a)) =
      (gnsColimitStageErlangenDatum Stage sys ω i).representation a) := by
  refine ⟨?_, ?_⟩
  · have hcompat := congrArg (fun s : State (Stage i) => s.functional a) (ω.compatible hij)
    exact hcompat
  · rw [systemRingColimitToGNSHilbertOp_stage_apply,
      globalStageRepresentation_transition Stage sys ω hij a]
    rfl

/-- Cofinal-tail `Erlangen20Datum` over `ℂ` on `HilbertDirectLimit (TailGNSStage ... i₀) ...`. -/
def tailColimitErlangenDatum (i₀ : I) :
    Erlangen20Datum ℂ
      (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀))
      (Stage i₀)
      (ErlangenGroupoidSymmetryPackage (Stage i₀) ℂ)
      (State (Stage i₀)) where
  operatorAlgebra :=
    (tailCompletedRepresentationStarAlgHom Stage sys ω i₀).toAlgHom.range.map
      (clmToComplexEndAlgHom _)
  representation :=
    ((clmToComplexEndAlgHom _).comp
      (tailCompletedRepresentationStarAlgHom Stage sys ω i₀).toAlgHom).toLieHom
  representation_mem a :=
    ⟨tailCompletedRepresentationStarAlgHom Stage sys ω i₀ a, ⟨a, rfl⟩, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofReadout (Stage i₀) ℂ
      ⟨1, IsStarProjection.one _⟩ (fun a => (ω.state i₀).functional a)
  invariantData := ω.state i₀

/-- Canonical `OperatorIntertwiner` across `tailHilbertGlobalEquiv Stage sys ω i₀`,
intertwining `tailCompletedRepresentation` with `globalStageRepresentationStarAlgHom`. -/
def tailGlobalOperatorIntertwiner (i₀ : I) (a : Stage i₀) :
    OperatorIntertwiner ℂ
      (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀))
      (GNSHilbertColimit Stage sys ω) where
  carrierEquiv := (tailHilbertGlobalEquiv Stage sys ω i₀).toLinearEquiv
  source := (tailCompletedRepresentation Stage sys ω a).toLinearMap
  target := (globalStageRepresentationStarAlgHom Stage sys ω i₀ a).toLinearMap
  intertwines v :=
    DFunLike.congr_fun
      (globalStageRepresentation_intertwines Stage sys ω a) v

theorem tailGlobalOperatorIntertwiner_target_eq_conjugated (i₀ : I) (a : Stage i₀) :
    (tailGlobalOperatorIntertwiner Stage sys ω i₀ a).target =
      conjEndAlgEquiv (tailHilbertGlobalEquiv Stage sys ω i₀).toLinearEquiv
        (tailGlobalOperatorIntertwiner Stage sys ω i₀ a).source :=
  (tailGlobalOperatorIntertwiner Stage sys ω i₀ a).target_eq_conjugated

theorem tailColimitErlangenDatum_transport_representation (i₀ : I) (a : Stage i₀) :
    (transportErlangen20Datum
        (tailHilbertGlobalEquiv Stage sys ω i₀).toLinearEquiv
        (tailColimitErlangenDatum Stage sys ω i₀)).representation a =
      (gnsColimitStageErlangenDatum Stage sys ω i₀).representation a :=
  rfl

/-- Unitary conjugation `StarRingHom` on bounded operators induced by
`tailHilbertGlobalEquiv Stage sys ω i₀`. -/
def tailGlobalConjStarRingHom (i₀ : I) :
    (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
      HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀)) →⋆+*
      (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  StarRingHom.ofClass (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv.toStarAlgHom

/-- Inverse unitary conjugation `StarRingHom` on bounded operators induced by
`(tailHilbertGlobalEquiv Stage sys ω i₀).symm`. -/
def tailGlobalConjSymmStarRingHom (i₀ : I) :
    (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) →⋆+*
      (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
          (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
        HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
          (tailGNSIsometricDirectSystem Stage sys ω i₀)) :=
  StarRingHom.ofClass (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv.symm.toStarAlgHom

theorem tailGlobalConjStarRingHom_comp_symm (i₀ : I) :
    (tailGlobalConjStarRingHom Stage sys ω i₀).comp
        (tailGlobalConjSymmStarRingHom Stage sys ω i₀) =
      StarRingHom.id _ := by
  apply StarRingHom.ext
  intro T
  exact (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv.apply_symm_apply T

theorem tailGlobalConjSymmStarRingHom_comp (i₀ : I) :
    (tailGlobalConjSymmStarRingHom Stage sys ω i₀).comp
        (tailGlobalConjStarRingHom Stage sys ω i₀) =
      StarRingHom.id _ := by
  apply StarRingHom.ext
  intro T
  exact (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv.symm_apply_apply T

private theorem tailGlobalConj_comp_tailCompleted (i₀ : I) :
    (tailGlobalConjStarRingHom Stage sys ω i₀).comp
        (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀)) =
      globalStageStarRingHom Stage sys ω i₀ := by
  apply StarRingHom.ext
  intro a
  apply ContinuousLinearMap.ext
  intro z
  change tailHilbertGlobalEquiv Stage sys ω i₀
      (tailCompletedRepresentation Stage sys ω a
        ((tailHilbertGlobalEquiv Stage sys ω i₀).symm z)) =
    globalStageRepresentationStarAlgHom Stage sys ω i₀ a z
  exact (globalStageRepresentation_apply Stage sys ω a z).symm

private theorem tailGlobal_unitary_factor (i₀ : I) :
    unitaryActionGroupoidMap
        (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀)) ⋙
      unitaryActionGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) =
    globalStageUnitaryGroupoidMap Stage sys ω i₀ := by
  have h1 := (unitaryActionGroupoidMap_comp
    (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀))
    (tailGlobalConjStarRingHom Stage sys ω i₀)).symm
  exact h1.trans (congrArg unitaryActionGroupoidMap
    (tailGlobalConj_comp_tailCompleted Stage sys ω i₀))

private theorem tailGlobal_partial_factor (i₀ : I) :
    partialIsometryGroupoidMap
        (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀)) ⋙
      partialIsometryGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) =
    globalStagePartialIsometryGroupoidMap Stage sys ω i₀ := by
  have h1 := (partialIsometryGroupoidMap_comp
    (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀))
    (tailGlobalConjStarRingHom Stage sys ω i₀)).symm
  exact h1.trans (congrArg partialIsometryGroupoidMap
    (tailGlobalConj_comp_tailCompleted Stage sys ω i₀))

private theorem tailGlobal_conj_unitary_id (i₀ : I) :
    unitaryActionGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) ⋙
      unitaryActionGroupoidMap (tailGlobalConjSymmStarRingHom Stage sys ω i₀) = 𝟭 _ :=
  (unitaryActionGroupoidMap_comp
      (tailGlobalConjStarRingHom Stage sys ω i₀)
      (tailGlobalConjSymmStarRingHom Stage sys ω i₀)).symm.trans
    ((congrArg unitaryActionGroupoidMap
      (tailGlobalConjSymmStarRingHom_comp Stage sys ω i₀)).trans
      unitaryActionGroupoidMap_id)

private theorem tailGlobal_conj_partial_id (i₀ : I) :
    partialIsometryGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) ⋙
      partialIsometryGroupoidMap (tailGlobalConjSymmStarRingHom Stage sys ω i₀) = 𝟭 _ :=
  (partialIsometryGroupoidMap_comp
      (tailGlobalConjStarRingHom Stage sys ω i₀)
      (tailGlobalConjSymmStarRingHom Stage sys ω i₀)).symm.trans
    ((congrArg partialIsometryGroupoidMap
      (tailGlobalConjSymmStarRingHom_comp Stage sys ω i₀)).trans
      partialIsometryGroupoidMap_id)

/-- Groupoid conjugation naturality across `tailHilbertGlobalEquiv`: both
`ActionGroupoid` and `PartialIsometryGroupoid` pushforwards factor through
`tailGlobalConjStarRingHom`, with strict inverse laws and `unitaryActionToPartialIsometry`
commutativity. -/
theorem tailGlobal_groupoid_factorization (i₀ : I) :
    (unitaryActionGroupoidMap
          (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀)) ⋙
        unitaryActionGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) =
      globalStageUnitaryGroupoidMap Stage sys ω i₀) ∧
    (partialIsometryGroupoidMap
          (StarRingHom.ofClass (tailCompletedRepresentationStarAlgHom Stage sys ω i₀)) ⋙
        partialIsometryGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) =
      globalStagePartialIsometryGroupoidMap Stage sys ω i₀) ∧
    (unitaryActionGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) ⋙
        unitaryActionGroupoidMap (tailGlobalConjSymmStarRingHom Stage sys ω i₀) = 𝟭 _) ∧
    (partialIsometryGroupoidMap (tailGlobalConjStarRingHom Stage sys ω i₀) ⋙
        partialIsometryGroupoidMap (tailGlobalConjSymmStarRingHom Stage sys ω i₀) = 𝟭 _) :=
  ⟨tailGlobal_unitary_factor Stage sys ω i₀,
   tailGlobal_partial_factor Stage sys ω i₀,
   tailGlobal_conj_unitary_id Stage sys ω i₀,
   tailGlobal_conj_partial_id Stage sys ω i₀⟩

private theorem starAlgEquiv_unitaryConjugation_equivariance
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B]
    (φ : A ≃⋆ₐ[ℂ] B) (u : unitary A) (T : A) :
    φ ((unitaryConjugationSymmetryAction A).act u T) =
      (unitaryConjugationSymmetryAction B).act
        (Unitary.map (StarMonoidHom.ofClass φ.toStarAlgHom) u) (φ T) := by
  rw [unitaryConjugationSymmetryAction_act_apply, unitaryConjugationSymmetryAction_act_apply]
  change φ ((u : A) * T * star (u : A)) = φ (u : A) * φ T * star (φ (u : A))
  rw [map_mul φ, map_mul φ, map_star φ]

/-- Unitary `SymmetryAction` equivariance across `tailHilbertGlobalEquiv`. -/
theorem tailGlobal_symmetryAction_equivariance (i₀ : I)
    (u : unitary (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
      HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀)))
    (T : HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
      HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀)) :
    (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv
        ((unitaryConjugationSymmetryAction
            (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
                (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
              HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
                (tailGNSIsometricDirectSystem Stage sys ω i₀))).act u T) =
      (unitaryConjugationSymmetryAction
          (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)).act
        (Unitary.map
          (StarMonoidHom.ofClass
            (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv.toStarAlgHom) u)
        ((tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv T) :=
  starAlgEquiv_unitaryConjugation_equivariance
    (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv u T

/-- Matrix-coefficient preservation across `tailHilbertGlobalEquiv` (including general
operators and `globalStageRepresentation_inner`). -/
theorem tailGlobal_inner_conjugation (i₀ : I)
    (T : HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
      HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀))
    (x y : HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
        (tailGNSIsometricDirectSystem Stage sys ω i₀)) :
    ⟪tailHilbertGlobalEquiv Stage sys ω i₀ x,
      (tailHilbertGlobalEquiv Stage sys ω i₀).conjStarAlgEquiv T
        (tailHilbertGlobalEquiv Stage sys ω i₀ y)⟫_ℂ =
      ⟪x, T y⟫_ℂ := by
  change ⟪tailHilbertGlobalEquiv Stage sys ω i₀ x,
      tailHilbertGlobalEquiv Stage sys ω i₀
        (T ((tailHilbertGlobalEquiv Stage sys ω i₀).symm
          (tailHilbertGlobalEquiv Stage sys ω i₀ y)))⟫_ℂ = ⟪x, T y⟫_ℂ
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (tailHilbertGlobalEquiv Stage sys ω i₀).inner_map_map x (T y)

/-- Pull back any unitary-conjugation `InvariantReadout` from `B(GNSHilbertColimit)` to
`B(HilbertDirectLimit)` across `tailHilbertGlobalEquiv`. -/
def tailGlobal_invariantReadout_pullback (i₀ : I) {F : Type*}
    (R : InvariantReadout
      (unitaryConjugationSymmetryAction
        (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)) F) :
    InvariantReadout
      (unitaryConjugationSymmetryAction
        (HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
            (tailGNSIsometricDirectSystem Stage sys ω i₀) →L[ℂ]
          HilbertDirectLimit (TailGNSStage Stage sys ω i₀)
            (tailGNSIsometricDirectSystem Stage sys ω i₀))) F :=
  pullbackInvariantReadout (tailGlobalConjStarRingHom Stage sys ω i₀) R

end NaturalityAndIntertwiners

/-! ## 8. Head–tail bimodule compatibility & Trap T16 non-commutativity witnesses -/

section HeadTailCompatibilityAndNonComm

/-- Lift `unitary (MatStage 1)` into units of `gradedTensorHeadTailErlangenDatum.operatorAlgebra`. -/
def matStageOneUnitaryToDatumUnit :
    unitary (MatStage 1) →* gradedTensorHeadTailErlangenDatum.operatorAlgebraˣ where
  toFun u :=
    { val := ⟨cl11StageOneToRealEndAlgHom (u : MatStage 1), ⟨u.1, rfl⟩⟩
      inv := ⟨cl11StageOneToRealEndAlgHom (star (u : MatStage 1)), ⟨star u.1, rfl⟩⟩
      val_inv := by
        apply Subtype.ext
        change cl11StageOneToRealEndAlgHom (u : MatStage 1) *
            cl11StageOneToRealEndAlgHom (star (u : MatStage 1)) = 1
        rw [← map_mul, Unitary.mul_star_self_of_mem u.prop, map_one]
      inv_val := by
        apply Subtype.ext
        change cl11StageOneToRealEndAlgHom (star (u : MatStage 1)) *
            cl11StageOneToRealEndAlgHom (u : MatStage 1) = 1
        rw [← map_mul, Unitary.star_mul_self_of_mem u.prop, map_one] }
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    exact map_one cl11StageOneToRealEndAlgHom
  map_mul' u v := by
    apply Units.ext
    apply Subtype.ext
    exact map_mul cl11StageOneToRealEndAlgHom (u : MatStage 1) (v : MatStage 1)

/-- The Erlangen conjugation symmetry action of `glideUnitaryMat` on
`gradedTensorHeadTailErlangenDatum` realizes `splitReflectionCliffordAuto` on `Cl(1,1)`. -/
theorem gradedTensorHeadTail_glide_eq_splitReflection (a : CliffordAlgebra q11) :
    (datumEndSymmetryAction gradedTensorHeadTailErlangenDatum
        matStageOneUnitaryToDatumUnit).act
      glideUnitaryMat (gradedTensorHeadTailErlangenDatum.representation a) =
    gradedTensorHeadTailErlangenDatum.representation (splitReflectionCliffordAuto a) := by
  have hstar_mat : star (matrixToCl11StageOne Eplus) = matrixToCl11StageOne Eplus := by
    have hstar : star (glideUnitaryMat : MatStage 1) * (glideUnitaryMat : MatStage 1) = 1 :=
      Unitary.star_mul_self_of_mem glideUnitaryMat.prop
    rw [glideUnitaryMat_val] at hstar
    have hmul : matrixToCl11StageOne Eplus * matrixToCl11StageOne Eplus = 1 := by
      rw [← map_mul, Eplus_sq, map_one]
    calc
      star (matrixToCl11StageOne Eplus)
          = star (matrixToCl11StageOne Eplus) * 1 := (mul_one _).symm
      _ = star (matrixToCl11StageOne Eplus) *
            (matrixToCl11StageOne Eplus * matrixToCl11StageOne Eplus) := by rw [hmul]
      _ = (star (matrixToCl11StageOne Eplus) * matrixToCl11StageOne Eplus) *
            matrixToCl11StageOne Eplus := by rw [mul_assoc]
      _ = 1 * matrixToCl11StageOne Eplus := by rw [hstar]
      _ = matrixToCl11StageOne Eplus := one_mul _
  have hconj :
      cl11StageOneToRealEndAlgHom (matrixToCl11StageOne Eplus) *
          cl11StageOneToRealEndAlgHom (matrixToCl11StageOne (cl11EquivMat a)) *
          cl11StageOneToRealEndAlgHom (matrixToCl11StageOne Eplus) =
        cl11StageOneToRealEndAlgHom
          (matrixToCl11StageOne (cl11EquivMat (splitReflectionCliffordAuto a))) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    rw [cl11EquivMat_splitReflectionCliffordAuto, adjointAlgEquiv_apply]
    rfl
  change cl11StageOneToRealEndAlgHom (glideUnitaryMat : MatStage 1) *
      cl11StageOneToRealEndAlgHom (matrixToCl11StageOne (cl11EquivMat a)) *
      cl11StageOneToRealEndAlgHom (star (glideUnitaryMat : MatStage 1)) =
    cl11StageOneToRealEndAlgHom
      (matrixToCl11StageOne (cl11EquivMat (splitReflectionCliffordAuto a)))
  rw [glideUnitaryMat_val, hstar_mat]
  exact hconj

/-- The same glide reflection expressed in the atom left–right bimodule
`cl11AtomHeadTailBimodule` (`Cl11LeftRightDoubleBridge`), whose left and right factors
commute. -/
theorem gradedTensorHeadTail_glide_atom_bimodule (a : CliffordAlgebra q11) :
    cl11EquivMat (splitReflectionCliffordAuto a) =
      cl11AtomHeadTailBimodule.leftAction Eplus
        (cl11AtomHeadTailBimodule.rightAction (MulOpposite.op Eplus) (cl11EquivMat a)) := by
  rw [cl11EquivMat_splitReflectionCliffordAuto, adjointAlgEquiv_apply, gammaUnit_value]
  change Eplus * cl11EquivMat a * Eplus = Eplus * (cl11EquivMat a * Eplus)
  rw [mul_assoc]

/-- Stage-2 doubled `Cl(1,1)_L / Cl(1,1)_R` compatibility (`cl11LeftRight_commute`) inside
`gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule`. -/
theorem gradedTensorHeadTail_stageTwo_commute
    (x y : Cl11LeftRightDoubleBridge.Cl11) :
    gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule.leftAction x *
        gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule.rightAction y =
      gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule.rightAction y *
        gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule.leftAction x :=
  gradedTensorHeadTailErlangenDatum.symmetryData.stageTwoBimodule.left_right_commute x y

/-- Graded tensor Morita supercommutation and dual-twist glide compatibility
(`Cl11GradedTensorMorita.head_tail_supercommute` & `tensorMatrixEquiv_splitReflection_tmul_parity`). -/
theorem gradedTensorHeadTail_morita_compat
    {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) :
    (∀ {i j : ZMod 2} (x : CliffordAlgebra.evenOdd q11 i) (a : 𝒜 j),
      (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).headHom x *
          (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tailHom a =
        (-1 : ℤˣ) ^ (j * i) •
          ((mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tailHom a *
            (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).headHom x)) ∧
    (∀ (x : CliffordAlgebra q11) (a : A),
      (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv
          (splitReflectionCliffordAuto x ᵍ⊗ₜ θ a) =
        matrixScalarAdjoint (A := A) (Units.mkOfMulEqOne J1 J1 J1_sq)
          ((mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv (x ᵍ⊗ₜ a))) :=
  ⟨fun x a => (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).supercommute x a,
   fun x a => tensorMatrixEquiv_splitReflection_tmul_parity 𝒜 θ hEven hOdd x a⟩

/-- Hilbert–Schmidt standard form compatibility (`stageOnePreGNSHilbertSchmidtReadout_sandwich`,
`_glide`, `_tomita`) coupled with `glideUnitaryCStar` in
`gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm`. -/
theorem gradedTensorHeadTail_hs_glide_compat (a : CliffordAlgebra q11) (A : CStarMatrixStage 1) :
    (gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.preGNSReadout
        ((cstarMatrixTraceState 1).functional.toPreGNS
          (cl11FiberToCStarStageOne (splitReflectionCliffordAuto a))) =
      gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.bimodule.leftAction
          ((CStarMatrix.ofMatrixStarAlgEquiv).symm
            (gradedTensorHeadTailErlangenDatum.symmetryData.glideCStar : CStarMatrixStage 1))
        (gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.bimodule.rightAction
          (MulOpposite.op ((CStarMatrix.ofMatrixStarAlgEquiv).symm
            (gradedTensorHeadTailErlangenDatum.symmetryData.glideCStar : CStarMatrixStage 1)))
          (gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.preGNSReadout
            ((cstarMatrixTraceState 1).functional.toPreGNS
              (cl11FiberToCStarStageOne a))))) ∧
    (gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.tomitaEquiv
        (gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.preGNSReadout
          ((cstarMatrixTraceState 1).functional.toPreGNS
            (cl11GlideImplementer * A * cl11GlideImplementer))) =
      gradedTensorHeadTailErlangenDatum.symmetryData.hsStandardForm.preGNSReadout
        ((cstarMatrixTraceState 1).functional.toPreGNS
          (cl11GlideImplementer * star A * cl11GlideImplementer))) := by
  refine ⟨?_, ?_⟩
  · have h := stageOnePreGNSHilbertSchmidtReadout_glide a
    rw [leftActionLinear_apply, rightActionLinear_apply] at h
    dsimp [gradedTensorHeadTailErlangenDatum, gradedTensorHeadTailSymmetryData,
      GradedTensorHeadTailSymmetryData.glideCStar, GradedTensorHeadTailSymmetryData.hsStandardForm]
    rw [glideUnitaryCStar_val]
    exact h
  · exact stageOnePreGNSHilbertSchmidtReadout_tomita_glide A

/-- Finite head–tail bond naturality from `SplitCliffordHeadMorita.finiteHeadMatrixEquiv_bond`. -/
theorem gradedTensorHeadTail_splitHead_bond_naturality (m n : ℕ) (h : m ≤ n) :
    (finiteHeadMatrixEquiv n).toAlgHom.comp
        (InfoGeometry.Canonical.SplitCliffordHeadTailTower.splitCliffordHeadTailMap 1 m n h) =
      (InfoGeometry.Canonical.SplitCliffordDirectLimit.splitCliffordMap m n h).mapMatrix.comp
        (finiteHeadMatrixEquiv m).toAlgHom :=
  finiteHeadMatrixEquiv_bond m n h

/-- Bimodule compatibility theorem for `ConditionalExpectationData` on a supplied
`TensorInductiveLimit` (kept distinct from `RingColimit`). -/
theorem conditionalExpectation_bimodule_compat
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    (L : TensorInductiveLimit bond) (n : ℕ)
    (CE : L.ConditionalExpectation n) (a b : A n) (x : L.AInf) :
    (mkConditionalExpectationData L n CE).expectation.E
        ((mkConditionalExpectationData L n CE).leftMul a
          ((mkConditionalExpectationData L n CE).rightMul b x)) =
      a * (mkConditionalExpectationData L n CE).expectation.E x * b :=
  (mkConditionalExpectationData L n CE).bimodule_law a b x

/-! ### Non-commutativity witnesses (Trap T16 & mathematical fidelity) -/

/-- Trap T16 witness: the `Cl(1,1)` representation in `gradedTensorHeadTailErlangenDatum`
on `CuntzMatrixTraceHilbertColimit` is genuinely noncommutative (`A * B ≠ B * A`). -/
theorem gradedTensorHeadTail_representation_noncomm :
    gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)) *
        gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)) ≠
      gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)) *
        gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)) := by
  intro h
  have h1 :
      cl11StageOneRepresentedOperator
          (matrixToCl11StageOne (Eplus * Eminus)) =
        cl11StageOneRepresentedOperator
          (matrixToCl11StageOne (Eminus * Eplus)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := LinearMap.congr_fun h v
    change (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)))
        (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)) v) =
      (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)))
        (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)) v)
      at hv
    simp only [gradedTensorHeadTailErlangenDatum, AlgHom.toLieHom_apply,
      cl11ToRealEndAlgHom_apply, cl11EquivMat_iota_pos, cl11EquivMat_iota_neg] at hv
    change (cl11StageOneRepresentedOperator (matrixToCl11StageOne Eplus) *
        cl11StageOneRepresentedOperator (matrixToCl11StageOne Eminus)) v =
      (cl11StageOneRepresentedOperator (matrixToCl11StageOne Eminus) *
        cl11StageOneRepresentedOperator (matrixToCl11StageOne Eplus)) v at hv
    rw [← cl11StageOneRepresentedOperator_mul, ← cl11StageOneRepresentedOperator_mul,
      ← map_mul, ← map_mul] at hv
    exact hv
  have h2 : matrixToCl11StageOne (Eplus * Eminus) =
      matrixToCl11StageOne (Eminus * Eplus) :=
    cl11StageOneRepresentedOperator_injective h1
  have h3 : Eplus * Eminus = Eminus * Eplus :=
    matrixToCl11StageOne.injective h2
  have h01 := congrArg (fun M : InfoGeometry.Clifford.Cl11Matrix.Mat2 => M 0 1) h3
  norm_num [Eplus, Eminus, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Trap T16 witness: the pushed-forward `MatStage 1` operators in
`CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit` do not commute. -/
theorem cl11StageOneToCuntzOp_noncomm :
    cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eplus) *
        cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eminus) ≠
      cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eminus) *
        cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eplus) := by
  intro h
  apply gradedTensorHeadTail_representation_noncomm
  apply LinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h v
  change (cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eplus))
      (cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eminus) v) =
    (cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eminus))
      (cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eplus) v) at hv
  simp only [cl11StageOneToCuntzOpStarRingHom_apply] at hv
  change (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)))
      (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)) v) =
    (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (0, 1)))
      (gradedTensorHeadTailErlangenDatum.representation (CliffordAlgebra.ι q11 (1, 0)) v)
  simp only [gradedTensorHeadTailErlangenDatum, AlgHom.toLieHom_apply,
    cl11ToRealEndAlgHom_apply, cl11EquivMat_iota_pos, cl11EquivMat_iota_neg]
  exact hv

/-- Trap T16 witness: the graded tensor Morita presentation `tensorMatrixEquiv` preserves
strict non-commutativity (`A * B ≠ B * A`). -/
theorem gradedTensorMorita_noncomm
    {A : Type*} [Ring A] [Algebra ℝ A] [Nontrivial A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) :
    (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv.symm
          (Matrix.single (0 : Fin 2) 1 (1 : A)) *
        (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv.symm
          (Matrix.single 1 0 1) ≠
      (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv.symm
          (Matrix.single (1 : Fin 2) 0 (1 : A)) *
        (mkGradedHeadTailMoritaPackage 𝒜 θ hEven hOdd).tensorEquiv.symm
          (Matrix.single 0 1 1) :=
  tensor_matrix_units_noncomm 𝒜 θ hEven hOdd

end HeadTailCompatibilityAndNonComm

end InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction
