/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenBase
import InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
import InfoGeometry.Canonical.FilteredGNSVacuumState
import InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
import InfoGeometry.Canonical.Cl11LeftRightDoubleBridge
import InfoGeometry.Canonical.SplitCliffordHeadMorita
import InfoGeometry.Canonical.TensorColimitExpectation
import InfoGeometry.Clifford.Cl11GradedTensorUntwist
import InfoGeometry.Clifford.Cl11GradedTensorMorita
import InfoGeometry.OperatorAlgebra.SymmetryInvariants


/-!
# Unified Head–Tail Erlangen Construction (`CuntzTraceDatum` & `GradedTensorHeadTailDatum`)

Head–tail concrete Erlangen datum constructions extracted from
`GradedTensorGNSErlangenConstruction` on top of `GradedTensorGNSErlangenBase`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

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

attribute [local instance 2000] representedClosureSpectralOrder
attribute [local instance 2000] representedClosureSpectralStarOrderedRing
attribute [local instance] cstarMatrixStageRealCFC cstarMatrixStageNonnegSpectrum


section ErlangenConstructions

/-- Concrete witness of `GNSColimitInvariantData` on the Cuntz matrix trace tower. -/
def cuntzGNSColimitInvariantDataWitness :
    GNSColimitInvariantData CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily :=
  (gnsColimitErlangenDatum CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0).invariantData

/-- Concrete witness of `GNSColimitStageInvariantData` at stage `0` of the Cuntz
matrix trace tower. -/
def cuntzGNSColimitStageInvariantDataWitness :
    GNSColimitStageInvariantData CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0 :=
  (gnsColimitStageErlangenDatum CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0).invariantData

section CuntzTraceDatum

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

private def cuntzVacuum0 : CuntzMatrixTraceHilbertColimit :=
  globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0

/-- Cyclicity of `representedVacuumFunctional CStarMatrixStage cstarMatrixInductiveSystem
cstarMatrixTraceStateFamily 0` on the full represented C⋆ closure. -/
theorem cuntzRepresentedVacuumState_cyclic
    (a b : representedCStarClosure CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily) :
    representedVacuumFunctional CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0 (a * b) =
    representedVacuumFunctional CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0 (b * a) := by
  refine representedVacuumFunctional_cyclic_of_stage_cyclic CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0 (fun n A B => ?_) a b
  change cstarMatrixPositiveTraceFunctional n (A * B) =
    cstarMatrixPositiveTraceFunctional n (B * A)
  rw [cstarMatrixPositiveTraceFunctional_apply, cstarMatrixPositiveTraceFunctional_apply,
    map_mul, map_mul]
  exact matrixTraceState_mul_comm n _ _

/-- Tracial `ErlangenGroupoidSymmetryPackage` on `RingColimit` (kept strictly separate
from `Algebra ℂ` since `RingColimit` has no `Algebra ℂ` instance). -/
def ringColimitSymmetryPackage :
    ErlangenGroupoidSymmetryPackage RingColimit ℂ :=
  ErlangenGroupoidSymmetryPackage.ofTracialReadout RingColimit ℂ
    ⟨1, IsStarProjection.one RingColimit⟩
    ringColimitTraceReadout
    ringColimitTraceReadout_cyclic

/-- Invariant data for `cuntzTraceErlangenDatum` coupling `representedCStarClosure`,
`RingColimit`, `ringColimitToGNSHilbertOp`, and `ringColimitToGNSVector`. -/
abbrev CuntzTraceInvariantData :=
  GenericCuntzTraceInvariantData CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily CuntzMatrixTraceHilbertColimit

set_option maxHeartbeats 200000 in
/-- Concrete invariant data instance for `cuntzTraceErlangenDatum`. -/
def cuntzTraceInvariantData : CuntzTraceInvariantData :=
  mkGenericCuntzTraceInvariantData CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily CuntzMatrixTraceHilbertColimit 0
    cuntzRepresentedVacuumState_cyclic
    ringColimitTraceReadout
    (tracialInvariantReadout ringColimitTraceReadout ringColimitTraceReadout_cyclic)
    ringColimitToGNSHilbertOp
    ringColimitToGNSVector

/-- Concrete `Type 0` `Erlangen20Datum` over `ℂ` on `CuntzMatrixTraceHilbertColimit`,
with verified tracial invariance on `representedCStarClosure` and `RingColimit`. -/
def cuntzTraceErlangenDatum :
    Erlangen20Datum ℂ
      (GNSHilbertColimit CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily)
      (representedCStarClosure CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily)
      (ErlangenGroupoidSymmetryPackage
        (representedCStarClosure CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily) ℂ)
      CuntzTraceInvariantData :=
  gnsColimitWithTracialErlangenDatum CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily
    (representedVacuumFunctional CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)
    cuntzRepresentedVacuumState_cyclic
    cuntzTraceInvariantData

private theorem matrixStageToCuntzHilbert_commutes (n : ℕ) (c : ℂ) :
    matrixStageToCuntzHilbertOp n (algebraMap ℂ (MatrixStage n) c) =
      algebraMap ℂ (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) c := by
  apply ringColimit_operator_eq_of_vector_eq
  intro x
  obtain ⟨x', rfl⟩ := algebraicCarrierRingEquiv.surjective x
  induction x' using DirectLimit.induction with
  | _ m B =>
      let k := max n m
      let hk1 : n ≤ k := le_max_left n m
      let hk2 : m ≤ k := le_max_right n m
      have hs1 : ringColimitInclusion n (algebraMap ℂ (MatrixStage n) c) =
          ringColimitInclusion k (algebraMap ℂ (MatrixStage k) c) := by
        rw [← ringColimit_stage_transition hk1 (algebraMap ℂ (MatrixStage n) c)]
        exact congrArg (ringColimitInclusion k) ((concreteMap hk1).toAlgHom.commutes c)
      have hs2 : ringColimitInclusion m B = ringColimitInclusion k (concreteMap hk2 B) :=
        (ringColimit_stage_transition hk2 B).symm
      have hsmul : algebraMap ℂ (MatrixStage k) c * concreteMap hk2 B = c • concreteMap hk2 B :=
        (Algebra.smul_def c (concreteMap hk2 B)).symm
      have hlhs :
          matrixStageToCuntzHilbertOp n (algebraMap ℂ (MatrixStage n) c)
              (ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection m B))) =
            ringColimitToGNSVector (ringColimitInclusion k (c • concreteMap hk2 B)) := by
        rw [algebraicCarrierRingEquiv_stage, ← ringColimitToGNSHilbertOp_stage_apply n,
          ← ringColimitToGNSVector_mul_action, hs1, hs2, ← ringColimitInclusion_mul, hsmul]
      have hrhs :
          (algebraMap ℂ (CuntzMatrixTraceHilbertColimit →L[ℂ]
              CuntzMatrixTraceHilbertColimit) c)
            (ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection m B))) =
            c • ringColimitToGNSVector (ringColimitInclusion k (concreteMap hk2 B)) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          algebraicCarrierRingEquiv_stage, hs2]
      change matrixStageToCuntzHilbertOp n (algebraMap ℂ (MatrixStage n) c)
          (ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection m B))) =
        (algebraMap ℂ (CuntzMatrixTraceHilbertColimit →L[ℂ]
          CuntzMatrixTraceHilbertColimit) c)
          (ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection m B)))
      rw [hlhs, hrhs]
      apply ext_inner_left ℂ
      intro z
      exact congrFun (ringColimitToGNSVector_denseRange.equalizer
        (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
        (funext fun y => by
          obtain ⟨y', rfl⟩ := algebraicCarrierRingEquiv.surjective y
          induction y' using DirectLimit.induction with
          | _ p D =>
              change ⟪ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection p D)),
                  ringColimitToGNSVector (ringColimitInclusion k (c • concreteMap hk2 B))⟫_ℂ =
                ⟪ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection p D)),
                  c • ringColimitToGNSVector (ringColimitInclusion k (concreteMap hk2 B))⟫_ℂ
              let K := max k p
              have hK1 : k ≤ K := le_max_left k p
              have hK2 : p ≤ K := le_max_right k p
              rw [algebraicCarrierRingEquiv_stage, inner_smul_right,
                ringColimitToGNSVector_inner, ringColimitToGNSVector_inner,
                ← ringColimit_stage_transition hK2 D, ringColimit_star_inclusion,
                ← ringColimit_stage_transition hK1 (c • concreteMap hk2 B),
                ← ringColimit_stage_transition hK1 (concreteMap hk2 B),
                ← ringColimitInclusion_mul, ← ringColimitInclusion_mul,
                ringColimitTraceReadout_stage, ringColimitTraceReadout_stage,
                map_smul (concreteMap hK1) c (concreteMap hk2 B),
                mul_smul_comm]
              simp only [matrixTraceState, matrixTraceFunctional_apply, Matrix.trace_smul,
                smul_eq_mul]
              ring)) z

private theorem matrixStageToCuntzHilbert_star (n : ℕ) (A : MatrixStage n) :
    matrixStageToCuntzHilbertOp n (star A) = star (matrixStageToCuntzHilbertOp n A) := by
  have h := ringColimitToGNSHilbertOp_star (ringColimitInclusion n A : RingColimit)
  dsimp only [ringColimitOpHom] at h
  rw [ringColimit_star_inclusion n A, ringColimitToGNSHilbertOp_stage_apply,
    ringColimitToGNSHilbertOp_stage_apply] at h
  exact h

/-- Complex `StarAlgHom` from `MatrixStage n` into bounded operators on
`CuntzMatrixTraceHilbertColimit`, upgrading `matrixStageToCuntzHilbertRingHom n`. -/
def matrixStageToCuntzHilbertStarAlgHom (n : ℕ) :
    MatrixStage n →⋆ₐ[ℂ]
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) where
  toFun := matrixStageToCuntzHilbertOp n
  map_one' := (matrixStageToCuntzHilbertRingHom n).map_one
  map_mul' := (matrixStageToCuntzHilbertRingHom n).map_mul
  map_zero' := (matrixStageToCuntzHilbertRingHom n).map_zero
  map_add' := (matrixStageToCuntzHilbertRingHom n).map_add
  commutes' := matrixStageToCuntzHilbert_commutes n
  map_star' := matrixStageToCuntzHilbert_star n

@[simp] theorem matrixStageToCuntzHilbertStarAlgHom_apply (n : ℕ) (A : MatrixStage n) :
    matrixStageToCuntzHilbertStarAlgHom n A = matrixStageToCuntzHilbertOp n A :=
  rfl

/-- Stage-`n` `MatrixStage n` specialization of `cuntzTraceErlangenDatum` on
`CuntzMatrixTraceHilbertColimit`. -/
def cuntzTraceStageErlangenDatum (n : ℕ) :
    Erlangen20Datum ℂ
      CuntzMatrixTraceHilbertColimit
      (MatrixStage n)
      (ErlangenGroupoidSymmetryPackage (MatrixStage n) ℂ)
      (ErlangenStateInvariantPackage (MatrixStage n) ℂ) where
  operatorAlgebra :=
    (matrixStageToCuntzHilbertStarAlgHom n).toAlgHom.range.map
      (clmToComplexEndAlgHom CuntzMatrixTraceHilbertColimit)
  representation :=
    ((clmToComplexEndAlgHom CuntzMatrixTraceHilbertColimit).comp
      (matrixStageToCuntzHilbertStarAlgHom n).toAlgHom).toLieHom
  representation_mem A := ⟨matrixStageToCuntzHilbertStarAlgHom n A, ⟨A, rfl⟩, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofTracialReadout (MatrixStage n) ℂ
      ⟨1, IsStarProjection.one _⟩
      (matrixTraceState n)
      (matrixTraceState_mul_comm n)
  invariantData :=
    ErlangenStateInvariantPackage.ofTracial
      (matrixTraceState n)
      (matrixTraceState_mul_comm n)

end CuntzTraceDatum

/-! ## 5. Real-vs-Complex Clifford Bridge & `gradedTensorHeadTailErlangenDatum` -/

section GradedTensorHeadTailDatum

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

/-- Equivalence `CliffordAlgebra q11 ≃ₐ[ℝ] MatStage 1` composing the Pauli matrix
isomorphism `cl11EquivMat` with the stage-1 reindexing `matrixToCl11StageOne`. -/
def cl11ToStageOneAlgEquiv : CliffordAlgebra q11 ≃ₐ[ℝ] MatStage 1 :=
  cl11EquivMat.trans matrixToCl11StageOne

@[simp] theorem cl11ToStageOneAlgEquiv_apply (x : CliffordAlgebra q11) :
    cl11ToStageOneAlgEquiv x = matrixToCl11StageOne (cl11EquivMat x) :=
  rfl

private def matrixStageOneToCuntzOpStarRingHom :
    MatrixStage 1 →⋆+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  ⟨matrixStageToCuntzHilbertRingHom 1, matrixStageToCuntzHilbert_star 1⟩

/-- Unital `StarRingHom` from `CStarMatrixStage 1` to bounded operators on
`CuntzMatrixTraceHilbertColimit`, directly wrapping `stageToGNSHilbertStarRingHom 1`. -/
def cstarStageOneToCuntzOpStarRingHom :
    CStarMatrixStage 1 →⋆+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  matrixStageOneToCuntzOpStarRingHom.comp
    ⟨{ toFun := fun A =>
          (CStarMatrix.ofMatrixStarAlgEquiv : MatrixStage 1 ≃⋆ₐ[ℂ] CStarMatrixStage 1).symm A
       map_one' := map_one _
       map_mul' := fun A B => map_mul _ A B
       map_zero' := map_zero _
       map_add' := fun A B => map_add _ A B },
     fun A =>
       map_star (CStarMatrix.ofMatrixStarAlgEquiv : MatrixStage 1 ≃⋆ₐ[ℂ] CStarMatrixStage 1).symm A⟩

@[simp] theorem cstarStageOneToCuntzOpStarRingHom_apply (A : CStarMatrixStage 1) :
    cstarStageOneToCuntzOpStarRingHom A =
      matrixStageToCuntzHilbertOp 1
        ((CStarMatrix.ofMatrixStarAlgEquiv : MatrixStage 1 ≃⋆ₐ[ℂ] CStarMatrixStage 1).symm A) :=
  rfl

/-- Unital `StarRingHom` from `MatStage 1` into bounded operators on
`CuntzMatrixTraceHilbertColimit`, factoring through `cl11StageOneToCStarMatrixStarRingHom`. -/
def cl11StageOneToCuntzOpStarRingHom :
    MatStage 1 →⋆+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  cstarStageOneToCuntzOpStarRingHom.comp cl11StageOneToCStarMatrixStarRingHom

@[simp] theorem cl11StageOneToCuntzOpStarRingHom_apply (X : MatStage 1) :
    cl11StageOneToCuntzOpStarRingHom X = cl11StageOneRepresentedOperator X := by
  change matrixStageToCuntzHilbertOp 1
      ((CStarMatrix.ofMatrixStarAlgEquiv : MatrixStage 1 ≃⋆ₐ[ℂ] CStarMatrixStage 1).symm
        (CStarMatrix.ofMatrixStarAlgEquiv (coherentComplexifyClStage 1 X))) =
    cl11StageOneRepresentedOperator X
  rw [(CStarMatrix.ofMatrixStarAlgEquiv :
      MatrixStage 1 ≃⋆ₐ[ℂ] CStarMatrixStage 1).symm_apply_apply,
    ← ringColimitToGNSHilbertOp_stage_apply 1,
    ← cl11StageOneRepresentedOperator_eq_ringColimit]

/-- Real algebra homomorphism `MatStage 1 →ₐ[ℝ] Module.End ℝ CuntzMatrixTraceHilbertColimit`
obtained by restricting scalars from `ℂ` to `ℝ` at the target Hilbert space. -/
def cl11StageOneToRealEndAlgHom :
    MatStage 1 →ₐ[ℝ] Module.End ℝ CuntzMatrixTraceHilbertColimit where
  toRingHom :=
    (clmComplexToRealEndRingHom CuntzMatrixTraceHilbertColimit).comp
      cl11StageOneToCuntzOpStarRingHom.toRingHom
  commutes' r := by
    ext v
    have hcoh :
        coherentComplexifyClStage 1 (algebraMap ℝ (MatStage 1) r) =
          (r : ℂ) • (1 : MatrixStage 1) := by
      rw [Algebra.algebraMap_eq_smul_one,
        map_smul (coherentComplexifyClStage 1),
        map_one (coherentComplexifyClStage 1),
        ← algebraMap_smul ℂ r (1 : MatrixStage 1)]
      rfl
    have hop :
        cl11StageOneRepresentedOperator (algebraMap ℝ (MatStage 1) r) =
          matrixStageToCuntzHilbertOp 1
            (coherentComplexifyClStage 1 (algebraMap ℝ (MatStage 1) r)) :=
      (cl11StageOneRepresentedOperator_eq_ringColimit _).trans
        (ringColimitToGNSHilbertOp_stage_apply 1 _)
    change (cl11StageOneToCuntzOpStarRingHom (algebraMap ℝ (MatStage 1) r)) v =
      (algebraMap ℝ (Module.End ℝ CuntzMatrixTraceHilbertColimit) r) v
    rw [cl11StageOneToCuntzOpStarRingHom_apply]
    have hsmul :
        (matrixStageToCuntzHilbertStarAlgHom 1) ((r : ℂ) • (1 : MatrixStage 1)) =
          (r : ℂ) • matrixStageToCuntzHilbertOp 1 1 :=
      map_smul (matrixStageToCuntzHilbertStarAlgHom 1) (r : ℂ) (1 : MatrixStage 1)
    have hone :
        matrixStageToCuntzHilbertOp 1 1 =
          (1 : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
      (matrixStageToCuntzHilbertRingHom 1).map_one
    have hsmul' :
        matrixStageToCuntzHilbertOp 1 ((r : ℂ) • (1 : MatrixStage 1)) =
          (r : ℂ) • (1 : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) := by
      rw [← hone]
      exact hsmul
    rw [hop, hcoh, hsmul', smul_apply, one_apply_eq_self, Module.algebraMap_end_apply]
    exact (algebraMap_smul ℂ r v).symm

@[simp] theorem cl11StageOneToRealEndAlgHom_apply
    (X : MatStage 1) (v : CuntzMatrixTraceHilbertColimit) :
    cl11StageOneToRealEndAlgHom X v = cl11StageOneRepresentedOperator X v :=
  congrArg (fun f => f v) (cl11StageOneToCuntzOpStarRingHom_apply X)

/-- Real algebra homomorphism `CliffordAlgebra q11 →ₐ[ℝ] Module.End ℝ CuntzMatrixTraceHilbertColimit`
factoring explicitly through `cl11ToStageOneAlgEquiv` and `cl11StageOneToRealEndAlgHom`. -/
def cl11ToRealEndAlgHom :
    CliffordAlgebra q11 →ₐ[ℝ] Module.End ℝ CuntzMatrixTraceHilbertColimit :=
  cl11StageOneToRealEndAlgHom.comp cl11ToStageOneAlgEquiv.toAlgHom

@[simp] theorem cl11ToRealEndAlgHom_apply
    (a : CliffordAlgebra q11) (v : CuntzMatrixTraceHilbertColimit) :
    cl11ToRealEndAlgHom a v =
      cl11StageOneRepresentedOperator (matrixToCl11StageOne (cl11EquivMat a)) v :=
  congrArg (fun f => f v)
    (cl11StageOneToCuntzOpStarRingHom_apply (matrixToCl11StageOne (cl11EquivMat a)))

/-- Distinguished Klein-glide unitary in `MatStage 1`. -/
def glideUnitaryMat : unitary (MatStage 1) :=
  ⟨matrixToCl11StageOne Eplus, by
    have hstar : star (matrixToCl11StageOne Eplus) = matrixToCl11StageOne Eplus := by
      change Matrix.transpose (matrixToCl11StageOne Eplus) = matrixToCl11StageOne Eplus
      simp only [matrixToCl11StageOne, InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo,
        Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv]
      rw [Matrix.transpose_reindex]
      rw [show Matrix.transpose (Eplus : InfoGeometry.Clifford.Cl11Matrix.Mat2) = Eplus by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Eplus]]
    have hsq : matrixToCl11StageOne Eplus * matrixToCl11StageOne Eplus = 1 := by
      rw [← map_mul, Eplus_sq, map_one]
    rw [Unitary.mem_iff, hstar, hsq]
    exact ⟨rfl, rfl⟩⟩

@[simp] theorem glideUnitaryMat_val :
    (glideUnitaryMat : MatStage 1) = matrixToCl11StageOne Eplus :=
  rfl

/-- Distinguished Klein-glide unitary pushed forward to `CStarMatrixStage 1`. -/
def glideUnitaryCStar : unitary (CStarMatrixStage 1) :=
  Unitary.map (StarMonoidHom.ofClass cl11StageOneToCStarMatrixStarRingHom) glideUnitaryMat

@[simp] theorem glideUnitaryCStar_val :
    (glideUnitaryCStar : CStarMatrixStage 1) = cl11GlideImplementer := by
  change cl11StageOneToCStarMatrix (matrixToCl11StageOne Eplus) =
    cl11FiberToCStarStageOne (CliffordAlgebra.ι q11 (1, 0))
  unfold cl11FiberToCStarStageOne
  rw [cl11EquivMat_iota_pos]

/-- Distinguished Klein-glide unitary pushed forward to bounded operators on
`CuntzMatrixTraceHilbertColimit`. -/
def glideUnitaryColimit :
    unitary (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  Unitary.map (StarMonoidHom.ofClass cl11StageOneToCuntzOpStarRingHom) glideUnitaryMat

@[simp] theorem glideUnitaryColimit_val :
    (glideUnitaryColimit :
        CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) =
      cl11StageOneRepresentedOperator (matrixToCl11StageOne Eplus) := by
  change cl11StageOneToCuntzOpStarRingHom (matrixToCl11StageOne Eplus) = _
  rw [cl11StageOneToCuntzOpStarRingHom_apply]

/-- Unital `StarRingHom` embedding `RingColimit` into bounded operators on
`CuntzMatrixTraceHilbertColimit`, combining `ringColimitOpHom` and
`ringColimitToGNSHilbertOp_star`. -/
def ringColimitToCuntzOpStarRingHom :
    RingColimit →⋆+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  ⟨ringColimitOpHom, ringColimitToGNSHilbertOp_star⟩

@[simp] theorem ringColimitToCuntzOpStarRingHom_apply (x : RingColimit) :
    ringColimitToCuntzOpStarRingHom x = ringColimitToGNSHilbertOp.hom x :=
  rfl

/-- Data-bearing symmetry bundle for `gradedTensorHeadTailErlangenDatum`, keeping
`ℝ`-graded tensor/bimodule layers and `ℂ`-Hilbert/groupoid layers strictly distinct. -/
def GradedTensorHeadTailSymmetryData :=
  ErlangenGroupoidPushforwardData (MatStage 1) (CStarMatrixStage 1) ×
  ErlangenGroupoidPushforwardData (MatStage 1)
    (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) ×
  ErlangenGroupoidPushforwardData RingColimit
    (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) ×
  ErlangenGroupoidSymmetryPackage (MatStage 1) ℝ ×
  ErlangenGroupoidSymmetryPackage (CStarMatrixStage 1) ℂ ×
  ((CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11) ≃ₐ[ℝ]
    Block2 (CliffordAlgebra q11)) ×
  GradedHeadTailMoritaPackage (trivialGrading ℝ) ×
  GradedHeadTailMoritaPackage
    (InfoGeometry.Canonical.SplitCliffordDirectLimitRingShift.splitCliffordTailGrade 0) ×
  HeadTailBimodulePackage ℝ Atom Atom Atomᵐᵒᵖ ×
  HeadTailBimodulePackage ℝ StageTwo
    Cl11LeftRightDoubleBridge.Cl11 Cl11LeftRightDoubleBridge.Cl11 ×
  HSStandardFormBimodulePackage ×
  unitary (MatStage 1) ×
  unitary (CStarMatrixStage 1) ×
  unitary (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)

def GradedTensorHeadTailSymmetryData.stageTwoBimodule
    (P : GradedTensorHeadTailSymmetryData) :
    HeadTailBimodulePackage ℝ StageTwo
      Cl11LeftRightDoubleBridge.Cl11 Cl11LeftRightDoubleBridge.Cl11 := P.2.2.2.2.2.2.2.2.2.1

def GradedTensorHeadTailSymmetryData.hsStandardForm
    (P : GradedTensorHeadTailSymmetryData) : HSStandardFormBimodulePackage := P.2.2.2.2.2.2.2.2.2.2.1

def GradedTensorHeadTailSymmetryData.glideCStar
    (P : GradedTensorHeadTailSymmetryData) : unitary (CStarMatrixStage 1) := P.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Data-bearing invariant bundle for `gradedTensorHeadTailErlangenDatum`. -/
def GradedTensorHeadTailInvariantData :=
  ErlangenStateInvariantPackage (MatStage 1) ℝ ×
  ErlangenStateInvariantPackage (CStarMatrixStage 1) ℂ ×
  ErlangenStateInvariantPackage RingColimit ℂ ×
  ((CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) → ℂ) ×
  ((cstarMatrixTraceState 1).functional.PreGNS →ₗ[ℂ] HS2) ×
  (RingColimit → CuntzMatrixTraceHilbertColimit) ×
  (InfoGeometry.Canonical.SplitCliffordDirectLimit.SplitCliffordInfinity ≃ₐ[ℝ]
    Matrix (Fin 2) (Fin 2)
      (InfoGeometry.Canonical.SplitCliffordDirectLimitRingShift.SplitCliffordTailInfinity 0))

private theorem normalizedTrace_mul_comm (n : ℕ) (X Y : MatStage n) :
    normalizedTrace n (X * Y) = normalizedTrace n (Y * X) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

/-- Concrete symmetry data instance for `gradedTensorHeadTailErlangenDatum`. -/
def gradedTensorHeadTailSymmetryData : GradedTensorHeadTailSymmetryData :=
  (ErlangenGroupoidPushforwardData.ofStarRingHom cl11StageOneToCStarMatrixStarRingHom,
    ErlangenGroupoidPushforwardData.ofStarRingHom cl11StageOneToCuntzOpStarRingHom,
    ErlangenGroupoidPushforwardData.ofStarRingHom ringColimitToCuntzOpStarRingHom,
    ErlangenGroupoidSymmetryPackage.ofTracialReadout (MatStage 1) ℝ
      ⟨1, IsStarProjection.one _⟩ (normalizedTrace 1) (normalizedTrace_mul_comm 1),
    ErlangenGroupoidSymmetryPackage.ofTracialReadout (CStarMatrixStage 1) ℂ
      ⟨1, IsStarProjection.one _⟩
      (fun A => (cstarMatrixTraceState 1).functional A)
      (fun A B => by
        change matrixTraceState 1 (CStarMatrix.ofMatrixStarAlgEquiv.symm (A * B)) =
          matrixTraceState 1 (CStarMatrix.ofMatrixStarAlgEquiv.symm (B * A))
        rw [map_mul, map_mul]
        exact matrixTraceState_mul_comm 1 _ _),
    untwistEquiv q11,
    trivialRealGradedMoritaPackage,
    splitCliffordInfinityMoritaPackage,
    cl11AtomHeadTailBimodule,
    cl11StageTwoHeadTailBimodule,
    hsStandardFormBimodulePackage,
    glideUnitaryMat,
    glideUnitaryCStar,
    glideUnitaryColimit)

/-- Concrete invariant data instance for `gradedTensorHeadTailErlangenDatum`. -/
def gradedTensorHeadTailInvariantData : GradedTensorHeadTailInvariantData :=
  (ErlangenStateInvariantPackage.ofTracial
      (normalizedTrace 1) (normalizedTrace_mul_comm 1),
    ErlangenStateInvariantPackage.ofTracial
      (fun A => (cstarMatrixTraceState 1).functional A)
      (fun A B => by
        change matrixTraceState 1 (CStarMatrix.ofMatrixStarAlgEquiv.symm (A * B)) =
          matrixTraceState 1 (CStarMatrix.ofMatrixStarAlgEquiv.symm (B * A))
        rw [map_mul, map_mul]
        exact matrixTraceState_mul_comm 1 _ _),
    ErlangenStateInvariantPackage.ofTracial
      ringColimitTraceReadout ringColimitTraceReadout_cyclic,
    (fun T => ⟪cuntzVacuum0, T cuntzVacuum0⟫_ℂ),
    stageOnePreGNSHilbertSchmidtReadout,
    ringColimitToGNSVector,
    splitInfinityMatrixEquiv)

/-- Unified `Erlangen20Datum` over `ℝ` acting on `CuntzMatrixTraceHilbertColimit` via
`cl11ToRealEndAlgHom`, packaging the graded tensor untwist/Morita layer, head–tail
bimodules, Hilbert–Schmidt standard form, `RingColimit` comparison, and star-projection /
partial-isometry groupoid pushforwards. -/
def gradedTensorHeadTailErlangenDatum :
    Erlangen20Datum ℝ
      CuntzMatrixTraceHilbertColimit
      (CliffordAlgebra q11)
      GradedTensorHeadTailSymmetryData
      GradedTensorHeadTailInvariantData where
  operatorAlgebra := cl11StageOneToRealEndAlgHom.range
  representation := cl11ToRealEndAlgHom.toLieHom
  representation_mem x := ⟨matrixToCl11StageOne (cl11EquivMat x), rfl⟩
  symmetryData := gradedTensorHeadTailSymmetryData
  invariantData := gradedTensorHeadTailInvariantData

end GradedTensorHeadTailDatum

end ErlangenConstructions

end InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction
