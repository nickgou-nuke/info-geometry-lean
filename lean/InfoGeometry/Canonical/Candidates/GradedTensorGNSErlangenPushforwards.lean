/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
import InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenBase
import InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenHeadTail
import InfoGeometry.Canonical.FilteredGNSVacuumState
import InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
import InfoGeometry.OperatorAlgebra.SymmetryInvariants

/-!
# Groupoid Pushforwards for the Graded-Tensor Erlangen Construction

Section 6 (`GroupoidPushforwards`) extracted from
`GradedTensorGNSErlangenConstruction` on top of
`GradedTensorGNSErlangenBase` and `GradedTensorGNSErlangenHeadTail`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

noncomputable section

namespace InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction

open CategoryTheory
open scoped ComplexOrder InnerProductSpace Matrix TensorProduct
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.CuntzMatrixRingColimitHestenesBridge
open InfoGeometry.Canonical.CuntzMatrixRingModuleComparisonBridge
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.Cl11CuntzCoherentIndexTopologicalBridge
open InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge
open InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
open InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertColimit
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open CStarStateColimit.Native.FilteredGNSGlobalStageRepresentation

/-! ## 6. Groupoid pushforwards (`MatStage 1`, `Stage i`, `RingColimit`) -/

section GroupoidPushforwards

section StageTransitionPushforwards

universe u
variable {I : Type u} [Preorder I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)

/-- Unital `StarRingHom` underlying the stage transition `sys.map hij : Stage i →⋆ₐ[ℂ] Stage j`. -/
def stageTransitionStarRingHom {i j : I} (hij : i ≤ j) : Stage i →⋆+* Stage j :=
  StarRingHom.ofClass (sys.map hij)

/-- Pushforward of `ActionGroupoid` along a stage transition `sys.map hij`. -/
def stageTransitionUnitaryGroupoidMap {i j : I} (hij : i ≤ j) :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid (Stage i) ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid (Stage j) :=
  unitaryActionGroupoidMap (stageTransitionStarRingHom Stage sys hij)

/-- Pushforward of `PartialIsometryGroupoid` along a stage transition `sys.map hij`. -/
def stageTransitionPartialIsometryGroupoidMap {i j : I} (hij : i ≤ j) :
    PartialIsometryGroupoid.Projection (Stage i) ⥤
      PartialIsometryGroupoid.Projection (Stage j) :=
  partialIsometryGroupoidMap (stageTransitionStarRingHom Stage sys hij)

theorem stageTransition_unitaryActionToPartialIsometry_naturality {i j : I} (hij : i ≤ j) :
    stageTransitionUnitaryGroupoidMap Stage sys hij ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        stageTransitionPartialIsometryGroupoidMap Stage sys hij :=
  unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry
    (stageTransitionStarRingHom Stage sys hij)

theorem stageTransitionStarRingHom_id (i : I) :
    stageTransitionStarRingHom Stage sys (le_refl i) = StarRingHom.id (Stage i) := by
  ext a
  change sys.map (le_refl i) a = a
  rw [sys.map_id]
  rfl

theorem stageTransitionStarRingHom_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    stageTransitionStarRingHom Stage sys (le_trans hij hjk) =
      (stageTransitionStarRingHom Stage sys hjk).comp
        (stageTransitionStarRingHom Stage sys hij) := by
  ext a
  change sys.map (le_trans hij hjk) a = sys.map hjk (sys.map hij a)
  exact congrArg (fun f : Stage i →⋆ₐ[ℂ] Stage k => f a) (sys.map_comp hij hjk).symm

theorem stageTransitionUnitaryGroupoidMap_id (i : I) :
    stageTransitionUnitaryGroupoidMap Stage sys (le_refl i) =
      𝟭 (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Stage i)) := by
  rw [stageTransitionUnitaryGroupoidMap, stageTransitionStarRingHom_id]
  exact unitaryActionGroupoidMap_id

theorem stageTransitionUnitaryGroupoidMap_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    stageTransitionUnitaryGroupoidMap Stage sys (le_trans hij hjk) =
      stageTransitionUnitaryGroupoidMap Stage sys hij ⋙
        stageTransitionUnitaryGroupoidMap Stage sys hjk := by
  rw [stageTransitionUnitaryGroupoidMap, stageTransitionStarRingHom_comp]
  exact unitaryActionGroupoidMap_comp _ _

theorem stageTransitionPartialIsometryGroupoidMap_id (i : I) :
    stageTransitionPartialIsometryGroupoidMap Stage sys (le_refl i) =
      𝟭 (PartialIsometryGroupoid.Projection (Stage i)) := by
  rw [stageTransitionPartialIsometryGroupoidMap, stageTransitionStarRingHom_id]
  exact partialIsometryGroupoidMap_id

theorem stageTransitionPartialIsometryGroupoidMap_comp
    {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    stageTransitionPartialIsometryGroupoidMap Stage sys (le_trans hij hjk) =
      stageTransitionPartialIsometryGroupoidMap Stage sys hij ⋙
        stageTransitionPartialIsometryGroupoidMap Stage sys hjk := by
  rw [stageTransitionPartialIsometryGroupoidMap, stageTransitionStarRingHom_comp]
  exact partialIsometryGroupoidMap_comp _ _

end StageTransitionPushforwards

section StageAndGlobalPushforwards

universe u
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)

/-- Unital `StarRingHom` underlying `globalStageRepresentationStarAlgHom Stage sys ω i`. -/
def globalStageStarRingHom (i : I) :
    Stage i →⋆+* (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  StarRingHom.ofClass (globalStageRepresentationStarAlgHom Stage sys ω i)

/-- Pushforward of `ActionGroupoid (Stage i)` into `ActionGroupoid (B(GNSHilbertColimit))`. -/
def globalStageUnitaryGroupoidMap (i : I) :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid (Stage i) ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid
        (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  unitaryActionGroupoidMap (globalStageStarRingHom Stage sys ω i)

/-- Pushforward of `PartialIsometryGroupoid (Stage i)` into `PartialIsometryGroupoid (B(GNSHilbertColimit))`. -/
def globalStagePartialIsometryGroupoidMap (i : I) :
    PartialIsometryGroupoid.Projection (Stage i) ⥤
      PartialIsometryGroupoid.Projection
        (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  partialIsometryGroupoidMap (globalStageStarRingHom Stage sys ω i)

theorem globalStage_unitaryActionToPartialIsometry_naturality (i : I) :
    globalStageUnitaryGroupoidMap Stage sys ω i ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        globalStagePartialIsometryGroupoidMap Stage sys ω i :=
  unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry
    (globalStageStarRingHom Stage sys ω i)

end StageAndGlobalPushforwards

section ConcreteMatStageAndRingColimitPushforwards

/-- Stage-`n` `RingColimit` inclusion upgraded to a unital `StarRingHom`. -/
def ringColimitInclusionStarRingHom (n : ℕ) : MatrixStage n →⋆+* RingColimit :=
  ⟨ringColimitInclusion n, fun A => (ringColimit_star_inclusion n A).symm⟩

@[simp] theorem ringColimitInclusionStarRingHom_apply (n : ℕ) (A : MatrixStage n) :
    ringColimitInclusionStarRingHom n A = ringColimitInclusion n A :=
  rfl

/-- Coherent complexification `MatStage n →⋆+* MatrixStage n`. -/
def coherentComplexifyClStageStarRingHom (n : ℕ) : MatStage n →⋆+* MatrixStage n :=
  ⟨(coherentComplexifyClStage n).toRingHom, coherentComplexifyClStage_star n⟩

@[simp] theorem coherentComplexifyClStageStarRingHom_apply (n : ℕ) (X : MatStage n) :
    coherentComplexifyClStageStarRingHom n X = coherentComplexifyClStage n X :=
  rfl

/-- Composite `StarRingHom` from `MatStage 1` into `RingColimit`. -/
def cl11StageOneToRingColimitStarRingHom : MatStage 1 →⋆+* RingColimit :=
  (ringColimitInclusionStarRingHom 1).comp (coherentComplexifyClStageStarRingHom 1)

@[simp] theorem cl11StageOneToRingColimitStarRingHom_apply (X : MatStage 1) :
    cl11StageOneToRingColimitStarRingHom X =
      ringColimitInclusion 1 (coherentComplexifyClStage 1 X) :=
  rfl

/-- Pushforward of `ActionGroupoid RingColimit` into `B(CuntzMatrixTraceHilbertColimit)`. -/
def ringColimitUnitaryGroupoidMap :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid RingColimit ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid
        (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  unitaryActionGroupoidMap ringColimitToCuntzOpStarRingHom

/-- Pushforward of `PartialIsometryGroupoid.Projection RingColimit` into
`B(CuntzMatrixTraceHilbertColimit)`. -/
def ringColimitPartialIsometryGroupoidMap :
    PartialIsometryGroupoid.Projection RingColimit ⥤
      PartialIsometryGroupoid.Projection
        (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  partialIsometryGroupoidMap ringColimitToCuntzOpStarRingHom

theorem ringColimit_unitaryActionToPartialIsometry_naturality :
    ringColimitUnitaryGroupoidMap ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        ringColimitPartialIsometryGroupoidMap :=
  unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry ringColimitToCuntzOpStarRingHom

/-- Stage-`n` `MatrixStage n` factorization of `ringColimitToCuntzOpStarRingHom`. -/
theorem ringColimitToCuntzOpStarRingHom_comp_inclusion (n : ℕ) :
    ringColimitToCuntzOpStarRingHom.comp (ringColimitInclusionStarRingHom n) =
      StarRingHom.ofClass (matrixStageToCuntzHilbertStarAlgHom n) := by
  apply StarRingHom.ext
  intro A
  exact ringColimitToGNSHilbertOp_stage_apply n A

/-- Factorization theorem: `cl11StageOneToCuntzOpStarRingHom` factors strictly through
`RingColimit` via `ringColimitToCuntzOpStarRingHom` (reconciling M1 and M2). -/
theorem cl11StageOneToCuntzOpStarRingHom_eq_comp_ringColimit :
    ringColimitToCuntzOpStarRingHom.comp cl11StageOneToRingColimitStarRingHom =
      cl11StageOneToCuntzOpStarRingHom := by
  apply StarRingHom.ext
  intro X
  rw [StarRingHom.comp_apply, cl11StageOneToRingColimitStarRingHom_apply,
    ringColimitToCuntzOpStarRingHom_apply, cl11StageOneToCuntzOpStarRingHom_apply]
  exact (cl11StageOneRepresentedOperator_eq_ringColimit X).symm

/-- Pushforward of `ActionGroupoid (MatStage 1)` into `B(CuntzMatrixTraceHilbertColimit)`. -/
def cl11StageOneToCuntzOpUnitaryGroupoidMap :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid (MatStage 1) ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid
        (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  unitaryActionGroupoidMap cl11StageOneToCuntzOpStarRingHom

/-- Pushforward of `PartialIsometryGroupoid.Projection (MatStage 1)` into
`B(CuntzMatrixTraceHilbertColimit)`. -/
def cl11StageOneToCuntzOpPartialIsometryGroupoidMap :
    PartialIsometryGroupoid.Projection (MatStage 1) ⥤
      PartialIsometryGroupoid.Projection
        (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  partialIsometryGroupoidMap cl11StageOneToCuntzOpStarRingHom

theorem cl11StageOneToCuntzOp_unitaryActionToPartialIsometry_naturality :
    cl11StageOneToCuntzOpUnitaryGroupoidMap ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        cl11StageOneToCuntzOpPartialIsometryGroupoidMap :=
  unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry
    cl11StageOneToCuntzOpStarRingHom

theorem cl11StageOneUnitaryGroupoidMap_eq_comp_cstar :
    cl11StageOneToCuntzOpUnitaryGroupoidMap =
      cl11StageOneUnitaryActionGroupoidMap ⋙
        unitaryActionGroupoidMap cstarStageOneToCuntzOpStarRingHom :=
  unitaryActionGroupoidMap_comp cl11StageOneToCStarMatrixStarRingHom
    cstarStageOneToCuntzOpStarRingHom

theorem cl11StageOnePartialIsometryGroupoidMap_eq_comp_cstar :
    cl11StageOneToCuntzOpPartialIsometryGroupoidMap =
      cl11StageOnePartialIsometryGroupoidMap ⋙
        partialIsometryGroupoidMap cstarStageOneToCuntzOpStarRingHom :=
  partialIsometryGroupoidMap_comp cl11StageOneToCStarMatrixStarRingHom
    cstarStageOneToCuntzOpStarRingHom

theorem cl11StageOneUnitaryGroupoidMap_eq_comp_ringColimit :
    cl11StageOneToCuntzOpUnitaryGroupoidMap =
      unitaryActionGroupoidMap cl11StageOneToRingColimitStarRingHom ⋙
        ringColimitUnitaryGroupoidMap :=
  (congrArg unitaryActionGroupoidMap
      cl11StageOneToCuntzOpStarRingHom_eq_comp_ringColimit.symm).trans
    (unitaryActionGroupoidMap_comp cl11StageOneToRingColimitStarRingHom
      ringColimitToCuntzOpStarRingHom)

theorem cl11StageOnePartialIsometryGroupoidMap_eq_comp_ringColimit :
    cl11StageOneToCuntzOpPartialIsometryGroupoidMap =
      partialIsometryGroupoidMap cl11StageOneToRingColimitStarRingHom ⋙
        ringColimitPartialIsometryGroupoidMap :=
  (congrArg partialIsometryGroupoidMap
      cl11StageOneToCuntzOpStarRingHom_eq_comp_ringColimit.symm).trans
    (partialIsometryGroupoidMap_comp cl11StageOneToRingColimitStarRingHom
      ringColimitToCuntzOpStarRingHom)

private theorem normalizedTrace_mul_comm (n : ℕ) (X Y : MatStage n) :
    normalizedTrace n (X * Y) = normalizedTrace n (Y * X) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

/-- Vacuum expectation of `cl11StageOneRepresentedOperator X` equals the complexified
normalized trace `Complex.ofReal (normalizedTrace 1 X)`. -/
theorem cl11StageOne_vacuumExpectation_eq_normalizedTrace (X : MatStage 1) :
    ⟪globalGNSVacuum CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
      cl11StageOneRepresentedOperator X
        (globalGNSVacuum CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ =
      Complex.ofReal (normalizedTrace 1 X) := by
  rw [cl11StageOneRepresentedOperator_eq_ringColimit, ← ringColimitToGNSVector_one,
    ← ringColimitToGNSVector_mul_action, mul_one, ringColimitToGNSVector_inner,
    star_one, one_mul, ringColimitTraceReadout_stage]
  exact coherentComplexifyClStage_normalizedTrace 1 X

private theorem cl11StageOne_partialIsometry_proj_eq
    (p : PartialIsometryGroupoid.Projection (MatStage 1)) :
    ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
        PartialIsometryGroupoid.Projection
          (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)) :
      CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) =
      cl11StageOneRepresentedOperator (p : MatStage 1) :=
  (partialIsometryGroupoidMap_obj_coe cl11StageOneToCuntzOpStarRingHom p).trans
    (cl11StageOneToCuntzOpStarRingHom_apply (p : MatStage 1))

private theorem cl11StageOne_vacuum_expectation_of_op_eq
    {T : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit}
    {X : MatStage 1} (hT : T = cl11StageOneRepresentedOperator X) :
    ⟪globalGNSVacuum CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
      T (globalGNSVacuum CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ =
      Complex.ofReal (normalizedTrace 1 X) := by
  subst hT
  exact cl11StageOne_vacuumExpectation_eq_normalizedTrace X

private theorem cl11StageOne_partialIsometry_op_lhs
    {p q : PartialIsometryGroupoid.Projection (MatStage 1)}
    (v : PartialIsometryGroupoid.Arrow p q) (x : MatStage 1) :
    (cl11StageOneToCuntzOpPartialIsometryGroupoidMap.map v).val *
        cl11StageOneRepresentedOperator x *
        star (cl11StageOneToCuntzOpPartialIsometryGroupoidMap.map v).val =
      cl11StageOneRepresentedOperator (v.val * x * star v.val) := by
  have hv :
      (cl11StageOneToCuntzOpPartialIsometryGroupoidMap.map v).val =
        cl11StageOneToCuntzOpStarRingHom v.val :=
    partialIsometryGroupoidMap_map_val cl11StageOneToCuntzOpStarRingHom v
  have hx : cl11StageOneRepresentedOperator x = cl11StageOneToCuntzOpStarRingHom x :=
    (cl11StageOneToCuntzOpStarRingHom_apply x).symm
  have hs :
      star (cl11StageOneToCuntzOpStarRingHom v.val) =
        cl11StageOneToCuntzOpStarRingHom (star v.val) :=
    (map_star cl11StageOneToCuntzOpStarRingHom v.val).symm
  have hm1 :
      cl11StageOneToCuntzOpStarRingHom v.val * cl11StageOneToCuntzOpStarRingHom x =
        cl11StageOneToCuntzOpStarRingHom (v.val * x) :=
    (map_mul cl11StageOneToCuntzOpStarRingHom v.val x).symm
  have hm2 :
      cl11StageOneToCuntzOpStarRingHom (v.val * x) *
          cl11StageOneToCuntzOpStarRingHom (star v.val) =
        cl11StageOneToCuntzOpStarRingHom (v.val * x * star v.val) :=
    (map_mul cl11StageOneToCuntzOpStarRingHom (v.val * x) (star v.val)).symm
  rw [hv, hx, hs, hm1, hm2, cl11StageOneToCuntzOpStarRingHom_apply]

private theorem cl11StageOne_partialIsometry_op_rhs
    (p : PartialIsometryGroupoid.Projection (MatStage 1)) (x : MatStage 1) :
    ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
        PartialIsometryGroupoid.Projection _) :
      CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) *
        cl11StageOneRepresentedOperator x *
        ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
          PartialIsometryGroupoid.Projection _) :
        CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) =
      cl11StageOneRepresentedOperator ((p : MatStage 1) * x * (p : MatStage 1)) := by
  have hp :
      ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
          PartialIsometryGroupoid.Projection
            (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)) :
        CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) =
      cl11StageOneToCuntzOpStarRingHom (p : MatStage 1) :=
    partialIsometryGroupoidMap_obj_coe cl11StageOneToCuntzOpStarRingHom p
  have hx : cl11StageOneRepresentedOperator x = cl11StageOneToCuntzOpStarRingHom x :=
    (cl11StageOneToCuntzOpStarRingHom_apply x).symm
  have hm1 :
      cl11StageOneToCuntzOpStarRingHom (p : MatStage 1) *
          cl11StageOneToCuntzOpStarRingHom x =
        cl11StageOneToCuntzOpStarRingHom ((p : MatStage 1) * x) :=
    (map_mul cl11StageOneToCuntzOpStarRingHom (p : MatStage 1) x).symm
  have hm2 :
      cl11StageOneToCuntzOpStarRingHom ((p : MatStage 1) * x) *
          cl11StageOneToCuntzOpStarRingHom (p : MatStage 1) =
        cl11StageOneToCuntzOpStarRingHom ((p : MatStage 1) * x * (p : MatStage 1)) :=
    (map_mul cl11StageOneToCuntzOpStarRingHom ((p : MatStage 1) * x) (p : MatStage 1)).symm
  rw [hp, hx, hm1, hm2, cl11StageOneToCuntzOpStarRingHom_apply]

/-- Pushed-forward `MatStage 1` partial-isometry arrows preserve the global GNS vacuum
expectation on `CuntzMatrixTraceHilbertColimit`. -/
theorem cl11StageOne_partialIsometry_vacuum_trace_eq
    {p q : PartialIsometryGroupoid.Projection (MatStage 1)}
    (v : PartialIsometryGroupoid.Arrow p q) :
    ⟪globalGNSVacuum CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
      ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj q :
          PartialIsometryGroupoid.Projection _) :
        CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)
        (globalGNSVacuum CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ =
      ⟪globalGNSVacuum CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
        ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
            PartialIsometryGroupoid.Projection _) :
          CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)
          (globalGNSVacuum CStarMatrixStage
            cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ :=
  ((cl11StageOne_vacuum_expectation_of_op_eq (cl11StageOne_partialIsometry_proj_eq q)).trans
    (congrArg Complex.ofReal (partialIsometry_trace_eq (normalizedTrace 1)
      (normalizedTrace_mul_comm 1) v))).trans
    (cl11StageOne_vacuum_expectation_of_op_eq (cl11StageOne_partialIsometry_proj_eq p)).symm

/-- Pushed-forward `MatStage 1` partial-isometry sandwich invariance under the global
GNS vacuum expectation on `CuntzMatrixTraceHilbertColimit`. -/
theorem cl11StageOne_partialIsometry_vacuum_sandwich
    {p q : PartialIsometryGroupoid.Projection (MatStage 1)}
    (v : PartialIsometryGroupoid.Arrow p q) (x : MatStage 1) :
    ⟪globalGNSVacuum CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
      ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.map v).val *
          cl11StageOneRepresentedOperator x *
          star (cl11StageOneToCuntzOpPartialIsometryGroupoidMap.map v).val)
        (globalGNSVacuum CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ =
      ⟪globalGNSVacuum CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0,
        (((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
            PartialIsometryGroupoid.Projection _) :
          CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) *
            cl11StageOneRepresentedOperator x *
            ((cl11StageOneToCuntzOpPartialIsometryGroupoidMap.obj p :
              PartialIsometryGroupoid.Projection _) :
            CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit))
          (globalGNSVacuum CStarMatrixStage
            cstarMatrixInductiveSystem cstarMatrixTraceStateFamily 0)⟫_ℂ :=
  ((cl11StageOne_vacuum_expectation_of_op_eq
      (cl11StageOne_partialIsometry_op_lhs v x)).trans
    (congrArg Complex.ofReal (partialIsometry_state_sandwich (normalizedTrace 1)
      (normalizedTrace_mul_comm 1) v x))).trans
    (cl11StageOne_vacuum_expectation_of_op_eq
      (cl11StageOne_partialIsometry_op_rhs p x)).symm

end ConcreteMatStageAndRingColimitPushforwards

end GroupoidPushforwards

end InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction
