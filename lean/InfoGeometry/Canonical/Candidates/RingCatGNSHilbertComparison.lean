/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import InfoGeometry.Canonical.FilteredGNSHilbertColimit
import InfoGeometry.Canonical.FilteredGNSHilbertNontrivial
import InfoGeometry.Canonical.FilteredGNSGlobalStageRepresentation
import InfoGeometry.Canonical.FilteredGNSGlobalRepresentationCompatibility
import InfoGeometry.Canonical.FilteredGNSAlgebraicColimitRepresentation
import InfoGeometry.Canonical.CuntzMatrixRingColimitHestenesBridge
import InfoGeometry.Canonical.CuntzMatrixRingModuleComparisonBridge
import InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
import InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge
import InfoGeometry.Canonical.CategoryTheoryConeUniqueness
import InfoGeometry.Categorical.OperatorAlgebraColimit

/-!
# Comparison between `RingCat` Colimits and Filtered GNS Hilbert Colimits

This module constructs explicit comparison morphisms between categorical `RingCat`
filtered colimits and completed GNS Hilbert spaces, keeping distinct categorical
carriers strictly separated per `docs/COLIMIT_LEDGER_PROTOCOL.md`:

- **Generic (`universe u`)**: For any `ContinuousStarInductiveSystem Stage` and
  `CompatibleStateFamily Stage sys`, the functor `ringDiagramOfSystem Stage sys : I ⥤ RingCat.{u}`
  descends universally via `systemRingColimitToGNSHilbertOp` into the bounded
  operators `GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω`.
  Applying this operator representation to the stage-independent global GNS vacuum
  produces `systemRingColimitToGNSVector` with dense range, matching
  `AlgebraicStarDirectLimit Stage sys` (via `systemAlgebraicStarDirectLimitEquiv`)
  and `OperatorAlgebraColimit.tomita_takesaki_colimit`.
- **Concrete (`Type 0`)**: Specializing to `ringDiagram` (`MatrixStage n`) and
  `CStarMatrixTraceHilbertColimit` via `CStarMatrix.ofMatrixStarAlgEquiv`, we obtain
  `ringColimitToGNSHilbertOp` and `ringColimitToGNSVector : RingColimit → CuntzMatrixTraceHilbertColimit`,
  proving trace inner-product isometry (`ringColimitToGNSVector_inner`), injectivity,
  dense range, density uniqueness, and universal uniqueness.
- **Cross-Owner Compatibility**: Factors `Cl11TraceGNSHilbertColimitBridge`
  (`cl11StageOneRepresentedOperator`, `cl11StageOneGNSVectorToColimit`,
  `traceGNS_to_CuntzMatrixHilbertColimit`) and reconciles with `OperatorAlgebraColimit`
  and `CategoryTheoryConeUniqueness.colimitCocone_apex_inversePair`.

No global `Algebra ℂ RingColimit` instance is introduced, `RingColimit` is not
claimed to be algebraically isomorphic to `CuntzMatrixTraceHilbertColimit`, and
`TensorColimitExpectation.TensorInductiveLimit` is not conflated with `RingColimit`.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

noncomputable section

namespace InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison

open CategoryTheory CategoryTheory.Limits
open scoped ComplexOrder InnerProductSpace
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNS
open CStarStateColimit.Native.FilteredGNSHilbertColimit
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open CStarStateColimit.Native.FilteredGNSTailRepresentation
open CStarStateColimit.Native.FilteredGNSGlobalStageRepresentation
open CStarStateColimit.Native.FilteredGNSGlobalRepresentationCompatibility
open CStarStateColimit.Native.FilteredStarAlgebraDirectLimit
open CStarStateColimit.Native.FilteredGNSAlgebraicColimitRepresentation
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.OperatorAlgebra.PositiveLinearMapGNSVacuum
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.CuntzMatrixRingColimitHestenesBridge
open InfoGeometry.Canonical.CuntzMatrixRingModuleComparisonBridge
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge
open InfoGeometry.Canonical.CategoryTheoryConeUniqueness
open InfoGeometry.Categorical.OperatorAlgebraColimit
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl11CuntzCoherentIndexTopologicalBridge
open InfoGeometry.Canonical.Cl11FiniteTraceGNSAction
open InfoGeometry.Prequantum.GNSBridge.AbstractGNSState

section GenericRingCatGNS

universe u

/-- The `RingCat.{u}` diagram underlying a `ContinuousStarInductiveSystem`. -/
def ringDiagramOfSystem
    {I : Type u} [Preorder I]
    (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage) :
    I ⥤ RingCat.{u} where
  obj i := RingCat.of (Stage i)
  map {i j} f := RingCat.ofHom (sys.map (leOfHom f)).toAlgHom.toRingHom
  map_id i := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    change sys.map (le_refl i) x = x
    rw [sys.map_id]
    rfl
  map_comp {i j k} f g := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg (fun h : Stage i →⋆ₐ[ℂ] Stage k => h x)
      (sys.map_comp (leOfHom f) (leOfHom g)).symm

section AlgebraicComparison

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)

/-- Cocone on `ringDiagramOfSystem` with apex `AlgebraicStarDirectLimit Stage sys`. -/
def algebraicStarDirectLimitRingCocone :
    Cocone (ringDiagramOfSystem Stage sys) where
  pt := RingCat.of (AlgebraicStarDirectLimit Stage sys)
  ι :=
    { app := fun i =>
        RingCat.ofHom (algebraicStarDirectLimitOf Stage sys i).toAlgHom.toRingHom
      naturality := by
        intro i j f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro x
        exact algebraicStarDirectLimitOf_transition Stage sys (leOfHom f) x }

/-- Ring homomorphism from `AlgebraicStarDirectLimit Stage sys` to the `RingCat` colimit. -/
def systemAlgebraicStarDirectLimitToRingColimit :
    AlgebraicStarDirectLimit Stage sys →+*
      ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u) :=
  DirectLimit.Ring.lift
    Stage
    (fun _ _ hij => starTransition Stage sys hij)
    ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u)
    (fun i => (colimit.ι (ringDiagramOfSystem Stage sys) i).hom)
    (by
      intro i j hij x
      have h := (colimit.cocone (ringDiagramOfSystem Stage sys)).w (homOfLE hij)
      exact congrArg
        (fun f : (ringDiagramOfSystem Stage sys).obj i ⟶
            colimit (ringDiagramOfSystem Stage sys) => f.hom x) h)

@[simp] theorem systemAlgebraicStarDirectLimitToRingColimit_stage
    (i : I) (a : Stage i) :
    systemAlgebraicStarDirectLimitToRingColimit Stage sys
        (algebraicStarDirectLimitOf Stage sys i a) =
      (colimit.ι (ringDiagramOfSystem Stage sys) i).hom a := by
  rfl

/-- Ring homomorphism from the `RingCat` colimit back to `AlgebraicStarDirectLimit Stage sys`. -/
def systemRingColimitToAlgebraicStarDirectLimit :
    ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u) →+*
      AlgebraicStarDirectLimit Stage sys :=
  (colimit.desc (ringDiagramOfSystem Stage sys)
    (algebraicStarDirectLimitRingCocone Stage sys)).hom

@[simp] theorem systemRingColimitToAlgebraicStarDirectLimit_stage
    (i : I) (a : Stage i) :
    systemRingColimitToAlgebraicStarDirectLimit Stage sys
        ((colimit.ι (ringDiagramOfSystem Stage sys) i).hom a) =
      algebraicStarDirectLimitOf Stage sys i a := by
  have h := colimit.ι_desc (algebraicStarDirectLimitRingCocone Stage sys) i
  exact congrArg (fun f : (ringDiagramOfSystem Stage sys).obj i ⟶
      RingCat.of (AlgebraicStarDirectLimit Stage sys) => f.hom a) h

/-- Canonical ring equivalence between the explicit filtered direct limit and the
`RingCat` colimit of `ringDiagramOfSystem Stage sys`. -/
def systemAlgebraicStarDirectLimitEquiv :
    AlgebraicStarDirectLimit Stage sys ≃+*
      ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u) where
  toEquiv :=
    { toFun := systemAlgebraicStarDirectLimitToRingColimit Stage sys
      invFun := systemRingColimitToAlgebraicStarDirectLimit Stage sys
      left_inv := by
        intro x
        induction x using DirectLimit.induction with
        | _ i a =>
            change systemRingColimitToAlgebraicStarDirectLimit Stage sys
              (systemAlgebraicStarDirectLimitToRingColimit Stage sys
                (algebraicStarDirectLimitOf Stage sys i a)) =
              algebraicStarDirectLimitOf Stage sys i a
            rw [systemAlgebraicStarDirectLimitToRingColimit_stage,
              systemRingColimitToAlgebraicStarDirectLimit_stage]
      right_inv := by
        intro x
        have hcomp :
            RingCat.ofHom
                (RingHom.id
                  ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u)) =
              RingCat.ofHom
                ((systemAlgebraicStarDirectLimitToRingColimit Stage sys).comp
                  (systemRingColimitToAlgebraicStarDirectLimit Stage sys)) := by
          apply colimit.hom_ext
          intro i
          apply RingCat.hom_ext
          apply RingHom.ext
          intro a
          change Stage i at a
          change (colimit.ι (ringDiagramOfSystem Stage sys) i).hom a =
            systemAlgebraicStarDirectLimitToRingColimit Stage sys
              (systemRingColimitToAlgebraicStarDirectLimit Stage sys
                ((colimit.ι (ringDiagramOfSystem Stage sys) i).hom a))
          rw [systemRingColimitToAlgebraicStarDirectLimit_stage,
            systemAlgebraicStarDirectLimitToRingColimit_stage]
        exact (congrArg (fun f => f.hom x) hcomp).symm }
  map_mul' := map_mul (systemAlgebraicStarDirectLimitToRingColimit Stage sys)
  map_add' := map_add (systemAlgebraicStarDirectLimitToRingColimit Stage sys)

@[simp] theorem systemAlgebraicStarDirectLimitEquiv_stage
    (i : I) (a : Stage i) :
    systemAlgebraicStarDirectLimitEquiv Stage sys
        (algebraicStarDirectLimitOf Stage sys i a) =
      (colimit.ι (ringDiagramOfSystem Stage sys) i).hom a :=
  rfl

@[simp] theorem systemAlgebraicStarDirectLimitEquiv_symm_stage
    (i : I) (a : Stage i) :
    (systemAlgebraicStarDirectLimitEquiv Stage sys).symm
        ((colimit.ι (ringDiagramOfSystem Stage sys) i).hom a) =
      algebraicStarDirectLimitOf Stage sys i a :=
  systemRingColimitToAlgebraicStarDirectLimit_stage Stage sys i a

end AlgebraicComparison

/-- `OperatorAlgebraColimit.infiniteObservableAlgebra` on `ringDiagramOfSystem` is
definitionally `colimit (ringDiagramOfSystem Stage sys)`. -/
theorem systemRingColimit_infiniteObservableAlgebra_eq
    {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage) :
    infiniteObservableAlgebra (ringDiagramOfSystem Stage sys) =
      colimit (ringDiagramOfSystem Stage sys) :=
  rfl

section WithState

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)

/-- Cocone on `ringDiagramOfSystem` formed by the global stage representations on
`GNSHilbertColimit Stage sys ω`. -/
def systemGNSOperatorCocone :
    Cocone (ringDiagramOfSystem Stage sys) where
  pt := RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)
  ι :=
    { app := fun i =>
        RingCat.ofHom (globalStageRepresentationStarAlgHom Stage sys ω i).toAlgHom.toRingHom
      naturality := by
        intro i j f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact globalStageRepresentation_transition Stage sys ω (leOfHom f) a }

/-- Universal `RingCat` comparison morphism from `colimit (ringDiagramOfSystem Stage sys)`
into bounded operators on `GNSHilbertColimit Stage sys ω`. -/
def systemRingColimitToGNSHilbertOp :
    colimit (ringDiagramOfSystem Stage sys) ⟶
      RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  colimit.desc (ringDiagramOfSystem Stage sys) (systemGNSOperatorCocone Stage sys ω)

@[simp] theorem systemRingColimitToGNSHilbertOp_stage (i : I) :
    colimit.ι (ringDiagramOfSystem Stage sys) i ≫
        systemRingColimitToGNSHilbertOp Stage sys ω =
      (systemGNSOperatorCocone Stage sys ω).ι.app i :=
  colimit.ι_desc (systemGNSOperatorCocone Stage sys ω) i

@[simp] theorem systemRingColimitToGNSHilbertOp_stage_apply (i : I) (a : Stage i) :
    (systemRingColimitToGNSHilbertOp Stage sys ω).hom
        ((colimit.ι (ringDiagramOfSystem Stage sys) i).hom a) =
      globalStageRepresentationStarAlgHom Stage sys ω i a :=
  congrArg (fun f : (ringDiagramOfSystem Stage sys).obj i ⟶
      RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) =>
      f.hom a)
    (systemRingColimitToGNSHilbertOp_stage Stage sys ω i)

/-- Universal uniqueness of `systemRingColimitToGNSHilbertOp` on stage injections. -/
theorem systemRingColimitToGNSHilbertOp_unique
    (f : colimit (ringDiagramOfSystem Stage sys) ⟶
      RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω))
    (hf : ∀ i : I, colimit.ι (ringDiagramOfSystem Stage sys) i ≫ f =
      (systemGNSOperatorCocone Stage sys ω).ι.app i) :
    f = systemRingColimitToGNSHilbertOp Stage sys ω := by
  apply colimit.hom_ext
  intro i
  rw [hf i, systemRingColimitToGNSHilbertOp_stage]

/-- Compatibility of `systemRingColimitToGNSHilbertOp` with `algebraicColimitGNSRepresentation`
under `systemAlgebraicStarDirectLimitEquiv`. -/
theorem systemRingColimitToGNSHilbertOp_comp_algebraicStarDirectLimitEquiv
    (x : AlgebraicStarDirectLimit Stage sys) :
    (systemRingColimitToGNSHilbertOp Stage sys ω).hom
        (systemAlgebraicStarDirectLimitEquiv Stage sys x) =
      algebraicColimitGNSRepresentation Stage sys ω x := by
  induction x using DirectLimit.induction with
  | _ i a =>
      change (systemRingColimitToGNSHilbertOp Stage sys ω).hom
          (systemAlgebraicStarDirectLimitEquiv Stage sys
            (algebraicStarDirectLimitOf Stage sys i a)) =
        algebraicColimitGNSRepresentation Stage sys ω
          (algebraicStarDirectLimitOf Stage sys i a)
      rw [systemAlgebraicStarDirectLimitEquiv_stage,
        systemRingColimitToGNSHilbertOp_stage_apply,
        algebraicColimitGNSRepresentation_of]

/-- Cyclic-vector comparison map from the `RingCat` colimit carrier into
`GNSHilbertColimit Stage sys ω`, acting on the global GNS vacuum. -/
def systemRingColimitToGNSVector
    (x : ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u)) :
    GNSHilbertColimit Stage sys ω :=
  (systemRingColimitToGNSHilbertOp Stage sys ω).hom x
    (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))

/-- Any two stage GNS vacuums coincide in `GNSHilbertColimit Stage sys ω`. -/
private theorem globalGNSVacuum_stages_eq (i j : I) :
    globalGNSVacuum Stage sys ω i = globalGNSVacuum Stage sys ω j := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have h1 : globalGNSVacuum Stage sys ω k = globalGNSVacuum Stage sys ω i := by
    have h := gnsStageToHilbertColimit_transition Stage sys ω hik
      ((ω.state i).functional.toPreGNS 1 : (ω.state i).functional.GNS)
    simpa only [filteredGNSMap_toPreGNS, map_one, globalGNSVacuum] using h
  have h2 : globalGNSVacuum Stage sys ω k = globalGNSVacuum Stage sys ω j := by
    have h := gnsStageToHilbertColimit_transition Stage sys ω hjk
      ((ω.state j).functional.toPreGNS 1 : (ω.state j).functional.GNS)
    simpa only [filteredGNSMap_toPreGNS, map_one, globalGNSVacuum] using h
  exact h1.symm.trans h2

/-- Independence of `systemRingColimitToGNSVector` from the chosen base stage `i`. -/
theorem systemRingColimitToGNSVector_eq_apply_vacuum (i : I)
    (x : ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u)) :
    systemRingColimitToGNSVector Stage sys ω x =
      (systemRingColimitToGNSHilbertOp Stage sys ω).hom x
        (globalGNSVacuum Stage sys ω i) := by
  unfold systemRingColimitToGNSVector
  rw [globalGNSVacuum_stages_eq Stage sys ω (Classical.choice inferInstance) i]

@[simp] theorem systemRingColimitToGNSVector_stage (i : I) (a : Stage i) :
    systemRingColimitToGNSVector Stage sys ω
        ((colimit.ι (ringDiagramOfSystem Stage sys) i).hom a) =
      gnsStageToHilbertColimit Stage sys ω i
        (((ω.state i).functional.toPreGNS a : (ω.state i).functional.PreGNS) :
          (ω.state i).functional.GNS) := by
  rw [systemRingColimitToGNSVector_eq_apply_vacuum Stage sys ω i,
    systemRingColimitToGNSHilbertOp_stage_apply]
  unfold globalGNSVacuum
  rw [globalStageRepresentation_stage Stage sys ω a ⟨i, le_refl i⟩]
  simp only [tailGNSOperator, tailObservable, sys.map_id]
  change gnsStageToHilbertColimit Stage sys ω i
      ((ω.state i).functional.gnsStarAlgHom a (cyclicVector (ω.state i).functional)) = _
  rw [gnsStarAlgHom_apply_cyclicVector]

theorem systemRingColimitToGNSVector_mul_action
    (x y : ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u)) :
    systemRingColimitToGNSVector Stage sys ω (x * y) =
      (systemRingColimitToGNSHilbertOp Stage sys ω).hom x
        (systemRingColimitToGNSVector Stage sys ω y) := by
  unfold systemRingColimitToGNSVector
  rw [map_mul]
  rfl

/-- The cyclic-vector image of the `RingCat` colimit has dense range in
`GNSHilbertColimit Stage sys ω`. -/
theorem systemRingColimitToGNSVector_denseRange :
    DenseRange (systemRingColimitToGNSVector Stage sys ω) := by
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rw [← (dense_iUnion_range_gnsStageToHilbertColimit Stage sys ω).closure_eq]
  apply closure_minimal _ isClosed_closure
  refine Set.iUnion_subset ?_
  intro i
  rintro _ ⟨v, rfl⟩
  have hdense_i : DenseRange (fun a : Stage i =>
      (((ω.state i).functional.toPreGNS a : (ω.state i).functional.PreGNS) :
        (ω.state i).functional.GNS)) :=
    gnsOrbitMap_denseRange (ω.state i).functional
  have hv_closure : v ∈ closure (Set.range (fun a : Stage i =>
      (((ω.state i).functional.toPreGNS a : (ω.state i).functional.PreGNS) :
        (ω.state i).functional.GNS))) := by
    rw [hdense_i.closure_eq]
    trivial
  have himg := image_closure_subset_closure_image
    (gnsStageToHilbertColimit Stage sys ω i).continuous
    (Set.mem_image_of_mem (gnsStageToHilbertColimit Stage sys ω i) hv_closure)
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨(colimit.ι (ringDiagramOfSystem Stage sys) i).hom a,
    systemRingColimitToGNSVector_stage Stage sys ω i a⟩

/-- Density uniqueness for bounded operators on `GNSHilbertColimit Stage sys ω`. -/
theorem systemRingColimit_operator_eq_of_vector_eq
    (T U : GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)
    (h : ∀ x : ((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u),
      T (systemRingColimitToGNSVector Stage sys ω x) =
        U (systemRingColimitToGNSVector Stage sys ω x)) :
    T = U := by
  ext z
  exact congrFun
    ((systemRingColimitToGNSVector_denseRange Stage sys ω).equalizer
      T.continuous U.continuous (funext h))
    z

/-- Compatibility of `systemRingColimitToGNSHilbertOp` with `OperatorAlgebraColimit.tomita_takesaki_colimit`
for any commutant diagram `F_commutant` naturally isomorphic to `ringDiagramOfSystem Stage sys`. -/
theorem systemRingColimit_tomita_takesaki_compatible
    (F_commutant : I ⥤ RingCat.{u})
    (tomita_takesaki : ringDiagramOfSystem Stage sys ≅ F_commutant) (i : I) :
    colimit.ι F_commutant i ≫
        ((tomita_takesaki_colimit (ringDiagramOfSystem Stage sys)
          F_commutant tomita_takesaki).inv ≫
          systemRingColimitToGNSHilbertOp Stage sys ω) =
      (tomita_takesaki.app i).inv ≫ (systemGNSOperatorCocone Stage sys ω).ι.app i := by
  change colimit.ι F_commutant i ≫
      ((HasColimit.isoOfNatIso tomita_takesaki).inv ≫
        systemRingColimitToGNSHilbertOp Stage sys ω) = _
  rw [← Category.assoc, HasColimit.ι_isoOfNatIso_inv, Category.assoc,
    systemRingColimitToGNSHilbertOp_stage]
  rfl

end WithState

end GenericRingCatGNS

section ConcreteRingColimitGNS

local instance cstarMatrixStageRealCFC (n : ℕ) :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance cstarMatrixStageNonnegSpectrum (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-- Natural isomorphism between `ringDiagram` (`MatrixStage n`) and
`ringDiagramOfSystem CStarMatrixStage cstarMatrixInductiveSystem`. -/
def ringDiagramIsoCStarMatrix :
    ringDiagram ≅
      ringDiagramOfSystem CStarMatrixStage cstarMatrixInductiveSystem :=
  NatIso.ofComponents
    (fun n =>
      { hom := RingCat.ofHom
          (CStarMatrix.ofMatrixStarAlgEquiv :
            MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).toAlgEquiv.toRingEquiv.toRingHom
        inv := RingCat.ofHom
          (CStarMatrix.ofMatrixStarAlgEquiv :
            MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).symm.toAlgEquiv.toRingEquiv.toRingHom
        hom_inv_id := by
          apply RingCat.hom_ext
          apply RingHom.ext
          intro A
          exact (CStarMatrix.ofMatrixStarAlgEquiv :
            MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).symm_apply_apply A
        inv_hom_id := by
          apply RingCat.hom_ext
          apply RingHom.ext
          intro A
          exact (CStarMatrix.ofMatrixStarAlgEquiv :
            MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).apply_symm_apply A })
    (by
      intro m n f
      apply RingCat.hom_ext
      apply RingHom.ext
      intro A
      rfl)

private theorem natDirectedInst : IsDirectedOrder ℕ := inferInstance

private theorem cstarStarOrderedInst :
    ∀ i : ℕ, StarOrderedRing (CStarMatrixStage i) :=
  fun _ => inferInstance

local notation "MyCuntzHilbert" =>
  @GNSHilbertColimit ℕ Nat.instPreorder inferInstance natDirectedInst inferInstance
    CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily

set_option maxHeartbeats 4000000 in
private def toCuntzOp :
    (MyCuntzHilbert →L[ℂ] MyCuntzHilbert) ≃⋆ₐ[ℂ]
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  (LinearIsometryEquiv.refl ℂ _).conjStarAlgEquiv

private theorem toCuntzOp_apply (T : MyCuntzHilbert →L[ℂ] MyCuntzHilbert)
    (z : CuntzMatrixTraceHilbertColimit) :
    (toCuntzOp T) z = T z :=
  rfl

private def localStageHom (n : ℕ) :
    CStarMatrixStage n →⋆ₐ[ℂ] (MyCuntzHilbert →L[ℂ] MyCuntzHilbert) :=
  @globalStageRepresentationStarAlgHom ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n

private def localOp (n : ℕ) (A : MatrixStage n) :
    MyCuntzHilbert →L[ℂ] MyCuntzHilbert :=
  localStageHom n (CStarMatrix.ofMatrixStarAlgEquiv A)

private theorem localOp_one (n : ℕ) : localOp n 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  have hmat : (CStarMatrix.ofMatrixStarAlgEquiv (1 : MatrixStage n) : CStarMatrixStage n) = 1 :=
    map_one _
  dsimp only [localOp, localStageHom]
  rw [hmat]
  exact @globalStageRepresentation_one_apply ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n z

private theorem localOp_mul (n : ℕ) (A B : MatrixStage n) :
    localOp n (A * B) = localOp n A * localOp n B := by
  apply ContinuousLinearMap.ext
  intro z
  have hmat : (CStarMatrix.ofMatrixStarAlgEquiv (A * B) : CStarMatrixStage n) =
      CStarMatrix.ofMatrixStarAlgEquiv A * CStarMatrix.ofMatrixStarAlgEquiv B :=
    map_mul _ A B
  dsimp only [localOp, localStageHom]
  rw [hmat]
  exact @globalStageRepresentation_mul_apply ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n _ _ z

private theorem localOp_zero (n : ℕ) : localOp n 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  have hmat : (CStarMatrix.ofMatrixStarAlgEquiv (0 : MatrixStage n) : CStarMatrixStage n) = 0 :=
    map_zero _
  dsimp only [localOp, localStageHom]
  rw [hmat]
  exact @globalStageRepresentation_zero_apply ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n z

private theorem localOp_add (n : ℕ) (A B : MatrixStage n) :
    localOp n (A + B) = localOp n A + localOp n B := by
  apply ContinuousLinearMap.ext
  intro z
  have hmat : (CStarMatrix.ofMatrixStarAlgEquiv (A + B) : CStarMatrixStage n) =
      CStarMatrix.ofMatrixStarAlgEquiv A + CStarMatrix.ofMatrixStarAlgEquiv B :=
    map_add _ A B
  dsimp only [localOp, localStageHom]
  rw [hmat]
  exact @globalStageRepresentation_add_apply ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n _ _ z

private theorem localOp_star (n : ℕ) (A : MatrixStage n) :
    localOp n (star A) = star (localOp n A) := by
  have hmat : (CStarMatrix.ofMatrixStarAlgEquiv (star A) : CStarMatrixStage n) =
      star (CStarMatrix.ofMatrixStarAlgEquiv A) :=
    map_star _ A
  dsimp only [localOp]
  rw [hmat]
  exact (localStageHom n).map_star' (CStarMatrix.ofMatrixStarAlgEquiv A)

private theorem localOp_transition {m n : ℕ} (hmn : m ≤ n) (A : MatrixStage m) :
    localOp n (concreteMap hmn A) = localOp m A := by
  have htr : (CStarMatrix.ofMatrixStarAlgEquiv (concreteMap hmn A) : CStarMatrixStage n) =
      cstarMatrixInductiveSystem.map hmn (CStarMatrix.ofMatrixStarAlgEquiv A) := rfl
  dsimp only [localOp, localStageHom]
  rw [htr]
  exact @globalStageRepresentation_transition ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily m n hmn
    (CStarMatrix.ofMatrixStarAlgEquiv A)

private theorem localOp_apply_vacuum (n : ℕ) (A : MatrixStage n) :
    localOp n A
      (@globalGNSVacuum ℕ Nat.instPreorder inferInstance natDirectedInst inferInstance
        CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
        cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n) =
    @gnsStageToHilbertColimit ℕ Nat.instPreorder inferInstance natDirectedInst inferInstance
      CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
      cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
      (((cstarMatrixTraceState n).functional.toPreGNS
          (CStarMatrix.ofMatrixStarAlgEquiv A) :
        (cstarMatrixTraceState n).functional.PreGNS) :
        (cstarMatrixTraceState n).functional.GNS) := by
  dsimp only [localOp, localStageHom]
  unfold globalGNSVacuum
  rw [@globalStageRepresentation_stage ℕ Nat.instPreorder inferInstance natDirectedInst
    inferInstance CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
    cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
    (CStarMatrix.ofMatrixStarAlgEquiv A) ⟨n, le_refl n⟩]
  simp only [tailGNSOperator, tailObservable, cstarMatrixInductiveSystem.map_id]
  change @gnsStageToHilbertColimit ℕ Nat.instPreorder inferInstance natDirectedInst inferInstance
      CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
      cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
      ((cstarMatrixTraceState n).functional.gnsStarAlgHom
        (CStarMatrix.ofMatrixStarAlgEquiv A)
        (cyclicVector (cstarMatrixTraceState n).functional)) = _
  rw [gnsStarAlgHom_apply_cyclicVector]

/-- Action of stage-`n` concrete matrices as bounded operators on
`CuntzMatrixTraceHilbertColimit`. -/
def matrixStageToCuntzHilbertOp (n : ℕ) (A : MatrixStage n) :
    CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit :=
  toCuntzOp (localOp n A)

private theorem matrixStageToCuntzHilbertOp_one (n : ℕ) :
    matrixStageToCuntzHilbertOp n 1 = 1 := by
  dsimp only [matrixStageToCuntzHilbertOp]
  rw [localOp_one]
  change toCuntzOp.toRingEquiv 1 = 1
  exact map_one toCuntzOp.toRingEquiv

private theorem matrixStageToCuntzHilbertOp_mul (n : ℕ) (A B : MatrixStage n) :
    matrixStageToCuntzHilbertOp n (A * B) =
      matrixStageToCuntzHilbertOp n A * matrixStageToCuntzHilbertOp n B := by
  dsimp only [matrixStageToCuntzHilbertOp]
  rw [localOp_mul]
  exact toCuntzOp.toRingEquiv.map_mul' (localOp n A) (localOp n B)

private theorem matrixStageToCuntzHilbertOp_zero (n : ℕ) :
    matrixStageToCuntzHilbertOp n 0 = 0 := by
  dsimp only [matrixStageToCuntzHilbertOp]
  rw [localOp_zero]
  change toCuntzOp.toRingEquiv 0 = 0
  exact map_zero toCuntzOp.toRingEquiv

private theorem matrixStageToCuntzHilbertOp_add (n : ℕ) (A B : MatrixStage n) :
    matrixStageToCuntzHilbertOp n (A + B) =
      matrixStageToCuntzHilbertOp n A + matrixStageToCuntzHilbertOp n B := by
  dsimp only [matrixStageToCuntzHilbertOp]
  rw [localOp_add]
  exact toCuntzOp.toRingEquiv.map_add' (localOp n A) (localOp n B)

private theorem matrixStageToCuntzHilbertOp_star (n : ℕ) (A : MatrixStage n) :
    matrixStageToCuntzHilbertOp n (star A) =
      star (matrixStageToCuntzHilbertOp n A) := by
  dsimp only [matrixStageToCuntzHilbertOp]
  rw [localOp_star]
  exact toCuntzOp.map_star' (localOp n A)

/-- Ring homomorphism sending stage-`n` concrete matrices to bounded operators on
`CuntzMatrixTraceHilbertColimit`. -/
def matrixStageToCuntzHilbertRingHom (n : ℕ) :
    MatrixStage n →+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) where
  toFun := matrixStageToCuntzHilbertOp n
  map_one' := matrixStageToCuntzHilbertOp_one n
  map_mul' := matrixStageToCuntzHilbertOp_mul n
  map_zero' := matrixStageToCuntzHilbertOp_zero n
  map_add' := matrixStageToCuntzHilbertOp_add n

/-- `RingCat` cocone on `ringDiagram` landing in bounded operators on
`CuntzMatrixTraceHilbertColimit`. -/
def cuntzGNSOperatorCocone : Cocone ringDiagram where
  pt := RingCat.of (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)
  ι :=
    { app := fun n => RingCat.ofHom (matrixStageToCuntzHilbertRingHom n)
      naturality := by
        intro m n f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro A
        change matrixStageToCuntzHilbertOp n (concreteMap (leOfHom f) A) =
          matrixStageToCuntzHilbertOp m A
        dsimp only [matrixStageToCuntzHilbertOp]
        rw [localOp_transition (leOfHom f) A] }

/-- Universal `RingCat` morphism from `RingColimitObject` into bounded operators on
`CuntzMatrixTraceHilbertColimit`. -/
def ringColimitToGNSHilbertOp :
    RingColimitObject ⟶
      RingCat.of (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  ringColimitLift cuntzGNSOperatorCocone

/-- The underlying `RingHom` of `ringColimitToGNSHilbertOp` typed directly on `RingColimit`. -/
def ringColimitOpHom :
    RingColimit →+*
      (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit) :=
  ringColimitToGNSHilbertOp.hom

@[simp] theorem ringColimitToGNSHilbertOp_stage (n : ℕ) :
    (colimit.cocone ringDiagram).ι.app n ≫ ringColimitToGNSHilbertOp =
      cuntzGNSOperatorCocone.ι.app n :=
  ringColimitLift_fac cuntzGNSOperatorCocone n

@[simp] theorem ringColimitToGNSHilbertOp_stage_apply (n : ℕ) (A : MatrixStage n) :
    ringColimitToGNSHilbertOp.hom (ringColimitInclusion n A) =
      matrixStageToCuntzHilbertOp n A :=
  congrArg (fun f : ringDiagram.obj n ⟶ cuntzGNSOperatorCocone.pt => f.hom A)
    (ringColimitToGNSHilbertOp_stage n)

/-- Universal uniqueness of `ringColimitToGNSHilbertOp`. -/
theorem ringColimitToGNSHilbertOp_unique
    (f : RingColimitObject ⟶
      RingCat.of (CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit))
    (hf : ∀ n : ℕ, (colimit.cocone ringDiagram).ι.app n ≫ f =
      cuntzGNSOperatorCocone.ι.app n) :
    f = ringColimitToGNSHilbertOp := by
  apply ringColimit_hom_ext
  intro n
  rw [hf n, ringColimitToGNSHilbertOp_stage]

set_option maxHeartbeats 2400000 in
private theorem localOp_eq_global (n : ℕ) (A : MatrixStage n)
    (z : CuntzMatrixTraceHilbertColimit) :
    localOp n A z =
      globalStageRepresentationStarAlgHom CStarMatrixStage
        cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
        (CStarMatrix.ofMatrixStarAlgEquiv A) z :=
  rfl

set_option maxHeartbeats 2400000 in
/-- `ringColimitToGNSHilbertOp` agrees pointwise on `CuntzMatrixTraceHilbertColimit`
with the generic `systemRingColimitToGNSHilbertOp` across `ringDiagramIsoCStarMatrix`. -/
theorem ringColimitToGNSHilbertOp_eq_system (x : RingColimit)
    (z : CuntzMatrixTraceHilbertColimit) :
    ringColimitToGNSHilbertOp.hom x z =
      (systemRingColimitToGNSHilbertOp CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily).hom
        ((HasColimit.isoOfNatIso ringDiagramIsoCStarMatrix).hom.hom x) z := by
  obtain ⟨x', rfl⟩ := algebraicCarrierRingEquiv.surjective x
  induction x' using DirectLimit.induction with
  | _ n A =>
      rw [← stageInjection_apply n A]
      have h0 :
          algebraicCarrierRingEquiv (stageInjection n A) = ringColimitInclusion n A :=
        algebraicCarrierRingEquiv_stage n A
      have h1 :
          ringColimitToGNSHilbertOp.hom (ringColimitInclusion n A) =
            matrixStageToCuntzHilbertOp n A :=
        ringColimitToGNSHilbertOp_stage_apply n A
      have hLHS :
          ringColimitToGNSHilbertOp.hom
              (algebraicCarrierRingEquiv (stageInjection n A)) z =
            localOp n A z :=
        (congrArg (fun f : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit =>
              f z)
            ((congrArg ringColimitToGNSHilbertOp.hom h0).trans h1)).trans
          (toCuntzOp_apply (localOp n A) z)
      have hι :
          (HasColimit.isoOfNatIso ringDiagramIsoCStarMatrix).hom.hom
              (algebraicCarrierRingEquiv (stageInjection n A)) =
            (colimit.ι (ringDiagramOfSystem CStarMatrixStage cstarMatrixInductiveSystem) n).hom
              (CStarMatrix.ofMatrixStarAlgEquiv A) := by
        rw [algebraicCarrierRingEquiv_stage]
        exact congrArg (fun f => f.hom A)
          (HasColimit.ι_isoOfNatIso_hom ringDiagramIsoCStarMatrix n)
      have hOp :
          (systemRingColimitToGNSHilbertOp CStarMatrixStage
              cstarMatrixInductiveSystem cstarMatrixTraceStateFamily).hom
            ((colimit.ι (ringDiagramOfSystem CStarMatrixStage cstarMatrixInductiveSystem) n).hom
              (CStarMatrix.ofMatrixStarAlgEquiv A)) =
            globalStageRepresentationStarAlgHom CStarMatrixStage
              cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
              (CStarMatrix.ofMatrixStarAlgEquiv A) :=
        systemRingColimitToGNSHilbertOp_stage_apply CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
          (CStarMatrix.ofMatrixStarAlgEquiv A)
      have hRHS_op :
          (systemRingColimitToGNSHilbertOp CStarMatrixStage
              cstarMatrixInductiveSystem cstarMatrixTraceStateFamily).hom
            ((HasColimit.isoOfNatIso ringDiagramIsoCStarMatrix).hom.hom
              (algebraicCarrierRingEquiv (stageInjection n A))) =
            globalStageRepresentationStarAlgHom CStarMatrixStage
              cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n
              (CStarMatrix.ofMatrixStarAlgEquiv A) :=
        (congrArg (systemRingColimitToGNSHilbertOp CStarMatrixStage
          cstarMatrixInductiveSystem cstarMatrixTraceStateFamily).hom hι).trans hOp
      exact (hLHS.trans (localOp_eq_global n A z)).trans
        (congrArg (fun f : GNSHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
              cstarMatrixTraceStateFamily →L[ℂ]
            GNSHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
              cstarMatrixTraceStateFamily => f z) hRHS_op.symm)

/-- `ringColimitToGNSHilbertOp` preserves the star involution inherited from
`ringColimitStarRing`. -/
theorem ringColimitToGNSHilbertOp_star (x : RingColimit) :
    ringColimitOpHom (star x) =
      star (ringColimitOpHom x) := by
  obtain ⟨x', rfl⟩ := algebraicCarrierStarRingEquiv.surjective x
  induction x' using DirectLimit.induction with
  | _ n A =>
      change ringColimitToGNSHilbertOp.hom
          (@star RingColimit ringColimitStarRing.toStar
            (algebraicCarrierRingEquiv (stageInjection n A))) =
        star (ringColimitToGNSHilbertOp.hom
          (algebraicCarrierRingEquiv (stageInjection n A)))
      rw [algebraicCarrierRingEquiv_stage, ringColimit_star_inclusion,
        ringColimitToGNSHilbertOp_stage_apply, ringColimitToGNSHilbertOp_stage_apply,
        matrixStageToCuntzHilbertOp_star]

/-- Cyclic-vector comparison map from `RingColimit` into `CuntzMatrixTraceHilbertColimit`.
This is a one-way injective dense-range embedding, not an algebraic isomorphism. -/
def ringColimitToGNSVector (x : RingColimit) : CuntzMatrixTraceHilbertColimit :=
  ringColimitToGNSHilbertOp.hom x
    (globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem
      cstarMatrixTraceStateFamily 0)

/-- Independence of `ringColimitToGNSVector` from the chosen base stage `n`. -/
theorem ringColimitToGNSVector_eq_apply_vacuum (n : ℕ) (x : RingColimit) :
    ringColimitToGNSVector x =
      ringColimitToGNSHilbertOp.hom x
        (globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem
          cstarMatrixTraceStateFamily n) := by
  unfold ringColimitToGNSVector
  rw [globalGNSVacuum_stages_eq CStarMatrixStage cstarMatrixInductiveSystem
    cstarMatrixTraceStateFamily 0 n]

@[simp] theorem ringColimitToGNSVector_stage (n : ℕ) (A : MatrixStage n) :
    ringColimitToGNSVector (ringColimitInclusion n A) =
      gnsStageToHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
        cstarMatrixTraceStateFamily n
        (((cstarMatrixTraceState n).functional.toPreGNS
            (CStarMatrix.ofMatrixStarAlgEquiv A) :
          (cstarMatrixTraceState n).functional.PreGNS) :
          (cstarMatrixTraceState n).functional.GNS) := by
  rw [ringColimitToGNSVector_eq_apply_vacuum n, ringColimitToGNSHilbertOp_stage_apply]
  change toCuntzOp (localOp n A) _ = _
  rw [toCuntzOp_apply]
  have hvac :
      globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem
          cstarMatrixTraceStateFamily n =
        @globalGNSVacuum ℕ Nat.instPreorder inferInstance natDirectedInst inferInstance
          CStarMatrixStage (fun _ => inferInstance) (fun _ => inferInstance)
          cstarStarOrderedInst cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n :=
    rfl
  rw [hvac, localOp_apply_vacuum n A]

theorem ringColimitToGNSVector_zero :
    ringColimitToGNSVector 0 = 0 := by
  unfold ringColimitToGNSVector
  rw [map_zero]
  rfl

theorem ringColimitToGNSVector_add (x y : RingColimit) :
    ringColimitToGNSVector (x + y) =
      ringColimitToGNSVector x + ringColimitToGNSVector y := by
  unfold ringColimitToGNSVector
  rw [map_add]
  rfl

theorem ringColimitToGNSVector_one :
    ringColimitToGNSVector 1 =
      globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem
        cstarMatrixTraceStateFamily 0 := by
  unfold ringColimitToGNSVector
  rw [map_one]
  rfl

theorem ringColimitToGNSVector_mul_action (x y : RingColimit) :
    ringColimitToGNSVector (x * y) =
      ringColimitToGNSHilbertOp.hom x (ringColimitToGNSVector y) := by
  unfold ringColimitToGNSVector
  rw [map_mul]
  rfl

/-- Trace inner-product isometry: the Hilbert inner product of two `RingColimit`
vectors equals `ringColimitTraceReadout (star x * y)`. -/
theorem ringColimitToGNSVector_inner (x y : RingColimit) :
    ⟪ringColimitToGNSVector x, ringColimitToGNSVector y⟫_ℂ =
      ringColimitTraceReadout (star x * y) := by
  obtain ⟨x', rfl⟩ := algebraicCarrierStarRingEquiv.surjective x
  obtain ⟨y', rfl⟩ := algebraicCarrierStarRingEquiv.surjective y
  induction x', y' using DirectLimit.induction₂ with
  | _ n A B =>
      change ⟪ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection n A)),
          ringColimitToGNSVector (algebraicCarrierRingEquiv (stageInjection n B))⟫_ℂ =
        ringColimitTraceReadout
          (star (algebraicCarrierRingEquiv (stageInjection n A)) *
            algebraicCarrierRingEquiv (stageInjection n B))
      rw [algebraicCarrierRingEquiv_stage, algebraicCarrierRingEquiv_stage,
        ringColimit_star_inclusion, ← ringColimitInclusion_mul,
        ringColimitTraceReadout_stage,
        ringColimitToGNSVector_stage, ringColimitToGNSVector_stage]
      have hinner :
          ⟪gnsStageToHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
              cstarMatrixTraceStateFamily n
              (((cstarMatrixTraceState n).functional.toPreGNS
                  (CStarMatrix.ofMatrixStarAlgEquiv A) :
                (cstarMatrixTraceState n).functional.PreGNS) :
                (cstarMatrixTraceState n).functional.GNS),
            gnsStageToHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
              cstarMatrixTraceStateFamily n
              (((cstarMatrixTraceState n).functional.toPreGNS
                  (CStarMatrix.ofMatrixStarAlgEquiv B) :
                (cstarMatrixTraceState n).functional.PreGNS) :
                (cstarMatrixTraceState n).functional.GNS)⟫_ℂ =
            ⟪((cstarMatrixTraceState n).functional.toPreGNS
                (CStarMatrix.ofMatrixStarAlgEquiv A) :
                (cstarMatrixTraceState n).functional.GNS),
              ((cstarMatrixTraceState n).functional.toPreGNS
                (CStarMatrix.ofMatrixStarAlgEquiv B) :
                (cstarMatrixTraceState n).functional.GNS)⟫_ℂ :=
        (gnsStageToHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
          cstarMatrixTraceStateFamily n).inner_map_map _ _
      rw [hinner, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
        PositiveLinearMap.ofPreGNS_toPreGNS]
      change cstarMatrixPositiveTraceFunctional n
          (star (CStarMatrix.ofMatrixStarAlgEquiv A) *
            CStarMatrix.ofMatrixStarAlgEquiv B) = matrixTraceState n (star A * B)
      rw [cstarMatrixPositiveTraceFunctional_apply]
      rfl

/-- Squared-norm identity for `ringColimitToGNSVector`. -/
theorem ringColimitToGNSVector_norm_sq (x : RingColimit) :
    ‖ringColimitToGNSVector x‖ ^ 2 = (ringColimitTraceReadout (star x * x)).re := by
  have h := congrArg Complex.re (ringColimitToGNSVector_inner x x)
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

/-- `ringColimitToGNSVector` is injective by faithfulness of the finite matrix trace. -/
theorem ringColimitToGNSVector_injective :
    Function.Injective ringColimitToGNSVector := by
  intro x y hxy
  have hsub_vec : ringColimitToGNSVector (x - y) = 0 := by
    have hadd := ringColimitToGNSVector_add (x - y) y
    rw [sub_add_cancel] at hadd
    have hzero : ringColimitToGNSVector (x - y) + ringColimitToGNSVector y =
        0 + ringColimitToGNSVector y := by
      rw [← hadd, hxy, zero_add]
    exact add_right_cancel hzero
  have htrace : ringColimitTraceReadout (star (x - y) * (x - y)) = 0 := by
    rw [← ringColimitToGNSVector_inner, hsub_vec, inner_zero_left]
  obtain ⟨z, hz⟩ := algebraicCarrierStarRingEquiv.surjective (x - y)
  apply sub_eq_zero.mp
  rw [← hz] at htrace ⊢
  induction z using DirectLimit.induction with
  | _ n A =>
      change ringColimitTraceReadout
          (star (algebraicCarrierRingEquiv (stageInjection n A)) *
            algebraicCarrierRingEquiv (stageInjection n A)) = 0 at htrace
      rw [algebraicCarrierRingEquiv_stage, ringColimit_star_inclusion,
        ← ringColimitInclusion_mul, ringColimitTraceReadout_stage] at htrace
      have hstate : (cstarMatrixTraceState n).functional
          (star (CStarMatrix.ofMatrixStarAlgEquiv A) *
            CStarMatrix.ofMatrixStarAlgEquiv A) = 0 := by
        change cstarMatrixPositiveTraceFunctional n
            (star (CStarMatrix.ofMatrixStarAlgEquiv A) *
              CStarMatrix.ofMatrixStarAlgEquiv A) = 0
        rw [cstarMatrixPositiveTraceFunctional_apply]
        exact htrace
      have hA_cstar : (CStarMatrix.ofMatrixStarAlgEquiv A : CStarMatrixStage n) = 0 :=
        (cstarMatrixTraceState_faithful n _).mp hstate
      have hA : A = 0 :=
        (CStarMatrix.ofMatrixStarAlgEquiv :
          MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).injective (by simpa using hA_cstar)
      change algebraicCarrierRingEquiv (stageInjection n A) = 0
      rw [algebraicCarrierRingEquiv_stage, hA, ringColimitInclusion_zero]

/-- The operator representation `ringColimitToGNSHilbertOp` is injective on `RingColimit`. -/
theorem ringColimitToGNSHilbertOp_injective :
    Function.Injective (fun x : RingColimit => ringColimitToGNSHilbertOp.hom x) := by
  intro x y hxy
  apply ringColimitToGNSVector_injective
  unfold ringColimitToGNSVector
  exact congrArg (fun T : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit =>
    T (globalGNSVacuum CStarMatrixStage cstarMatrixInductiveSystem
      cstarMatrixTraceStateFamily 0)) hxy

/-- `ringColimitToGNSVector` has dense range in `CuntzMatrixTraceHilbertColimit`. -/
theorem ringColimitToGNSVector_denseRange :
    DenseRange ringColimitToGNSVector := by
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rw [← (dense_iUnion_range_gnsStageToHilbertColimit CStarMatrixStage
    cstarMatrixInductiveSystem cstarMatrixTraceStateFamily).closure_eq]
  apply closure_minimal _ isClosed_closure
  refine Set.iUnion_subset ?_
  intro n
  rintro _ ⟨v, rfl⟩
  have hdense_n : DenseRange (fun B : CStarMatrixStage n =>
      (((cstarMatrixTraceState n).functional.toPreGNS B :
        (cstarMatrixTraceState n).functional.PreGNS) :
        (cstarMatrixTraceState n).functional.GNS)) :=
    gnsOrbitMap_denseRange (cstarMatrixTraceState n).functional
  have hv_closure : v ∈ closure (Set.range (fun B : CStarMatrixStage n =>
      (((cstarMatrixTraceState n).functional.toPreGNS B :
        (cstarMatrixTraceState n).functional.PreGNS) :
        (cstarMatrixTraceState n).functional.GNS))) := by
    rw [hdense_n.closure_eq]
    trivial
  have himg := image_closure_subset_closure_image
    (gnsStageToHilbertColimit CStarMatrixStage cstarMatrixInductiveSystem
      cstarMatrixTraceStateFamily n).continuous
    (Set.mem_image_of_mem (gnsStageToHilbertColimit CStarMatrixStage
      cstarMatrixInductiveSystem cstarMatrixTraceStateFamily n) hv_closure)
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
  refine ⟨ringColimitInclusion n ((CStarMatrix.ofMatrixStarAlgEquiv :
    MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).symm B), ?_⟩
  rw [ringColimitToGNSVector_stage,
    (CStarMatrix.ofMatrixStarAlgEquiv :
      MatrixStage n ≃⋆ₐ[ℂ] CStarMatrixStage n).apply_symm_apply]

/-- Density uniqueness for bounded operators on `CuntzMatrixTraceHilbertColimit`
tested on `ringColimitToGNSVector`. -/
theorem ringColimit_operator_eq_of_vector_eq
    (T U : CuntzMatrixTraceHilbertColimit →L[ℂ] CuntzMatrixTraceHilbertColimit)
    (h : ∀ x : RingColimit,
      T (ringColimitToGNSVector x) = U (ringColimitToGNSVector x)) :
    T = U := by
  ext z
  exact congrFun
    (ringColimitToGNSVector_denseRange.equalizer T.continuous U.continuous (funext h))
    z

end ConcreteRingColimitGNS

section CrossOwnerCompatibility

/-- `cl11StageOneRepresentedOperator` factors strictly through `ringColimitToGNSHilbertOp`
at stage `1` via `coherentComplexifyClStage 1`. -/
theorem cl11StageOneRepresentedOperator_eq_ringColimit (X : MatStage 1) :
    cl11StageOneRepresentedOperator X =
      ringColimitToGNSHilbertOp.hom
        (ringColimitInclusion 1 (coherentComplexifyClStage 1 X)) := by
  rw [ringColimitToGNSHilbertOp_stage_apply]
  apply ContinuousLinearMap.ext
  intro z
  change cl11StageOneRepresentedOperator X z =
    toCuntzOp (localOp 1 (coherentComplexifyClStage 1 X)) z
  rw [toCuntzOp_apply]
  rfl

/-- `cl11StageOneGNSVectorToColimit` factors strictly through `ringColimitToGNSVector`
at stage `1` via `coherentComplexifyClStage 1`. -/
theorem cl11StageOneGNSVectorToColimit_eq_ringColimit (X : MatStage 1) :
    cl11StageOneGNSVectorToColimit X =
      ringColimitToGNSVector
        (ringColimitInclusion 1 (coherentComplexifyClStage 1 X)) := by
  rw [ringColimitToGNSVector_stage]
  rfl

/-- `traceGNS_to_CuntzMatrixHilbertColimit` factors strictly through `ringColimitToGNSVector`
on every finite `Cl(1,1)` trace-GNS quotient class. -/
theorem traceGNS_to_CuntzMatrixHilbertColimit_eq_ringColimit (X : MatStage 1) :
    traceGNS_to_CuntzMatrixHilbertColimit
        (Quotient.mk (gnsSetoid (cl11RepresentationState 1).state) X) =
      ringColimitToGNSVector
        (ringColimitInclusion 1 (coherentComplexifyClStage 1 X)) := by
  rw [traceGNS_to_CuntzMatrixHilbertColimit_mk,
    cl11StageOneGNSVectorToColimit_eq_ringColimit]

/-- Quotient-level action compatibility between `cl11Action` and the `RingColimit`
operator/vector comparison. -/
theorem traceGNS_to_CuntzMatrixHilbertColimit_action_eq_ringColimit
    (A X : MatStage 1) :
    traceGNS_to_CuntzMatrixHilbertColimit
        (cl11Action 1 A
          (Quotient.mk (gnsSetoid (cl11RepresentationState 1).state) X)) =
      ringColimitToGNSHilbertOp.hom
          (ringColimitInclusion 1 (coherentComplexifyClStage 1 A))
        (ringColimitToGNSVector
          (ringColimitInclusion 1 (coherentComplexifyClStage 1 X))) := by
  rw [cl11Action_mk, traceGNS_to_CuntzMatrixHilbertColimit_eq_ringColimit,
    map_mul, ringColimitInclusion_mul, ringColimitToGNSVector_mul_action,
    ← traceGNS_to_CuntzMatrixHilbertColimit_eq_ringColimit]

/-- `OperatorAlgebraColimit.infiniteObservableAlgebra ringDiagram` is definitionally
`RingColimitObject`. -/
theorem concreteRingColimit_infiniteObservableAlgebra_eq :
    infiniteObservableAlgebra ringDiagram = RingColimitObject :=
  rfl

/-- Compatibility of `ringColimitToGNSHilbertOp` with `OperatorAlgebraColimit.tomita_takesaki_colimit`
for any commutant diagram `F_commutant : ℕ ⥤ RingCat` naturally isomorphic to `ringDiagram`. -/
theorem concreteRingColimit_tomita_takesaki_compatible
    (F_commutant : ℕ ⥤ RingCat) (tomita_takesaki : ringDiagram ≅ F_commutant) (n : ℕ) :
    colimit.ι F_commutant n ≫
        ((tomita_takesaki_colimit ringDiagram F_commutant tomita_takesaki).inv ≫
          ringColimitToGNSHilbertOp) =
      (tomita_takesaki.app n).inv ≫ cuntzGNSOperatorCocone.ι.app n := by
  change colimit.ι F_commutant n ≫
      ((HasColimit.isoOfNatIso tomita_takesaki).inv ≫ ringColimitToGNSHilbertOp) = _
  rw [← Category.assoc, HasColimit.ι_isoOfNatIso_inv, Category.assoc]
  change (tomita_takesaki.app n).inv ≫
      ((colimit.cocone ringDiagram).ι.app n ≫ ringColimitToGNSHilbertOp) = _
  rw [ringColimitToGNSHilbertOp_stage]
  rfl

/-- Apex uniqueness compatibility with `CategoryTheoryConeUniqueness.colimitCocone_apex_inversePair`
for any alternative colimiting cocone `t : Cocone ringDiagram`. -/
theorem ringColimitToGNSHilbertOp_cocone_apex_compatible
    (t : Cocone ringDiagram) (ht : IsColimit t) :
    (∃ (f : RingColimitObject ⟶ t.pt) (g : t.pt ⟶ RingColimitObject),
      f ≫ g = 𝟙 RingColimitObject ∧ g ≫ f = 𝟙 t.pt) ∧
    ((IsColimit.coconePointUniqueUpToIso ringColimit_isColimit ht).hom ≫
        ht.desc cuntzGNSOperatorCocone =
      ringColimitToGNSHilbertOp) ∧
    ((IsColimit.coconePointUniqueUpToIso ringColimit_isColimit ht).inv ≫
        ringColimitToGNSHilbertOp =
      ht.desc cuntzGNSOperatorCocone) ∧
    (∀ n : ℕ, t.ι.app n ≫ ht.desc cuntzGNSOperatorCocone =
      cuntzGNSOperatorCocone.ι.app n) := by
  refine ⟨colimitCocone_apex_inversePair ringColimit_isColimit ht, ?_, ?_, ?_⟩
  · apply ringColimit_hom_ext
    intro n
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom, ht.fac]
    exact (ringColimitToGNSHilbertOp_stage n).symm
  · apply ht.hom_ext
    intro n
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_inv,
      ringColimitToGNSHilbertOp_stage]
    exact (ht.fac cuntzGNSOperatorCocone n).symm
  · intro n
    exact ht.fac cuntzGNSOperatorCocone n

end CrossOwnerCompatibility

/-- `ringColimitTraceReadout` vanishes at `0`. -/
@[simp] theorem ringColimitTraceReadout_zero :
    ringColimitTraceReadout 0 = 0 := by
  dsimp [ringColimitTraceReadout]
  rw [map_zero, map_zero]

end InfoGeometry.Canonical.Candidates.RingCatGNSHilbertComparison
