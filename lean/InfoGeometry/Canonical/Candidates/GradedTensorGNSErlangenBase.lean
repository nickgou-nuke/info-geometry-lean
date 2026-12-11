/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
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
# Unified Graded-Tensor, Head–Tail Bimodule, GNS Colimit, and Groupoid Erlangen Construction

This module synthesizes the M1 projection/partial-isometry groupoid functoriality
(`StarProjectionGroupoidFunctoriality`) and M2 `RingCat`–GNS Hilbert comparison
(`RingCatGNSHilbertComparison`) with the graded `Cl(1,1)` tensor untwist/Morita
layer (`Cl11GradedTensorUntwist`, `Cl11GradedTensorMorita`, `SplitCliffordHeadMorita`),
the doubled `Cl(1,1)` left/right bimodule (`Cl11LeftRightDoubleBridge`), the finite
Hilbert–Schmidt standard form (`FiniteHestenesHilbertSchmidtStandardForm`), and
`Erlangen20Datum` / `OperatorIntertwiner` (`Erlangen20OperatorGeometryDatum`).

All carrier boundaries from `docs/COLIMIT_LEDGER_PROTOCOL.md` are preserved:
- `ℝ`-algebras (`CliffordAlgebra q11`, `MatStage 1`, `SplitCliffordInfinity`) are
  mapped explicitly into complex carriers via `cl11StageOneToCStarMatrixStarRingHom`
  and `.restrictScalars ℝ`, never identified silently with `ℂ`-algebras.
- `TensorColimitExpectation.TensorInductiveLimit` (supplied cocone) is kept
  distinct from `RingColimit` (`RingCat` colimit) and `CuntzMatrixTraceHilbertColimit`.
- `RingColimit` carries `[Ring RingColimit] [StarRing RingColimit]` only (no
  `Algebra ℂ RingColimit` instance).
- `unitaryActionToPartialIsometry` remains strictly one-way.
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

universe u_rep

local instance (priority := 2000) representedClosureSpectralOrder
    {I : Type u_rep} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type u_rep) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys) :
    PartialOrder ↥(representedCStarClosure Stage sys ω) :=
  CStarAlgebra.spectralOrder ↥(representedCStarClosure Stage sys ω)

local instance (priority := 2000) representedClosureSpectralStarOrderedRing
    {I : Type u_rep} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type u_rep) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys) :
    StarOrderedRing ↥(representedCStarClosure Stage sys ω) :=
  CStarAlgebra.spectralOrderedRing ↥(representedCStarClosure Stage sys ω)

local instance cstarMatrixStageRealCFC (n : ℕ) :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance cstarMatrixStageNonnegSpectrum (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-! ## 1. `CLM ↔ Module.End` bridges and local Erlangen symmetry helpers -/

section BridgesAndSymmetryHelpers

/-- Embed bounded `ℂ`-linear operators `H →L[ℂ] H` into `Module.End ℂ H` as a `ℂ`-algebra
homomorphism. -/
def clmToComplexEndAlgHom
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ H where
  toRingHom := ContinuousLinearMap.toLinearMapRingHom
  commutes' r := by
    ext v
    change (algebraMap ℂ (H →L[ℂ] H) r) v = (algebraMap ℂ (Module.End ℂ H) r) v
    rw [ContinuousLinearMap.algebraMap_apply, Module.algebraMap_end_apply]

@[simp] theorem clmToComplexEndAlgHom_apply
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (v : H) :
    clmToComplexEndAlgHom H T v = T v :=
  rfl

/-- Restrict bounded `ℂ`-linear operators `H →L[ℂ] H` to `Module.End ℝ H` as a unital
ring homomorphism. -/
def clmComplexToRealEndRingHom
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H →L[ℂ] H) →+* Module.End ℝ H where
  toFun T := (T.restrictScalars ℝ).toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem clmComplexToRealEndRingHom_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (v : H) :
    clmComplexToRealEndRingHom H T v = T v :=
  rfl

/-- Restrict bounded `ℂ`-linear operators `H →L[ℂ] H` to `Module.End ℝ H` as an
`ℝ`-algebra homomorphism (keeping `ℝ` and `ℂ` actions separated). -/
def clmComplexToRealEndAlgHom
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H →L[ℂ] H) →ₐ[ℝ] Module.End ℝ H where
  toRingHom := clmComplexToRealEndRingHom H
  commutes' r := by
    ext v
    change (algebraMap ℝ (H →L[ℂ] H) r) v = (algebraMap ℝ (Module.End ℝ H) r) v
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

@[simp] theorem clmComplexToRealEndAlgHom_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (v : H) :
    clmComplexToRealEndAlgHom H T v = T v :=
  rfl

/-- Conjugation `R`-algebra equivalence `Module.End R V ≃ₐ[R] Module.End R W` induced by
a linear equivalence `e : V ≃ₗ[R] W`. -/
def conjEndAlgEquiv
    {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) :
    Module.End R V ≃ₐ[R] Module.End R W where
  toFun T := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  invFun S := e.symm.toLinearMap.comp (S.comp e.toLinearMap)
  left_inv T := by
    ext v
    simp
  right_inv S := by
    ext w
    simp
  map_mul' T₁ T₂ := by
    ext w
    simp
  map_add' T₁ T₂ := by
    ext w
    simp
  commutes' r := by
    ext w
    simp [Module.algebraMap_end_apply]

@[simp] theorem conjEndAlgEquiv_apply
    {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (T : Module.End R V) (w : W) :
    conjEndAlgEquiv e T w = e (T (e.symm w)) :=
  rfl

/-- Transport an `Erlangen20Datum` along a carrier linear equivalence `e : V ≃ₗ[R] W`. -/
def transportErlangen20Datum
    {R V W 𝔤 𝒮 ℐ : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [LieRing 𝔤] [LieAlgebra R 𝔤]
    (e : V ≃ₗ[R] W) (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) :
    Erlangen20Datum R W 𝔤 𝒮 ℐ where
  operatorAlgebra := E.operatorAlgebra.map (conjEndAlgEquiv e).toAlgHom
  representation := (conjEndAlgEquiv e).toAlgHom.toLieHom.comp E.representation
  representation_mem X := ⟨E.representation X, E.representation_mem X, rfl⟩
  symmetryData := E.symmetryData
  invariantData := E.invariantData

/-- Conjugation automorphism on `Module.End R V` by a unit of `E.operatorAlgebra`. -/
def datumEndConjAlgEquiv
    {R V 𝔤 𝒮 ℐ : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [LieRing 𝔤] [LieAlgebra R 𝔤]
    (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) (u : E.operatorAlgebraˣ) :
    Module.End R V ≃ₐ[R] Module.End R V where
  toFun T := (u : E.operatorAlgebra).val * T * (↑(u⁻¹) : E.operatorAlgebra).val
  invFun T := (↑(u⁻¹) : E.operatorAlgebra).val * T * (u : E.operatorAlgebra).val
  left_inv T := by
    calc
      (↑(u⁻¹) : E.operatorAlgebra).val *
          ((u : E.operatorAlgebra).val * T * (↑(u⁻¹) : E.operatorAlgebra).val) *
          (u : E.operatorAlgebra).val
          = (((u⁻¹ * u : E.operatorAlgebraˣ) : E.operatorAlgebra).val) * T *
              (((u⁻¹ * u : E.operatorAlgebraˣ) : E.operatorAlgebra).val) := by
                simp only [Units.val_mul, Subalgebra.coe_mul, mul_assoc]
      _ = T := by simp
  right_inv T := by
    calc
      (u : E.operatorAlgebra).val *
          ((↑(u⁻¹) : E.operatorAlgebra).val * T * (u : E.operatorAlgebra).val) *
          (↑(u⁻¹) : E.operatorAlgebra).val
          = (((u * u⁻¹ : E.operatorAlgebraˣ) : E.operatorAlgebra).val) * T *
              (((u * u⁻¹ : E.operatorAlgebraˣ) : E.operatorAlgebra).val) := by
                simp only [Units.val_mul, Subalgebra.coe_mul, mul_assoc]
      _ = T := by simp
  map_mul' T₁ T₂ := by
    calc
      (u : E.operatorAlgebra).val * (T₁ * T₂) * (↑(u⁻¹) : E.operatorAlgebra).val
          = (u : E.operatorAlgebra).val * T₁ *
              (((u⁻¹ * u : E.operatorAlgebraˣ) : E.operatorAlgebra).val) * T₂ *
              (↑(u⁻¹) : E.operatorAlgebra).val := by
                simp only [inv_mul_cancel, Units.val_one, Subalgebra.coe_one, mul_one, mul_assoc]
      _ = ((u : E.operatorAlgebra).val * T₁ * (↑(u⁻¹) : E.operatorAlgebra).val) *
            ((u : E.operatorAlgebra).val * T₂ * (↑(u⁻¹) : E.operatorAlgebra).val) := by
              simp only [Units.val_mul, Subalgebra.coe_mul, mul_assoc]
  map_add' T₁ T₂ := by rw [mul_add, add_mul]
  commutes' r := by
    calc
      (u : E.operatorAlgebra).val * algebraMap R (Module.End R V) r *
          (↑(u⁻¹) : E.operatorAlgebra).val
          = (u : E.operatorAlgebra).val * (↑(u⁻¹) : E.operatorAlgebra).val *
              algebraMap R (Module.End R V) r := by
                rw [mul_assoc, Algebra.commutes, ← mul_assoc]
      _ = (((u * u⁻¹ : E.operatorAlgebraˣ) : E.operatorAlgebra).val) *
            algebraMap R (Module.End R V) r := by
              rw [← Subalgebra.coe_mul, ← Units.val_mul]
      _ = algebraMap R (Module.End R V) r := by
            rw [mul_inv_cancel, Units.val_one, Subalgebra.coe_one, one_mul]

/-- Group conjugation `SymmetryAction` on `Module.End R V` via a group homomorphism into
`E.operatorAlgebraˣ`. -/
def datumEndSymmetryAction
    {R V 𝔤 𝒮 ℐ G : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [LieRing 𝔤] [LieAlgebra R 𝔤] [Group G]
    (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) (ρ : G →* E.operatorAlgebraˣ) :
    SymmetryAction G (Module.End R V) where
  act g := (datumEndConjAlgEquiv E (ρ g)).toRingEquiv
  act_one T := by
    change (datumEndConjAlgEquiv E (ρ 1)) T = T
    rw [map_one]
    simp [datumEndConjAlgEquiv]
  act_mul g h T := by
    change (datumEndConjAlgEquiv E (ρ (g * h))) T =
      (datumEndConjAlgEquiv E (ρ g)) ((datumEndConjAlgEquiv E (ρ h)) T)
    rw [map_mul]
    simp only [datumEndConjAlgEquiv, Equiv.coe_fn_mk, AlgEquiv.coe_mk,
      _root_.mul_inv_rev, Units.val_mul, Subalgebra.coe_mul, mul_assoc]

@[simp] theorem datumEndSymmetryAction_act_apply
    {R V 𝔤 𝒮 ℐ G : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [LieRing 𝔤] [LieAlgebra R 𝔤] [Group G]
    (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) (ρ : G →* E.operatorAlgebraˣ)
    (g : G) (T : Module.End R V) :
    (datumEndSymmetryAction E ρ).act g T =
      ((ρ g : E.operatorAlgebra) : Module.End R V) * T *
        ((↑((ρ g)⁻¹) : E.operatorAlgebra) : Module.End R V) :=
  rfl

theorem datumEndSymmetryAction_stabilizes_operatorAlgebra
    {R V 𝔤 𝒮 ℐ G : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [LieRing 𝔤] [LieAlgebra R 𝔤] [Group G]
    (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) (ρ : G →* E.operatorAlgebraˣ)
    (g : G) {T : Module.End R V} (hT : T ∈ E.operatorAlgebra) :
    (datumEndSymmetryAction E ρ).act g T ∈ E.operatorAlgebra :=
  E.operatorAlgebra.mul_mem
    (E.operatorAlgebra.mul_mem (ρ g : E.operatorAlgebra).2 hT)
    ((↑((ρ g)⁻¹) : E.operatorAlgebra).2)

theorem datumEndSymmetryAction_stabilizes_representation
    {R V 𝔤 𝒮 ℐ G : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [LieRing 𝔤] [LieAlgebra R 𝔤] [Group G]
    (E : Erlangen20Datum R V 𝔤 𝒮 ℐ) (ρ : G →* E.operatorAlgebraˣ)
    (g : G) (X : 𝔤) :
    (datumEndSymmetryAction E ρ).act g (E.representation X) ∈ E.operatorAlgebra :=
  datumEndSymmetryAction_stabilizes_operatorAlgebra E ρ g (E.representation_mem X)

end BridgesAndSymmetryHelpers

/-! ## 2. Data-bearing packaging structures -/

section PackagingStructures

/-- Data-bearing Erlangen groupoid symmetry package on a star ring `B` with scalar
readout values in `F`. Pairs `unitaryConjugationSymmetryAction B`, the one-way bridge
`unitaryActionToPartialIsometry`, a distinguished star projection, the unitary-fixed
subring, and an optional `InvariantReadout` (populated for tracial readouts). -/
def ErlangenGroupoidSymmetryPackage
    (B F : Type*) [Ring B] [StarRing B] :=
  { x : Σ (sa : SymmetryAction (unitary B) B),
      (StarProjectionUnitaryActionGroupoid.ActionGroupoid B ⥤
        PartialIsometryGroupoid.Projection B) ×
      StarProjectionUnitaryActionGroupoid.Point B ×
      PartialIsometryGroupoid.Projection B ×
      Subring B × (B → F) × Option (InvariantReadout sa F) //
    x.1 = unitaryConjugationSymmetryAction B ∧
      x.2.1 = StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry }

def ErlangenGroupoidSymmetryPackage.symmetryAction
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    SymmetryAction (unitary B) B := pkg.1.1

def ErlangenGroupoidSymmetryPackage.groupoidBridge
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid B ⥤
      PartialIsometryGroupoid.Projection B := pkg.1.2.1

theorem ErlangenGroupoidSymmetryPackage.symmetryAction_eq
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    pkg.symmetryAction = unitaryConjugationSymmetryAction B := pkg.2.1

theorem ErlangenGroupoidSymmetryPackage.groupoidBridge_eq
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    pkg.groupoidBridge = StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry :=
  pkg.2.2

def ErlangenGroupoidSymmetryPackage.baseProjection
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    StarProjectionUnitaryActionGroupoid.Point B := pkg.1.2.2.1

def ErlangenGroupoidSymmetryPackage.basePartialIsometryObject
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    PartialIsometryGroupoid.Projection B := pkg.1.2.2.2.1

def ErlangenGroupoidSymmetryPackage.fixedSubring
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    Subring B := pkg.1.2.2.2.2.1

def ErlangenGroupoidSymmetryPackage.readout
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    B → F := pkg.1.2.2.2.2.2.1

def ErlangenGroupoidSymmetryPackage.invariantReadout
    {B F : Type*} [Ring B] [StarRing B] (pkg : ErlangenGroupoidSymmetryPackage B F) :
    Option (InvariantReadout pkg.symmetryAction F) := pkg.1.2.2.2.2.2.2

/-- Construct an `ErlangenGroupoidSymmetryPackage` for a general (not necessarily
tracial) readout. -/
def ErlangenGroupoidSymmetryPackage.ofReadout
    (B F : Type*) [Ring B] [StarRing B]
    (p₀ : StarProjectionUnitaryActionGroupoid.Point B)
    (readout : B → F) :
    ErlangenGroupoidSymmetryPackage B F :=
  ⟨⟨unitaryConjugationSymmetryAction B,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry,
    p₀,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry.obj
      (StarProjectionUnitaryActionGroupoid.object B p₀),
    invariantSubring (unitaryConjugationSymmetryAction B),
    readout,
    none⟩, rfl, rfl⟩

/-- Construct an `ErlangenGroupoidSymmetryPackage` with a verified tracial
`InvariantReadout`. -/
def ErlangenGroupoidSymmetryPackage.ofTracialReadout
    (B F : Type*) [Ring B] [StarRing B]
    (p₀ : StarProjectionUnitaryActionGroupoid.Point B)
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) :
    ErlangenGroupoidSymmetryPackage B F :=
  ⟨⟨unitaryConjugationSymmetryAction B,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry,
    p₀,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry.obj
      (StarProjectionUnitaryActionGroupoid.object B p₀),
    invariantSubring (unitaryConjugationSymmetryAction B),
    τ,
    some (tracialInvariantReadout τ hτ)⟩, rfl, rfl⟩

/-- Pull back a unitary-conjugation `InvariantReadout` along a `StarRingHom`. -/
def pullbackInvariantReadout
    {A B F : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B)
    (R : InvariantReadout (unitaryConjugationSymmetryAction B) F) :
    InvariantReadout (unitaryConjugationSymmetryAction A) F :=
  InvariantReadout.mk (fun a => R.read (φ a)) (fun u a => by
    change R.read (φ ((u : A) * a * star (u : A))) = R.read (φ a)
    rw [map_mul, map_mul, map_star]
    exact R.invariant (Unitary.map (StarMonoidHom.ofClass φ) u) (φ a))

/-- Pull back an `ErlangenGroupoidSymmetryPackage` along a `StarRingHom`. -/
def ErlangenGroupoidSymmetryPackage.pullback
    {A B F : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B)
    (pkg : ErlangenGroupoidSymmetryPackage B F)
    (p₀ : StarProjectionUnitaryActionGroupoid.Point A) :
    ErlangenGroupoidSymmetryPackage A F :=
  ⟨⟨unitaryConjugationSymmetryAction A,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry,
    p₀,
    StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry.obj
      (StarProjectionUnitaryActionGroupoid.object A p₀),
    invariantSubring (unitaryConjugationSymmetryAction A),
    (fun a => pkg.readout (φ a)),
    pkg.invariantReadout.map (fun R =>
      pullbackInvariantReadout φ (pkg.symmetryAction_eq ▸ R))⟩, rfl, rfl⟩

theorem ErlangenGroupoidSymmetryPackage.ofTracialReadout_partialIsometry_eq
    {B F : Type*} [Ring B] [StarRing B]
    (p₀ : StarProjectionUnitaryActionGroupoid.Point B)
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a))
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) :
    (ErlangenGroupoidSymmetryPackage.ofTracialReadout B F p₀ τ hτ).readout (q : B) =
      (ErlangenGroupoidSymmetryPackage.ofTracialReadout B F p₀ τ hτ).readout (p : B) :=
  partialIsometry_trace_eq τ hτ v

theorem ErlangenGroupoidSymmetryPackage.ofTracialReadout_sandwich
    {B F : Type*} [Ring B] [StarRing B]
    (p₀ : StarProjectionUnitaryActionGroupoid.Point B)
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a))
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) (x : B) :
    (ErlangenGroupoidSymmetryPackage.ofTracialReadout B F p₀ τ hτ).readout
        (v.val * x * star v.val) =
      (ErlangenGroupoidSymmetryPackage.ofTracialReadout B F p₀ τ hτ).readout
        ((p : B) * x * (p : B)) :=
  partialIsometry_state_sandwich τ hτ v x

/-- Data-bearing pushforward package along a `StarRingHom` `φ : A →⋆+* B`, bundling
`ActionGroupoid` and `PartialIsometryGroupoid` functors and their strict naturality square. -/
def ErlangenGroupoidPushforwardData
    (A B : Type*) [Ring A] [StarRing A] [Ring B] [StarRing B] :=
  { x : (A →⋆+* B) × SymmetryAction (unitary B) B ×
      (StarProjectionUnitaryActionGroupoid.ActionGroupoid A ⥤
        StarProjectionUnitaryActionGroupoid.ActionGroupoid B) ×
      (PartialIsometryGroupoid.Projection A ⥤ PartialIsometryGroupoid.Projection B) //
    (x.2.2.1 ⋙ StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙ x.2.2.2) ∧
    (∀ {y z : StarProjectionUnitaryActionGroupoid.ActionGroupoid B}
      (f : y ⟶ z), x.2.1.act f.hom (y.back : B) = (z.back : B)) }

/-- Canonical `ErlangenGroupoidPushforwardData` induced by a unital `StarRingHom`. -/
def ErlangenGroupoidPushforwardData.ofStarRingHom
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) :
    ErlangenGroupoidPushforwardData A B :=
  ⟨(φ, unitaryConjugationSymmetryAction B, unitaryActionGroupoidMap φ,
    partialIsometryGroupoidMap φ),
    unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry φ,
    fun f => unitaryConjugationSymmetryAction_hom_map f⟩

/-- Concrete witness of `ErlangenGroupoidPushforwardData` for `MatStage 1 →⋆+* CStarMatrixStage 1`. -/
def cl11StageOnePushforwardWitness :
    ErlangenGroupoidPushforwardData (MatStage 1) (CStarMatrixStage 1) :=
  ErlangenGroupoidPushforwardData.ofStarRingHom cl11StageOneToCStarMatrixStarRingHom

/-- Data-bearing tracial invariant package pairing a readout `B → F` with its
`InvariantReadout` and Murray–von Neumann equal-trace law. -/
def ErlangenStateInvariantPackage
    (B F : Type*) [Ring B] [StarRing B] :=
  { x : (B → F) × InvariantReadout (unitaryConjugationSymmetryAction B) F //
    (∀ (u : unitary B) (y : B), x.1 ((u : B) * y * star (u : B)) = x.1 y) ∧
    (∀ {p q : PartialIsometryGroupoid.Projection B},
      PartialIsometryGroupoid.Arrow p q → x.1 (q : B) = x.1 (p : B)) }

/-- Construct an `ErlangenStateInvariantPackage` from any cyclic functional. -/
def ErlangenStateInvariantPackage.ofTracial
    {B F : Type*} [Ring B] [StarRing B]
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) :
    ErlangenStateInvariantPackage B F :=
  ⟨(τ, tracialInvariantReadout τ hτ),
    fun u x => by
      dsimp only
      rw [mul_assoc, hτ (u : B) (x * star (u : B)), mul_assoc,
        Unitary.coe_star_mul_self, mul_one],
    fun v => partialIsometry_trace_eq τ hτ v⟩

/-- Concrete witness of `ErlangenStateInvariantPackage` for `ringColimitTraceReadout`. -/
def ringColimitTraceInvariantWitness :
    ErlangenStateInvariantPackage RingColimit ℂ :=
  ErlangenStateInvariantPackage.ofTracial ringColimitTraceReadout ringColimitTraceReadout_cyclic

/-- Data-bearing bimodule package for commuting left (head) and right (tail/opposite)
algebra representations on an `R`-module `H`, together with an involutive `R`-linear
structural symmetry. -/
def HeadTailBimodulePackage
    (R H A B : Type*)
    [CommRing R] [AddCommGroup H] [Module R H]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] :=
  { x : (A →ₐ[R] Module.End R H) × (B →ₐ[R] Module.End R H) × (H ≃ₗ[R] H) //
    (∀ (a : A) (b : B), x.1 a * x.2.1 b = x.2.1 b * x.1 a) ∧
    Function.Involutive x.2.2 }

def HeadTailBimodulePackage.leftAction
    {R H A B : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (P : HeadTailBimodulePackage R H A B) : A →ₐ[R] Module.End R H := P.1.1

def HeadTailBimodulePackage.rightAction
    {R H A B : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (P : HeadTailBimodulePackage R H A B) : B →ₐ[R] Module.End R H := P.1.2.1

theorem HeadTailBimodulePackage.left_right_commute
    {R H A B : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (P : HeadTailBimodulePackage R H A B) (a : A) (b : B) :
    P.leftAction a * P.rightAction b = P.rightAction b * P.leftAction a := P.2.1 a b

def HeadTailBimodulePackage.structuralInvolution
    {R H A B : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (P : HeadTailBimodulePackage R H A B) : H ≃ₗ[R] H := P.1.2.2

/-- Data-bearing graded head–tail supercommutation and Morita untwist package over `ℝ`. -/
def GradedHeadTailMoritaPackage
    {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜] :=
  { x : (A ≃ₐ[ℝ] A) ×
      (CliffordAlgebra q11 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A) ×
      (A →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A) ×
      ((CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) A) ×
      ((CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) ≃ₐ[ℝ]
        (CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜)) ×
      HeadTailBimodulePackage ℝ (Matrix (Fin 2) (Fin 2) A) (CliffordAlgebra q11) Aᵐᵒᵖ //
    ∀ {i j : ZMod 2} (y : CliffordAlgebra.evenOdd q11 i) (a : 𝒜 j),
      x.2.1 y * x.2.2.1 a = (-1 : ℤˣ) ^ (j * i) • (x.2.2.1 a * x.2.1 y) }

def GradedHeadTailMoritaPackage.headHom
    {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    (P : GradedHeadTailMoritaPackage 𝒜) :
    CliffordAlgebra q11 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A := P.1.2.1

def GradedHeadTailMoritaPackage.tailHom
    {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    (P : GradedHeadTailMoritaPackage 𝒜) :
    A →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A := P.1.2.2.1

def GradedHeadTailMoritaPackage.tensorEquiv
    {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    (P : GradedHeadTailMoritaPackage 𝒜) :
    (CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) A := P.1.2.2.2.1

theorem GradedHeadTailMoritaPackage.supercommute
    {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    (P : GradedHeadTailMoritaPackage 𝒜) {i j : ZMod 2}
    (x : CliffordAlgebra.evenOdd q11 i) (a : 𝒜 j) :
    P.headHom x * P.tailHom a = (-1 : ℤˣ) ^ (j * i) • (P.tailHom a * P.headHom x) := P.2 x a

/-- Data-bearing Hilbert–Schmidt standard form package on `HS2` and the stage-1
`PreGNS` readout. -/
def HSStandardFormBimodulePackage :=
  { x : HeadTailBimodulePackage ℂ HS2 HS2 HS2ᵐᵒᵖ ×
      (HS2 ≃ₗ⋆[ℂ] HS2) × (HS2 → HS2 → ℂ) ×
      ((cstarMatrixTraceState 1).functional.PreGNS →ₗ[ℂ] HS2) //
    (∀ X Y : HS2, x.2.2.1 (x.2.1 X) (x.2.1 Y) = star (x.2.2.1 X Y)) ∧
    (∀ y : (cstarMatrixTraceState 1).functional.PreGNS,
      x.2.1 (x.2.2.2 y) =
        x.2.2.2 (CStarStateColimit.Native.FilteredGNSTomitaCore.tomitaCore
          (cstarMatrixTraceState 1) y)) ∧
    (∀ U A : CStarMatrixStage 1,
      x.2.2.2 ((cstarMatrixTraceState 1).functional.toPreGNS (U * A * U)) =
        x.1.leftAction ((CStarMatrix.ofMatrixStarAlgEquiv).symm U)
          (x.1.rightAction (MulOpposite.op ((CStarMatrix.ofMatrixStarAlgEquiv).symm U))
            (x.2.2.2 ((cstarMatrixTraceState 1).functional.toPreGNS A)))) }

def HSStandardFormBimodulePackage.bimodule
    (P : HSStandardFormBimodulePackage) :
    HeadTailBimodulePackage ℂ HS2 HS2 HS2ᵐᵒᵖ := P.1.1

def HSStandardFormBimodulePackage.tomitaEquiv
    (P : HSStandardFormBimodulePackage) : HS2 ≃ₗ⋆[ℂ] HS2 := P.1.2.1

def HSStandardFormBimodulePackage.preGNSReadout
    (P : HSStandardFormBimodulePackage) :
    (cstarMatrixTraceState 1).functional.PreGNS →ₗ[ℂ] HS2 := P.1.2.2.2

/-- Data-bearing conditional-expectation bimodule package on `TensorInductiveLimit`
(avoiding any `[Ring L.AInf]` instance diamond with `L.instSemiring`). -/
def ConditionalExpectationData
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    (L : TensorInductiveLimit bond) (n : ℕ) :=
  { x : L.ConditionalExpectation n × (A n → L.AInf → L.AInf) × (A n → L.AInf → L.AInf) //
    (∀ y : A n, x.1.E (L.inj n y) = y) ∧
    (∀ (a b : A n) (z : L.AInf), x.1.E (x.2.1 a (x.2.2 b z)) = a * x.1.E z * b) }

def ConditionalExpectationData.expectation
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    {L : TensorInductiveLimit bond} {n : ℕ}
    (P : ConditionalExpectationData L n) : L.ConditionalExpectation n := P.1.1

def ConditionalExpectationData.leftMul
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    {L : TensorInductiveLimit bond} {n : ℕ}
    (P : ConditionalExpectationData L n) : A n → L.AInf → L.AInf := P.1.2.1

def ConditionalExpectationData.rightMul
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    {L : TensorInductiveLimit bond} {n : ℕ}
    (P : ConditionalExpectationData L n) : A n → L.AInf → L.AInf := P.1.2.2

theorem ConditionalExpectationData.bimodule_law
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    {L : TensorInductiveLimit bond} {n : ℕ}
    (P : ConditionalExpectationData L n) (a b : A n) (z : L.AInf) :
    P.expectation.E (P.leftMul a (P.rightMul b z)) = a * P.expectation.E z * b := P.2.2 a b z

/-- Construct `ConditionalExpectationData` from any `L.ConditionalExpectation n`. -/
def mkConditionalExpectationData
    {R : Type*} [CommSemiring R]
    {A : ℕ → Type*} [∀ n, Semiring (A n)] [∀ n, Algebra R (A n)]
    {bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)}
    (L : TensorInductiveLimit bond) (n : ℕ)
    (CE : L.ConditionalExpectation n) :
    ConditionalExpectationData L n :=
  ⟨(CE, (fun a x => L.inj n a * x), (fun b x => x * L.inj n b)),
    CE.projection,
    fun a b x => by dsimp only; rw [← mul_assoc]; exact CE.bimodule a b x⟩

/-- Constant `Mat2` inductive limit witnessing `TensorInductiveLimit` and
`ConditionalExpectationData` non-degeneracy. -/
def atomConstantTensorLimit :
    TensorInductiveLimit (fun _ : ℕ => AlgHom.id ℝ Atom) where
  AInf := Atom
  instSemiring := inferInstance
  instAlgebra := inferInstance
  inj _ := AlgHom.id ℝ Atom
  inj_compat _ _ := rfl

/-- Concrete witness of `ConditionalExpectationData` on `atomConstantTensorLimit`. -/
def atomConstantConditionalExpectationData :
    ConditionalExpectationData atomConstantTensorLimit 0 :=
  mkConditionalExpectationData atomConstantTensorLimit 0
    { E := LinearMap.id
      projection := fun _ => rfl
      unital := rfl
      bimodule := fun _ _ _ => rfl
      state_compat := fun _ Ω hΩ x => by
        change Ω (atomConstantTensorLimit.inj 0 x) = _
        exact hΩ 0 x }

end PackagingStructures

/-! ## 3. Concrete `HeadTailBimodulePackage` instantiations -/

section HeadTailInstantiations

private def leftRegularAlgHom (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A →ₐ[R] Module.End R A where
  toFun a :=
    { toFun := fun x => a * x
      map_add' := fun x y => mul_add a x y
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm] }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [add_mul]
  commutes' r := by ext x; simp [Algebra.smul_def, Module.algebraMap_end_apply]

private def rightRegularOpAlgHom (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    Aᵐᵒᵖ →ₐ[R] Module.End R A where
  toFun b :=
    { toFun := fun x => x * b.unop
      map_add' := fun x y => add_mul x y b.unop
      map_smul' := fun r x => by simp [Algebra.smul_mul_assoc] }
  map_one' := by ext x; simp
  map_mul' b₁ b₂ := by ext x; simp [MulOpposite.unop_mul, mul_assoc]
  map_zero' := by ext x; simp
  map_add' b₁ b₂ := by ext x; simp [mul_add]
  commutes' r := by
    ext x
    simp [Algebra.smul_def, Algebra.commutes, Module.algebraMap_end_apply]

/-- Doubled-atom `HeadTailBimodulePackage` on `Atom = M₂(ℝ)` with `gammaUnit` adjoint
structural involution. -/
def cl11AtomHeadTailBimodule :
    HeadTailBimodulePackage ℝ Atom Atom Atomᵐᵒᵖ :=
  ⟨(leftRegularAlgHom ℝ Atom, rightRegularOpAlgHom ℝ Atom,
    (adjointAlgEquiv gammaUnit).toLinearEquiv),
    (fun a b => by
      apply LinearMap.ext
      intro x
      change a * (x * b.unop) = (a * x) * b.unop
      rw [mul_assoc]),
    gamma_adjoint_square⟩

@[simp] theorem cl11AtomHeadTailBimodule_leftAction (A X : Atom) :
    cl11AtomHeadTailBimodule.leftAction A X = Cl11LeftRightDoubleBridge.leftAction A X :=
  rfl

@[simp] theorem cl11AtomHeadTailBimodule_rightAction (B X : Atom) :
    cl11AtomHeadTailBimodule.rightAction (MulOpposite.op B) X =
      Cl11LeftRightDoubleBridge.rightAction B X :=
  rfl

private def cl11ToStageTwoLeftAlgHom : Cl11LeftRightDoubleBridge.Cl11 →ₐ[ℝ] StageTwo where
  toFun := cl11LeftStageTwo
  map_one' := by simp [cl11LeftStageTwo]
  map_mul' x y := by simp [cl11LeftStageTwo]
  map_zero' := by
    change leftStageTwo (cl11EquivMat 0) = 0
    rw [map_zero]
    exact Matrix.zero_kronecker _
  map_add' x y := by
    change leftStageTwo (cl11EquivMat (x + y)) =
      leftStageTwo (cl11EquivMat x) + leftStageTwo (cl11EquivMat y)
    dsimp [leftStageTwo]
    rw [map_add, map_add]
    exact Matrix.add_kronecker _ _ _
  commutes' r := by
    change leftStageTwo (cl11EquivMat (algebraMap ℝ Cl11LeftRightDoubleBridge.Cl11 r)) =
      algebraMap ℝ StageTwo r
    rw [cl11EquivMat.commutes r, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    dsimp [leftStageTwo]
    rw [map_smul, map_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    rfl

private def cl11ToStageTwoRightAlgHom : Cl11LeftRightDoubleBridge.Cl11 →ₐ[ℝ] StageTwo where
  toFun := cl11RightStageTwo
  map_one' := by simp [cl11RightStageTwo]
  map_mul' x y := by simp [cl11RightStageTwo]
  map_zero' := by
    change rightStageTwo (cl11EquivMat 0) = 0
    rw [map_zero]
    exact Matrix.kronecker_zero _
  map_add' x y := by
    change rightStageTwo (cl11EquivMat (x + y)) =
      rightStageTwo (cl11EquivMat x) + rightStageTwo (cl11EquivMat y)
    dsimp [rightStageTwo]
    rw [map_add]
    exact Matrix.kronecker_add _ _ _
  commutes' r := by
    change rightStageTwo (cl11EquivMat (algebraMap ℝ Cl11LeftRightDoubleBridge.Cl11 r)) =
      algebraMap ℝ StageTwo r
    rw [cl11EquivMat.commutes r, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    dsimp [rightStageTwo]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rfl

/-- Stage-2 doubled `Cl(1,1)_L / Cl(1,1)_R` bimodule acting by commuting left
multiplications on `StageTwo = MatStage 2`, with transpose involution. -/
def cl11StageTwoHeadTailBimodule :
    HeadTailBimodulePackage ℝ StageTwo
      Cl11LeftRightDoubleBridge.Cl11 Cl11LeftRightDoubleBridge.Cl11 :=
  ⟨((leftRegularAlgHom ℝ StageTwo).comp cl11ToStageTwoLeftAlgHom,
    (leftRegularAlgHom ℝ StageTwo).comp cl11ToStageTwoRightAlgHom,
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun r M => Matrix.transpose_smul r M }),
    (fun x y => by
      apply LinearMap.ext
      intro M
      change cl11LeftStageTwo x * (cl11RightStageTwo y * M) =
        cl11RightStageTwo y * (cl11LeftStageTwo x * M)
      rw [← mul_assoc, ← mul_assoc, cl11LeftRight_commute x y]),
    Matrix.transpose_transpose⟩

/-- Construct a `GradedHeadTailMoritaPackage` from any `ZMod 2`-graded `ℝ`-algebra
`(𝒜, θ, hEven, hOdd)`. -/
def mkGradedHeadTailMoritaPackage
    {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) :
    GradedHeadTailMoritaPackage 𝒜 :=
  ⟨(θ, head (A := A), tail θ, tensorMatrixEquiv 𝒜 θ hEven hOdd,
    tensorParity 𝒜 θ hEven hOdd,
    ⟨((leftRegularAlgHom ℝ (Matrix (Fin 2) (Fin 2) A)).comp (head (A := A)),
      (rightRegularOpAlgHom ℝ (Matrix (Fin 2) (Fin 2) A)).comp ((tail θ).op),
      { toFun := matrixGrade θ.toRingEquiv
        invFun := matrixGrade θ.toRingEquiv
        left_inv := matrixGrade_involutive θ.toRingEquiv
          (coefficientParity_involutive 𝒜 θ hEven hOdd)
        right_inv := matrixGrade_involutive θ.toRingEquiv
          (coefficientParity_involutive 𝒜 θ hEven hOdd)
        map_add' := fun M N => map_add (matrixGrade θ.toRingEquiv) M N
        map_smul' := fun r M => by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [matrixGrade_apply, map_smul] }),
      (fun x b => by
        apply LinearMap.ext
        intro M
        change head (A := A) x * (M * tail θ b.unop) = (head (A := A) x * M) * tail θ b.unop
        rw [mul_assoc]),
      matrixGrade_involutive θ.toRingEquiv (coefficientParity_involutive 𝒜 θ hEven hOdd)⟩),
    fun x a => head_tail_supercommute 𝒜 θ hEven hOdd x a⟩

/-- Graded head–tail Morita package specialized to the trivial grading on `ℝ`. -/
def trivialRealGradedMoritaPackage :
    GradedHeadTailMoritaPackage (trivialGrading ℝ) :=
  mkGradedHeadTailMoritaPackage (trivialGrading ℝ) AlgEquiv.refl
    (fun _ => rfl) (fun {a} ha => by
      have h0 : a = 0 := by simpa [trivialGrading] using ha
      simp [h0])

/-- Graded head–tail Morita package at finite tower stage `n : ℕ`. -/
def splitCliffordFiniteHeadMoritaPackage (n : ℕ) :
    GradedHeadTailMoritaPackage
      (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n)) :=
  mkGradedHeadTailMoritaPackage
    (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n))
    (CliffordAlgebra.involuteEquiv (Q := InfoGeometry.CliffordTower.Qsplit n))
    (fun ha => CliffordAlgebra.involute_eq_of_mem_even ha)
    (fun ha => CliffordAlgebra.involute_eq_of_mem_odd ha)

/-- Graded head–tail Morita package on the infinite algebraic tail
`SplitCliffordTailInfinity 0`. -/
def splitCliffordInfinityMoritaPackage :
    GradedHeadTailMoritaPackage
      (InfoGeometry.Canonical.SplitCliffordDirectLimitRingShift.splitCliffordTailGrade 0) :=
  mkGradedHeadTailMoritaPackage
    (InfoGeometry.Canonical.SplitCliffordDirectLimitRingShift.splitCliffordTailGrade 0)
    (tailParity 0)
    (tailParity_even 0)
    (tailParity_odd 0)

/-- Complex Hilbert–Schmidt standard form bimodule package on `HS2`. -/
def hsStandardFormBimodulePackage : HSStandardFormBimodulePackage :=
  ⟨(⟨(leftRegularAlgHom ℂ HS2, rightRegularOpAlgHom ℂ HS2,
      (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.refl (Fin 2))).toLinearEquiv),
      (fun A B => by
        apply LinearMap.ext
        intro X
        change A * (X * B.unop) = (A * X) * B.unop
        rw [Matrix.mul_assoc]),
      fun _X => rfl⟩,
    matrixTomitaSemilinearEquiv,
    hilbertSchmidtInner,
    stageOnePreGNSHilbertSchmidtReadout),
    matrixTomita_antiunitary,
    stageOnePreGNSHilbertSchmidtReadout_tomita,
    fun U A => stageOnePreGNSHilbertSchmidtReadout_sandwich U A⟩

end HeadTailInstantiations

/-! ## 4. Unified `Erlangen20Datum` constructions -/

section ErlangenConstructions

universe u

section GenericGNSDatum

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (Stage : I → Type u) [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)

/-- Invariant data for the generic `GNSHilbertColimit` Erlangen datum indexed by the
represented C⋆ closure. -/
def GNSColimitInvariantData :=
  I × GNSHilbertColimit Stage sys ω × State (representedCStarClosure Stage sys ω) ×
    Subring (representedCStarClosure Stage sys ω) ×
    (colimit (ringDiagramOfSystem Stage sys) ⟶
      RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)) ×
    (((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u) →
      GNSHilbertColimit Stage sys ω)

/-- Stage-indexed invariant data for `gnsColimitStageErlangenDatum`. -/
def GNSColimitStageInvariantData (i : I) :=
  { x : ((Stage i) →ₚ[ℂ] ℂ) × GNSHilbertColimit Stage sys ω ×
      ((GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) → ℂ) ×
      ErlangenGroupoidPushforwardData (Stage i)
        (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) ×
      (colimit (ringDiagramOfSystem Stage sys) ⟶
        RingCat.of (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω)) ×
      (((colimit (ringDiagramOfSystem Stage sys) : RingCat.{u}) : Type u) →
        GNSHilbertColimit Stage sys ω) //
    ∀ (p q : PartialIsometryGroupoid.Projection (Stage i)) (v : p ⟶ q) (y : Stage i),
      0 ≤ x.1 (v.val * (star y * y) * star v.val) }

/-- Generic `Erlangen20Datum` over `ℂ` on `GNSHilbertColimit Stage sys ω`, with Lie
algebra `representedCStarClosure Stage sys ω`. -/
def gnsColimitErlangenDatum (i₀ : I) :
    Erlangen20Datum ℂ
      (GNSHilbertColimit Stage sys ω)
      (representedCStarClosure Stage sys ω)
      (ErlangenGroupoidSymmetryPackage (representedCStarClosure Stage sys ω) ℂ)
      (GNSColimitInvariantData Stage sys ω) where
  operatorAlgebra :=
    (representedCStarClosure Stage sys ω).toSubalgebra.map
      (clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω))
  representation :=
    ((clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω)).comp
      (representedCStarClosure Stage sys ω).subtype.toAlgHom).toLieHom
  representation_mem X := ⟨X.1, X.2, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofReadout (representedCStarClosure Stage sys ω) ℂ
      ⟨1, IsStarProjection.one _⟩
      (fun a => (representedVacuumState Stage sys ω i₀).functional a)
  invariantData :=
    (i₀, globalGNSVacuum Stage sys ω i₀, representedVacuumState Stage sys ω i₀,
      invariantSubring (unitaryConjugationSymmetryAction (representedCStarClosure Stage sys ω)),
      systemRingColimitToGNSHilbertOp Stage sys ω,
      systemRingColimitToGNSVector Stage sys ω)

/-- Stage-indexed `Erlangen20Datum` over `ℂ` on `GNSHilbertColimit Stage sys ω`, with
`operatorAlgebra` independent of stage `i` to enable strict transition naturality. -/
def gnsColimitStageErlangenDatum (i : I) :
    Erlangen20Datum ℂ
      (GNSHilbertColimit Stage sys ω)
      (Stage i)
      (ErlangenGroupoidSymmetryPackage (Stage i) ℂ)
      (GNSColimitStageInvariantData Stage sys ω i) where
  operatorAlgebra :=
    (representedCStarClosure Stage sys ω).toSubalgebra.map
      (clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω))
  representation :=
    ((clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω)).comp
      (globalStageRepresentationStarAlgHom Stage sys ω i).toAlgHom).toLieHom
  representation_mem a :=
    ⟨globalStageRepresentationStarAlgHom Stage sys ω i a,
      globalStageRepresentation_mem_representedCStarClosure Stage sys ω i a, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofReadout (Stage i) ℂ
      ⟨1, IsStarProjection.one _⟩
      (fun a => (ω.state i).functional a)
  invariantData :=
    ⟨((ω.state i).functional,
      globalGNSVacuum Stage sys ω i,
      (fun T => ⟪globalGNSVacuum Stage sys ω i, T (globalGNSVacuum Stage sys ω i)⟫_ℂ),
      ErlangenGroupoidPushforwardData.ofStarRingHom
        (StarRingHom.ofClass (globalStageRepresentationStarAlgHom Stage sys ω i)),
      systemRingColimitToGNSHilbertOp Stage sys ω,
      systemRingColimitToGNSVector Stage sys ω),
      fun _p _q v x => partialIsometry_positiveFunctional_nonneg (ω.state i).functional v x⟩

/-- Algebraic-colimit `Erlangen20Datum` over `ℂ` on `GNSHilbertColimit Stage sys ω`,
with Lie algebra `AlgebraicStarDirectLimit Stage sys`. -/
def gnsColimitAlgebraicErlangenDatum (i₀ : I) :
    Erlangen20Datum ℂ
      (GNSHilbertColimit Stage sys ω)
      (AlgebraicStarDirectLimit Stage sys)
      (ErlangenGroupoidSymmetryPackage (AlgebraicStarDirectLimit Stage sys) ℂ)
      (GNSColimitInvariantData Stage sys ω) where
  operatorAlgebra :=
    (representedCStarClosure Stage sys ω).toSubalgebra.map
      (clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω))
  representation :=
    ((clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω)).comp
      (algebraicColimitGNSRepresentation Stage sys ω).toAlgHom).toLieHom
  representation_mem x :=
    ⟨algebraicColimitGNSRepresentation Stage sys ω x,
      StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofReadout (AlgebraicStarDirectLimit Stage sys) ℂ
      ⟨1, IsStarProjection.one _⟩
      (fun x => ⟪globalGNSVacuum Stage sys ω i₀,
        algebraicColimitGNSRepresentation Stage sys ω x (globalGNSVacuum Stage sys ω i₀)⟫_ℂ)
  invariantData :=
    (i₀, globalGNSVacuum Stage sys ω i₀, representedVacuumState Stage sys ω i₀,
      invariantSubring (unitaryConjugationSymmetryAction (representedCStarClosure Stage sys ω)),
      systemRingColimitToGNSHilbertOp Stage sys ω,
      systemRingColimitToGNSVector Stage sys ω)

/-- Unital `StarRingHom` from stage `i` into bounded operators on `GNSHilbertColimit Stage sys ω`,
wrapping `globalStageRepresentationStarAlgHom Stage sys ω i`. -/
def stageToGNSHilbertStarRingHom (i : I) :
    Stage i →⋆+* (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  StarRingHom.ofClass (globalStageRepresentationStarAlgHom Stage sys ω i)

theorem globalStageRepresentationStarAlgHom_algebraMap_apply (i : I) (c : ℂ)
    (v : GNSHilbertColimit Stage sys ω) :
    globalStageRepresentationStarAlgHom Stage sys ω i (algebraMap ℂ (Stage i) c) v = c • v := by
  rw [Algebra.algebraMap_eq_smul_one,
    map_smul (globalStageRepresentationStarAlgHom Stage sys ω i),
    map_one (globalStageRepresentationStarAlgHom Stage sys ω i),
    smul_apply, one_apply_eq_self]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Generic cyclicity of `representedVacuumFunctional Stage sys ω i₀` whenever every stage
state `(ω.state i).functional` is tracial. -/
theorem representedVacuumFunctional_cyclic_of_stage_cyclic (i₀ : I)
    (htracial : ∀ (i : I) (A B : Stage i),
      (ω.state i).functional (A * B) = (ω.state i).functional (B * A))
    (a b : representedCStarClosure Stage sys ω) :
    representedVacuumFunctional Stage sys ω i₀ (a * b) =
      representedVacuumFunctional Stage sys ω i₀ (b * a) := by
  let τ := representedVacuumFunctional Stage sys ω i₀
  have hτ_cont : Continuous (fun x : representedCStarClosure Stage sys ω => τ x) :=
    (representedVacuumFunctional Stage sys ω i₀).continuous
  have hdense := algebraicColimitToRepresentedClosure_denseRange Stage sys ω
  have h_alg : ∀ x y : AlgebraicStarDirectLimit Stage sys,
      τ (algebraicColimitToRepresentedClosure Stage sys ω x *
          algebraicColimitToRepresentedClosure Stage sys ω y) =
        τ (algebraicColimitToRepresentedClosure Stage sys ω y *
          algebraicColimitToRepresentedClosure Stage sys ω x) := by
    intro x y
    induction x, y using DirectLimit.induction₂ with
    | _ n A B =>
        have hrepr (C : Stage n) :
            algebraicColimitToRepresentedClosure Stage sys ω
                (algebraicStarDirectLimitOf Stage sys n C) =
              ⟨globalStageRepresentationStarAlgHom Stage sys ω n C,
                globalStageRepresentation_mem_representedCStarClosure Stage sys ω n C⟩ := by
          apply Subtype.ext
          exact algebraicColimitGNSRepresentation_of Stage sys ω n C
        have hmul (X Y : Stage n) :
            algebraicColimitToRepresentedClosure Stage sys ω
                (algebraicStarDirectLimitOf Stage sys n (X * Y)) =
              algebraicColimitToRepresentedClosure Stage sys ω
                  (algebraicStarDirectLimitOf Stage sys n X) *
                algebraicColimitToRepresentedClosure Stage sys ω
                  (algebraicStarDirectLimitOf Stage sys n Y) := by
          rw [map_mul (algebraicStarDirectLimitOf Stage sys n) X Y,
            map_mul (algebraicColimitToRepresentedClosure Stage sys ω)]
        change τ (algebraicColimitToRepresentedClosure Stage sys ω
              (algebraicStarDirectLimitOf Stage sys n A) *
            algebraicColimitToRepresentedClosure Stage sys ω
              (algebraicStarDirectLimitOf Stage sys n B)) =
          τ (algebraicColimitToRepresentedClosure Stage sys ω
              (algebraicStarDirectLimitOf Stage sys n B) *
            algebraicColimitToRepresentedClosure Stage sys ω
              (algebraicStarDirectLimitOf Stage sys n A))
        rw [← hmul A B, ← hmul B A, hrepr (A * B), hrepr (B * A)]
        rw [representedVacuumFunctional_stage Stage sys ω i₀ n (A * B),
          representedVacuumFunctional_stage Stage sys ω i₀ n (B * A)]
        exact htracial n A B
  have h_left_alg : ∀ (x : AlgebraicStarDirectLimit Stage sys)
      (b' : representedCStarClosure Stage sys ω),
      τ (algebraicColimitToRepresentedClosure Stage sys ω x * b') =
        τ (b' * algebraicColimitToRepresentedClosure Stage sys ω x) := by
    intro x
    exact fun b' => congrFun (hdense.equalizer
      (hτ_cont.comp (continuous_const.mul continuous_id))
      (hτ_cont.comp (continuous_id.mul continuous_const))
      (funext (h_alg x))) b'
  exact congrFun (hdense.equalizer
    (hτ_cont.comp (continuous_id.mul continuous_const))
    (hτ_cont.comp (continuous_const.mul continuous_id))
    (funext (fun x => h_left_alg x b))) a

/-- Generic cyclicity of `(gnsColimitErlangenDatum Stage sys ω i₀).invariantData.2.2.1.functional`
whenever every stage state `(ω.state i).functional` is tracial. -/
theorem gnsColimitVacuumState_cyclic_of_stage_cyclic (i₀ : I)
    (htracial : ∀ (i : I) (A B : Stage i),
      (ω.state i).functional (A * B) = (ω.state i).functional (B * A))
    (a b : representedCStarClosure Stage sys ω) :
    (gnsColimitErlangenDatum Stage sys ω i₀).invariantData.2.2.1.functional (a * b) =
      (gnsColimitErlangenDatum Stage sys ω i₀).invariantData.2.2.1.functional (b * a) :=
  representedVacuumFunctional_cyclic_of_stage_cyclic Stage sys ω i₀ htracial a b

/-- Generic `Erlangen20Datum` constructor on `GNSHilbertColimit Stage sys ω` equipping
`representedCStarClosure Stage sys ω` with a tracial `ErlangenGroupoidSymmetryPackage`. -/
def gnsColimitWithTracialErlangenDatum {Invariant : Type*}
    (τ : representedCStarClosure Stage sys ω → ℂ)
    (hτ : ∀ a b : representedCStarClosure Stage sys ω, τ (a * b) = τ (b * a))
    (inv : Invariant) :
    Erlangen20Datum ℂ
      (GNSHilbertColimit Stage sys ω)
      (representedCStarClosure Stage sys ω)
      (ErlangenGroupoidSymmetryPackage (representedCStarClosure Stage sys ω) ℂ)
      Invariant where
  operatorAlgebra :=
    (representedCStarClosure Stage sys ω).toSubalgebra.map
      (clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω))
  representation :=
    ((clmToComplexEndAlgHom (GNSHilbertColimit Stage sys ω)).comp
      (representedCStarClosure Stage sys ω).subtype.toAlgHom).toLieHom
  representation_mem X := ⟨X.1, X.2, rfl⟩
  symmetryData :=
    ErlangenGroupoidSymmetryPackage.ofTracialReadout
      (representedCStarClosure Stage sys ω) ℂ
      ⟨1, IsStarProjection.one _⟩
      τ hτ
  invariantData := inv

/-- Generic invariant bundle coupling `GNSColimitInvariantData` and a unitary-invariant
vacuum readout on `representedCStarClosure Stage sys ω` with `RingColimit` data on `H`. -/
def GenericCuntzTraceInvariantData (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  GNSColimitInvariantData Stage sys ω ×
    InvariantReadout
      (unitaryConjugationSymmetryAction (representedCStarClosure Stage sys ω)) ℂ ×
    (RingColimit → ℂ) ×
    InvariantReadout (unitaryConjugationSymmetryAction RingColimit) ℂ ×
    (RingColimitObject ⟶ RingCat.of (H →L[ℂ] H)) ×
    (RingColimit → H)

/-- Construct `GenericCuntzTraceInvariantData` inside the abstract `GenericGNSDatum`
context so typeclass instances on `representedCStarClosure` match without unfolding stages. -/
def mkGenericCuntzTraceInvariantData (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (i₀ : I)
    (htracial : ∀ a b : representedCStarClosure Stage sys ω,
      representedVacuumFunctional Stage sys ω i₀ (a * b) =
        representedVacuumFunctional Stage sys ω i₀ (b * a))
    (ringFn : RingColimit → ℂ)
    (ringRd : InvariantReadout (unitaryConjugationSymmetryAction RingColimit) ℂ)
    (hilbHom : RingColimitObject ⟶ RingCat.of (H →L[ℂ] H))
    (vecMap : RingColimit → H) :
    GenericCuntzTraceInvariantData Stage sys ω H :=
  ((gnsColimitErlangenDatum Stage sys ω i₀).invariantData,
    tracialInvariantReadout (representedVacuumFunctional Stage sys ω i₀) htracial,
    ringFn, ringRd, hilbHom, vecMap)

end GenericGNSDatum

end ErlangenConstructions

theorem gradedTensor_matrix2_noncomm {A : Type*} [Ring A] [Nontrivial A] :
    ∃ a b : Matrix (Fin 2) (Fin 2) A, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  have hlhs :
      ((Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : A) else 0) *
        (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : A) else 0)) 0 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hrhs :
      ((Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : A) else 0) *
        (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : A) else 0)) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  rw [hlhs, hrhs] at h01
  exact one_ne_zero h01

end InfoGeometry.Canonical.Candidates.GradedTensorGNSErlangenConstruction
