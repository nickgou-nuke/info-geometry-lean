/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FilteredDirectLimitOwner
import InfoGeometry.Spectral.Colimit.SequentialModule
import InfoGeometry.Canonical.Cl11FilteredInductiveInverseColimitBridge
import InfoGeometry.Clifford.Cl11TensorTowerLimit
import InfoGeometry.Canonical.TensorColimitExpectation
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
import InfoGeometry.Canonical.UHFCategoricalColimit
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Spectral.Colimit.NativeModuleColimit
import InfoGeometry.Canonical.SplitCliffordDirectLimit
import InfoGeometry.Canonical.SplitCliffordMatrixLimitSoldering
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Colimit Registry Gap Closures

Constructive Lean 4 closures for the open comparison gaps in
`tools/data/colimit_registry.json`:

1. `gap.sequential-filtered-reexport`: exact identification and `ModuleCat`
   isomorphism between `SequentialModule.Carrier` and
   `FilteredDirectLimitOwner.DirectLimitModule` on `ℕ`-indexed diagrams.
2. `gap.cl11-ring-star-coherence`:
   - `ModuleCat` isomorphism `cl11NativeModuleColimitIsoLimit` upgrading
     `Cl11FilteredInductiveInverseColimitBridge.limitReadout`;
   - `RingCat` colimit `cl11RingColimit` and full `StarRingEquiv`
     `cl11RingColimitStarRingEquivLimit` identifying the categorical `RingCat`
     colimit of `Cl11TensorTowerLimit.Stage n` with `Cl11TensorTowerLimit.Limit`.
3. `gap.tensor-expectation-universal-promotion`: genuine universal
   `DirectLimit` instance `directLimitTensorInductiveLimit` of
   `TensorColimitExpectation.TensorInductiveLimit`, with unique `AlgHom`
   descent to any supplied `L : TensorInductiveLimit bond` and unique
   extension of any `CompatibleFunctionalFamily bond`.
4. `gap.uhf-ring-vs-cylinder`: injective ring evaluation
   `uhfColimitToBoundaryFun : UHFColimitRing _ →+* (CantorBoundary → ℂ)`
   with range `CylinderColimit`, yielding a genuine ring isomorphism
   `uhfColimitRingEquivCylinderSubring` onto `cylinderColimitSubring`.
5. `gap.clifford-direct-vs-cl11`: linear equivalence
   `splitCliffordModuleCoconeEquivInfinity` between
   `SplitCliffordModuleCocone.pt` and `SplitCliffordInfinity`, plus the
   explicit soldering classification separating the recursive graded-tensor
   obstruction (`gradedTensorSuccessor_not_algHom`) from the untwisted bit-word
   ring isomorphism (`canonicalCliffordUHFColimitEquiv`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ColimitRegistryGapClosures

open CategoryTheory CategoryTheory.Limits

/-! ## 1. `gap.sequential-filtered-reexport`: SequentialModule vs FilteredDirectLimitOwner -/

section SequentialFilteredReexport

open InfoGeometry.Spectral.Colimit
open InfoGeometry.Categorical.FilteredDirectLimitOwner

variable (R : Type) [Ring R]

/-- On `ℕ`-indexed `ModuleCat` diagrams over `R : Type`, `SequentialModule.Carrier`
and `FilteredDirectLimitOwner.DirectLimitModule` are definitionally the same
`colimit F`. -/
theorem sequentialCarrier_eq_directLimitModule
    (F : ℕ ⥤ ModuleCat.{0} R) :
    SequentialModule.Carrier R F = DirectLimitModule R F :=
  rfl

/-- Canonical stage inclusions coincide on `ℕ`-indexed `ModuleCat` diagrams. -/
theorem sequentialInclusion_eq_directLimitInjection
    (F : ℕ ⥤ ModuleCat.{0} R) (n : ℕ) :
    SequentialModule.inclusion R (F := F) n = directLimitInjection R F n :=
  rfl

/-- Universal descent maps coincide on `ℕ`-indexed `ModuleCat` diagrams. -/
theorem sequentialDescend_eq_descendDirectLimit
    (F : ℕ ⥤ ModuleCat.{0} R) (t : CategoryTheory.Limits.Cocone F) :
    SequentialModule.descend R t = descendDirectLimit R F t :=
  rfl

/-- Explicit `ModuleCat` isomorphism identifying `SequentialModule.Carrier` and
`FilteredDirectLimitOwner.DirectLimitModule`. -/
def sequentialCarrierIsoDirectLimitModule
    (F : ℕ ⥤ ModuleCat.{0} R) :
    SequentialModule.Carrier R F ≅ DirectLimitModule R F :=
  Iso.refl _

@[simp, reassoc]
theorem sequentialCarrierIsoDirectLimitModule_hom_comp
    (F : ℕ ⥤ ModuleCat.{0} R) (n : ℕ) :
    SequentialModule.inclusion R (F := F) n ≫
        (sequentialCarrierIsoDirectLimitModule R F).hom =
      directLimitInjection R F n := by
  simp [sequentialCarrierIsoDirectLimitModule,
    sequentialInclusion_eq_directLimitInjection]
  exact Category.comp_id _

end SequentialFilteredReexport

/-! ## 2. `gap.cl11-ring-star-coherence`: Cl(1,1) ModuleCat Iso & RingCat StarRingEquiv -/

section Cl11RingStarCoherence

open FilteredColimit
open FilteredColimit.Native
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl11FilteredInductiveInverseColimitBridge
open InfoGeometry.Categorical.FilteredDirectLimitOwner

private abbrev Cl11Stage (n : ℕ) : Type :=
  InfoGeometry.Clifford.Cl11TensorTowerLimit.Stage n

private abbrev Cl11Limit : Type :=
  InfoGeometry.Clifford.Cl11TensorTowerLimit.Limit

private def cl11StageBond (n : ℕ) : Cl11Stage n →+* Cl11Stage (n + 1) :=
  InfoGeometry.Clifford.Cl11TensorTowerLimit.stageBond n

private def cl11OfStage (n : ℕ) : Cl11Stage n →+* Cl11Limit :=
  InfoGeometry.Clifford.Cl11TensorTowerLimit.ofStage n

private lemma cl11_stageBond_injective (n : ℕ) :
    Function.Injective (cl11StageBond n) :=
  matStageEmbed_injective n

/-- Canonical `ofStage n` into `Cl11TensorTowerLimit.Limit` is injective. -/
theorem cl11_ofStage_injective (n : ℕ) :
    Function.Injective (cl11OfStage n) :=
  directLimitOf_injective cl11StageBond cl11_stageBond_injective n

private noncomputable def cl11IsoFilteredColimit :
    nativeModuleColimit ≅
      (ModuleCat.FilteredColimits.colimitCocone (moduleDiagram directSystem)).pt :=
  (colimit.isColimit (moduleDiagram directSystem)).coconePointUniqueUpToIso
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit (moduleDiagram directSystem))

/-- Every element of `nativeModuleColimit` originates at some finite stage `n`. -/
theorem cl11_nativeModuleColimit_exists_stage_rep
    (x : (nativeModuleColimit : Type)) :
    ∃ (n : ℕ) (a : Cl11Stage n),
      x = (colimit.ι (moduleDiagram directSystem) n).hom a := by
  let y := cl11IsoFilteredColimit.hom x
  rcases ModuleCat.FilteredColimits.M.mk_surjective (moduleDiagram directSystem) y with
    ⟨n, a, ha⟩
  refine ⟨n, a, ?_⟩
  have h_id : cl11IsoFilteredColimit.hom ≫ cl11IsoFilteredColimit.inv = 𝟙 _ :=
    cl11IsoFilteredColimit.hom_inv_id
  have hx : x = cl11IsoFilteredColimit.inv y :=
    (congrArg (fun F => F.hom x) h_id).symm
  have h_mk :
      ModuleCat.FilteredColimits.M.mk (moduleDiagram directSystem) ⟨n, a⟩ =
        ((ModuleCat.FilteredColimits.colimitCocone
          (moduleDiagram directSystem)).ι.app n).hom a := rfl
  have h_fac :=
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit (moduleDiagram directSystem)).fac
      (colimit.cocone (moduleDiagram directSystem)) n
  have h_eval := congrArg (fun F => F.hom a) h_fac
  rw [hx, ← ha, h_mk]
  exact h_eval

/-- `Cl11FilteredInductiveInverseColimitBridge.limitReadout` is injective. -/
theorem cl11_limitReadout_injective :
    Function.Injective limitReadout.hom := by
  intro x y hxy
  have hdiff : limitReadout.hom (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  rcases cl11_nativeModuleColimit_exists_stage_rep (x - y) with ⟨n, a, ha⟩
  rw [ha, limitReadout_stage_apply] at hdiff
  have ha0 : a = 0 :=
    cl11_ofStage_injective n (hdiff.trans (map_zero (cl11OfStage n)).symm)
  have hxy0 : x - y = 0 := by
    rw [ha, ha0]
    exact map_zero ((colimit.ι (moduleDiagram directSystem) n).hom)
  exact sub_eq_zero.mp hxy0

/-- `Cl11FilteredInductiveInverseColimitBridge.limitReadout` is surjective. -/
theorem cl11_limitReadout_surjective :
    Function.Surjective limitReadout.hom := by
  intro z
  rcases DirectLimit.exists_eq_mk
      (f := fun m n h => bondMap cl11StageBond m n h) z with ⟨n, a, rfl⟩
  refine ⟨(colimit.ι (moduleDiagram directSystem) n).hom a, ?_⟩
  exact limitReadout_stage_apply n a

/-- Linear equivalence upgrading `limitReadout` to an isomorphism between
`nativeModuleColimit` and `Cl11TensorTowerLimit.Limit`. -/
def cl11NativeModuleColimitEquivLimit :
    (nativeModuleColimit : Type) ≃ₗ[ℝ] Cl11Limit :=
  LinearEquiv.ofBijective limitReadout.hom
    ⟨cl11_limitReadout_injective, cl11_limitReadout_surjective⟩

@[simp] theorem cl11NativeModuleColimitEquivLimit_stage
    (n : ℕ) (a : Cl11Stage n) :
    cl11NativeModuleColimitEquivLimit
        ((colimit.ι (moduleDiagram directSystem) n).hom a) =
      cl11OfStage n a :=
  limitReadout_stage_apply n a

/-- Categorical `ModuleCat ℝ` isomorphism upgrading `limitReadout`. -/
def cl11NativeModuleColimitIsoLimit :
    nativeModuleColimit ≅ ModuleCat.of ℝ Cl11Limit :=
  LinearEquiv.toModuleIso cl11NativeModuleColimitEquivLimit

/-- The `RingCat.{0}` diagram of the `Cl(1,1)` finite matrix tower. -/
def cl11RingDiagram : ℕ ⥤ RingCat.{0} where
  obj n := RingCat.of (Cl11Stage n)
  map {m n} f := RingCat.ofHom (bondMap cl11StageBond m n (leOfHom f))
  map_id m := by
    apply RingCat.hom_ext
    exact bondMap_refl cl11StageBond m
  map_comp {m n k} f g :=
    RingCat.hom_ext <| RingHom.ext fun x =>
      bondMap_apply_trans cl11StageBond m n k (leOfHom f) (leOfHom g) x

/-- Categorical `RingCat` colimit of the `Cl(1,1)` tensor tower. -/
@[reducible] def cl11RingColimit : RingCat.{0} :=
  DirectLimitRing cl11RingDiagram

/-- Canonical stage homomorphism into `cl11RingColimit`. -/
def cl11RingColimitInclusion (n : ℕ) :
    Cl11Stage n →+* (cl11RingColimit : Type) :=
  (directLimitRingInjection cl11RingDiagram n).hom

theorem cl11RingColimit_stage_transition {m n : ℕ} (hmn : m ≤ n) (a : Cl11Stage m) :
    cl11RingColimitInclusion n (bondMap cl11StageBond m n hmn a) =
      cl11RingColimitInclusion m a := by
  have h := colimit.w cl11RingDiagram (homOfLE hmn)
  exact congrArg (fun f : cl11RingDiagram.obj m ⟶ cl11RingColimit => f.hom a) h

/-- Cocone over `cl11RingDiagram` with apex `Cl11TensorTowerLimit.Limit`. -/
def cl11LimitRingCocone : Cocone cl11RingDiagram where
  pt := RingCat.of Cl11Limit
  ι :=
    { app := fun n => RingCat.ofHom (cl11OfStage n)
      naturality := by
        intro m n f
        apply RingCat.hom_ext
        ext a
        exact directLimitOf_bondMap cl11StageBond m n (leOfHom f) a }

/-- Ring homomorphism from `cl11RingColimit` to `Cl11TensorTowerLimit.Limit`. -/
def cl11RingColimitToLimit :
    (cl11RingColimit : Type) →+* Cl11Limit :=
  (descendDirectLimitRing cl11RingDiagram cl11LimitRingCocone).hom

@[simp] theorem cl11RingColimitToLimit_stage (n : ℕ) (a : Cl11Stage n) :
    cl11RingColimitToLimit (cl11RingColimitInclusion n a) = cl11OfStage n a := by
  have h := directLimitRing_desc_commutes cl11RingDiagram cl11LimitRingCocone n
  exact congrArg (fun f => f.hom a) h

/-- Inverse ring homomorphism from `Cl11TensorTowerLimit.Limit` to `cl11RingColimit`. -/
def limitToCl11RingColimit :
    Cl11Limit →+* (cl11RingColimit : Type) :=
  DirectLimit.Ring.lift
    Cl11Stage
    (fun _ _ h => bondMap cl11StageBond _ _ h)
    (cl11RingColimit : Type)
    cl11RingColimitInclusion
    (fun _ _ h a => cl11RingColimit_stage_transition h a)

@[simp] theorem limitToCl11RingColimit_stage (n : ℕ) (a : Cl11Stage n) :
    limitToCl11RingColimit (cl11OfStage n a) = cl11RingColimitInclusion n a :=
  rfl

/-- Ring equivalence identifying `cl11RingColimit` and `Cl11TensorTowerLimit.Limit`. -/
def cl11RingColimitRingEquivLimit :
    (cl11RingColimit : Type) ≃+* Cl11Limit where
  toEquiv :=
    { toFun := cl11RingColimitToLimit
      invFun := limitToCl11RingColimit
      left_inv := by
        intro x
        have hcomp :
            RingCat.ofHom (RingHom.id (cl11RingColimit : Type)) =
              RingCat.ofHom (limitToCl11RingColimit.comp cl11RingColimitToLimit) := by
          apply colimit.hom_ext
          intro n
          apply RingCat.hom_ext
          refine RingHom.ext fun (a : Cl11Stage n) => ?_
          change cl11RingColimitInclusion n a =
            limitToCl11RingColimit (cl11RingColimitToLimit (cl11RingColimitInclusion n a))
          rw [cl11RingColimitToLimit_stage, limitToCl11RingColimit_stage]
        exact (congrArg (fun f => f.hom x) hcomp).symm
      right_inv := by
        intro x
        rcases DirectLimit.exists_eq_mk
            (f := fun m n h => bondMap cl11StageBond m n h) x with ⟨n, a, rfl⟩
        change cl11RingColimitToLimit (limitToCl11RingColimit (cl11OfStage n a)) =
          cl11OfStage n a
        rw [limitToCl11RingColimit_stage, cl11RingColimitToLimit_stage] }
  map_mul' := map_mul cl11RingColimitToLimit
  map_add' := map_add cl11RingColimitToLimit

@[simp] theorem cl11RingColimitRingEquivLimit_stage (n : ℕ) (a : Cl11Stage n) :
    cl11RingColimitRingEquivLimit (cl11RingColimitInclusion n a) = cl11OfStage n a :=
  cl11RingColimitToLimit_stage n a

@[simp] theorem cl11RingColimitRingEquivLimit_symm_stage (n : ℕ) (a : Cl11Stage n) :
    cl11RingColimitRingEquivLimit.symm (cl11OfStage n a) = cl11RingColimitInclusion n a :=
  rfl

/-- Transported star operation on `cl11RingColimit` via `cl11RingColimitRingEquivLimit`. -/
def cl11RingColimitStar (x : (cl11RingColimit : Type)) : (cl11RingColimit : Type) :=
  cl11RingColimitRingEquivLimit.symm (star (cl11RingColimitRingEquivLimit x))

instance cl11RingColimitStarRing : StarRing (cl11RingColimit : Type) where
  star := cl11RingColimitStar
  star_involutive x := by
    unfold cl11RingColimitStar
    rw [cl11RingColimitRingEquivLimit.apply_symm_apply, star_involutive,
      cl11RingColimitRingEquivLimit.symm_apply_apply]
  star_mul x y := by
    unfold cl11RingColimitStar
    simp only [map_mul, star_mul]
  star_add x y := by
    unfold cl11RingColimitStar
    simp only [map_add, star_add]

@[simp] theorem cl11RingColimit_star_stage (n : ℕ) (a : Cl11Stage n) :
    star (cl11RingColimitInclusion n a) = cl11RingColimitInclusion n (star a) := by
  change cl11RingColimitRingEquivLimit.symm
      (star (cl11RingColimitRingEquivLimit (cl11RingColimitInclusion n a))) =
    cl11RingColimitInclusion n (star a)
  rw [cl11RingColimitRingEquivLimit_stage]
  dsimp only [cl11OfStage]
  rw [← InfoGeometry.Clifford.Cl11TensorTowerLimit.ofStage_star]
  exact cl11RingColimitRingEquivLimit_symm_stage n (star a)

/-- Full `StarRingEquiv` identifying the categorical `RingCat` colimit of the
`Cl(1,1)` matrix tower with `Cl11TensorTowerLimit.Limit`. -/
def cl11RingColimitStarRingEquivLimit :
    (cl11RingColimit : Type) ≃⋆+* Cl11Limit :=
  StarRingEquiv.mk cl11RingColimitRingEquivLimit (by
    intro x
    change cl11RingColimitRingEquivLimit
        (cl11RingColimitRingEquivLimit.symm (star (cl11RingColimitRingEquivLimit x))) =
      star (cl11RingColimitRingEquivLimit x)
    exact cl11RingColimitRingEquivLimit.apply_symm_apply _)

@[simp] theorem cl11RingColimitStarRingEquivLimit_stage (n : ℕ) (a : Cl11Stage n) :
    cl11RingColimitStarRingEquivLimit (cl11RingColimitInclusion n a) = cl11OfStage n a :=
  cl11RingColimitRingEquivLimit_stage n a

end Cl11RingStarCoherence

/-! ## 3. `gap.tensor-expectation-universal-promotion`: Universal TensorInductiveLimit -/

section TensorExpectationUniversalPromotion

open InfoGeometry.Canonical.TensorColimitExpectation
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas

universe u

variable {R : Type u} [CommRing R]
variable {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]

private def bondRingHom (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (n : ℕ) : A n →+* A (n + 1) :=
  (bond n).toRingHom

private theorem directLimitOf_algebraMap (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (n : ℕ) (r : R) :
    directLimitOf (bondRingHom bond) 0 (algebraMap R (A 0) r) =
      directLimitOf (bondRingHom bond) n (algebraMap R (A n) r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [ih]
      symm
      rw [← (bond n).commutes r]
      exact directLimitOf_bond (bondRingHom bond) n (algebraMap R (A n) r)

/-- Canonical `Algebra R` instance on `DirectLimitSuperClosure (bondRingHom bond)`. -/
@[instance_reducible]
def directLimitSuperClosureAlgebra (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)) :
    Algebra R (DirectLimitSuperClosure (bondRingHom bond)) :=
  RingHom.toAlgebra'
    ((directLimitOf (bondRingHom bond) 0).comp (algebraMap R (A 0))) (by
    intro r x
    rcases DirectLimit.exists_eq_mk
        (f := fun m n h => bondMap (bondRingHom bond) m n h) x with ⟨n, a, hx⟩
    rw [hx]
    change directLimitOf (bondRingHom bond) 0 (algebraMap R (A 0) r) *
        directLimitOf (bondRingHom bond) n a =
      directLimitOf (bondRingHom bond) n a *
        directLimitOf (bondRingHom bond) 0 (algebraMap R (A 0) r)
    rw [directLimitOf_algebraMap bond n r,
      ← map_mul (directLimitOf (bondRingHom bond) n),
      ← map_mul (directLimitOf (bondRingHom bond) n),
      Algebra.commutes])

/-- Stage `AlgHom` into `DirectLimitSuperClosure (bondRingHom bond)`. -/
def directLimitStageAlgHom (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)) (n : ℕ) :
    @AlgHom R (A n) (DirectLimitSuperClosure (bondRingHom bond))
      _ _ _ _ (directLimitSuperClosureAlgebra bond) :=
  letI : Algebra R (DirectLimitSuperClosure (bondRingHom bond)) :=
    directLimitSuperClosureAlgebra bond
  { toRingHom := directLimitOf (bondRingHom bond) n
    commutes' := fun r => (directLimitOf_algebraMap bond n r).symm }

/-- Genuine universal `TensorInductiveLimit bond` constructed from Mathlib's
`DirectLimit`. -/
def directLimitTensorInductiveLimit (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1)) :
    TensorInductiveLimit bond where
  AInf := DirectLimitSuperClosure (bondRingHom bond)
  instSemiring := inferInstance
  instAlgebra := directLimitSuperClosureAlgebra bond
  inj := directLimitStageAlgHom bond
  inj_compat n x := by
    change directLimitOf (bondRingHom bond) (n + 1) (bondRingHom bond n x) =
      directLimitOf (bondRingHom bond) n x
    exact directLimitOf_bond (bondRingHom bond) n x

private theorem suppliedLimit_inj_bondMap (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (L : TensorInductiveLimit bond) {m n : ℕ} (h : m ≤ n) (x : A m) :
    L.inj n (bondMap (bondRingHom bond) m n h x) = L.inj m x := by
  induction n, h using Nat.le_induction with
  | base =>
      simp [bondMap_refl]
  | succ k hk ih =>
      rw [bondMap_succ (bondRingHom bond) m k hk, RingHom.comp_apply]
      change L.inj (k + 1) (bond k (bondMap (bondRingHom bond) m k hk x)) = L.inj m x
      rw [L.inj_compat k _, ih]

/-- Universal `AlgHom` descent from `directLimitTensorInductiveLimit bond` to any
supplied `L : TensorInductiveLimit bond`. -/
def descendToSuppliedLimit (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (L : TensorInductiveLimit bond) :
    (directLimitTensorInductiveLimit bond).AInf →ₐ[R] L.AInf :=
  letI := (directLimitTensorInductiveLimit bond).instAlgebra
  let f : DirectLimitSuperClosure (bondRingHom bond) →+* L.AInf :=
    DirectLimit.Ring.lift
      A
      (fun _ _ h => bondMap (bondRingHom bond) _ _ h)
      L.AInf
      (fun n => (L.inj n).toRingHom)
      (fun _ _ h x => suppliedLimit_inj_bondMap bond L h x)
  { toRingHom := f
    commutes' := fun r => by
      change f (directLimitOf (bondRingHom bond) 0 (algebraMap R (A 0) r)) =
        algebraMap R L.AInf r
      change (L.inj 0).toRingHom (algebraMap R (A 0) r) = algebraMap R L.AInf r
      exact (L.inj 0).commutes r }

@[simp] theorem descendToSuppliedLimit_stage (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (L : TensorInductiveLimit bond) (n : ℕ) (x : A n) :
    descendToSuppliedLimit bond L
        ((directLimitTensorInductiveLimit bond).inj n x) =
      L.inj n x := by
  dsimp only [descendToSuppliedLimit, directLimitTensorInductiveLimit, directLimitStageAlgHom]
  rfl

/-- Uniqueness of `AlgHom` morphisms out of `directLimitTensorInductiveLimit`. -/
theorem descendToSuppliedLimit_unique (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (L : TensorInductiveLimit bond)
    (g : (directLimitTensorInductiveLimit bond).AInf →ₐ[R] L.AInf)
    (hg : ∀ n (x : A n),
      g ((directLimitTensorInductiveLimit bond).inj n x) = L.inj n x) :
    g = descendToSuppliedLimit bond L := by
  ext z
  rcases DirectLimit.exists_eq_mk
      (f := fun m n h => bondMap (bondRingHom bond) m n h) z with ⟨n, x, hx⟩
  have hz : z = (directLimitTensorInductiveLimit bond).inj n x := hx
  rw [hz, hg n x, descendToSuppliedLimit_stage]

private theorem compatibleFamily_bondMap (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (F : CompatibleFunctionalFamily bond)
    {m n : ℕ} (h : m ≤ n) (x : A m) :
    F.omega n (bondMap (bondRingHom bond) m n h x) = F.omega m x := by
  induction n, h using Nat.le_induction with
  | base =>
      simp [bondMap_refl]
  | succ k hk ih =>
      rw [bondMap_succ (bondRingHom bond) m k hk, RingHom.comp_apply]
      change F.omega (k + 1) (bond k (bondMap (bondRingHom bond) m k hk x)) = F.omega m x
      rw [F.compatible k _, ih]

/-- Universal global functional extending a compatible finite family `F` on
`directLimitTensorInductiveLimit bond`. -/
def universalLimitFunctional (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (F : CompatibleFunctionalFamily bond) :
    (directLimitTensorInductiveLimit bond).LimitFunctional :=
  letI : Algebra R (DirectLimitSuperClosure (bondRingHom bond)) :=
    directLimitSuperClosureAlgebra bond
  { toFun := fun (z : DirectLimitSuperClosure (bondRingHom bond)) =>
      _root_.DirectLimit.lift
        (fun m n h => bondMap (bondRingHom bond) m n h)
        (fun n => F.omega n)
        (fun m n h x => (compatibleFamily_bondMap bond F h x).symm)
        z
    map_add' := fun x y => by
      rcases DirectLimit.exists_eq_mk
          (f := fun m n h => bondMap (bondRingHom bond) m n h) x with ⟨m, a, hx⟩
      rcases DirectLimit.exists_eq_mk
          (f := fun m n h => bondMap (bondRingHom bond) m n h) y with ⟨n, b, hy⟩
      let k := max m n
      have hm : m ≤ k := le_max_left m n
      have hn : n ≤ k := le_max_right m n
      have hadd :
          x + y =
            directLimitOf (bondRingHom bond) k
              (bondMap (bondRingHom bond) m k hm a +
                bondMap (bondRingHom bond) n k hn b) := by
        rw [hx, hy]
        change directLimitOf (bondRingHom bond) m a +
            directLimitOf (bondRingHom bond) n b =
          directLimitOf (bondRingHom bond) k
            (bondMap (bondRingHom bond) m k hm a +
              bondMap (bondRingHom bond) n k hn b)
        rw [← directLimitOf_bondMap (bondRingHom bond) m k hm a,
          ← directLimitOf_bondMap (bondRingHom bond) n k hn b,
          ← map_add (directLimitOf (bondRingHom bond) k)]
      rw [hadd, hx, hy]
      change F.omega k (bondMap (bondRingHom bond) m k hm a +
          bondMap (bondRingHom bond) n k hn b) = F.omega m a + F.omega n b
      rw [map_add, compatibleFamily_bondMap bond F hm a,
        compatibleFamily_bondMap bond F hn b]
    map_smul' := fun (r : R) (x : DirectLimitSuperClosure (bondRingHom bond)) => by
      rcases DirectLimit.exists_eq_mk
          (f := fun m n h => bondMap (bondRingHom bond) m n h) x with ⟨n, a, hx⟩
      rw [hx]
      have hsmul :
          algebraMap R (DirectLimitSuperClosure (bondRingHom bond)) r *
              directLimitOf (bondRingHom bond) n a =
            directLimitOf (bondRingHom bond) n (r • a) := by
        change directLimitOf (bondRingHom bond) 0 (algebraMap R (A 0) r) *
            directLimitOf (bondRingHom bond) n a =
          directLimitOf (bondRingHom bond) n (r • a)
        rw [directLimitOf_algebraMap bond n r,
          ← map_mul (directLimitOf (bondRingHom bond) n),
          Algebra.smul_def]
      change _root_.DirectLimit.lift
          (fun m n h => bondMap (bondRingHom bond) m n h)
          (fun n => F.omega n)
          (fun m n h x => (compatibleFamily_bondMap bond F h x).symm)
          (algebraMap R (DirectLimitSuperClosure (bondRingHom bond)) r *
            directLimitOf (bondRingHom bond) n a) =
        r • F.omega n a
      rw [hsmul]
      change F.omega n (r • a) = r • F.omega n a
      exact map_smul (F.omega n) r a }

/-- `universalLimitFunctional` extends the compatible family `F`. -/
theorem universalLimitFunctional_extends (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (F : CompatibleFunctionalFamily bond) :
    (directLimitTensorInductiveLimit bond).ExtendsFamily F
      (universalLimitFunctional bond F) := by
  intro n x
  dsimp only [universalLimitFunctional, directLimitTensorInductiveLimit, directLimitStageAlgHom]
  rfl

/-- Uniqueness of the extending global functional on `directLimitTensorInductiveLimit`. -/
theorem universalLimitFunctional_unique (bond : ∀ n : ℕ, A n →ₐ[R] A (n + 1))
    (F : CompatibleFunctionalFamily bond)
    (Ω : (directLimitTensorInductiveLimit bond).LimitFunctional)
    (hΩ : (directLimitTensorInductiveLimit bond).ExtendsFamily F Ω) :
    Ω = universalLimitFunctional bond F := by
  ext z
  rcases DirectLimit.exists_eq_mk
      (f := fun m n h => bondMap (bondRingHom bond) m n h) z with ⟨n, x, hx⟩
  have hz : z = (directLimitTensorInductiveLimit bond).inj n x := hx
  rw [hz, hΩ n x, universalLimitFunctional_extends bond F n x]

end TensorExpectationUniversalPromotion

/-! ## 4. `gap.uhf-ring-vs-cylinder`: Ring Isomorphism between UHFColimitRing and CylinderColimit -/

section UhfRingVsCylinder

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFCategoricalColimit

/-- The diagonal `DiagAlg` tower forms a Mathlib `DirectedSystem` under `diagRingMapLE`. -/
instance diagRingDirectedSystem :
    DirectedSystem DiagAlg (fun _ _ h => diagRingMapLE h) where
  map_self _ f := by
    simp [diagRingMapLE_refl]
  map_map _ _ _ hij hjk f := by
    have h := congrArg (fun φ : DiagAlg _ →+* DiagAlg _ => φ f)
      (diagRingMapLE_comp hij hjk)
    exact h.symm

/-- Stage-`n` ring homomorphism sending diagonal observables to boundary functions. -/
def cylinderRingHom (n : ℕ) : DiagAlg n →+* (CantorBoundary → ℂ) where
  toFun := cylinder n
  map_one' := cylinder_one n
  map_mul' := cylinder_mul n
  map_zero' := by ext b; rfl
  map_add' := cylinder_add n

private def extendBoundary (n : ℕ) (w : BitWord n) : CantorBoundary :=
  fun k => if hk : k < n then w ⟨k, hk⟩ else false

private theorem boundaryPrefix_extendBoundary (n : ℕ) (w : BitWord n) :
    boundaryPrefix n (extendBoundary n w) = w := by
  ext i
  simp [boundaryPrefix, extendBoundary, i.isLt]

/-- `cylinder n` is injective at every stage `n`. -/
theorem cylinderRingHom_injective (n : ℕ) :
    Function.Injective (cylinderRingHom n) := by
  intro f g hfg
  ext w
  have h := congrFun hfg (extendBoundary n w)
  simpa [cylinderRingHom, cylinder, boundaryPrefix_extendBoundary] using h

/-- Canonical ring homomorphism from `UHFColimitRing` to `CantorBoundary → ℂ`. -/
def uhfColimitToBoundaryFun :
    UHFColimitRing (fun _ _ h => diagRingMapLE h) →+* (CantorBoundary → ℂ) :=
  Ring.DirectLimit.lift
    DiagAlg
    (fun _ _ h => diagRingMapLE h)
    (CantorBoundary → ℂ)
    cylinderRingHom
    (fun _ _ h f => cylinder_compatible_le h f)

@[simp] theorem uhfColimitToBoundaryFun_stage (n : ℕ) (f : DiagAlg n) :
    uhfColimitToBoundaryFun
        (stageInjection (fun _ _ h => diagRingMapLE h) n f) =
      cylinder n f :=
  Ring.DirectLimit.lift_of (CantorBoundary → ℂ) cylinderRingHom
    (fun _ _ h x => cylinder_compatible_le h x) n f

/-- `uhfColimitToBoundaryFun` is injective on `UHFColimitRing`. -/
theorem uhfColimitToBoundaryFun_injective :
    Function.Injective
      (uhfColimitToBoundaryFun :
        UHFColimitRing (fun _ _ h => diagRingMapLE h) → (CantorBoundary → ℂ)) :=
  Ring.DirectLimit.lift_injective (CantorBoundary → ℂ) cylinderRingHom
    (fun _ _ h f => cylinder_compatible_le h f)
    cylinderRingHom_injective

/-- The range of `uhfColimitToBoundaryFun` is exactly `CylinderColimit`. -/
theorem uhfColimitToBoundaryFun_range :
    Set.range
        (uhfColimitToBoundaryFun :
          UHFColimitRing (fun _ _ h => diagRingMapLE h) → (CantorBoundary → ℂ)) =
      CylinderColimit := by
  ext φ
  constructor
  · rintro ⟨x, rfl⟩
    rcases Ring.DirectLimit.exists_of x with ⟨n, f, rfl⟩
    change uhfColimitToBoundaryFun
        (stageInjection (fun _ _ h => diagRingMapLE h) n f) ∈ CylinderColimit
    rw [uhfColimitToBoundaryFun_stage]
    exact cylinder_mem_colimit n f
  · rintro ⟨⟨n, f⟩, rfl⟩
    exact ⟨stageInjection (fun _ _ h => diagRingMapLE h) n f,
      uhfColimitToBoundaryFun_stage n f⟩

/-- `CylinderColimit` as a subring of `CantorBoundary → ℂ`. -/
def cylinderColimitSubring : Subring (CantorBoundary → ℂ) :=
  uhfColimitToBoundaryFun.range

@[simp] theorem mem_cylinderColimitSubring_iff (φ : CantorBoundary → ℂ) :
    φ ∈ cylinderColimitSubring ↔ φ ∈ CylinderColimit := by
  change φ ∈ Set.range uhfColimitToBoundaryFun ↔ φ ∈ CylinderColimit
  rw [uhfColimitToBoundaryFun_range]

/-- Genuine ring isomorphism identifying `UHFColimitRing` with the cylinder
observable subring `cylinderColimitSubring ⊆ (CantorBoundary → ℂ)`. -/
def uhfColimitRingEquivCylinderSubring :
    UHFColimitRing (fun _ _ h => diagRingMapLE h) ≃+* cylinderColimitSubring :=
  RingEquiv.ofBijective
    (uhfColimitToBoundaryFun.codRestrict cylinderColimitSubring (fun x => ⟨x, rfl⟩))
    ⟨fun _ _ hxy =>
      uhfColimitToBoundaryFun_injective (congrArg Subtype.val hxy),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem uhfColimitRingEquivCylinderSubring_stage (n : ℕ) (f : DiagAlg n) :
    (uhfColimitRingEquivCylinderSubring
        (stageInjection (fun _ _ h => diagRingMapLE h) n f) : CantorBoundary → ℂ) =
      cylinder n f :=
  uhfColimitToBoundaryFun_stage n f

end UhfRingVsCylinder

/-! ## 5. `gap.clifford-direct-vs-cl11`: SplitClifford Colimits vs Cl11TensorTowerLimit -/

section CliffordDirectVsCl11

open InfoGeometry.Spectral.Colimit
open InfoGeometry.Canonical.SplitCliffordTensorBridge
open InfoGeometry.Canonical.SplitCliffordDirectLimit
open InfoGeometry.Canonical.SplitCliffordMatrixLimitSoldering

private def splitCliffordInfinityCocone :
    Cocone (ModuleCat.directLimitDiagram SplitClNNAlg
      (fun m n h => splitCliffordLinearMap m n h)) where
  pt := ModuleCat.of ℝ SplitCliffordInfinity
  ι :=
    { app := fun n =>
        ModuleCat.ofHom
          (DirectLimit.Module.of ℝ ℕ SplitClNNAlg
            (fun m n h => splitCliffordMap m n h) n)
      naturality := by
        intro m n f
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (x : SplitClNNAlg m) => ?_
        change DirectLimit.Module.of ℝ ℕ SplitClNNAlg
            (fun m n h => splitCliffordMap m n h) n (splitCliffordMap m n (leOfHom f) x) =
          DirectLimit.Module.of ℝ ℕ SplitClNNAlg
            (fun m n h => splitCliffordMap m n h) m x
        exact DirectLimit.Module.of_f (i := m) (j := n) (hij := leOfHom f) (x := x) }

private def splitCliffordCoconeToInfinity :
    (SplitCliffordModuleCocone.pt : Type) →ₗ[ℝ] SplitCliffordInfinity :=
  (splitCliffordModuleCoconeIsColimit.desc splitCliffordInfinityCocone).hom

private theorem splitCliffordCoconeToInfinity_stage (n : ℕ) (x : SplitClNNAlg n) :
    splitCliffordCoconeToInfinity
        ((SplitCliffordModuleCocone.ι.app n).hom x) =
      DirectLimit.Module.of ℝ ℕ SplitClNNAlg
        (fun m n h => splitCliffordMap m n h) n x := by
  have h := splitCliffordModuleCoconeIsColimit.fac splitCliffordInfinityCocone n
  exact congrArg (fun f => f.hom x) h

private def infinityToSplitCliffordCocone :
    SplitCliffordInfinity →ₗ[ℝ] (SplitCliffordModuleCocone.pt : Type) :=
  DirectLimit.Module.lift ℝ ℕ SplitClNNAlg
    (fun m n h => splitCliffordMap m n h)
    (fun n => (SplitCliffordModuleCocone.ι.app n).hom)
    (fun {m n} h x => by
      have hw := SplitCliffordModuleCocone.w (homOfLE h)
      exact congrArg (fun f => f.hom x) hw)

private theorem infinityToSplitCliffordCocone_stage (n : ℕ) (x : SplitClNNAlg n) :
    infinityToSplitCliffordCocone
        (DirectLimit.Module.of ℝ ℕ SplitClNNAlg
          (fun m n h => splitCliffordMap m n h) n x) =
      (SplitCliffordModuleCocone.ι.app n).hom x :=
  rfl

/-- Exact `ℝ`-linear isomorphism identifying `SplitCliffordModuleCocone.pt`
(`Spectral.Colimit.NativeModuleColimit`) with `SplitCliffordInfinity`
(`Canonical.SplitCliffordDirectLimit`). -/
def splitCliffordModuleCoconeEquivInfinity :
    (SplitCliffordModuleCocone.pt : Type) ≃ₗ[ℝ] SplitCliffordInfinity :=
  LinearEquiv.ofLinearMap
    splitCliffordCoconeToInfinity
    infinityToSplitCliffordCocone
    (by
      ext n x
      change splitCliffordCoconeToInfinity
          (infinityToSplitCliffordCocone
            (DirectLimit.Module.of ℝ ℕ SplitClNNAlg
              (fun m n h => splitCliffordMap m n h) n x)) =
        DirectLimit.Module.of ℝ ℕ SplitClNNAlg
          (fun m n h => splitCliffordMap m n h) n x
      rw [infinityToSplitCliffordCocone_stage, splitCliffordCoconeToInfinity_stage])
    (by
      have hcomp :
          ModuleCat.ofHom
              (infinityToSplitCliffordCocone.comp splitCliffordCoconeToInfinity) =
            𝟙 SplitCliffordModuleCocone.pt := by
        apply splitCliffordModuleCoconeIsColimit.hom_ext
        intro n
        apply ModuleCat.hom_ext
        ext x
        have h1 :
            (ModuleCat.ofHom
                (infinityToSplitCliffordCocone.comp splitCliffordCoconeToInfinity)).hom
                ((SplitCliffordModuleCocone.ι.app n).hom x) =
              infinityToSplitCliffordCocone
                (splitCliffordCoconeToInfinity ((SplitCliffordModuleCocone.ι.app n).hom x)) := rfl
        have h2 :
            infinityToSplitCliffordCocone
                (splitCliffordCoconeToInfinity ((SplitCliffordModuleCocone.ι.app n).hom x)) =
              (SplitCliffordModuleCocone.ι.app n).hom x := by
          have hA :
              splitCliffordCoconeToInfinity ((SplitCliffordModuleCocone.ι.app n).hom x) =
                DirectLimit.Module.of ℝ ℕ SplitClNNAlg
                  (fun m n h => splitCliffordMap m n h) n x :=
            splitCliffordCoconeToInfinity_stage n x
          rw [hA]
          exact infinityToSplitCliffordCocone_stage n x
        exact h1.trans h2
      ext x
      exact congrArg (fun f => f.hom x) hcomp)

@[simp] theorem splitCliffordModuleCoconeEquivInfinity_stage
    (n : ℕ) (x : SplitClNNAlg n) :
    splitCliffordModuleCoconeEquivInfinity
        ((SplitCliffordModuleCocone.ι.app n).hom x) =
      DirectLimit.Module.of ℝ ℕ SplitClNNAlg
        (fun m n h => splitCliffordMap m n h) n x :=
  splitCliffordCoconeToInfinity_stage n x

/-- Complete structural classification comparing the split Clifford tower and
the `Cl(1,1)` tensor tower:
1. Both `SplitCliffordModuleCocone.pt` and `SplitCliffordInfinity` are linearly
   isomorphic (`splitCliffordModuleCoconeEquivInfinity`).
2. The recursive graded-tensor successor on `SplitGammaMatrix` cannot lift to
   an untwisted algebra homomorphism (`gradedTensorSuccessor_not_algHom`).
3. Passing to the untwisted bit-word presentation yields a genuine ring
   isomorphism `canonicalCliffordUHFColimitEquiv : ClCarrier ≃+* UHFCarrier`. -/
theorem splitClifford_vs_cl11_soldering_classification :
    Nonempty ((SplitCliffordModuleCocone.pt : Type) ≃ₗ[ℝ] SplitCliffordInfinity) ∧
    (∀ n : ℕ, ¬ ∃ F : InfoGeometry.Clifford.GammaMatrices.SplitGammaMatrix n →ₐ[ℝ]
        InfoGeometry.Clifford.GammaMatrices.SplitGammaMatrix (n + 1),
      F.toLinearMap = gradedTensorSuccessor n) ∧
    Nonempty (InfoGeometry.Algebra.CliffordBitWordEquivalence.ClCarrier ≃+*
      InfoGeometry.Algebra.CliffordBitWordEquivalence.UHFCarrier) :=
  ⟨⟨splitCliffordModuleCoconeEquivInfinity⟩,
   gradedTensorSuccessor_not_algHom,
   ⟨canonicalCliffordUHFColimitEquiv⟩⟩

end CliffordDirectVsCl11

end InfoGeometry.Canonical.ColimitRegistryGapClosures
