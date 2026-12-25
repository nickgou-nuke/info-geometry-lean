/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Limits.IsLimit
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Categorical.SequentialRingColimit
import InfoGeometry.Categorical.CantorDoubleCylinderColimitAlgebra
import InfoGeometry.Categorical.BraidGroupInfiniteColimitIso
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.TensorTowerColimit
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.Algebra.SplitCliffordTensorTowerBridge
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas

/-!
# Colimit / Continuum Functor `Fin → ∞` for 5-Graded Superalgebras

This module constructs the categorical passage from finite `N`-mode towers of
5-graded algebras/superalgebras to their inductive `∞`-mode colimits:

1. **Unified Category `FiveGradedTowerObj R`**:
   Objects pair a `stageTag : Option ℕ` (`some N` for finite `N`-mode stages,
   `none` for the `∞` colimit) with a `FiveGradedObj R`. Morphisms
   `FiveGradedTowerHom` wrap `FiveGradedHom` together with `StageTagLE`,
   explicitly permitting `some m → some n` (`m ≤ n`), `some N → none`
   (stage-to-limit), and `none → none` morphisms so finite stages and their
   colimit sit in the same category.

2. **Directed Tower Category `FiniteModeTowerCat R` & `Fin → ∞` Functors**:
   `FiniteModeTowerObj R` packages an `ℕ`-indexed tower of `FiveGradedObj R`
   stages with unital `AlgHom` bonding maps preserving `Pp` and `Pm` for `n ≥ n₀`.
   We construct:
   - `finStageEmbed R N : FiniteModeTowerCat R ⥤ FiveGradedTowerObj R`
   - `finToInfinityFunctor R : FiniteModeTowerCat R ⥤ FiveGradedTowerObj R`
   - `stageToLimitNatTrans R N : finStageEmbed R N ⟶ finToInfinityFunctor R`
   - `stageToStageNatTrans R h : finStageEmbed R m ⟶ finStageEmbed R n` (`m ≤ n`)

3. **`Cl(1,1)^{⊗̂N}` Double-Cylinder Realization & Braid/Krein Compatibility**:
   `Cl11TowerStage R N := DoubleCylinderStage R N` (`dim = 4^N = 2^{2N}`)
   packages into `cl11DoubleCylinderTower R : FiniteModeTowerCat R`, whose
   colimit under `finToInfinityFunctor` is `CantorDoubleCylinderColimitRing R`,
   carrying an explicit `Cl11Atom` (`cptOperator^2 = 1`) and linking with
   `braidGroupColimitIsoInfinite`, `doubleCylinderKrein_cl11_relations`,
   `TensorTowerColimit`, and `CuntzO2SplitClifford55CARTower` in
   `braid_tower_and_cl11_colimit_compat`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.FiveGradedColimitContinuumBridge

open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Algebra
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Algebra.SplitCliffordTensorTowerBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Categorical.SequentialRingColimit
open InfoGeometry.Categorical.CantorDoubleCylinderColimitAlgebra
open InfoGeometry.Categorical.BraidGroupFiniteInfiniteColimitBridge
open InfoGeometry.Categorical.BraidGroupInfiniteColimitIso
open InfoGeometry.OperatorAlgebra.CantorDoubleCylinderFractalColimit

universe uR uA

/-! ## 1. Unified Finite-and-Continuum Category `FiveGradedTowerObj R` -/

/-- Stage-tag ordering on `Option ℕ`, explicitly permitting finite-to-finite
`some m ≤ some n` (`m ≤ n`), finite-to-limit `some N ≤ none`, and `none ≤ none`. -/
inductive StageTagLE : Option ℕ → Option ℕ → Prop
  | finite {m n : ℕ} (h : m ≤ n) : StageTagLE (some m) (some n)
  | toLimit (N : ℕ) : StageTagLE (some N) none
  | limit : StageTagLE none none

namespace StageTagLE

theorem refl (t : Option ℕ) : StageTagLE t t := by
  cases t with
  | none => exact StageTagLE.limit
  | some n => exact StageTagLE.finite le_rfl

theorem trans {t₁ t₂ t₃ : Option ℕ}
    (h₁₂ : StageTagLE t₁ t₂) (h₂₃ : StageTagLE t₂ t₃) :
    StageTagLE t₁ t₃ := by
  cases h₁₂ with
  | finite hmn =>
      cases h₂₃ with
      | finite hnk => exact StageTagLE.finite (le_trans hmn hnk)
      | toLimit _ => exact StageTagLE.toLimit _
  | toLimit N =>
      cases h₂₃ with
      | limit => exact StageTagLE.toLimit N
  | limit =>
      cases h₂₃ with
      | limit => exact StageTagLE.limit

end StageTagLE

/-- Unified object bundling a stage tag (`some N` for finite `N`-mode stages,
`none` for the `∞` colimit) with a `FiveGradedObj R`. -/
structure FiveGradedTowerObj (R : Type uR) [CommRing R] where
  stageTag : Option ℕ
  graded : FiveGradedObj.{uR, uA} R

/-- Unified morphism preserving `FiveGradedHom` across compatible stage tags
(`some m → some n` for `m ≤ n`, `some N → none`, and `none → none`). -/
structure FiveGradedTowerHom {R : Type uR} [CommRing R]
    (X Y : FiveGradedTowerObj.{uR, uA} R) where
  stageLE : StageTagLE X.stageTag Y.stageTag
  hom : FiveGradedHom X.graded Y.graded

namespace FiveGradedTowerHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {X Y : FiveGradedTowerObj.{uR, uA} R}
    {f g : FiveGradedTowerHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `FiveGradedTowerObj R`. -/
def id (X : FiveGradedTowerObj.{uR, uA} R) : FiveGradedTowerHom X X where
  stageLE := StageTagLE.refl X.stageTag
  hom := FiveGradedHom.id X.graded

/-- Composition of morphisms in `FiveGradedTowerObj R`. -/
def comp {X Y Z : FiveGradedTowerObj.{uR, uA} R}
    (f : FiveGradedTowerHom X Y) (g : FiveGradedTowerHom Y Z) :
    FiveGradedTowerHom X Z where
  stageLE := StageTagLE.trans f.stageLE g.stageLE
  hom := FiveGradedHom.comp f.hom g.hom

end FiveGradedTowerHom

/-- Native Mathlib `CategoryTheory.Category` instance placing finite `N`-mode
stages (`some N`) and `∞` colimits (`none`) in the same category. -/
instance instCategoryFiveGradedTowerObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (FiveGradedTowerObj.{uR, uA} R) where
  Hom X Y := FiveGradedTowerHom X Y
  id X := FiveGradedTowerHom.id X
  comp f g := FiveGradedTowerHom.comp f g
  id_comp _ := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    rfl
  comp_id _ := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    rfl
  assoc _ _ _ := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    rfl

/-- Construct a finite-stage `FiveGradedTowerObj R` tagged `some N`. -/
def mkFiniteTowerObj {R : Type uR} [CommRing R] (N : ℕ)
    (S : FiveGradedObj.{uR, uA} R) : FiveGradedTowerObj.{uR, uA} R :=
  ⟨some N, S⟩

/-- Construct a continuum/colimit `FiveGradedTowerObj R` tagged `none`. -/
def mkLimitTowerObj {R : Type uR} [CommRing R]
    (S : FiveGradedObj.{uR, uA} R) : FiveGradedTowerObj.{uR, uA} R :=
  ⟨none, S⟩

/-- Explicit stage-to-stage morphism `some m → some n` (`m ≤ n`) in `FiveGradedTowerObj R`. -/
def mkStageToStageHom {R : Type uR} [CommRing R] {m n : ℕ} (h : m ≤ n)
    {S₁ S₂ : FiveGradedObj.{uR, uA} R} (f : FiveGradedHom S₁ S₂) :
    mkFiniteTowerObj m S₁ ⟶ mkFiniteTowerObj n S₂ :=
  ⟨StageTagLE.finite h, f⟩

/-- Explicit stage-to-limit morphism `some N → none` in `FiveGradedTowerObj R`. -/
def mkStageToLimitHom {R : Type uR} [CommRing R] (N : ℕ)
    {S₁ S₂ : FiveGradedObj.{uR, uA} R} (f : FiveGradedHom S₁ S₂) :
    mkFiniteTowerObj N S₁ ⟶ mkLimitTowerObj S₂ :=
  ⟨StageTagLE.toLimit N, f⟩

instance (R : Type uR) [CommRing R] : Inhabited (FiveGradedTowerObj.{uR, uR} R) where
  default := mkFiniteTowerObj 0 (glThreeSectorObj 1 1 1 R true)

/-- Concrete non-degenerate `FiveGradedTowerObj` witness over `ℤ`. -/
def witnessFiveGradedTowerObj : FiveGradedTowerObj ℤ :=
  mkFiniteTowerObj 0 witnessFiveGradedObj

/-- Concrete non-degenerate `FiveGradedTowerHom` witness over `ℤ`. -/
def witnessFiveGradedTowerHom :
    FiveGradedTowerHom witnessFiveGradedTowerObj witnessFiveGradedTowerObj :=
  FiveGradedTowerHom.id witnessFiveGradedTowerObj

instance {R : Type uR} [CommRing R] (X : FiveGradedTowerObj.{uR, uA} R) :
    Inhabited (FiveGradedTowerHom X X) where
  default := FiveGradedTowerHom.id X

/-! ## 2. Directed Tower Category `FiniteModeTowerCat R` & `Fin → ∞` Functors -/

/-- `ℕ`-indexed directed tower of 5-graded algebras over `R` with unital
algebra bonding maps stabilizing the split Peirce frame `(Pp, Pm)` from `n ≥ n₀`. -/
structure FiniteModeTowerObj (R : Type uR) [CommRing R] where
  isSuperalgebra : Bool
  n₀ : ℕ
  stage : ℕ → FiveGradedObj.{uR, uR} R
  stage_isSuper : ∀ n, (stage n).isSuperalgebra = isSuperalgebra
  bondAlgHom : ∀ n, (stage n).A →ₐ[R] (stage (n + 1)).A
  bond : ∀ n, stage n ⟶ stage (n + 1)
  bond_hom_eq : ∀ n, (bond n).toNonUnitalAlgHom = (bondAlgHom n).toNonUnitalAlgHom
  bond_Pp : ∀ n, n₀ ≤ n → bondAlgHom n (stage n).frame.Pp = (stage (n + 1)).frame.Pp
  bond_Pm : ∀ n, n₀ ≤ n → bondAlgHom n (stage n).frame.Pm = (stage (n + 1)).frame.Pm

private lemma ringHom_map_gradedBracket {A B : Type*} [Ring A] [Ring B]
    (φ : A →+* B) {s₁ s₂ : Bool} (hs : s₁ = s₂) (p q : Bool) (X Y : A) :
    φ (gradedBracket s₁ p q X Y) = gradedBracket s₂ p q (φ X) (φ Y) := by
  subst hs
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.anticommutator SupergradedBracket.commutator
  cases s₁ <;> cases p <;> cases q <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, map_add, map_mul,
      map_sub]

namespace FiniteModeTowerObj

variable {R : Type uR} [CommRing R] (T : FiniteModeTowerObj R)

/-- Underlying one-step `RingHom` bonding maps for `SequentialRingColimit`. -/
def bondRingHom (n : ℕ) : (T.stage n).A →+* (T.stage (n + 1)).A :=
  (T.bondAlgHom n).toRingHom

/-- Iterated `FiveGradedHom` transition map from stage `m` to stage `n` for `m ≤ n`. -/
def iterBondFiveGraded {m n : ℕ} (h : m ≤ n) : T.stage m ⟶ T.stage n :=
  Nat.leRecOn h
    (motive := fun k => T.stage m ⟶ T.stage k)
    (fun {k} ih => ih ≫ T.bond k)
    (FiveGradedHom.id (T.stage m))

@[simp]
theorem iterBondFiveGraded_refl (m : ℕ) :
    T.iterBondFiveGraded (le_rfl : m ≤ m) = FiveGradedHom.id (T.stage m) := by
  unfold iterBondFiveGraded
  exact Nat.leRecOn_self _

theorem iterBondFiveGraded_succ {m n : ℕ} (h : m ≤ n) :
    T.iterBondFiveGraded (Nat.le_trans h (Nat.le_succ n)) =
      T.iterBondFiveGraded h ≫ T.bond n := by
  unfold iterBondFiveGraded
  rw [Nat.leRecOn_trans h (Nat.le_succ n), Nat.leRecOn_succ']

theorem iterBondFiveGraded_apply_eq_bondMap {m n : ℕ} (h : m ≤ n)
    (x : (T.stage m).A) :
    (T.iterBondFiveGraded h).toNonUnitalAlgHom x =
      bondMap T.bondRingHom m n h x := by
  refine Nat.le_induction
    (m := m)
    (motive := fun k hk =>
      (T.iterBondFiveGraded hk).toNonUnitalAlgHom x = bondMap T.bondRingHom m k hk x)
    ?base ?succ n h
  · rw [iterBondFiveGraded_refl, bondMap_refl]
    rfl
  · intro k hk ih
    rw [T.iterBondFiveGraded_succ hk, bondMap_succ T.bondRingHom m k hk]
    change (T.bond k).toNonUnitalAlgHom ((T.iterBondFiveGraded hk).toNonUnitalAlgHom x) =
      T.bondRingHom k (bondMap T.bondRingHom m k hk x)
    rw [T.bond_hom_eq k, ih]
    rfl

theorem bondMap_Pp {n : ℕ} (hn : T.n₀ ≤ n) :
    bondMap T.bondRingHom T.n₀ n hn (T.stage T.n₀).frame.Pp = (T.stage n).frame.Pp := by
  refine Nat.le_induction
    (m := T.n₀)
    (motive := fun k hk =>
      bondMap T.bondRingHom T.n₀ k hk (T.stage T.n₀).frame.Pp = (T.stage k).frame.Pp)
    ?base ?succ n hn
  · rw [bondMap_refl]
    rfl
  · intro k hk ih
    rw [bondMap_succ T.bondRingHom T.n₀ k hk]
    change T.bondAlgHom k (bondMap T.bondRingHom T.n₀ k hk (T.stage T.n₀).frame.Pp) =
      (T.stage (k + 1)).frame.Pp
    rw [ih, T.bond_Pp k hk]

theorem bondMap_Pm {n : ℕ} (hn : T.n₀ ≤ n) :
    bondMap T.bondRingHom T.n₀ n hn (T.stage T.n₀).frame.Pm = (T.stage n).frame.Pm := by
  refine Nat.le_induction
    (m := T.n₀)
    (motive := fun k hk =>
      bondMap T.bondRingHom T.n₀ k hk (T.stage T.n₀).frame.Pm = (T.stage k).frame.Pm)
    ?base ?succ n hn
  · rw [bondMap_refl]
    rfl
  · intro k hk ih
    rw [bondMap_succ T.bondRingHom T.n₀ k hk]
    change T.bondAlgHom k (bondMap T.bondRingHom T.n₀ k hk (T.stage T.n₀).frame.Pm) =
      (T.stage (k + 1)).frame.Pm
    rw [ih, T.bond_Pm k hk]

theorem bondRingHom_algebraMap (n : ℕ) (r : R) :
    T.bondRingHom n (algebraMap R (T.stage n).A r) =
      algebraMap R (T.stage (n + 1)).A r :=
  (T.bondAlgHom n).commutes r

theorem directLimitOf_algebraMap (n : ℕ) (r : R) :
    directLimitOf T.bondRingHom n (algebraMap R (T.stage n).A r) =
      directLimitOf T.bondRingHom 0 (algebraMap R (T.stage 0).A r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [← T.bondRingHom_algebraMap n r, directLimitOf_bond, ih]

/-- Direct-limit `R`-algebra structure on `DirectLimitSuperClosure T.bondRingHom`
induced by stage `0`. -/
@[instance_reducible]
def colimitAlgebra : Algebra R (DirectLimitSuperClosure T.bondRingHom) :=
  RingHom.toAlgebra'
    ((directLimitOf T.bondRingHom 0).comp (algebraMap R (T.stage 0).A))
    (by
      intro r X
      induction X using DirectLimit.induction with
      | ih n x =>
          change directLimitOf T.bondRingHom 0 (algebraMap R (T.stage 0).A r) *
              directLimitOf T.bondRingHom n x =
            directLimitOf T.bondRingHom n x *
              directLimitOf T.bondRingHom 0 (algebraMap R (T.stage 0).A r)
          rw [← T.directLimitOf_algebraMap n r,
            ← (directLimitOf T.bondRingHom n).map_mul,
            ← (directLimitOf T.bondRingHom n).map_mul,
            Algebra.commutes])

/-- Transported `SplitPeirceFrame` on the colimit ring along `directLimitOf T.bondRingHom T.n₀`. -/
def colimitFrame : SplitPeirceFrame (DirectLimitSuperClosure T.bondRingHom) where
  Pp := directLimitOf T.bondRingHom T.n₀ (T.stage T.n₀).frame.Pp
  Pm := directLimitOf T.bondRingHom T.n₀ (T.stage T.n₀).frame.Pm
  hpp := by
    rw [← map_mul, (T.stage T.n₀).frame.hpp]
  hmm := by
    rw [← map_mul, (T.stage T.n₀).frame.hmm]
  hpm := by
    rw [← map_mul, (T.stage T.n₀).frame.hpm, map_zero]
  hmp := by
    rw [← map_mul, (T.stage T.n₀).frame.hmp, map_zero]

theorem directLimitOf_Pp_of_ge {N : ℕ} (hN : T.n₀ ≤ N) :
    directLimitOf T.bondRingHom N (T.stage N).frame.Pp = T.colimitFrame.Pp := by
  rw [← T.bondMap_Pp hN, directLimitOf_bondMap]
  rfl

theorem directLimitOf_Pm_of_ge {N : ℕ} (hN : T.n₀ ≤ N) :
    directLimitOf T.bondRingHom N (T.stage N).frame.Pm = T.colimitFrame.Pm := by
  rw [← T.bondMap_Pm hN, directLimitOf_bondMap]
  rfl

theorem directLimitOf_P0_of_ge {N : ℕ} (hN : T.n₀ ≤ N) :
    directLimitOf T.bondRingHom N (T.stage N).frame.P0 = T.colimitFrame.P0 := by
  unfold SplitPeirceFrame.P0
  rw [map_sub, map_sub, _root_.map_one, T.directLimitOf_Pp_of_ge hN, T.directLimitOf_Pm_of_ge hN]

private theorem directLimitOf_grade_of_ge {N : ℕ} (hN : T.n₀ ≤ N) (X : (T.stage N).A) :
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeP2 X) =
      T.colimitFrame.gradeP2 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeP1 X) =
      T.colimitFrame.gradeP1 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.grade0 X) =
      T.colimitFrame.grade0 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeM1 X) =
      T.colimitFrame.gradeM1 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeM2 X) =
      T.colimitFrame.gradeM2 (directLimitOf T.bondRingHom N X)) := by
  have hPp := T.directLimitOf_Pp_of_ge hN
  have hPm := T.directLimitOf_Pm_of_ge hN
  have hP0 := T.directLimitOf_P0_of_ge hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [SplitPeirceFrame.gradeP2, map_mul, hPp, hPm]
  · simp only [SplitPeirceFrame.gradeP1, map_add, map_mul, hPp, hP0, hPm]
  · simp only [SplitPeirceFrame.grade0, map_add, map_mul, hPp, hP0, hPm]
  · simp only [SplitPeirceFrame.gradeM1, map_add, map_mul, hP0, hPp, hPm]
  · simp only [SplitPeirceFrame.gradeM2, map_mul, hPm, hPp]

private theorem directLimitOf_grade_all (N : ℕ) {X : (T.stage N).A}
    (hX : X ∈ (T.stage N).sub) :
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeP2 X) =
      T.colimitFrame.gradeP2 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeP1 X) =
      T.colimitFrame.gradeP1 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.grade0 X) =
      T.colimitFrame.grade0 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeM1 X) =
      T.colimitFrame.gradeM1 (directLimitOf T.bondRingHom N X)) ∧
    (directLimitOf T.bondRingHom N ((T.stage N).frame.gradeM2 X) =
      T.colimitFrame.gradeM2 (directLimitOf T.bondRingHom N X)) := by
  by_cases hN : T.n₀ ≤ N
  · exact T.directLimitOf_grade_of_ge hN X
  · have hle : N ≤ T.n₀ := Nat.le_of_not_ge hN
    let φ := T.iterBondFiveGraded hle
    have hge := T.directLimitOf_grade_of_ge (le_rfl : T.n₀ ≤ T.n₀) (φ.toNonUnitalAlgHom X)
    have hbond : ∀ Y : (T.stage N).A,
        directLimitOf T.bondRingHom T.n₀ (φ.toNonUnitalAlgHom Y) =
          directLimitOf T.bondRingHom N Y := fun Y => by
      rw [T.iterBondFiveGraded_apply_eq_bondMap hle Y, directLimitOf_bondMap]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hbond ((T.stage N).frame.gradeP2 X), φ.map_gradeP2 hX, hge.1, hbond X]
    · rw [← hbond ((T.stage N).frame.gradeP1 X), φ.map_gradeP1 hX, hge.2.1, hbond X]
    · rw [← hbond ((T.stage N).frame.grade0 X), φ.map_grade0 hX, hge.2.2.1, hbond X]
    · rw [← hbond ((T.stage N).frame.gradeM1 X), φ.map_gradeM1 hX, hge.2.2.2.1, hbond X]
    · rw [← hbond ((T.stage N).frame.gradeM2 X), φ.map_gradeM2 hX, hge.2.2.2.2, hbond X]

private lemma directLimitOf_Gamma5_conj (N : ℕ) {X : (T.stage N).A}
    (hX : X ∈ (T.stage N).sub) :
    directLimitOf T.bondRingHom N ((T.stage N).frame.Gamma5 * X * (T.stage N).frame.Gamma5) =
      T.colimitFrame.Gamma5 * directLimitOf T.bondRingHom N X * T.colimitFrame.Gamma5 := by
  have hg := T.directLimitOf_grade_all N hX
  rw [(T.stage N).frame.Gamma5_conj_eq_graded_sign X,
    T.colimitFrame.Gamma5_conj_eq_graded_sign]
  simp only [map_add, map_sub, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]

/-- Colimit `R`-submodule generated by all finite-stage submodules `(T.stage n).sub`. -/
def colimitSub :
    @Submodule R (DirectLimitSuperClosure T.bondRingHom) _ _ T.colimitAlgebra.toModule :=
  letI : Algebra R (DirectLimitSuperClosure T.bondRingHom) := T.colimitAlgebra
  { carrier := { y | ∃ n : ℕ, ∃ x ∈ (T.stage n).sub, directLimitOf T.bondRingHom n x = y }
    add_mem' := by
      rintro a b ⟨n₁, x₁, hx₁, rfl⟩ ⟨n₂, x₂, hx₂, rfl⟩
      let m := max n₁ n₂
      let φ₁ := T.iterBondFiveGraded (le_max_left n₁ n₂)
      let φ₂ := T.iterBondFiveGraded (le_max_right n₁ n₂)
      refine ⟨m, φ₁.toNonUnitalAlgHom x₁ + φ₂.toNonUnitalAlgHom x₂,
        Submodule.add_mem _ (φ₁.map_sub hx₁) (φ₂.map_sub hx₂), ?_⟩
      rw [map_add, T.iterBondFiveGraded_apply_eq_bondMap,
        T.iterBondFiveGraded_apply_eq_bondMap, directLimitOf_bondMap, directLimitOf_bondMap]
    zero_mem' := ⟨0, 0, Submodule.zero_mem _, map_zero _⟩
    smul_mem' := by
      rintro r y ⟨n, x, hx, rfl⟩
      refine ⟨n, r • x, Submodule.smul_mem _ r hx, ?_⟩
      change directLimitOf T.bondRingHom n (r • x) =
        directLimitOf T.bondRingHom 0 (algebraMap R (T.stage 0).A r) *
          directLimitOf T.bondRingHom n x
      rw [Algebra.smul_def, map_mul, T.directLimitOf_algebraMap n r] }

theorem mem_colimitSub_iff {y : DirectLimitSuperClosure T.bondRingHom} :
    y ∈ T.colimitSub ↔ ∃ n : ℕ, ∃ x ∈ (T.stage n).sub,
      directLimitOf T.bondRingHom n x = y :=
  Iff.rfl

theorem directLimitOf_mem_colimitSub (n : ℕ) {x : (T.stage n).A}
    (hx : x ∈ (T.stage n).sub) :
    directLimitOf T.bondRingHom n x ∈ T.colimitSub :=
  (T.mem_colimitSub_iff).2 ⟨n, x, hx, rfl⟩

/-- Finite-stage parity lifting: any parity-homogeneous element of `T.colimitSub`
admits a parity-homogeneous representative at some finite stage. -/
theorem colimit_parity_lift {p : Bool} {y : DirectLimitSuperClosure T.bondRingHom}
    (hy : y ∈ T.colimitSub) (hp : parityCond T.colimitFrame p y) :
    ∃ k : ℕ, ∃ x ∈ (T.stage k).sub,
      directLimitOf T.bondRingHom k x = y ∧ parityCond (T.stage k).frame p x := by
  rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
  have hdiff : directLimitOf T.bondRingHom n
      (if p then (T.stage n).frame.Gamma5 * x * (T.stage n).frame.Gamma5 + x
       else (T.stage n).frame.Gamma5 * x * (T.stage n).frame.Gamma5 - x) = 0 := by
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      rw [T.directLimitOf_Gamma5_conj n hx]
      simpa [parityCond] using sub_eq_zero.mpr hp
    · simp only [↓reduceIte, map_add]
      rw [T.directLimitOf_Gamma5_conj n hx]
      simpa [parityCond] using add_eq_zero_iff_eq_neg.mpr hp
  obtain ⟨k, hnk, hk⟩ := directLimitOf_zero_exact T.bondRingHom hdiff
  let φ := T.iterBondFiveGraded hnk
  refine ⟨k, φ.toNonUnitalAlgHom x, φ.map_sub hx, ?_, ?_⟩
  · rw [T.iterBondFiveGraded_apply_eq_bondMap hnk x, directLimitOf_bondMap]
  · have hk' : (φ.toNonUnitalAlgHom)
        (if p then (T.stage n).frame.Gamma5 * x * (T.stage n).frame.Gamma5 + x
         else (T.stage n).frame.Gamma5 * x * (T.stage n).frame.Gamma5 - x) = 0 := by
      rw [T.iterBondFiveGraded_apply_eq_bondMap hnk _]
      exact hk
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, parityCond] at hk' ⊢
      have hsub : φ.toNonUnitalAlgHom
          ((T.stage n).frame.Gamma5 * x * (T.stage n).frame.Gamma5) -
          φ.toNonUnitalAlgHom x = 0 := by
        have hadd : ∀ u v : (T.stage n).A,
            φ.toNonUnitalAlgHom (u - v) = φ.toNonUnitalAlgHom u - φ.toNonUnitalAlgHom v :=
          fun u v => eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])
        rwa [hadd] at hk'
      rw [φ.map_Gamma5_conj hx] at hsub
      exact sub_eq_zero.mp hsub
    · simp only [↓reduceIte, parityCond] at hk' ⊢
      rw [map_add, φ.map_Gamma5_conj hx] at hk'
      exact add_eq_zero_iff_eq_neg.mp hk'

/-- The inductive colimit of `T` packaged as a `FiveGradedObj.{uR, uR} R`. -/
def colimitFiveGradedObj : FiveGradedObj.{uR, uR} R where
  A := DirectLimitSuperClosure T.bondRingHom
  ringInst := inferInstance
  algInst := T.colimitAlgebra
  frame := T.colimitFrame
  sub := T.colimitSub
  isSuperalgebra := T.isSuperalgebra
  gradeP2_mem := by
    intro y hy
    rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    rw [← (T.directLimitOf_grade_all n hx).1]
    exact T.directLimitOf_mem_colimitSub n ((T.stage n).gradeP2_mem hx)
  gradeP1_mem := by
    intro y hy
    rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    rw [← (T.directLimitOf_grade_all n hx).2.1]
    exact T.directLimitOf_mem_colimitSub n ((T.stage n).gradeP1_mem hx)
  grade0_mem := by
    intro y hy
    rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    rw [← (T.directLimitOf_grade_all n hx).2.2.1]
    exact T.directLimitOf_mem_colimitSub n ((T.stage n).grade0_mem hx)
  gradeM1_mem := by
    intro y hy
    rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    rw [← (T.directLimitOf_grade_all n hx).2.2.2.1]
    exact T.directLimitOf_mem_colimitSub n ((T.stage n).gradeM1_mem hx)
  gradeM2_mem := by
    intro y hy
    rcases (T.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    rw [← (T.directLimitOf_grade_all n hx).2.2.2.2]
    exact T.directLimitOf_mem_colimitSub n ((T.stage n).gradeM2_mem hx)
  bracket_mem := by
    intro p q y₁ y₂ hy₁ hy₂ hp hq
    obtain ⟨k₁, x₁, hx₁, rfl, hp₁⟩ := T.colimit_parity_lift hy₁ hp
    obtain ⟨k₂, x₂, hx₂, rfl, hq₂⟩ := T.colimit_parity_lift hy₂ hq
    let K := max k₁ k₂
    let φ₁ := T.iterBondFiveGraded (le_max_left k₁ k₂)
    let φ₂ := T.iterBondFiveGraded (le_max_right k₁ k₂)
    have hx₁' : φ₁.toNonUnitalAlgHom x₁ ∈ (T.stage K).sub := φ₁.map_sub hx₁
    have hx₂' : φ₂.toNonUnitalAlgHom x₂ ∈ (T.stage K).sub := φ₂.map_sub hx₂
    have hp₁' : parityCond (T.stage K).frame p (φ₁.toNonUnitalAlgHom x₁) :=
      φ₁.map_parityCond p hx₁ hp₁
    have hq₂' : parityCond (T.stage K).frame q (φ₂.toNonUnitalAlgHom x₂) :=
      φ₂.map_parityCond q hx₂ hq₂
    have hbr : gradedBracket (T.stage K).isSuperalgebra p q
        (φ₁.toNonUnitalAlgHom x₁) (φ₂.toNonUnitalAlgHom x₂) ∈ (T.stage K).sub :=
      (T.stage K).bracket_mem p q hx₁' hx₂' hp₁' hq₂'
    have hmem := T.directLimitOf_mem_colimitSub K hbr
    have h1 : directLimitOf T.bondRingHom K (φ₁.toNonUnitalAlgHom x₁) =
        directLimitOf T.bondRingHom k₁ x₁ := by
      rw [T.iterBondFiveGraded_apply_eq_bondMap (le_max_left k₁ k₂) x₁, directLimitOf_bondMap]
    have h2 : directLimitOf T.bondRingHom K (φ₂.toNonUnitalAlgHom x₂) =
        directLimitOf T.bondRingHom k₂ x₂ := by
      rw [T.iterBondFiveGraded_apply_eq_bondMap (le_max_right k₁ k₂) x₂, directLimitOf_bondMap]
    have hmap := ringHom_map_gradedBracket
      (directLimitOf T.bondRingHom K)
      (T.stage_isSuper K) p q (φ₁.toNonUnitalAlgHom x₁) (φ₂.toNonUnitalAlgHom x₂)
    rw [h1, h2] at hmap
    change gradedBracket T.isSuperalgebra p q
      (directLimitOf T.bondRingHom k₁ x₁) (directLimitOf T.bondRingHom k₂ x₂) ∈ T.colimitSub
    rw [← hmap]
    exact hmem

/-- Canonical `R`-algebra homomorphism from stage `N` into `T.colimitFiveGradedObj.A`. -/
def colimitAlgHom (N : ℕ) : (T.stage N).A →ₐ[R] T.colimitFiveGradedObj.A where
  toRingHom := directLimitOf T.bondRingHom N
  commutes' r := by
    change directLimitOf T.bondRingHom N (algebraMap R (T.stage N).A r) =
      directLimitOf T.bondRingHom 0 (algebraMap R (T.stage 0).A r)
    exact T.directLimitOf_algebraMap N r

/-- Canonical `FiveGradedHom` from stage `N` into `T.colimitFiveGradedObj`,
whose underlying map is `directLimitOf T.bondRingHom N` (`cocone.ι.app N`). -/
def colimitStageFiveGradedHom (N : ℕ) : T.stage N ⟶ T.colimitFiveGradedObj where
  toNonUnitalAlgHom := (T.colimitAlgHom N).toNonUnitalAlgHom
  map_sub := fun hx => T.directLimitOf_mem_colimitSub N hx
  map_gradeP2 := fun hx => (T.directLimitOf_grade_all N hx).1
  map_gradeP1 := fun hx => (T.directLimitOf_grade_all N hx).2.1
  map_grade0  := fun hx => (T.directLimitOf_grade_all N hx).2.2.1
  map_gradeM1 := fun hx => (T.directLimitOf_grade_all N hx).2.2.2.1
  map_gradeM2 := fun hx => (T.directLimitOf_grade_all N hx).2.2.2.2
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (T.colimitAlgHom N).toNonUnitalAlgHom (T.stage_isSuper N) p q _ _

@[simp]
theorem colimitStageFiveGradedHom_apply (N : ℕ) (x : (T.stage N).A) :
    (T.colimitStageFiveGradedHom N).toNonUnitalAlgHom x =
      directLimitOf T.bondRingHom N x :=
  rfl

theorem colimitStageFiveGradedHom_bond_compat (N : ℕ) :
    T.bond N ≫ T.colimitStageFiveGradedHom (N + 1) =
      T.colimitStageFiveGradedHom N := by
  apply FiveGradedHom.ext
  ext x
  simp only [CategoryStruct.comp, FiveGradedHom.comp, NonUnitalAlgHom.comp_apply,
    colimitStageFiveGradedHom_apply]
  rw [T.bond_hom_eq N]
  exact directLimitOf_bond T.bondRingHom N x

/-- Universal `RingCat` colimit witness for `T.bondRingHom` via `SequentialRingColimit`,
matching `colimitStageFiveGradedHom` on every stage `N`. -/
def sequentialRingIsColimit :
    IsColimit (SequentialRingColimit.cocone T.bondRingHom) :=
  SequentialRingColimit.isColimit T.bondRingHom

theorem sequentialRingCocone_ι_app_apply (N : ℕ) (x : (T.stage N).A) :
    ((SequentialRingColimit.cocone T.bondRingHom).ι.app N).hom x =
      (T.colimitStageFiveGradedHom N).toNonUnitalAlgHom x :=
  rfl

/-- Connection with `TensorTowerColimit`: the `R`-module direct limit `TowerLimit`
of `(T.stage ·).A` lifts canonically onto `T.colimitFiveGradedObj.A` agreeing
with `colimitStageFiveGradedHom N` on every stage `N`. -/
def towerLimitToColimitLinearMap :
    @TowerLimit R _ (fun n => (T.stage n).A)
      (fun n => (T.stage n).ringInst.toAddCommGroup)
      (fun n => (T.stage n).algInst.toModule)
      (fun n => (T.bondAlgHom n).toLinearMap) →ₗ[R]
      T.colimitFiveGradedObj.A :=
  @towerLift R _ (fun n => (T.stage n).A)
    (fun n => (T.stage n).ringInst.toAddCommGroup)
    (fun n => (T.stage n).algInst.toModule)
    (fun n => (T.bondAlgHom n).toLinearMap)
    T.colimitFiveGradedObj.A
    inferInstance
    inferInstance
    (fun n => (T.colimitAlgHom n).toLinearMap)
    (fun m n h x => by
      have htm : @towerMap R _ (fun k => (T.stage k).A)
          (fun k => (T.stage k).ringInst.toAddCommGroup)
          (fun k => (T.stage k).algInst.toModule)
          (fun k => (T.bondAlgHom k).toLinearMap) m n h x =
          bondMap T.bondRingHom m n h x := by
        refine Nat.le_induction
          (m := m)
          (motive := fun k hk =>
            @towerMap R _ (fun j => (T.stage j).A)
              (fun j => (T.stage j).ringInst.toAddCommGroup)
              (fun j => (T.stage j).algInst.toModule)
              (fun j => (T.bondAlgHom j).toLinearMap) m k hk x =
              bondMap T.bondRingHom m k hk x)
          ?base ?succ n h
        · rw [towerMap_refl, bondMap_refl]; rfl
        · intro k hk ih
          rw [towerMap_succ (B := R) (A := fun j => (T.stage j).A)
              (iota := fun j => (T.bondAlgHom j).toLinearMap) m k hk,
            bondMap_succ T.bondRingHom m k hk]
          change (T.bondAlgHom k).toLinearMap _ = T.bondRingHom k _
          rw [ih]
          rfl
      change directLimitOf T.bondRingHom n _ = directLimitOf T.bondRingHom m x
      rw [htm, directLimitOf_bondMap])

theorem towerLimitToColimitLinearMap_towerOf (N : ℕ) (x : (T.stage N).A) :
    T.towerLimitToColimitLinearMap
        (@towerOf R _ (fun n => (T.stage n).A)
          (fun n => (T.stage n).ringInst.toAddCommGroup)
          (fun n => (T.stage n).algInst.toModule)
          (fun n => (T.bondAlgHom n).toLinearMap) N x) =
      (T.colimitStageFiveGradedHom N).toNonUnitalAlgHom x := by
  exact towerLift_towerOf (B := R) (A := fun n => (T.stage n).A)
    (iota := fun n => (T.bondAlgHom n).toLinearMap)
    (P := T.colimitFiveGradedObj.A)
    (fun n => (T.colimitAlgHom n).toLinearMap) _ N x

end FiniteModeTowerObj

/-- Morphism in `FiniteModeTowerCat R`: a levelwise family of unital `FiveGradedHom`s
commuting with the tower bonding maps. -/
structure FiniteModeTowerHom {R : Type uR} [CommRing R]
    (T₁ T₂ : FiniteModeTowerObj.{uR} R) where
  levelAlgHom : ∀ n, (T₁.stage n).A →ₐ[R] (T₂.stage n).A
  levelHom : ∀ n, T₁.stage n ⟶ T₂.stage n
  levelHom_eq : ∀ n, (levelHom n).toNonUnitalAlgHom = (levelAlgHom n).toNonUnitalAlgHom
  comm_bond : ∀ n, T₁.bond n ≫ levelHom (n + 1) = levelHom n ≫ T₂.bond n

namespace FiniteModeTowerHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    {f g : FiniteModeTowerHom T₁ T₂}
    (h : ∀ n, f.levelAlgHom n = g.levelAlgHom n) : f = g := by
  have h1 : f.levelAlgHom = g.levelAlgHom := funext h
  have h2 : f.levelHom = g.levelHom := by
    funext n
    apply FiveGradedHom.ext
    rw [f.levelHom_eq n, g.levelHom_eq n, h n]
  cases f
  cases g
  simp only at h1 h2
  subst h1 h2
  rfl

/-- Identity morphism of `FiniteModeTowerObj R`. -/
def id (T : FiniteModeTowerObj.{uR} R) : FiniteModeTowerHom T T where
  levelAlgHom := fun n => AlgHom.id R (T.stage n).A
  levelHom := fun n => FiveGradedHom.id (T.stage n)
  levelHom_eq := fun _ => rfl
  comm_bond := fun _ => by
    apply FiveGradedHom.ext
    ext x
    rfl

/-- Composition of morphisms in `FiniteModeTowerObj R`. -/
def comp {T₁ T₂ T₃ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) (g : FiniteModeTowerHom T₂ T₃) :
    FiniteModeTowerHom T₁ T₃ where
  levelAlgHom := fun n => (g.levelAlgHom n).comp (f.levelAlgHom n)
  levelHom := fun n => f.levelHom n ≫ g.levelHom n
  levelHom_eq := fun n => by
    ext x
    change (g.levelHom n).toNonUnitalAlgHom ((f.levelHom n).toNonUnitalAlgHom x) =
      g.levelAlgHom n (f.levelAlgHom n x)
    rw [f.levelHom_eq n, g.levelHom_eq n]
    rfl
  comm_bond := fun n => by
    rw [← Category.assoc, f.comm_bond n, Category.assoc, g.comm_bond n, ← Category.assoc]

theorem comm_bond_apply {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) (n : ℕ) (x : (T₁.stage n).A) :
    f.levelAlgHom (n + 1) (T₁.bondRingHom n x) =
      T₂.bondRingHom n (f.levelAlgHom n x) := by
  have h := congrArg (fun φ : T₁.stage n ⟶ T₂.stage (n + 1) => φ.toNonUnitalAlgHom x)
    (f.comm_bond n)
  change (f.levelHom (n + 1)).toNonUnitalAlgHom ((T₁.bond n).toNonUnitalAlgHom x) =
    (T₂.bond n).toNonUnitalAlgHom ((f.levelHom n).toNonUnitalAlgHom x) at h
  rw [f.levelHom_eq (n + 1), T₁.bond_hom_eq n, f.levelHom_eq n, T₂.bond_hom_eq n] at h
  exact h

/-- Direct-limit ring homomorphism induced by a `FiniteModeTowerHom`. -/
def colimitRingHom {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) :
    DirectLimitSuperClosure T₁.bondRingHom →+* DirectLimitSuperClosure T₂.bondRingHom :=
  directLimitLift T₁.bondRingHom
    (fun n => (directLimitOf T₂.bondRingHom n).comp (f.levelAlgHom n).toRingHom)
    (by
      intro n x
      change directLimitOf T₂.bondRingHom (n + 1) (f.levelAlgHom (n + 1) (T₁.bondRingHom n x)) =
        directLimitOf T₂.bondRingHom n (f.levelAlgHom n x)
      rw [f.comm_bond_apply n x, directLimitOf_bond])

@[simp]
theorem colimitRingHom_of {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) (n : ℕ) (x : (T₁.stage n).A) :
    f.colimitRingHom (directLimitOf T₁.bondRingHom n x) =
      directLimitOf T₂.bondRingHom n (f.levelAlgHom n x) :=
  directLimitLift_of T₁.bondRingHom _ _ n x

/-- Direct-limit `R`-algebra homomorphism induced by a `FiniteModeTowerHom`. -/
def colimitAlgHom {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) :
    T₁.colimitFiveGradedObj.A →ₐ[R] T₂.colimitFiveGradedObj.A where
  toRingHom := f.colimitRingHom
  commutes' := fun r => by
    change f.colimitRingHom (directLimitOf T₁.bondRingHom 0 (algebraMap R (T₁.stage 0).A r)) =
      directLimitOf T₂.bondRingHom 0 (algebraMap R (T₂.stage 0).A r)
    rw [f.colimitRingHom_of 0, (f.levelAlgHom 0).commutes r]

private theorem colimitRingHom_grade_compat {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) {y : T₁.colimitFiveGradedObj.A}
    (hy : y ∈ T₁.colimitFiveGradedObj.sub) :
    (f.colimitRingHom (T₁.colimitFiveGradedObj.frame.gradeP2 y) =
      T₂.colimitFiveGradedObj.frame.gradeP2 (f.colimitRingHom y)) ∧
    (f.colimitRingHom (T₁.colimitFiveGradedObj.frame.gradeP1 y) =
      T₂.colimitFiveGradedObj.frame.gradeP1 (f.colimitRingHom y)) ∧
    (f.colimitRingHom (T₁.colimitFiveGradedObj.frame.grade0 y) =
      T₂.colimitFiveGradedObj.frame.grade0 (f.colimitRingHom y)) ∧
    (f.colimitRingHom (T₁.colimitFiveGradedObj.frame.gradeM1 y) =
      T₂.colimitFiveGradedObj.frame.gradeM1 (f.colimitRingHom y)) ∧
    (f.colimitRingHom (T₁.colimitFiveGradedObj.frame.gradeM2 y) =
      T₂.colimitFiveGradedObj.frame.gradeM2 (f.colimitRingHom y)) := by
  rcases (T₁.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
  have hl : ∀ z : (T₁.stage n).A, f.levelAlgHom n z = (f.levelHom n).toNonUnitalAlgHom z :=
    fun z => by rw [f.levelHom_eq n]; rfl
  have hg1 := T₁.directLimitOf_grade_all n hx
  have hx2 : f.levelAlgHom n x ∈ (T₂.stage n).sub := by
    rw [hl x]
    exact (f.levelHom n).map_sub hx
  have hg2 := T₂.directLimitOf_grade_all n hx2
  have hlP2 : f.levelAlgHom n ((T₁.stage n).frame.gradeP2 x) =
      (T₂.stage n).frame.gradeP2 (f.levelAlgHom n x) := by
    rw [hl, hl]
    exact (f.levelHom n).map_gradeP2 hx
  have hlP1 : f.levelAlgHom n ((T₁.stage n).frame.gradeP1 x) =
      (T₂.stage n).frame.gradeP1 (f.levelAlgHom n x) := by
    rw [hl, hl]
    exact (f.levelHom n).map_gradeP1 hx
  have hl0 : f.levelAlgHom n ((T₁.stage n).frame.grade0 x) =
      (T₂.stage n).frame.grade0 (f.levelAlgHom n x) := by
    rw [hl, hl]
    exact (f.levelHom n).map_grade0 hx
  have hlM1 : f.levelAlgHom n ((T₁.stage n).frame.gradeM1 x) =
      (T₂.stage n).frame.gradeM1 (f.levelAlgHom n x) := by
    rw [hl, hl]
    exact (f.levelHom n).map_gradeM1 hx
  have hlM2 : f.levelAlgHom n ((T₁.stage n).frame.gradeM2 x) =
      (T₂.stage n).frame.gradeM2 (f.levelAlgHom n x) := by
    rw [hl, hl]
    exact (f.levelHom n).map_gradeM2 hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change f.colimitRingHom (T₁.colimitFrame.gradeP2 (directLimitOf T₁.bondRingHom n x)) =
      T₂.colimitFrame.gradeP2 (f.colimitRingHom (directLimitOf T₁.bondRingHom n x))
    rw [← hg1.1, f.colimitRingHom_of, hlP2, hg2.1, f.colimitRingHom_of]
  · change f.colimitRingHom (T₁.colimitFrame.gradeP1 (directLimitOf T₁.bondRingHom n x)) =
      T₂.colimitFrame.gradeP1 (f.colimitRingHom (directLimitOf T₁.bondRingHom n x))
    rw [← hg1.2.1, f.colimitRingHom_of, hlP1, hg2.2.1, f.colimitRingHom_of]
  · change f.colimitRingHom (T₁.colimitFrame.grade0 (directLimitOf T₁.bondRingHom n x)) =
      T₂.colimitFrame.grade0 (f.colimitRingHom (directLimitOf T₁.bondRingHom n x))
    rw [← hg1.2.2.1, f.colimitRingHom_of, hl0, hg2.2.2.1, f.colimitRingHom_of]
  · change f.colimitRingHom (T₁.colimitFrame.gradeM1 (directLimitOf T₁.bondRingHom n x)) =
      T₂.colimitFrame.gradeM1 (f.colimitRingHom (directLimitOf T₁.bondRingHom n x))
    rw [← hg1.2.2.2.1, f.colimitRingHom_of, hlM1, hg2.2.2.2.1, f.colimitRingHom_of]
  · change f.colimitRingHom (T₁.colimitFrame.gradeM2 (directLimitOf T₁.bondRingHom n x)) =
      T₂.colimitFrame.gradeM2 (f.colimitRingHom (directLimitOf T₁.bondRingHom n x))
    rw [← hg1.2.2.2.2, f.colimitRingHom_of, hlM2, hg2.2.2.2.2, f.colimitRingHom_of]

private lemma colimitAlgHom_apply {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) (y : T₁.colimitFiveGradedObj.A) :
    f.colimitAlgHom.toNonUnitalAlgHom y = f.colimitRingHom y :=
  rfl

/-- Colimit `FiveGradedHom` induced by a `FiniteModeTowerHom`. -/
def colimitFiveGradedHom {T₁ T₂ : FiniteModeTowerObj.{uR} R}
    (f : FiniteModeTowerHom T₁ T₂) :
    T₁.colimitFiveGradedObj ⟶ T₂.colimitFiveGradedObj where
  toNonUnitalAlgHom := f.colimitAlgHom.toNonUnitalAlgHom
  map_sub := by
    intro y hy
    rw [f.colimitAlgHom_apply]
    rcases (T₁.mem_colimitSub_iff).1 hy with ⟨n, x, hx, rfl⟩
    change f.colimitRingHom (directLimitOf T₁.bondRingHom n x) ∈ T₂.colimitSub
    rw [f.colimitRingHom_of n x]
    apply T₂.directLimitOf_mem_colimitSub n
    have hl : f.levelAlgHom n x = (f.levelHom n).toNonUnitalAlgHom x := by
      rw [f.levelHom_eq n]; rfl
    rw [hl]
    exact (f.levelHom n).map_sub hx
  map_gradeP2 := fun hy => by
    simp only [colimitAlgHom_apply]
    exact (f.colimitRingHom_grade_compat hy).1
  map_gradeP1 := fun hy => by
    simp only [colimitAlgHom_apply]
    exact (f.colimitRingHom_grade_compat hy).2.1
  map_grade0 := fun hy => by
    simp only [colimitAlgHom_apply]
    exact (f.colimitRingHom_grade_compat hy).2.2.1
  map_gradeM1 := fun hy => by
    simp only [colimitAlgHom_apply]
    exact (f.colimitRingHom_grade_compat hy).2.2.2.1
  map_gradeM2 := fun hy => by
    simp only [colimitAlgHom_apply]
    exact (f.colimitRingHom_grade_compat hy).2.2.2.2
  compat_bracket := by
    intro p q y₁ y₂ hy₁ hy₂ hp hq
    simp only [colimitAlgHom_apply]
    have hy₁' : y₁ ∈ T₁.colimitSub := hy₁
    have hy₂' : y₂ ∈ T₁.colimitSub := hy₂
    have hp' : parityCond T₁.colimitFrame p y₁ := hp
    have hq' : parityCond T₁.colimitFrame q y₂ := hq
    obtain ⟨k₁, x₁, hx₁, hy₁_eq, hp₁⟩ := T₁.colimit_parity_lift hy₁' hp'
    obtain ⟨k₂, x₂, hx₂, hy₂_eq, hq₂⟩ := T₁.colimit_parity_lift hy₂' hq'
    let K := max k₁ k₂
    let φ₁ := T₁.iterBondFiveGraded (le_max_left k₁ k₂)
    let φ₂ := T₁.iterBondFiveGraded (le_max_right k₁ k₂)
    have hx₁' : φ₁.toNonUnitalAlgHom x₁ ∈ (T₁.stage K).sub := φ₁.map_sub hx₁
    have hx₂' : φ₂.toNonUnitalAlgHom x₂ ∈ (T₁.stage K).sub := φ₂.map_sub hx₂
    have hp₁' : parityCond (T₁.stage K).frame p (φ₁.toNonUnitalAlgHom x₁) :=
      φ₁.map_parityCond p hx₁ hp₁
    have hq₂' : parityCond (T₁.stage K).frame q (φ₂.toNonUnitalAlgHom x₂) :=
      φ₂.map_parityCond q hx₂ hq₂
    have h1 : directLimitOf T₁.bondRingHom K (φ₁.toNonUnitalAlgHom x₁) =
        directLimitOf T₁.bondRingHom k₁ x₁ := by
      rw [T₁.iterBondFiveGraded_apply_eq_bondMap (le_max_left k₁ k₂) x₁, directLimitOf_bondMap]
    have h2 : directLimitOf T₁.bondRingHom K (φ₂.toNonUnitalAlgHom x₂) =
        directLimitOf T₁.bondRingHom k₂ x₂ := by
      rw [T₁.iterBondFiveGraded_apply_eq_bondMap (le_max_right k₁ k₂) x₂, directLimitOf_bondMap]
    have hbr_stage := (f.levelHom K).compat_bracket p q hx₁' hx₂' hp₁' hq₂'
    have hmap1 : directLimitOf T₁.bondRingHom K (gradedBracket (T₁.stage K).isSuperalgebra p q
          (φ₁.toNonUnitalAlgHom x₁) (φ₂.toNonUnitalAlgHom x₂)) =
        gradedBracket T₁.isSuperalgebra p q
          (directLimitOf T₁.bondRingHom k₁ x₁) (directLimitOf T₁.bondRingHom k₂ x₂) := by
      have hm := ringHom_map_gradedBracket (directLimitOf T₁.bondRingHom K)
        (T₁.stage_isSuper K) p q (φ₁.toNonUnitalAlgHom x₁) (φ₂.toNonUnitalAlgHom x₂)
      rwa [h1, h2] at hm
    have hl : ∀ z : (T₁.stage K).A,
        (f.levelHom K).toNonUnitalAlgHom z = f.levelAlgHom K z := fun z => by
      rw [f.levelHom_eq K]; rfl
    have hmap2 : directLimitOf T₂.bondRingHom K (gradedBracket (T₂.stage K).isSuperalgebra p q
          ((f.levelHom K).toNonUnitalAlgHom (φ₁.toNonUnitalAlgHom x₁))
          ((f.levelHom K).toNonUnitalAlgHom (φ₂.toNonUnitalAlgHom x₂))) =
        gradedBracket T₂.isSuperalgebra p q
          (directLimitOf T₂.bondRingHom K (f.levelAlgHom K (φ₁.toNonUnitalAlgHom x₁)))
          (directLimitOf T₂.bondRingHom K (f.levelAlgHom K (φ₂.toNonUnitalAlgHom x₂))) := by
      have hm := ringHom_map_gradedBracket (directLimitOf T₂.bondRingHom K)
        (T₂.stage_isSuper K) p q
        ((f.levelHom K).toNonUnitalAlgHom (φ₁.toNonUnitalAlgHom x₁))
        ((f.levelHom K).toNonUnitalAlgHom (φ₂.toNonUnitalAlgHom x₂))
      simpa only [hl] using hm
    change f.colimitRingHom (gradedBracket T₁.isSuperalgebra p q y₁ y₂) =
      gradedBracket T₂.isSuperalgebra p q (f.colimitRingHom y₁) (f.colimitRingHom y₂)
    rw [← hy₁_eq, ← hy₂_eq, ← hmap1, f.colimitRingHom_of K _, ← hl, hbr_stage, hmap2,
      ← h1, ← h2, f.colimitRingHom_of K _, f.colimitRingHom_of K _]

end FiniteModeTowerHom

instance {R : Type uR} [CommRing R] (T : FiniteModeTowerObj.{uR} R) :
    Inhabited (FiniteModeTowerHom T T) where
  default := FiniteModeTowerHom.id T

/-- Category of finite-mode directed 5-graded towers over `R`. -/
abbrev FiniteModeTowerCat (R : Type uR) [CommRing R] : Type (uR + 1) :=
  FiniteModeTowerObj.{uR} R

instance instCategoryFiniteModeTowerCat (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uR, uR + 1} (FiniteModeTowerCat.{uR} R) where
  Hom T₁ T₂ := FiniteModeTowerHom T₁ T₂
  id T := FiniteModeTowerHom.id T
  comp f g := FiniteModeTowerHom.comp f g
  id_comp _ := by
    apply FiniteModeTowerHom.ext
    intro _
    ext x
    rfl
  comp_id _ := by
    apply FiniteModeTowerHom.ext
    intro _
    ext x
    rfl
  assoc _ _ _ := by
    apply FiniteModeTowerHom.ext
    intro _
    ext x
    rfl

section ContinuumFunctors

variable (R : Type uR) [CommRing R]

/-- Embedding of finite `N`-mode stage `some N` into `FiveGradedTowerObj R`. -/
def finStageEmbed (N : ℕ) :
    FiniteModeTowerCat.{uR} R ⥤ FiveGradedTowerObj.{uR, uR} R where
  obj T := mkFiniteTowerObj N (T.stage N)
  map f := mkStageToStageHom (le_rfl : N ≤ N) (f.levelHom N)
  map_id _ := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    rfl
  map_comp _ _ := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    rfl

/-- Colimit / continuum functor sending each finite-mode tower to its inductive
colimit tagged `none` in `FiveGradedTowerObj R`. -/
def finToInfinityFunctor :
    FiniteModeTowerCat.{uR} R ⥤ FiveGradedTowerObj.{uR, uR} R where
  obj T := mkLimitTowerObj T.colimitFiveGradedObj
  map f := ⟨StageTagLE.limit, f.colimitFiveGradedHom⟩
  map_id T := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    induction x using DirectLimit.induction with
    | ih n y =>
        change (FiniteModeTowerHom.id T).colimitRingHom (directLimitOf T.bondRingHom n y) =
          directLimitOf T.bondRingHom n y
        rw [FiniteModeTowerHom.colimitRingHom_of]
        rfl
  map_comp {T₁ T₂ T₃} f g := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    induction x using DirectLimit.induction with
    | ih n y =>
        change (FiniteModeTowerHom.comp f g).colimitRingHom (directLimitOf T₁.bondRingHom n y) =
          g.colimitRingHom (f.colimitRingHom (directLimitOf T₁.bondRingHom n y))
        rw [FiniteModeTowerHom.colimitRingHom_of, FiniteModeTowerHom.colimitRingHom_of,
          FiniteModeTowerHom.colimitRingHom_of]
        rfl

/-- Natural transformation `stageToLimitNatTrans N : finStageEmbed R N ⟶ finToInfinityFunctor R`
mapping every finite `N`-mode stage into its `∞` colimit via `cocone.ι.app N`. -/
def stageToLimitNatTrans (N : ℕ) :
    finStageEmbed R N ⟶ finToInfinityFunctor R where
  app T := mkStageToLimitHom N (T.colimitStageFiveGradedHom N)
  naturality {T₁ T₂} f := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    let x' : (T₁.stage N).A := x
    simp only [finStageEmbed, finToInfinityFunctor, mkStageToStageHom, mkStageToLimitHom,
      CategoryStruct.comp, FiveGradedTowerHom.comp, FiveGradedHom.comp]
    change directLimitOf T₂.bondRingHom N ((f.levelHom N).toNonUnitalAlgHom x') =
      f.colimitRingHom (directLimitOf T₁.bondRingHom N x')
    rw [f.colimitRingHom_of, f.levelHom_eq N]
    rfl

/-- Natural transformation `finStageEmbed R m ⟶ finStageEmbed R n` for `m ≤ n`
given by iterated bonding maps. -/
def stageToStageNatTrans {m n : ℕ} (h : m ≤ n) :
    finStageEmbed R m ⟶ finStageEmbed R n where
  app T := mkStageToStageHom h (T.iterBondFiveGraded h)
  naturality {T₁ T₂} f := by
    apply FiveGradedTowerHom.ext
    apply FiveGradedHom.ext
    ext x
    simp only [finStageEmbed, mkStageToStageHom, CategoryStruct.comp, FiveGradedTowerHom.comp,
      FiveGradedHom.comp]
    refine Nat.le_induction
      (m := m)
      (motive := fun k hk =>
        (T₂.iterBondFiveGraded hk).toNonUnitalAlgHom ((f.levelHom m).toNonUnitalAlgHom x) =
          (f.levelHom k).toNonUnitalAlgHom ((T₁.iterBondFiveGraded hk).toNonUnitalAlgHom x))
      ?base ?succ n h
    · rw [T₁.iterBondFiveGraded_refl, T₂.iterBondFiveGraded_refl]
      rfl
    · intro k hk ih
      rw [T₁.iterBondFiveGraded_succ hk, T₂.iterBondFiveGraded_succ hk]
      have hcomm := congrArg
        (fun φ : T₁.stage k ⟶ T₂.stage (k + 1) =>
          φ.toNonUnitalAlgHom ((T₁.iterBondFiveGraded hk).toNonUnitalAlgHom x))
        (f.comm_bond k)
      change (f.levelHom (k + 1)).toNonUnitalAlgHom
          ((T₁.bond k).toNonUnitalAlgHom ((T₁.iterBondFiveGraded hk).toNonUnitalAlgHom x)) =
        (T₂.bond k).toNonUnitalAlgHom
          ((f.levelHom k).toNonUnitalAlgHom ((T₁.iterBondFiveGraded hk).toNonUnitalAlgHom x)) at hcomm
      change (T₂.bond k).toNonUnitalAlgHom
          ((T₂.iterBondFiveGraded hk).toNonUnitalAlgHom ((f.levelHom m).toNonUnitalAlgHom x)) =
        (f.levelHom (k + 1)).toNonUnitalAlgHom
          ((T₁.bond k).toNonUnitalAlgHom ((T₁.iterBondFiveGraded hk).toNonUnitalAlgHom x))
      rw [ih, hcomm]

/-- Cocone compatibility inside `FiveGradedTowerObj R`: transitioning from stage `m`
to stage `n` and then to `∞` agrees with embedding stage `m` directly to `∞`. -/
theorem stageToStage_comp_stageToLimit {m n : ℕ} (h : m ≤ n) :
    stageToStageNatTrans R h ≫ stageToLimitNatTrans R n =
      stageToLimitNatTrans R m := by
  ext T
  apply FiveGradedTowerHom.ext
  apply FiveGradedHom.ext
  ext x
  let x' : (T.stage m).A := x
  change directLimitOf T.bondRingHom n ((T.iterBondFiveGraded h).toNonUnitalAlgHom x') =
    directLimitOf T.bondRingHom m x'
  rw [T.iterBondFiveGraded_apply_eq_bondMap h x', directLimitOf_bondMap]

end ContinuumFunctors

/-! ## 3. `Cl(1,1)^{⊗̂N}` Double-Cylinder Realization & `Cl11Atom` Tower -/

/-- Stage `N` of the `Cl(1,1)^{⊗̂N}` double-cylinder tower (`dim = 4^N = 2^{2N}`). -/
abbrev Cl11TowerStage (R : Type uR) [CommRing R] (N : ℕ) : Type uR :=
  DoubleCylinderStage R N

theorem cl11TowerStage_card (N : ℕ) :
    Fintype.card (DoubleCylinderWord N) = 4 ^ N := by
  simp only [DoubleCylinderWord, Fintype.card_prod, card_bitWord, ← mul_pow]
  norm_num

theorem cl11TowerStage5_card :
    Fintype.card (DoubleCylinderWord 5) = 1024 := by
  rw [cl11TowerStage_card 5]
  norm_num

/-- Canonical `SplitPeirceFrame` on `DoubleCylinderStage R N`:
trivial `(0, 0)` at `N = 0` (`1×1`), and first-bit diagonal polarization for `N ≥ 1`. -/
def cl11StageFrame (R : Type uR) [CommRing R] :
    ∀ N : ℕ, SplitPeirceFrame (DoubleCylinderStage R N)
  | 0 => default
  | N + 1 =>
      { Pp := Matrix.diagonal fun w : BitWord (N + 1) =>
          if w ⟨0, Nat.zero_lt_succ N⟩ = false then 1 else 0
        Pm := Matrix.diagonal fun w : BitWord (N + 1) =>
          if w ⟨0, Nat.zero_lt_succ N⟩ = true then 1 else 0
        hpp := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext w
          cases hw : w ⟨0, Nat.zero_lt_succ N⟩ <;> simp
        hmm := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext w
          cases hw : w ⟨0, Nat.zero_lt_succ N⟩ <;> simp
        hpm := by
          rw [Matrix.diagonal_mul_diagonal]
          have h0 : (fun w : BitWord (N + 1) =>
              (if w ⟨0, Nat.zero_lt_succ N⟩ = false then (1 : R) else 0) *
              (if w ⟨0, Nat.zero_lt_succ N⟩ = true then (1 : R) else 0)) = 0 := by
            ext w
            cases hw : w ⟨0, Nat.zero_lt_succ N⟩ <;> simp
          rw [h0]
          simp
        hmp := by
          rw [Matrix.diagonal_mul_diagonal]
          have h0 : (fun w : BitWord (N + 1) =>
              (if w ⟨0, Nat.zero_lt_succ N⟩ = true then (1 : R) else 0) *
              (if w ⟨0, Nat.zero_lt_succ N⟩ = false then (1 : R) else 0)) = 0 := by
            ext w
            cases hw : w ⟨0, Nat.zero_lt_succ N⟩ <;> simp
          rw [h0]
          simp }

@[simp]
theorem cl11StageFrame_zero_Pp (R : Type uR) [CommRing R] :
    (cl11StageFrame R 0).Pp = 0 := rfl

@[simp]
theorem cl11StageFrame_zero_Pm (R : Type uR) [CommRing R] :
    (cl11StageFrame R 0).Pm = 0 := rfl

theorem doubleCylinderBond_cl11_Pp (R : Type uR) [CommRing R] (N : ℕ) :
    doubleCylinderBond R (N + 1) (cl11StageFrame R (N + 1)).Pp =
      (cl11StageFrame R (N + 2)).Pp := by
  ext v w
  dsimp [cl11StageFrame, doubleCylinderBond, doubleCylinderBondFun, Matrix.diagonal_apply]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte]
    rfl
  · have h_not : ¬(prefixSucc (N + 1) v = prefixSucc (N + 1) w ∧
        v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = w ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) := by
      intro h
      apply hvw
      funext i
      by_cases hi : i.1 < N + 1
      · exact congrFun h.1 ⟨i.1, hi⟩
      · have hi' : i.1 = N + 1 := by omega
        have hi_eq : i = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := Fin.ext hi'
        rw [hi_eq, h.2]
    by_cases hlast : v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = w ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
    · have hpref : prefixSucc (N + 1) v ≠ prefixSucc (N + 1) w := fun hp => h_not ⟨hp, hlast⟩
      simp [hvw, hlast, hpref]
    · simp [hvw, hlast]

theorem doubleCylinderBond_cl11_Pm (R : Type uR) [CommRing R] (N : ℕ) :
    doubleCylinderBond R (N + 1) (cl11StageFrame R (N + 1)).Pm =
      (cl11StageFrame R (N + 2)).Pm := by
  ext v w
  dsimp [cl11StageFrame, doubleCylinderBond, doubleCylinderBondFun, Matrix.diagonal_apply]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte]
    rfl
  · have h_not : ¬(prefixSucc (N + 1) v = prefixSucc (N + 1) w ∧
        v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = w ⟨N + 1, Nat.lt_succ_self (N + 1)⟩) := by
      intro h
      apply hvw
      funext i
      by_cases hi : i.1 < N + 1
      · exact congrFun h.1 ⟨i.1, hi⟩
      · have hi' : i.1 = N + 1 := by omega
        have hi_eq : i = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := Fin.ext hi'
        rw [hi_eq, h.2]
    by_cases hlast : v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = w ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
    · have hpref : prefixSucc (N + 1) v ≠ prefixSucc (N + 1) w := fun hp => h_not ⟨hp, hlast⟩
      simp [hvw, hlast, hpref]
    · simp [hvw, hlast]

theorem doubleCylinderBond_cl11_P0 (R : Type uR) [CommRing R] (N : ℕ) :
    doubleCylinderBond R (N + 1) (cl11StageFrame R (N + 1)).P0 =
      (cl11StageFrame R (N + 2)).P0 := by
  unfold SplitPeirceFrame.P0
  rw [map_sub, map_sub, _root_.map_one, doubleCylinderBond_cl11_Pp, doubleCylinderBond_cl11_Pm]

/-- `doubleCylinderBond R n` packaged as a unital `R`-algebra homomorphism. -/
def doubleCylinderBondAlgHom (R : Type uR) [CommRing R] (n : ℕ) :
    DoubleCylinderStage R n →ₐ[R] DoubleCylinderStage R (n + 1) where
  toRingHom := doubleCylinderBond R n
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext v w
    dsimp [doubleCylinderBond, doubleCylinderBondFun]
    split_ifs with h
    · simp only [Matrix.one_apply]
      by_cases hvw : v = w
      · subst hvw; simp
      · have hpref : prefixSucc n v ≠ prefixSucc n w := by
          intro hp
          apply hvw
          funext i
          by_cases hi : i.1 < n
          · exact congrFun hp ⟨i.1, hi⟩
          · have hi' : i.1 = n := by omega
            have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi'
            rw [hi_eq, h]
        simp [hvw, hpref]
    · have hvw : v ≠ w := fun hEq => h (congrArg (fun x => x ⟨n, Nat.lt_succ_self n⟩) hEq)
      simp [hvw]

private lemma stage0_eq_smul_one (R : Type uR) [CommRing R] (X : DoubleCylinderStage R 0) :
    X = X default default • (1 : DoubleCylinderStage R 0) := by
  ext a b
  have ha : a = default := Subsingleton.elim a default
  have hb : b = default := Subsingleton.elim b default
  subst ha hb
  simp

private lemma cl11StageFrame_1_P0 (R : Type uR) [CommRing R] :
    (cl11StageFrame R 1).P0 = 0 := by
  unfold SplitPeirceFrame.P0 cl11StageFrame
  ext u v
  dsimp [Matrix.one_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    by_cases h0 : u 0 = false
    · simp [h0]
    · have h1 : u 0 = true := Bool.eq_true_of_not_eq_false h0
      simp [h1]
  · simp [huv]

/-- Stage `N` of the `Cl(1,1)^{⊗̂N}` tower as a `FiveGradedObj R`. -/
@[reducible]
def cl11StageFiveGradedObj (R : Type uR) [CommRing R] (N : ℕ)
    (isSuper : Bool := false) : FiveGradedObj.{uR, uR} R where
  A := DoubleCylinderStage R N
  frame := cl11StageFrame R N
  sub := ⊤
  isSuperalgebra := isSuper
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- One-step `FiveGradedHom` induced by `doubleCylinderBond R N`. -/
def doubleCylinderBondFiveGradedHom (R : Type uR) [CommRing R]
    (isSuper : Bool := false) (N : ℕ) :
    cl11StageFiveGradedObj R N isSuper ⟶ cl11StageFiveGradedObj R (N + 1) isSuper :=
  match N with
  | 0 =>
      { toNonUnitalAlgHom := (doubleCylinderBondAlgHom R 0).toNonUnitalAlgHom
        map_sub := fun _ => Submodule.mem_top
        map_gradeP2 := fun {X} _ => by
          rw [stage0_eq_smul_one R X]
          have h1 : (doubleCylinderBondAlgHom R 0).toNonUnitalAlgHom
              (1 : DoubleCylinderStage R 0) = 1 :=
            _root_.map_one (doubleCylinderBondAlgHom R 0)
          simp only [SplitPeirceFrame.gradeP2, cl11StageFrame_zero_Pp, zero_mul, map_zero,
            map_smul, h1]
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
            (cl11StageFrame R 1).hpm, smul_zero]
        map_gradeP1 := fun {X} _ => by
          rw [stage0_eq_smul_one R X]
          simp [SplitPeirceFrame.gradeP1, cl11StageFrame_zero_Pp, cl11StageFrame_zero_Pm,
            cl11StageFrame_1_P0]
        map_grade0 := fun {X} _ => by
          rw [stage0_eq_smul_one R X]
          change (doubleCylinderBondAlgHom R 0) ((cl11StageFrame R 0).grade0 (X default default • 1)) =
            (cl11StageFrame R 1).grade0 ((doubleCylinderBondAlgHom R 0) (X default default • 1))
          have h0 : (cl11StageFrame R 0).grade0 (X default default • (1 : DoubleCylinderStage R 0)) =
              X default default • (1 : DoubleCylinderStage R 0) := by
            simp [SplitPeirceFrame.grade0, SplitPeirceFrame.P0, cl11StageFrame_zero_Pp,
              cl11StageFrame_zero_Pm]
          have h1 : (cl11StageFrame R 1).grade0 (X default default • (1 : DoubleCylinderStage R 1)) =
              X default default • (1 : DoubleCylinderStage R 1) := by
            rw [SplitPeirceFrame.grade0_smul]
            congr 1
            simp only [SplitPeirceFrame.grade0, cl11StageFrame_1_P0, mul_one, zero_mul, add_zero,
              (cl11StageFrame R 1).hpp, (cl11StageFrame R 1).hmm]
            have hp := (cl11StageFrame R 1).partition_of_unity
            rwa [cl11StageFrame_1_P0, add_zero] at hp
          rw [h0, map_smul, _root_.map_one, h1]
        map_gradeM1 := fun {X} _ => by
          rw [stage0_eq_smul_one R X]
          simp [SplitPeirceFrame.gradeM1, cl11StageFrame_zero_Pp, cl11StageFrame_zero_Pm,
            cl11StageFrame_1_P0]
        map_gradeM2 := fun {X} _ => by
          rw [stage0_eq_smul_one R X]
          have h1 : (doubleCylinderBondAlgHom R 0).toNonUnitalAlgHom
              (1 : DoubleCylinderStage R 0) = 1 :=
            _root_.map_one (doubleCylinderBondAlgHom R 0)
          simp only [SplitPeirceFrame.gradeM2, cl11StageFrame_zero_Pm, zero_mul, map_zero,
            map_smul, h1]
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
            (cl11StageFrame R 1).hmp, smul_zero]
        compat_bracket := fun p q {_ _} _ _ _ _ =>
          map_gradedBracket_of_eq (doubleCylinderBondAlgHom R 0).toNonUnitalAlgHom rfl p q _ _ }
  | k + 1 =>
      { toNonUnitalAlgHom := (doubleCylinderBondAlgHom R (k + 1)).toNonUnitalAlgHom
        map_sub := fun _ => Submodule.mem_top
        map_gradeP2 := fun {X} _ => by
          change doubleCylinderBond R (k + 1) ((cl11StageFrame R (k + 1)).gradeP2 X) =
            (cl11StageFrame R (k + 2)).gradeP2 (doubleCylinderBond R (k + 1) X)
          simp [SplitPeirceFrame.gradeP2, doubleCylinderBond_cl11_Pp, doubleCylinderBond_cl11_Pm]
        map_gradeP1 := fun {X} _ => by
          change doubleCylinderBond R (k + 1) ((cl11StageFrame R (k + 1)).gradeP1 X) =
            (cl11StageFrame R (k + 2)).gradeP1 (doubleCylinderBond R (k + 1) X)
          simp [SplitPeirceFrame.gradeP1, doubleCylinderBond_cl11_Pp, doubleCylinderBond_cl11_P0,
            doubleCylinderBond_cl11_Pm]
        map_grade0 := fun {X} _ => by
          change doubleCylinderBond R (k + 1) ((cl11StageFrame R (k + 1)).grade0 X) =
            (cl11StageFrame R (k + 2)).grade0 (doubleCylinderBond R (k + 1) X)
          simp [SplitPeirceFrame.grade0, doubleCylinderBond_cl11_Pp, doubleCylinderBond_cl11_P0,
            doubleCylinderBond_cl11_Pm]
        map_gradeM1 := fun {X} _ => by
          change doubleCylinderBond R (k + 1) ((cl11StageFrame R (k + 1)).gradeM1 X) =
            (cl11StageFrame R (k + 2)).gradeM1 (doubleCylinderBond R (k + 1) X)
          simp [SplitPeirceFrame.gradeM1, doubleCylinderBond_cl11_P0, doubleCylinderBond_cl11_Pp,
            doubleCylinderBond_cl11_Pm]
        map_gradeM2 := fun {X} _ => by
          change doubleCylinderBond R (k + 1) ((cl11StageFrame R (k + 1)).gradeM2 X) =
            (cl11StageFrame R (k + 2)).gradeM2 (doubleCylinderBond R (k + 1) X)
          simp [SplitPeirceFrame.gradeM2, doubleCylinderBond_cl11_Pm, doubleCylinderBond_cl11_Pp]
        compat_bracket := fun p q {_ _} _ _ _ _ =>
          map_gradedBracket_of_eq
            (doubleCylinderBondAlgHom R (k + 1)).toNonUnitalAlgHom rfl p q _ _ }

/-- The `Cl(1,1)^{⊗̂N}` double-cylinder tower packaged as a `FiniteModeTowerCat R`
object with stabilization index `n₀ = 1` and bonding maps `doubleCylinderBond R n`. -/
def cl11DoubleCylinderTower (R : Type uR) [CommRing R] (isSuper : Bool := false) :
    FiniteModeTowerCat.{uR} R where
  isSuperalgebra := isSuper
  n₀ := 1
  stage N := cl11StageFiveGradedObj R N isSuper
  stage_isSuper _ := rfl
  bondAlgHom N := doubleCylinderBondAlgHom R N
  bond N := doubleCylinderBondFiveGradedHom R isSuper N
  bond_hom_eq N := by
    cases N <;> rfl
  bond_Pp N hN := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact doubleCylinderBond_cl11_Pp R k
  bond_Pm N hN := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact doubleCylinderBond_cl11_Pm R k

instance (R : Type uR) [CommRing R] : Inhabited (FiniteModeTowerObj.{uR} R) where
  default := cl11DoubleCylinderTower R false

/-- Concrete `FiniteModeTowerObj` witness over `ℤ`. -/
def witnessFiniteModeTowerObj : FiniteModeTowerObj ℤ :=
  cl11DoubleCylinderTower ℤ false

/-- Concrete `FiniteModeTowerHom` witness over `ℤ`. -/
def witnessFiniteModeTowerHom :
    FiniteModeTowerHom witnessFiniteModeTowerObj witnessFiniteModeTowerObj :=
  FiniteModeTowerHom.id witnessFiniteModeTowerObj

/-- The colimit carrier of `cl11DoubleCylinderTower R` under `finToInfinityFunctor`
is definitionally `CantorDoubleCylinderColimitRing R`. -/
theorem cl11DoubleCylinderTower_colimit_carrier (R : Type uR) [CommRing R] (isSuper : Bool := false) :
    ((finToInfinityFunctor R).obj (cl11DoubleCylinderTower R isSuper)).graded.A =
      CantorDoubleCylinderColimitRing R :=
  rfl

/-- Concrete `Cl11Atom` inside stage `1` (`M₂(R)`) of the double-cylinder tower. -/
def cl11AtomStage1 (R : Type uR) [CommRing R] : Cl11Atom (Cl11TowerStage R 1) where
  e1 :=
    doubleCylinderUnit R 1 (fun _ => false) (fun _ => true) +
    doubleCylinderUnit R 1 (fun _ => true) (fun _ => false)
  e2 :=
    doubleCylinderUnit R 1 (fun _ => false) (fun _ => true) -
    doubleCylinderUnit R 1 (fun _ => true) (fun _ => false)
  e1_sq := by
    ext v w
    let b0 : BitWord 1 := fun _ => false
    let b1 : BitWord 1 := fun _ => true
    have hb : b0 ≠ b1 := fun h => Bool.false_ne_true (congrFun h 0)
    have hmul :
        (doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0) =
          doubleCylinderUnit R 1 b0 b0 + doubleCylinderUnit R 1 b1 b1 := by
      simp only [add_mul, mul_add, doubleCylinderUnit_mul, hb, hb.symm, ↓reduceIte]
      abel
    change ((doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0)) v w =
      (1 : DoubleCylinderStage R 1) v w
    rw [hmul]
    dsimp [doubleCylinderUnit, Matrix.single_apply, Matrix.one_apply]
    have hv : v = b0 ∨ v = b1 := by
      cases hv0 : v 0 with
      | false => left; funext i; fin_cases i; exact hv0
      | true  => right; funext i; fin_cases i; exact hv0
    have hw : w = b0 ∨ w = b1 := by
      cases hw0 : w 0 with
      | false => left; funext i; fin_cases i; exact hw0
      | true  => right; funext i; fin_cases i; exact hw0
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hb, hb.symm]
  e2_sq := by
    ext v w
    let b0 : BitWord 1 := fun _ => false
    let b1 : BitWord 1 := fun _ => true
    have hb : b0 ≠ b1 := fun h => Bool.false_ne_true (congrFun h 0)
    have hmul :
        (doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0) =
          -(doubleCylinderUnit R 1 b0 b0 + doubleCylinderUnit R 1 b1 b1) := by
      simp only [sub_mul, mul_sub, doubleCylinderUnit_mul, hb, hb.symm, ↓reduceIte]
      abel
    change ((doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0)) v w =
      (-1 : DoubleCylinderStage R 1) v w
    rw [hmul]
    dsimp [doubleCylinderUnit, Matrix.single_apply, Matrix.one_apply]
    have hv : v = b0 ∨ v = b1 := by
      cases hv0 : v 0 with
      | false => left; funext i; fin_cases i; exact hv0
      | true  => right; funext i; fin_cases i; exact hv0
    have hw : w = b0 ∨ w = b1 := by
      cases hw0 : w 0 with
      | false => left; funext i; fin_cases i; exact hw0
      | true  => right; funext i; fin_cases i; exact hw0
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hb, hb.symm]
  anticomm := by
    let b0 : BitWord 1 := fun _ => false
    let b1 : BitWord 1 := fun _ => true
    have hb : b0 ≠ b1 := fun h => Bool.false_ne_true (congrFun h 0)
    change (doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0) +
      (doubleCylinderUnit R 1 b0 b1 - doubleCylinderUnit R 1 b1 b0) *
        (doubleCylinderUnit R 1 b0 b1 + doubleCylinderUnit R 1 b1 b0) = 0
    simp only [add_mul, mul_add, sub_mul, mul_sub, doubleCylinderUnit_mul,
      hb, hb.symm, ↓reduceIte]
    abel

/-- Transport a `Cl11Atom` along any unital `RingHom`. -/
def cl11AtomMap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (atom : Cl11Atom A) :
    Cl11Atom B where
  e1 := φ atom.e1
  e2 := φ atom.e2
  e1_sq := by rw [← map_mul, atom.e1_sq, _root_.map_one]
  e2_sq := by rw [← map_mul, atom.e2_sq, map_neg, _root_.map_one]
  anticomm := by rw [← map_mul, ← map_mul, ← map_add, atom.anticomm, map_zero]

/-- `Cl11Atom` at any finite stage `N ≥ 1` of the double-cylinder tower. -/
def cl11AtomAtStage (R : Type uR) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    Cl11Atom (Cl11TowerStage R N) :=
  cl11AtomMap (bondMap (doubleCylinderBond R) 1 N hN) (cl11AtomStage1 R)

/-- `Cl11Atom` in the `∞` colimit `CantorDoubleCylinderColimitRing R`
pushed forward along `colimitInclusion R 1`. -/
def cl11AtomAtColimit (R : Type uR) [CommRing R] :
    Cl11Atom (CantorDoubleCylinderColimitRing R) :=
  cl11AtomMap (colimitInclusion R 1) (cl11AtomStage1 R)

theorem cl11AtomAtColimit_cpt_sq (R : Type uR) [CommRing R] :
    (cl11AtomAtColimit R).cptOperator * (cl11AtomAtColimit R).cptOperator = 1 :=
  (cl11AtomAtColimit R).cptOperator_squared

/-! ## 4. Compatibility with `BraidGroupInfiniteColimitIso`, `CuntzO2`, & `doubleCylinderKrein_cl11_relations` -/

/-- Master compatibility theorem linking:
1. The infinite braid-group colimit isomorphism `braidGroupColimitIsoInfinite`
   (`colim_n B_n ≅ B_∞`, `IsIso groupFromColimit`, `IsColimit braidGroupBoundaryCocone`);
2. The two-sheet Krein `Cl(1,1)` relations `doubleCylinderKrein_cl11_relations E`
   (`J² = id`, `ε² = id`, `Jε = -εJ`);
3. The `finToInfinityFunctor` stage inclusions on `cl11DoubleCylinderTower R`,
   which agree with `colimitInclusion R N`, are injective (`colimitInclusion_injective`),
   preserve the 5-grading, land in the noncommutative colimit ring `CantorDoubleCylinderColimitRing R`
   (`colimitRing_noncommutative`), carry `cl11AtomAtColimit R` (`cptOperator^2 = 1`),
   satisfy the `O₂` CAR tower relations (`ePlus_eMinus_anticomm_self`), and match
   `tensor_tower_5_step_growth` / `cl55_dimension` (`4^5 = 1024 = 2^(2*5)`) at `N = 5`. -/
theorem braid_tower_and_cl11_colimit_compat
    (R : Type uR) [CommRing R] [Nontrivial R]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (isSuper : Bool := false) :
    (IsIso groupFromColimit ∧
      Nonempty (IsColimit braidGroupBoundaryCocone) ∧
      ∀ n : ℕ, (GrpCat.FilteredColimits.colimitCocone braidGroupDiagram).ι.app n ≫
        braidGroupColimitIsoInfinite.hom = GrpCat.ofHom (finiteToInfiniteGroupHom n)) ∧
    (doubleCylinderModularJ E * doubleCylinderModularJ E = LinearMap.id ∧
      doubleCylinderSpectralEpsilon E * doubleCylinderSpectralEpsilon E = LinearMap.id ∧
      doubleCylinderModularJ E * doubleCylinderSpectralEpsilon E =
        -(doubleCylinderSpectralEpsilon E * doubleCylinderModularJ E)) ∧
    ((∀ X : Cl11TowerStage R N,
        ((stageToLimitNatTrans R N).app (cl11DoubleCylinderTower R isSuper)).hom.toNonUnitalAlgHom X =
          colimitInclusion R N X) ∧
      Function.Injective (colimitInclusion R N) ∧
      (∃ a b : CantorDoubleCylinderColimitRing R, a * b ≠ b * a) ∧
      (cl11AtomAtColimit R).cptOperator * (cl11AtomAtColimit R).cptOperator = 1 ∧
      Fintype.card (DoubleCylinderWord 5) = 2 ^ (2 * 5) ∧
      (∀ k : ℕ, ePlus complexStarCuntzO2Carrier k * eMinus complexStarCuntzO2Carrier k +
        eMinus complexStarCuntzO2Carrier k * ePlus complexStarCuntzO2Carrier k = 1)) := by
  refine ⟨⟨groupFromColimit_isIso, ⟨braidGroupBoundaryCoconeIsColimit⟩, groupFromColimit_ι⟩,
    doubleCylinderKrein_cl11_relations E, ?_⟩
  refine ⟨fun _ => rfl, colimitInclusion_injective R N, colimitRing_noncommutative R,
    cl11AtomAtColimit_cpt_sq R, ?_, ePlus_eMinus_anticomm_self complexStarCuntzO2Carrier⟩
  rw [cl11TowerStage5_card]
  exact cl55_dimension.symm

/-! ## 5. Non-Commutativity Witnesses (OpenGauss T16) & Axiom Audit -/

/-- Explicit non-commutativity witness at finite stage `1` of `cl11DoubleCylinderTower R`. -/
theorem cl11Tower_stage_noncommutative (R : Type uR) [CommRing R] [Nontrivial R]
    (isSuper : Bool := false) :
    ∃ A B : ((finStageEmbed R 1).obj (cl11DoubleCylinderTower R isSuper)).graded.A,
      A * B ≠ B * A := by
  let u : BitWord 1 := fun _ => false
  let v : BitWord 1 := fun _ => true
  have huv : u ≠ v := fun h => Bool.false_ne_true (congrFun h 0)
  refine ⟨doubleCylinderUnit R 1 u v, doubleCylinderUnit R 1 v u, ?_⟩
  exact doubleCylinderOp_noncommutative R 1 huv

/-- Explicit non-commutativity witness in the `∞` colimit of `cl11DoubleCylinderTower R`. -/
theorem cl11Tower_colimit_noncommutative (R : Type uR) [CommRing R] [Nontrivial R]
    (isSuper : Bool := false) :
    ∃ A B : ((finToInfinityFunctor R).obj (cl11DoubleCylinderTower R isSuper)).graded.A,
      A * B ≠ B * A :=
  colimitRing_noncommutative R

#print axioms StageTagLE.trans
#print axioms FiniteModeTowerObj.colimitFiveGradedObj
#print axioms FiniteModeTowerObj.towerLimitToColimitLinearMap_towerOf
#print axioms finStageEmbed
#print axioms finToInfinityFunctor
#print axioms stageToLimitNatTrans
#print axioms stageToStage_comp_stageToLimit
#print axioms cl11DoubleCylinderTower
#print axioms cl11AtomAtColimit_cpt_sq
#print axioms braid_tower_and_cl11_colimit_compat
#print axioms cl11Tower_stage_noncommutative
#print axioms cl11Tower_colimit_noncommutative

end InfoGeometry.Categorical.FiveGradedColimitContinuumBridge
