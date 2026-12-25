/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Categorical.BraidGroupInfiniteColimitIso
import InfoGeometry.Categorical.CantorDoubleCylinderColimitAlgebra
import InfoGeometry.Algebra.CuntzTensorQuotient
import InfoGeometry.Physics.ComplexStarCuntzRedesign
import InfoGeometry.Algebra.FiniteInfiniteModeBridge
import InfoGeometry.Clifford.Cl11TensorTower
import InfoGeometry.Clifford.Cl11TensorTowerLimit
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas

/-!
# Colimit / Continuum Functor (Fin → ∞) in `FiveGradedObj`

This module implements the Fin → ∞ colimit/continuum unification in
`FiveGradedObj R` across:

1. **General sequential colimit in `FiveGradedObj R`**:
   `fiveGradedSeqLimitObj`, `fiveGradedSeqLimitCocone`, and
   `fiveGradedSeqLimitIsColimit : CategoryTheory.Limits.IsColimit fiveGradedSeqLimitCocone`
   via `DirectLimit.NonUnitalAlgebra.lift` and `DirectLimit.NonUnitalAlgebra.hom_ext`.
2. **`Cl(1,1)^{⊗N}` 5-graded tower and colimit in `FiveGradedObj ℝ`**:
   `cl11FiveGradedDiagram : ℕ ⥤ FiveGradedObj ℝ` (`MatStage (n + 2)`) and
   `cl11LimitFiveGradedObj : FiveGradedObj ℝ` (`Cl11TensorTowerLimit.Limit`)
   with a genuine `IsColimit` proof.
3. **Cantor double-cylinder complex colimit and `ℝ`/`ℂ` scalar bridge**:
   `Algebra ℂ (CantorDoubleCylinderColimitRing ℂ)` via `RingHom.toAlgebra'`,
   `doubleCylinderFiveGradedDiagram : ℕ ⥤ FiveGradedObj ℂ`,
   `doubleCylinderLimitFiveGradedObj : FiveGradedObj ℂ` with `IsColimit`,
   `restrictScalarsFiveGraded : FiveGradedObj ℂ ⥤ FiveGradedObj ℝ`,
   `complexifyMatStage`, and injective embedding of `cl11LimitFiveGradedObj`
   into `restrictScalarsFiveGraded.obj doubleCylinderLimitFiveGradedObj`.
4. **`CAR_∞ / O_2` embedding in `FiveGradedObj ℂ`**:
   `cuntzO2FiveGradedObj : FiveGradedObj ℂ` on `ComplexStarCuntzAlg Bool`
   with infinite-mode Kawamura CAR generators `kawamuraEPlus` / `kawamuraEMinus`,
   stagewise `FiveGradedHom`s from `doubleCylinderFiveGradedDiagram`, and unique
   factorization `doubleCylinderLimitFiveGradedObj ⟶ cuntzO2FiveGradedObj`
   via `IsColimit.desc`.
5. **Fin-to-∞ stabilization functors and `B_∞` / `N=2` unification**:
   `finToInfFiveGradedConeFunctor` and `braidStageToInfFunctor` unifying
   `BraidGroupInfiniteColimitIso` and
   `FiniteInfiniteModeBridge.finite_iterate_n2_closure_structural_plus_central`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.FiveGradedColimitContinuumFunctor

open CategoryTheory
open CategoryTheory.Limits
open scoped Kronecker TensorProduct Matrix
open InfoGeometry.Algebra
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Categorical.BraidGroupFiniteInfiniteColimitBridge
open InfoGeometry.Categorical.BraidGroupInfiniteColimitIso
open InfoGeometry.Categorical.CantorDoubleCylinderColimitAlgebra
open InfoGeometry.OperatorAlgebra.CantorDoubleCylinderFractalColimit
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford
open InfoGeometry.Physics.ComplexStarCuntzRedesign
open InfoGeometry.Topology.AlgebraicCuntzQuotient
open InfoGeometry.Algebra.FiniteInfiniteModeBridge
open InfoGeometry.Algebra.FiniteN2Induction
open Braid
open InfoGeometry.Canonical.ConcreteHilbertCommutation
open InfoGeometry.Canonical.ConcreteHilbertCuntzO2

universe uR uA

/-! ## 0. Peirce Frame Transport Along Unital Homomorphisms -/

section FrameTransport

/-- Transport a `SplitPeirceFrame` along any unital ring homomorphism. -/
def mapSplitPeirceFrame {A : Type*} {B : Type*} [Ring A] [Ring B]
    (φ : A →+* B) (F : SplitPeirceFrame A) : SplitPeirceFrame B where
  Pp := φ F.Pp
  Pm := φ F.Pm
  hpp := by rw [← map_mul, F.hpp]
  hmm := by rw [← map_mul, F.hmm]
  hpm := by rw [← map_mul, F.hpm, map_zero]
  hmp := by rw [← map_mul, F.hmp, map_zero]

lemma ringHom_map_P0 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) :
    φ F₁.P0 = F₂.P0 := by
  simp only [SplitPeirceFrame.P0, map_sub, map_one, hPp, hPm]

lemma ringHom_map_Gamma5 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) :
    φ F₁.Gamma5 = F₂.Gamma5 := by
  simp only [SplitPeirceFrame.Gamma5, map_add, map_sub, hPp, hPm,
    ringHom_map_P0 φ F₁ F₂ hPp hPm]

lemma ringHom_map_gradeP2 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) (X : A) :
    φ (F₁.gradeP2 X) = F₂.gradeP2 (φ X) := by
  simp only [SplitPeirceFrame.gradeP2, map_mul, hPp, hPm]

lemma ringHom_map_gradeP1 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) (X : A) :
    φ (F₁.gradeP1 X) = F₂.gradeP1 (φ X) := by
  simp only [SplitPeirceFrame.gradeP1, map_add, map_mul, hPp, hPm,
    ringHom_map_P0 φ F₁ F₂ hPp hPm]

lemma ringHom_map_grade0 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) (X : A) :
    φ (F₁.grade0 X) = F₂.grade0 (φ X) := by
  simp only [SplitPeirceFrame.grade0, map_add, map_mul, hPp, hPm,
    ringHom_map_P0 φ F₁ F₂ hPp hPm]

lemma ringHom_map_gradeM1 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) (X : A) :
    φ (F₁.gradeM1 X) = F₂.gradeM1 (φ X) := by
  simp only [SplitPeirceFrame.gradeM1, map_add, map_mul, hPp, hPm,
    ringHom_map_P0 φ F₁ F₂ hPp hPm]

lemma ringHom_map_gradeM2 {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (F₁ : SplitPeirceFrame A) (F₂ : SplitPeirceFrame B)
    (hPp : φ F₁.Pp = F₂.Pp) (hPm : φ F₁.Pm = F₂.Pm) (X : A) :
    φ (F₁.gradeM2 X) = F₂.gradeM2 (φ X) := by
  simp only [SplitPeirceFrame.gradeM2, map_mul, hPp, hPm]

lemma ringHom_map_gradedBracket {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {s₁ s₂ : Bool} (hs : s₁ = s₂) (p q : Bool) (X Y : A) :
    φ (gradedBracket s₁ p q X Y) = gradedBracket s₂ p q (φ X) (φ Y) := by
  subst hs
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.anticommutator SupergradedBracket.commutator
  cases s₁ <;> cases p <;> cases q <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, map_add, map_mul,
      map_sub]

/-- Build a `FiveGradedHom` from a unital `R`-algebra homomorphism preserving `Pp` and `Pm`. -/
def fiveGradedHomOfAlgHom {R : Type uR} [CommRing R]
    {S₁ S₂ : FiveGradedObj.{uR, uA} R}
    (φ : S₁.A →ₐ[R] S₂.A)
    (hsub : ∀ {X : S₁.A}, X ∈ S₁.sub → φ X ∈ S₂.sub)
    (hPp : φ S₁.frame.Pp = S₂.frame.Pp)
    (hPm : φ S₁.frame.Pm = S₂.frame.Pm)
    (hsuper : S₁.isSuperalgebra = S₂.isSuperalgebra) :
    S₁ ⟶ S₂ where
  toNonUnitalAlgHom := φ.toNonUnitalAlgHom
  map_sub := fun hX => hsub hX
  map_gradeP2 := fun _ => ringHom_map_gradeP2 φ.toRingHom S₁.frame S₂.frame hPp hPm _
  map_gradeP1 := fun _ => ringHom_map_gradeP1 φ.toRingHom S₁.frame S₂.frame hPp hPm _
  map_grade0  := fun _ => ringHom_map_grade0  φ.toRingHom S₁.frame S₂.frame hPp hPm _
  map_gradeM1 := fun _ => ringHom_map_gradeM1 φ.toRingHom S₁.frame S₂.frame hPp hPm _
  map_gradeM2 := fun _ => ringHom_map_gradeM2 φ.toRingHom S₁.frame S₂.frame hPp hPm _
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    ringHom_map_gradedBracket φ.toRingHom hsuper p q _ _

end FrameTransport

/-! ## 1. General Sequential Colimit in `FiveGradedObj R` (`IsColimit`) -/

section SequentialFiveGradedColimit

variable {R : Type uR} [CommRing R]

/-- Iterated `AlgHom` transition map generated by a sequential system of unital `AlgHom`s. -/
def seqBondAlg {Stage : ℕ → Type uA} [∀ n, Ring (Stage n)] [∀ n, Algebra R (Stage n)]
    (b : ∀ n, Stage n →ₐ[R] Stage (n + 1)) (m n : ℕ) (h : m ≤ n) :
    Stage m →ₐ[R] Stage n :=
  Nat.leRecOn h
    (motive := fun k => Stage m →ₐ[R] Stage k)
    (fun {k} ih => (b k).comp ih)
    (AlgHom.id R (Stage m))

@[simp]
theorem seqBondAlg_refl {Stage : ℕ → Type uA} [∀ n, Ring (Stage n)] [∀ n, Algebra R (Stage n)]
    (b : ∀ n, Stage n →ₐ[R] Stage (n + 1)) (m : ℕ) :
    seqBondAlg b m m le_rfl = AlgHom.id R (Stage m) := by
  simpa [seqBondAlg] using
    (Nat.leRecOn_self
      (motive := fun k => Stage m →ₐ[R] Stage k)
      (next := fun {k} ih => (b k).comp ih)
      (base := AlgHom.id R (Stage m)))

@[simp]
theorem seqBondAlg_succ {Stage : ℕ → Type uA} [∀ n, Ring (Stage n)] [∀ n, Algebra R (Stage n)]
    (b : ∀ n, Stage n →ₐ[R] Stage (n + 1)) (m n : ℕ) (h : m ≤ n) :
    seqBondAlg b m (n + 1) (Nat.le_trans h (Nat.le_succ n)) =
      (b n).comp (seqBondAlg b m n h) := by
  unfold seqBondAlg
  rw [Nat.leRecOn_trans h (Nat.le_succ n)]
  rw [Nat.leRecOn_succ']

theorem seqBondAlg_apply_trans {Stage : ℕ → Type uA} [∀ n, Ring (Stage n)]
    [∀ n, Algebra R (Stage n)] (b : ∀ n, Stage n →ₐ[R] Stage (n + 1))
    (m n k : ℕ) (hmn : m ≤ n) (hnk : n ≤ k) (x : Stage m) :
    seqBondAlg b m k (hmn.trans hnk) x =
      seqBondAlg b n k hnk (seqBondAlg b m n hmn x) := by
  refine Nat.le_induction
    (m := n)
    (motive := fun t ht =>
      seqBondAlg b m t (Nat.le_trans hmn ht) x =
        seqBondAlg b n t ht (seqBondAlg b m n hmn x))
    ?base ?succ k hnk
  · simp [seqBondAlg_refl]
  · intro t ht ih
    have hmt : m ≤ t := Nat.le_trans hmn ht
    rw [seqBondAlg_succ b m t hmt, seqBondAlg_succ b n t ht]
    exact congrArg (fun y => b t y) ih

/-- Directed system instance for sequential `AlgHom` transitions. -/
instance seqBondAlgDirectedSystem {Stage : ℕ → Type uA} [∀ n, Ring (Stage n)]
    [∀ n, Algebra R (Stage n)] (b : ∀ n, Stage n →ₐ[R] Stage (n + 1)) :
    DirectedSystem Stage (fun m n h => seqBondAlg b m n h) where
  map_self := by
    intro m x
    simp [seqBondAlg_refl]
  map_map := by
    intro k j i hij hjk x
    exact (seqBondAlg_apply_trans b i j k hij hjk x).symm

section WithDiagram

variable (D : ℕ ⥤ FiveGradedObj.{uR, uA} R)
variable (b : ∀ n, (D.obj n).A →ₐ[R] (D.obj (n + 1)).A)

/-- Carrier of the sequential colimit in `FiveGradedObj R` via Mathlib's `DirectLimit`. -/
abbrev FiveGradedSeqLimitCarrier : Type uA :=
  _root_.DirectLimit (fun n => (D.obj n).A) (fun m n h => seqBondAlg b m n h)

/-- Canonical stage inclusion into `FiveGradedSeqLimitCarrier D b`. -/
def fiveGradedSeqOf (n : ℕ) : (D.obj n).A →ₐ[R] FiveGradedSeqLimitCarrier D b :=
  DirectLimit.Algebra.of (fun n => (D.obj n).A) (fun m n h => seqBondAlg b m n h) n

/-- Split Peirce frame on `FiveGradedSeqLimitCarrier D b` generated by stage 0. -/
def fiveGradedSeqLimitFrame : SplitPeirceFrame (FiveGradedSeqLimitCarrier D b) :=
  mapSplitPeirceFrame (fiveGradedSeqOf D b 0).toRingHom (D.obj 0).frame

lemma seqBondAlg_map_Pp
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (m n : ℕ) (h : m ≤ n) :
    seqBondAlg b m n h (D.obj m).frame.Pp = (D.obj n).frame.Pp := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht => seqBondAlg b m t ht (D.obj m).frame.Pp = (D.obj t).frame.Pp)
    ?base ?succ n h
  · simp [seqBondAlg_refl]
  · intro t hmt ih
    rw [seqBondAlg_succ b m t hmt, AlgHom.comp_apply, ih, hPp t]

lemma seqBondAlg_map_Pm
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    (m n : ℕ) (h : m ≤ n) :
    seqBondAlg b m n h (D.obj m).frame.Pm = (D.obj n).frame.Pm := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht => seqBondAlg b m t ht (D.obj m).frame.Pm = (D.obj t).frame.Pm)
    ?base ?succ n h
  · simp [seqBondAlg_refl]
  · intro t hmt ih
    rw [seqBondAlg_succ b m t hmt, AlgHom.comp_apply, ih, hPm t]

lemma fiveGradedSeqOf_Pp
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp) (n : ℕ) :
    fiveGradedSeqOf D b n (D.obj n).frame.Pp = (fiveGradedSeqLimitFrame D b).Pp := by
  rw [← seqBondAlg_map_Pp D b hPp 0 n (Nat.zero_le n)]
  exact DirectLimit.Algebra.of_f (G := fun n => (D.obj n).A)
    (f := fun m k h => seqBondAlg b m k h) (Nat.zero_le n) (D.obj 0).frame.Pp

lemma fiveGradedSeqOf_Pm
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm) (n : ℕ) :
    fiveGradedSeqOf D b n (D.obj n).frame.Pm = (fiveGradedSeqLimitFrame D b).Pm := by
  rw [← seqBondAlg_map_Pm D b hPm 0 n (Nat.zero_le n)]
  exact DirectLimit.Algebra.of_f (G := fun n => (D.obj n).A)
    (f := fun m k h => seqBondAlg b m k h) (Nat.zero_le n) (D.obj 0).frame.Pm

/-- Sequential colimit object in `FiveGradedObj R`. -/
@[reducible]
def fiveGradedSeqLimitObj : FiveGradedObj.{uR, uA} R where
  A := FiveGradedSeqLimitCarrier D b
  frame := fiveGradedSeqLimitFrame D b
  sub := ⊤
  isSuperalgebra := (D.obj 0).isSuperalgebra
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Canonical `FiveGradedHom` from stage `n` into `fiveGradedSeqLimitObj D b`. -/
def fiveGradedSeqOfHom
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    (hsuper : ∀ n, (D.obj n).isSuperalgebra = (D.obj 0).isSuperalgebra)
    (n : ℕ) :
    D.obj n ⟶ fiveGradedSeqLimitObj D b :=
  fiveGradedHomOfAlgHom (fiveGradedSeqOf D b n)
    (fun _ => Submodule.mem_top)
    (fiveGradedSeqOf_Pp D b hPp n)
    (fiveGradedSeqOf_Pm D b hPm n)
    (hsuper n)

private lemma diagram_map_toNonUnitalAlgHom
    (hmap : ∀ n, (D.map (homOfLE (Nat.le_succ n))).toNonUnitalAlgHom = (b n).toNonUnitalAlgHom)
    (m n : ℕ) (h : m ≤ n) :
    (D.map (homOfLE h)).toNonUnitalAlgHom = (seqBondAlg b m n h).toNonUnitalAlgHom := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht =>
      (D.map (homOfLE ht)).toNonUnitalAlgHom = (seqBondAlg b m t ht).toNonUnitalAlgHom)
    ?base ?succ n h
  · have hid : homOfLE (le_refl m) = 𝟙 m := rfl
    rw [hid, D.map_id, seqBondAlg_refl]
    rfl
  · intro t hmt ih
    have hcomp : homOfLE (Nat.le_trans hmt (Nat.le_succ t)) =
        homOfLE hmt ≫ homOfLE (Nat.le_succ t) := rfl
    rw [hcomp, D.map_comp, seqBondAlg_succ b m t hmt]
    change (D.map (homOfLE (Nat.le_succ t))).toNonUnitalAlgHom.comp
        (D.map (homOfLE hmt)).toNonUnitalAlgHom =
      (b t).toNonUnitalAlgHom.comp (seqBondAlg b m t hmt).toNonUnitalAlgHom
    rw [ih, hmap t]

/-- Colimit cocone for the sequential diagram `D` in `FiveGradedObj R`. -/
def fiveGradedSeqLimitCocone
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    (hsuper : ∀ n, (D.obj n).isSuperalgebra = (D.obj 0).isSuperalgebra)
    (hmap : ∀ n, (D.map (homOfLE (Nat.le_succ n))).toNonUnitalAlgHom = (b n).toNonUnitalAlgHom) :
    Cocone D where
  pt := fiveGradedSeqLimitObj D b
  ι :=
    { app := fun n => fiveGradedSeqOfHom D b hPp hPm hsuper n
      naturality := by
        intro m n f
        apply FiveGradedHom.ext
        ext x
        have hcomp : (D.map f ≫ fiveGradedSeqOfHom D b hPp hPm hsuper n).toNonUnitalAlgHom x =
            (fiveGradedSeqOf D b n) ((D.map (homOfLE (leOfHom f))).toNonUnitalAlgHom x) := rfl
        rw [hcomp]
        have hdm := congrArg (fun φ : (D.obj m).A →ₙₐ[R] (D.obj n).A => φ x)
          (diagram_map_toNonUnitalAlgHom D b hmap m n (leOfHom f))
        rw [hdm]
        exact DirectLimit.Algebra.of_f (G := fun k => (D.obj k).A)
          (f := fun i j h => seqBondAlg b i j h) (leOfHom f) x }

private lemma lift_parity_witness
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    {n : ℕ} {x : (D.obj n).A} (p : Bool)
    (hp : parityCond (fiveGradedSeqLimitFrame D b) p (fiveGradedSeqOf D b n x)) :
    ∃ m : ℕ, ∃ hnm : n ≤ m,
      parityCond (D.obj m).frame p (seqBondAlg b n m hnm x) := by
  have hGamma : fiveGradedSeqOf D b n (D.obj n).frame.Gamma5 =
      (fiveGradedSeqLimitFrame D b).Gamma5 :=
    ringHom_map_Gamma5 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
      (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n) (fiveGradedSeqOf_Pm D b hPm n)
  cases p
  · unfold parityCond at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have hdiff : (fiveGradedSeqOf D b n)
        ((D.obj n).frame.Gamma5 * x * (D.obj n).frame.Gamma5 - x) = 0 := by
      rw [map_sub, map_mul, map_mul, hGamma, hp, sub_self]
    obtain ⟨m, hnm, hm⟩ :=
      (DirectLimit.exists_eq_zero (G := fun n => (D.obj n).A)
        (f := fun i j h => seqBondAlg b i j h)
        ⟨n, (D.obj n).frame.Gamma5 * x * (D.obj n).frame.Gamma5 - x⟩).mp hdiff
    refine ⟨m, hnm, ?_⟩
    unfold parityCond
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hG : seqBondAlg b n m hnm (D.obj n).frame.Gamma5 = (D.obj m).frame.Gamma5 :=
      ringHom_map_Gamma5 (seqBondAlg b n m hnm).toRingHom (D.obj n).frame (D.obj m).frame
        (seqBondAlg_map_Pp D b hPp n m hnm) (seqBondAlg_map_Pm D b hPm n m hnm)
    rw [map_sub, map_mul, map_mul, hG] at hm
    exact sub_eq_zero.mp hm
  · unfold parityCond at hp
    simp only [↓reduceIte] at hp
    have hsum : (fiveGradedSeqOf D b n)
        ((D.obj n).frame.Gamma5 * x * (D.obj n).frame.Gamma5 + x) = 0 := by
      rw [map_add, map_mul, map_mul, hGamma, hp, neg_add_cancel]
    obtain ⟨m, hnm, hm⟩ :=
      (DirectLimit.exists_eq_zero (G := fun n => (D.obj n).A)
        (f := fun i j h => seqBondAlg b i j h)
        ⟨n, (D.obj n).frame.Gamma5 * x * (D.obj n).frame.Gamma5 + x⟩).mp hsum
    refine ⟨m, hnm, ?_⟩
    unfold parityCond
    simp only [↓reduceIte]
    have hG : seqBondAlg b n m hnm (D.obj n).frame.Gamma5 = (D.obj m).frame.Gamma5 :=
      ringHom_map_Gamma5 (seqBondAlg b n m hnm).toRingHom (D.obj n).frame (D.obj m).frame
        (seqBondAlg_map_Pp D b hPp n m hnm) (seqBondAlg_map_Pm D b hPm n m hnm)
    rw [map_add, map_mul, map_mul, hG] at hm
    exact eq_neg_of_add_eq_zero_left hm

private lemma seqBondAlg_map_parityCond
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    {m k : ℕ} (hmk : m ≤ k) (p : Bool) {x : (D.obj m).A}
    (hp : parityCond (D.obj m).frame p x) :
    parityCond (D.obj k).frame p (seqBondAlg b m k hmk x) := by
  have hG : seqBondAlg b m k hmk (D.obj m).frame.Gamma5 = (D.obj k).frame.Gamma5 :=
    ringHom_map_Gamma5 (seqBondAlg b m k hmk).toRingHom (D.obj m).frame (D.obj k).frame
      (seqBondAlg_map_Pp D b hPp m k hmk) (seqBondAlg_map_Pm D b hPm m k hmk)
  unfold parityCond at hp ⊢
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rw [← hG, ← map_mul, ← map_mul, hp]
  · simp only [↓reduceIte] at hp ⊢
    rw [← hG, ← map_mul, ← map_mul, hp, map_neg]

/-- Universal colimit witness: `fiveGradedSeqLimitCocone` is a genuine `IsColimit`
in `FiveGradedObj R`, constructed via `DirectLimit.NonUnitalAlgebra.lift` and
`DirectLimit.NonUnitalAlgebra.hom_ext`. -/
def fiveGradedSeqLimitIsColimit
    (hsub : ∀ n, (D.obj n).sub = ⊤)
    (hPp : ∀ n, b n (D.obj n).frame.Pp = (D.obj (n + 1)).frame.Pp)
    (hPm : ∀ n, b n (D.obj n).frame.Pm = (D.obj (n + 1)).frame.Pm)
    (hsuper : ∀ n, (D.obj n).isSuperalgebra = (D.obj 0).isSuperalgebra)
    (hmap : ∀ n, (D.map (homOfLE (Nat.le_succ n))).toNonUnitalAlgHom = (b n).toNonUnitalAlgHom) :
    IsColimit (fiveGradedSeqLimitCocone D b hPp hPm hsuper hmap) where
  desc c :=
    let legs : ∀ n, (D.obj n).A →ₙₐ[R] c.pt.A := fun n => (c.ι.app n).toNonUnitalAlgHom
    let hcompat : ∀ i j (hij : i ≤ j) x, legs j (seqBondAlg b i j hij x) = legs i x := by
      intro i j hij x
      have hdm := congrArg (fun φ : (D.obj i).A →ₙₐ[R] (D.obj j).A => φ x)
        (diagram_map_toNonUnitalAlgHom D b hmap i j hij)
      change (c.ι.app j).toNonUnitalAlgHom ((seqBondAlg b i j hij).toNonUnitalAlgHom x) =
        (c.ι.app i).toNonUnitalAlgHom x
      rw [← hdm]
      exact congrArg (fun (g : D.obj i ⟶ c.pt) => g.toNonUnitalAlgHom x) (c.w (homOfLE hij))
    let φ : FiveGradedSeqLimitCarrier D b →ₙₐ[R] c.pt.A :=
      DirectLimit.NonUnitalAlgebra.lift (fun n => (D.obj n).A) (fun m n h => seqBondAlg b m n h)
        c.pt.A legs hcompat
    { toNonUnitalAlgHom := φ
      map_sub := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
            (fun i j h => seqBondAlg b i j h) n x) ∈ c.pt.sub
          rw [DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_sub (by rw [hsub n]; exact Submodule.mem_top)
      map_gradeP2 := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ ((fiveGradedSeqLimitFrame D b).gradeP2 ((fiveGradedSeqOf D b n).toRingHom x)) =
            c.pt.frame.gradeP2 (φ ((fiveGradedSeqOf D b n).toRingHom x))
          rw [← ringHom_map_gradeP2 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
            (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n)
            (fiveGradedSeqOf_Pm D b hPm n) x]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n ((D.obj n).frame.gradeP2 x)) =
            c.pt.frame.gradeP2 (φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n x))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_gradeP2 (by rw [hsub n]; exact Submodule.mem_top)
      map_gradeP1 := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ ((fiveGradedSeqLimitFrame D b).gradeP1 ((fiveGradedSeqOf D b n).toRingHom x)) =
            c.pt.frame.gradeP1 (φ ((fiveGradedSeqOf D b n).toRingHom x))
          rw [← ringHom_map_gradeP1 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
            (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n)
            (fiveGradedSeqOf_Pm D b hPm n) x]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n ((D.obj n).frame.gradeP1 x)) =
            c.pt.frame.gradeP1 (φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n x))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_gradeP1 (by rw [hsub n]; exact Submodule.mem_top)
      map_grade0 := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ ((fiveGradedSeqLimitFrame D b).grade0 ((fiveGradedSeqOf D b n).toRingHom x)) =
            c.pt.frame.grade0 (φ ((fiveGradedSeqOf D b n).toRingHom x))
          rw [← ringHom_map_grade0 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
            (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n)
            (fiveGradedSeqOf_Pm D b hPm n) x]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n ((D.obj n).frame.grade0 x)) =
            c.pt.frame.grade0 (φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n x))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_grade0 (by rw [hsub n]; exact Submodule.mem_top)
      map_gradeM1 := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ ((fiveGradedSeqLimitFrame D b).gradeM1 ((fiveGradedSeqOf D b n).toRingHom x)) =
            c.pt.frame.gradeM1 (φ ((fiveGradedSeqOf D b n).toRingHom x))
          rw [← ringHom_map_gradeM1 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
            (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n)
            (fiveGradedSeqOf_Pm D b hPm n) x]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n ((D.obj n).frame.gradeM1 x)) =
            c.pt.frame.gradeM1 (φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n x))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_gradeM1 (by rw [hsub n]; exact Submodule.mem_top)
      map_gradeM2 := by
        intro X _
        induction X using DirectLimit.induction with
        | _ n x =>
          change φ ((fiveGradedSeqLimitFrame D b).gradeM2 ((fiveGradedSeqOf D b n).toRingHom x)) =
            c.pt.frame.gradeM2 (φ ((fiveGradedSeqOf D b n).toRingHom x))
          rw [← ringHom_map_gradeM2 (fiveGradedSeqOf D b n).toRingHom (D.obj n).frame
            (fiveGradedSeqLimitFrame D b) (fiveGradedSeqOf_Pp D b hPp n)
            (fiveGradedSeqOf_Pm D b hPm n) x]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n ((D.obj n).frame.gradeM2 x)) =
            c.pt.frame.gradeM2 (φ (DirectLimit.NonUnitalAlgebra.of (fun k => (D.obj k).A)
              (fun i j h => seqBondAlg b i j h) n x))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app n).map_gradeM2 (by rw [hsub n]; exact Submodule.mem_top)
      compat_bracket := by
        intro p q X Y _ _ hp hq
        induction X, Y using DirectLimit.induction₂ with
        | _ n x y =>
          obtain ⟨n', hn, hpn'⟩ := lift_parity_witness D b hPp hPm p hp
          obtain ⟨m', hm, hqm'⟩ := lift_parity_witness D b hPp hPm q hq
          let k := max n' m'
          have hnk : n' ≤ k := le_max_left n' m'
          have hmk : m' ≤ k := le_max_right n' m'
          let xk : (D.obj k).A := seqBondAlg b n' k hnk (seqBondAlg b n n' hn x)
          let yk : (D.obj k).A := seqBondAlg b m' k hmk (seqBondAlg b n m' hm y)
          have hXk : (⟦⟨n, x⟩⟧ : FiveGradedSeqLimitCarrier D b) =
              DirectLimit.Algebra.of (fun i => (D.obj i).A) (fun i j h => seqBondAlg b i j h) k xk := by
            dsimp [xk]
            change DirectLimit.Algebra.of (fun i => (D.obj i).A)
                (fun i j h => seqBondAlg b i j h) n x = _
            rw [DirectLimit.Algebra.of_f (G := fun i => (D.obj i).A)
                (f := fun i j h => seqBondAlg b i j h) hnk,
              DirectLimit.Algebra.of_f (G := fun i => (D.obj i).A)
                (f := fun i j h => seqBondAlg b i j h) hn]
          have hYk : (⟦⟨n, y⟩⟧ : FiveGradedSeqLimitCarrier D b) =
              DirectLimit.Algebra.of (fun i => (D.obj i).A) (fun i j h => seqBondAlg b i j h) k yk := by
            dsimp [yk]
            change DirectLimit.Algebra.of (fun i => (D.obj i).A)
                (fun i j h => seqBondAlg b i j h) n y = _
            rw [DirectLimit.Algebra.of_f (G := fun i => (D.obj i).A)
                (f := fun i j h => seqBondAlg b i j h) hmk,
              DirectLimit.Algebra.of_f (G := fun i => (D.obj i).A)
                (f := fun i j h => seqBondAlg b i j h) hm]
          have hpk : parityCond (D.obj k).frame p xk :=
            seqBondAlg_map_parityCond D b hPp hPm hnk p hpn'
          have hqk : parityCond (D.obj k).frame q yk :=
            seqBondAlg_map_parityCond D b hPp hPm hmk q hqm'
          rw [hXk, hYk]
          change φ (gradedBracket (D.obj 0).isSuperalgebra p q
              ((fiveGradedSeqOf D b k).toRingHom xk) ((fiveGradedSeqOf D b k).toRingHom yk)) =
            gradedBracket c.pt.isSuperalgebra p q
              (φ ((fiveGradedSeqOf D b k).toRingHom xk))
              (φ ((fiveGradedSeqOf D b k).toRingHom yk))
          rw [← ringHom_map_gradedBracket (fiveGradedSeqOf D b k).toRingHom (hsuper k) p q xk yk]
          change φ (DirectLimit.NonUnitalAlgebra.of (fun i => (D.obj i).A)
              (fun i j h => seqBondAlg b i j h) k
              (gradedBracket (D.obj k).isSuperalgebra p q xk yk)) =
            gradedBracket c.pt.isSuperalgebra p q
              (φ (DirectLimit.NonUnitalAlgebra.of (fun i => (D.obj i).A)
                (fun i j h => seqBondAlg b i j h) k xk))
              (φ (DirectLimit.NonUnitalAlgebra.of (fun i => (D.obj i).A)
                (fun i j h => seqBondAlg b i j h) k yk))
          rw [DirectLimit.NonUnitalAlgebra.lift_of, DirectLimit.NonUnitalAlgebra.lift_of,
            DirectLimit.NonUnitalAlgebra.lift_of]
          exact (c.ι.app k).compat_bracket p q
            (by rw [hsub k]; exact Submodule.mem_top)
            (by rw [hsub k]; exact Submodule.mem_top) hpk hqk }
  fac c n := by
    apply FiveGradedHom.ext
    ext x
    rfl
  uniq c m hm := by
    apply FiveGradedHom.ext
    apply DirectLimit.NonUnitalAlgebra.hom_ext
    intro n
    ext x
    exact congrArg (fun (g : D.obj n ⟶ c.pt) => g.toNonUnitalAlgHom x) (hm n)

end WithDiagram

end SequentialFiveGradedColimit

/-! ## 2. `Cl(1,1)^{⊗N}` 5-Graded Tower & Colimit in `FiveGradedObj ℝ` -/

section Cl11TowerFiveGraded

/-- Rank-1 projector `e₀₀` in `M₂(ℝ)`. -/
def e00Real : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1

/-- Rank-1 projector `e₁₁` in `M₂(ℝ)`. -/
def e11Real : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1

lemma e00Real_mul_e00Real : e00Real * e00Real = e00Real := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e00Real, Matrix.mul_apply, Fin.sum_univ_two]

lemma e11Real_mul_e11Real : e11Real * e11Real = e11Real := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e11Real, Matrix.mul_apply, Fin.sum_univ_two]

lemma e00Real_mul_e11Real : e00Real * e11Real = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e00Real, e11Real, Matrix.mul_apply, Fin.sum_univ_two]

lemma e11Real_mul_e00Real : e11Real * e00Real = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [e00Real, e11Real, Matrix.mul_apply, Fin.sum_univ_two]

/-- Stage-1 positive projector `1 ⊗ e₀₀` in `MatStage 1`. -/
def cl11Pp1 : MatStage 1 := (1 : MatStage 0) ⊗ₖ e00Real

/-- Stage-1 negative projector `1 ⊗ e₁₁` in `MatStage 1`. -/
def cl11Pm1 : MatStage 1 := (1 : MatStage 0) ⊗ₖ e11Real

/-- Stage-2 positive projector `P₊₂ = (1 ⊗ e₀₀) ⊗ e₀₀` in `MatStage 2`. -/
def cl11Pp2 : MatStage 2 := cl11Pp1 ⊗ₖ e00Real

/-- Stage-2 negative projector `P₋₂ = (1 ⊗ e₁₁) ⊗ e₁₁` in `MatStage 2`. -/
def cl11Pm2 : MatStage 2 := cl11Pm1 ⊗ₖ e11Real

/-- 2-mode `SplitPeirceFrame` on `MatStage 2` with non-zero central projector `P₀`. -/
def cl11Frame2 : SplitPeirceFrame (MatStage 2) where
  Pp := cl11Pp2
  Pm := cl11Pm2
  hpp := by
    have h1 : cl11Pp1 * cl11Pp1 = cl11Pp1 := by
      change ((1 : MatStage 0) ⊗ₖ e00Real) * ((1 : MatStage 0) ⊗ₖ e00Real) =
        (1 : MatStage 0) ⊗ₖ e00Real
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, e00Real_mul_e00Real]
    change (cl11Pp1 ⊗ₖ e00Real) * (cl11Pp1 ⊗ₖ e00Real) = cl11Pp1 ⊗ₖ e00Real
    rw [← Matrix.mul_kronecker_mul, h1, e00Real_mul_e00Real]
  hmm := by
    have h1 : cl11Pm1 * cl11Pm1 = cl11Pm1 := by
      change ((1 : MatStage 0) ⊗ₖ e11Real) * ((1 : MatStage 0) ⊗ₖ e11Real) =
        (1 : MatStage 0) ⊗ₖ e11Real
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, e11Real_mul_e11Real]
    change (cl11Pm1 ⊗ₖ e11Real) * (cl11Pm1 ⊗ₖ e11Real) = cl11Pm1 ⊗ₖ e11Real
    rw [← Matrix.mul_kronecker_mul, h1, e11Real_mul_e11Real]
  hpm := by
    change (cl11Pp1 ⊗ₖ e00Real) * (cl11Pm1 ⊗ₖ e11Real) = 0
    rw [← Matrix.mul_kronecker_mul, e00Real_mul_e11Real, Matrix.kronecker_zero]
  hmp := by
    change (cl11Pm1 ⊗ₖ e11Real) * (cl11Pp1 ⊗ₖ e00Real) = 0
    rw [← Matrix.mul_kronecker_mul, e11Real_mul_e00Real, Matrix.kronecker_zero]

/-- The 2-mode `SplitPeirceFrame` on `MatStage 2` has a strictly non-zero central projector `P₀`. -/
theorem cl11Frame2_P0_ne_zero : cl11Frame2.P0 ≠ 0 := by
  intro h
  let idx0 : TowerMatrix.Idx 0 := (0 : Fin 1)
  let idx1 : TowerMatrix.Idx 1 := (idx0, (0 : Fin 2))
  let idx2 : TowerMatrix.Idx 2 := (idx1, (1 : Fin 2))
  have h01 : cl11Frame2.P0 idx2 idx2 = 0 := congrFun (congrFun h idx2) idx2
  have h1 : (1 : MatStage 2) idx2 idx2 = 1 := Matrix.one_apply_eq idx2
  have h2 : cl11Pp2 idx2 idx2 = 0 := by
    change ((1 : MatStage 0) idx0 idx0 * e00Real (0 : Fin 2) (0 : Fin 2)) *
      e00Real (1 : Fin 2) (1 : Fin 2) = 0
    have he : e00Real (1 : Fin 2) (1 : Fin 2) = 0 := by simp [e00Real]
    rw [he, mul_zero]
  have h3 : cl11Pm2 idx2 idx2 = 0 := by
    change ((1 : MatStage 0) idx0 idx0 * e11Real (0 : Fin 2) (0 : Fin 2)) *
      e11Real (1 : Fin 2) (1 : Fin 2) = 0
    have he : e11Real (0 : Fin 2) (0 : Fin 2) = 0 := by simp [e11Real]
    rw [he, mul_zero, zero_mul]
  have hsub : cl11Frame2.P0 idx2 idx2 =
      (1 : MatStage 2) idx2 idx2 - cl11Pp2 idx2 idx2 - cl11Pm2 idx2 idx2 := rfl
  rw [hsub, h1, h2, h3] at h01
  norm_num at h01

/-- Inductive `SplitPeirceFrame` on `MatStage (n + 2)` transported by `stageEmbed`. -/
def cl11StageFrame : (n : ℕ) → SplitPeirceFrame (MatStage (n + 2))
  | 0 => cl11Frame2
  | n + 1 => mapSplitPeirceFrame (stageEmbed (n + 2)).toRingHom (cl11StageFrame n)

@[simp]
theorem stageEmbed_cl11StageFrame_Pp (n : ℕ) :
    stageEmbed (n + 2) (cl11StageFrame n).Pp = (cl11StageFrame (n + 1)).Pp := rfl

@[simp]
theorem stageEmbed_cl11StageFrame_Pm (n : ℕ) :
    stageEmbed (n + 2) (cl11StageFrame n).Pm = (cl11StageFrame (n + 1)).Pm := rfl

/-- `MatStage (n + 2)` as an object in `FiveGradedObj ℝ`. -/
@[reducible]
def cl11StageObj (n : ℕ) : FiveGradedObj.{0, 0} ℝ where
  A := MatStage (n + 2)
  frame := cl11StageFrame n
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- One-step `FiveGradedHom` between `cl11StageObj n` and `cl11StageObj (n + 1)`. -/
@[reducible]
def cl11StageStepHom (n : ℕ) : cl11StageObj n ⟶ cl11StageObj (n + 1) :=
  fiveGradedHomOfAlgHom (stageEmbed (n + 2))
    (fun _ => Submodule.mem_top)
    (stageEmbed_cl11StageFrame_Pp n)
    (stageEmbed_cl11StageFrame_Pm n)
    rfl

/-- Sequential 5-graded diagram of the `Cl(1,1)^{⊗(n+2)}` tower in `FiveGradedObj ℝ`. -/
@[reducible]
def cl11FiveGradedDiagram : ℕ ⥤ FiveGradedObj.{0, 0} ℝ :=
  Functor.ofSequence cl11StageStepHom

/-- Promote `Cl11TensorTowerLimit.ofStage n` to an `ℝ`-algebra homomorphism. -/
def cl11OfStageAlgHom (n : ℕ) : MatStage n →ₐ[ℝ] Cl11TensorTowerLimit.Limit where
  toRingHom := Cl11TensorTowerLimit.ofStage n
  commutes' r := (Cl11TensorTowerLimit.realAlgebraMap_stage n r).symm

/-- `Cl11TensorTowerLimit.Limit` equipped with the 2-mode 5-grading as an object in `FiveGradedObj ℝ`. -/
@[reducible]
def cl11LimitFiveGradedObj : FiveGradedObj.{0, 0} ℝ where
  A := Cl11TensorTowerLimit.Limit
  frame := mapSplitPeirceFrame (Cl11TensorTowerLimit.ofStage 2) cl11Frame2
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

lemma cl11OfStage_Pp (n : ℕ) :
    cl11OfStageAlgHom (n + 2) (cl11StageFrame n).Pp = cl11LimitFiveGradedObj.frame.Pp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Cl11TensorTowerLimit.ofStage (n + 3) (stageEmbed (n + 2) (cl11StageFrame n).Pp) = _
    rw [Cl11TensorTowerLimit.ofStage_apply_bond]
    exact ih

lemma cl11OfStage_Pm (n : ℕ) :
    cl11OfStageAlgHom (n + 2) (cl11StageFrame n).Pm = cl11LimitFiveGradedObj.frame.Pm := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Cl11TensorTowerLimit.ofStage (n + 3) (stageEmbed (n + 2) (cl11StageFrame n).Pm) = _
    rw [Cl11TensorTowerLimit.ofStage_apply_bond]
    exact ih

/-- Canonical stage inclusion `cl11StageObj n ⟶ cl11LimitFiveGradedObj` in `FiveGradedObj ℝ`. -/
def cl11LimitStageHom (n : ℕ) : cl11StageObj n ⟶ cl11LimitFiveGradedObj :=
  fiveGradedHomOfAlgHom (cl11OfStageAlgHom (n + 2))
    (fun _ => Submodule.mem_top)
    (cl11OfStage_Pp n)
    (cl11OfStage_Pm n)
    rfl

private abbrev cl11Bond (k : ℕ) :
    (cl11FiveGradedDiagram.obj k).A →ₐ[ℝ] (cl11FiveGradedDiagram.obj (k + 1)).A :=
  stageEmbed (k + 2)

private lemma cl11Diagram_map_toNonUnitalAlgHom (m n : ℕ) (h : m ≤ n) :
    (cl11FiveGradedDiagram.map (homOfLE h)).toNonUnitalAlgHom =
      (seqBondAlg cl11Bond m n h).toNonUnitalAlgHom :=
  diagram_map_toNonUnitalAlgHom cl11FiveGradedDiagram cl11Bond
    (fun k => by
      simp only [cl11FiveGradedDiagram, Functor.ofSequence_map_homOfLE_succ]
      rfl) m n h

/-- Cocone with vertex `cl11LimitFiveGradedObj` over `cl11FiveGradedDiagram`. -/
def cl11LimitCocone : Cocone cl11FiveGradedDiagram where
  pt := cl11LimitFiveGradedObj
  ι :=
    { app := cl11LimitStageHom
      naturality := by
        intro m n f
        apply FiveGradedHom.ext
        ext x
        have hdm := congrArg (fun φ : (cl11FiveGradedDiagram.obj m).A →ₙₐ[ℝ]
            (cl11FiveGradedDiagram.obj n).A => φ x)
          (cl11Diagram_map_toNonUnitalAlgHom m n (leOfHom f))
        change Cl11TensorTowerLimit.ofStage (n + 2)
            ((cl11FiveGradedDiagram.map (homOfLE (leOfHom f))).toNonUnitalAlgHom x) =
          Cl11TensorTowerLimit.ofStage (m + 2) x
        erw [hdm]
        clear hdm
        refine Nat.le_induction (m := m)
          (motive := fun t ht =>
            Cl11TensorTowerLimit.ofStage (t + 2) (seqBondAlg cl11Bond m t ht x) =
            Cl11TensorTowerLimit.ofStage (m + 2) x)
          ?base ?succ n (leOfHom f)
        · simp [seqBondAlg_refl]
        · intro t hmt ih
          rw [seqBondAlg_succ cl11Bond m t hmt, AlgHom.comp_apply]
          change Cl11TensorTowerLimit.ofStage (t + 3)
            (stageEmbed (t + 2) (seqBondAlg cl11Bond m t hmt x)) = _
          erw [Cl11TensorTowerLimit.ofStage_apply_bond]
          exact ih }

private lemma bondMap_stageBond_algebraMap (m n : ℕ) (h : m ≤ n) (r : ℝ) :
    bondMap Cl11TensorTowerLimit.stageBond m n h (algebraMap ℝ (MatStage m) r) =
      algebraMap ℝ (MatStage n) r := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht =>
      bondMap Cl11TensorTowerLimit.stageBond m t ht (algebraMap ℝ (MatStage m) r) =
        algebraMap ℝ (MatStage t) r)
    ?base ?succ n h
  · rw [bondMap_refl]; rfl
  · intro t hmt ih
    rw [bondMap_succ]
    change stageEmbed t
        (bondMap Cl11TensorTowerLimit.stageBond m t hmt (algebraMap ℝ (MatStage m) r)) =
      algebraMap ℝ (MatStage (t + 1)) r
    rw [ih, (stageEmbed t).commutes r]

private lemma cl11_seqBondAlg_eq_bondMap (m n : ℕ) (h : m ≤ n) :
    (seqBondAlg cl11Bond m n h).toRingHom =
      bondMap Cl11TensorTowerLimit.stageBond (m + 2) (n + 2) (Nat.add_le_add_right h 2) := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht =>
      (seqBondAlg cl11Bond m t ht).toRingHom =
        bondMap Cl11TensorTowerLimit.stageBond (m + 2) (t + 2) (Nat.add_le_add_right ht 2))
    ?base ?succ n h
  · rw [seqBondAlg_refl, bondMap_refl]; rfl
  · intro t hmt ih
    rw [seqBondAlg_succ cl11Bond m t hmt,
      bondMap_succ Cl11TensorTowerLimit.stageBond (m + 2) (t + 2) (Nat.add_le_add_right hmt 2)]
    apply RingHom.ext
    intro x
    change stageEmbed (t + 2) ((seqBondAlg cl11Bond m t hmt).toRingHom x) =
      Cl11TensorTowerLimit.stageBond (t + 2)
        (bondMap Cl11TensorTowerLimit.stageBond (m + 2) (t + 2) (Nat.add_le_add_right hmt 2) x)
    rw [ih]
    rfl

/-- Isomorphism in `FiveGradedObj ℝ` between `fiveGradedSeqLimitObj cl11FiveGradedDiagram`
and `cl11LimitFiveGradedObj`. -/
def cl11SeqLimitIsoLimit :
    fiveGradedSeqLimitObj cl11FiveGradedDiagram cl11Bond ≅
      cl11LimitFiveGradedObj := by
  let seqObj := fiveGradedSeqLimitObj cl11FiveGradedDiagram cl11Bond
  let toFunAlg : seqObj.A →ₐ[ℝ] Cl11TensorTowerLimit.Limit :=
    DirectLimit.Algebra.lift (fun n => (cl11FiveGradedDiagram.obj n).A)
      (fun m n h => seqBondAlg cl11Bond m n h)
      Cl11TensorTowerLimit.Limit
      (fun n => cl11OfStageAlgHom (n + 2))
      (fun i j hij x => by
        have hdm := congrArg (fun φ : MatStage (i + 2) →+* MatStage (j + 2) => φ x)
          (cl11_seqBondAlg_eq_bondMap i j hij)
        change Cl11TensorTowerLimit.ofStage (j + 2) ((seqBondAlg cl11Bond i j hij).toRingHom x) =
          Cl11TensorTowerLimit.ofStage (i + 2) x
        erw [hdm]
        change directLimitOf Cl11TensorTowerLimit.stageBond (j + 2) _ =
          directLimitOf Cl11TensorTowerLimit.stageBond (i + 2) x
        exact directLimitOf_bondMap Cl11TensorTowerLimit.stageBond (i + 2) (j + 2)
          (Nat.add_le_add_right hij 2) x)
  let seqOf (n : ℕ) : (cl11FiveGradedDiagram.obj n).A →ₐ[ℝ] seqObj.A :=
    fiveGradedSeqOf cl11FiveGradedDiagram cl11Bond n
  let invLegs : ∀ m : ℕ, MatStage m →+* seqObj.A := fun m =>
    (seqOf m).toRingHom.comp
      (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) (Nat.le_add_right m 2))
  let invCompat : CompatibleCone Cl11TensorTowerLimit.stageBond invLegs := by
    intro m x
    change seqOf (m + 1) (bondMap Cl11TensorTowerLimit.stageBond (m + 1) (m + 3)
      (Nat.le_add_right (m + 1) 2) (Cl11TensorTowerLimit.stageBond m x)) =
      seqOf m (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) (Nat.le_add_right m 2) x)
    have h0 : Cl11TensorTowerLimit.stageBond m x =
        bondMap Cl11TensorTowerLimit.stageBond m (m + 1) (Nat.le_succ m) x := by
      rw [bondMap_succ Cl11TensorTowerLimit.stageBond m m (Nat.le_refl m), bondMap_refl]
      rfl
    erw [h0, ← bondMap_apply_trans Cl11TensorTowerLimit.stageBond m (m + 1) (m + 3)
      (Nat.le_succ m) (Nat.le_add_right (m + 1) 2) x]
    have h1 : m ≤ m + 2 := Nat.le_add_right m 2
    have h2 : m + 2 ≤ m + 3 := Nat.le_succ (m + 2)
    have htrans : (Nat.le_succ m).trans (Nat.le_add_right (m + 1) 2) = h1.trans h2 :=
      Subsingleton.elim _ _
    erw [htrans, bondMap_apply_trans Cl11TensorTowerLimit.stageBond m (m + 2) (m + 3) h1 h2 x]
    have hstep : bondMap Cl11TensorTowerLimit.stageBond (m + 2) (m + 3) h2 =
        (stageEmbed (m + 2)).toRingHom := by
      rw [bondMap_succ Cl11TensorTowerLimit.stageBond (m + 2) (m + 2) (Nat.le_refl (m + 2)),
        bondMap_refl, RingHom.comp_id]
    erw [hstep]
    have hof := DirectLimit.Algebra.of_f (G := fun k => (cl11FiveGradedDiagram.obj k).A)
      (f := fun i j h => seqBondAlg cl11Bond i j h) (Nat.le_succ m)
      (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) h1 x)
    rw [seqBondAlg_succ cl11Bond m m (Nat.le_refl m), seqBondAlg_refl, AlgHom.comp_id] at hof
    exact hof
  let invFunRing : Cl11TensorTowerLimit.Limit →+* seqObj.A :=
    directLimitLift Cl11TensorTowerLimit.stageBond invLegs invCompat
  let invFunAlg : Cl11TensorTowerLimit.Limit →ₐ[ℝ] seqObj.A :=
    { toRingHom := invFunRing
      commutes' := fun r => by
        change invFunRing (Cl11TensorTowerLimit.realAlgebraMap r) = algebraMap ℝ seqObj.A r
        change invFunRing (Cl11TensorTowerLimit.ofStage 0 (algebraMap ℝ (MatStage 0) r)) = _
        change invFunRing (directLimitOf Cl11TensorTowerLimit.stageBond 0
          (algebraMap ℝ (MatStage 0) r)) = _
        erw [directLimitLift_of]
        change seqOf 0 (bondMap Cl11TensorTowerLimit.stageBond 0 2 (Nat.le_add_right 0 2)
          (algebraMap ℝ (MatStage 0) r)) = _
        have halg : bondMap Cl11TensorTowerLimit.stageBond 0 2 (Nat.le_add_right 0 2)
            (algebraMap ℝ (MatStage 0) r) = algebraMap ℝ (MatStage 2) r :=
          bondMap_stageBond_algebraMap 0 2 (Nat.le_add_right 0 2) r
        erw [halg, AlgHom.commutes] }
  let homMor : seqObj ⟶ cl11LimitFiveGradedObj :=
    fiveGradedHomOfAlgHom toFunAlg (fun _ => Submodule.mem_top)
      (by change toFunAlg (DirectLimit.Algebra.of (fun n => (cl11FiveGradedDiagram.obj n).A)
            (fun i j h => seqBondAlg cl11Bond i j h) 0 cl11Frame2.Pp) =
            cl11LimitFiveGradedObj.frame.Pp
          rfl)
      (by change toFunAlg (DirectLimit.Algebra.of (fun n => (cl11FiveGradedDiagram.obj n).A)
            (fun i j h => seqBondAlg cl11Bond i j h) 0 cl11Frame2.Pm) =
            cl11LimitFiveGradedObj.frame.Pm
          rfl)
      rfl
  let invMor : cl11LimitFiveGradedObj ⟶ seqObj :=
    fiveGradedHomOfAlgHom invFunAlg (fun _ => Submodule.mem_top)
      (by change invFunRing (directLimitOf Cl11TensorTowerLimit.stageBond 2 cl11Frame2.Pp) =
            seqObj.frame.Pp
          erw [directLimitLift_of]
          change seqOf 2 (bondMap Cl11TensorTowerLimit.stageBond 2 4 (Nat.le_add_right 2 2)
            cl11Frame2.Pp) = seqOf 0 cl11Frame2.Pp
          have hb := congrArg (fun φ : MatStage 2 →+* MatStage 4 => φ cl11Frame2.Pp)
            (cl11_seqBondAlg_eq_bondMap 0 2 (Nat.zero_le 2))
          erw [← hb]
          exact DirectLimit.Algebra.of_f (G := fun k => (cl11FiveGradedDiagram.obj k).A)
            (f := fun i j h => seqBondAlg cl11Bond i j h)
            (Nat.zero_le 2) cl11Frame2.Pp)
      (by change invFunRing (directLimitOf Cl11TensorTowerLimit.stageBond 2 cl11Frame2.Pm) =
            seqObj.frame.Pm
          erw [directLimitLift_of]
          change seqOf 2 (bondMap Cl11TensorTowerLimit.stageBond 2 4 (Nat.le_add_right 2 2)
            cl11Frame2.Pm) = seqObj.frame.Pm
          have hb := congrArg (fun φ : MatStage 2 →+* MatStage 4 => φ cl11Frame2.Pm)
            (cl11_seqBondAlg_eq_bondMap 0 2 (Nat.zero_le 2))
          erw [← hb]
          exact DirectLimit.Algebra.of_f (G := fun k => (cl11FiveGradedDiagram.obj k).A)
            (f := fun i j h => seqBondAlg cl11Bond i j h)
            (Nat.zero_le 2) cl11Frame2.Pm)
      rfl
  refine ⟨homMor, invMor, ?_, ?_⟩
  · apply FiveGradedHom.ext
    apply DirectLimit.NonUnitalAlgebra.hom_ext
    intro n
    ext x
    change invFunRing (toFunAlg (DirectLimit.Algebra.of
      (fun k => (cl11FiveGradedDiagram.obj k).A) (fun i j h => seqBondAlg cl11Bond i j h) n x)) =
      seqOf n x
    have hto : toFunAlg (DirectLimit.Algebra.of
        (fun k => (cl11FiveGradedDiagram.obj k).A) (fun i j h => seqBondAlg cl11Bond i j h) n x) =
        directLimitOf Cl11TensorTowerLimit.stageBond (n + 2) x := rfl
    erw [hto, directLimitLift_of]
    change seqOf (n + 2) (bondMap Cl11TensorTowerLimit.stageBond (n + 2) (n + 4)
      (Nat.le_add_right (n + 2) 2) x) = seqOf n x
    have hle : n ≤ n + 2 := Nat.le_add_right n 2
    have hb := congrArg (fun φ : MatStage (n + 2) →+* MatStage (n + 4) => φ x)
      (cl11_seqBondAlg_eq_bondMap n (n + 2) hle)
    erw [← hb]
    exact DirectLimit.Algebra.of_f (G := fun k => (cl11FiveGradedDiagram.obj k).A)
      (f := fun i j h => seqBondAlg cl11Bond i j h) hle x
  · apply FiveGradedHom.ext
    ext x
    change toFunAlg.toRingHom (invFunRing x) = x
    have hcomp : toFunAlg.toRingHom.comp invFunRing = RingHom.id Cl11TensorTowerLimit.Limit := by
      apply DirectLimit.Ring.hom_ext
      intro m
      ext y
      change toFunAlg (invFunRing (directLimitOf Cl11TensorTowerLimit.stageBond m y)) =
        directLimitOf Cl11TensorTowerLimit.stageBond m y
      erw [directLimitLift_of]
      change toFunAlg (DirectLimit.Algebra.of (fun k => (cl11FiveGradedDiagram.obj k).A)
        (fun i j h => seqBondAlg cl11Bond i j h) m
        (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) (Nat.le_add_right m 2) y)) = _
      have hto : toFunAlg (DirectLimit.Algebra.of (fun k => (cl11FiveGradedDiagram.obj k).A)
          (fun i j h => seqBondAlg cl11Bond i j h) m
          (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) (Nat.le_add_right m 2) y)) =
          directLimitOf Cl11TensorTowerLimit.stageBond (m + 2)
            (bondMap Cl11TensorTowerLimit.stageBond m (m + 2) (Nat.le_add_right m 2) y) := rfl
      rw [hto]
      exact directLimitOf_bondMap Cl11TensorTowerLimit.stageBond m (m + 2)
        (Nat.le_add_right m 2) y
    exact congrArg (fun φ : Cl11TensorTowerLimit.Limit →+* Cl11TensorTowerLimit.Limit => φ x) hcomp

/-- Genuine `IsColimit` proof for `cl11LimitFiveGradedObj` in `FiveGradedObj ℝ`. -/
def cl11LimitIsColimit : IsColimit cl11LimitCocone := by
  let hPp : ∀ n, cl11Bond n (cl11FiveGradedDiagram.obj n).frame.Pp =
      (cl11FiveGradedDiagram.obj (n + 1)).frame.Pp := fun n => stageEmbed_cl11StageFrame_Pp n
  let hPm : ∀ n, cl11Bond n (cl11FiveGradedDiagram.obj n).frame.Pm =
      (cl11FiveGradedDiagram.obj (n + 1)).frame.Pm := fun n => stageEmbed_cl11StageFrame_Pm n
  let hmap : ∀ n, (cl11FiveGradedDiagram.map (homOfLE (Nat.le_succ n))).toNonUnitalAlgHom =
      (cl11Bond n).toNonUnitalAlgHom := fun n => by
    simp only [cl11FiveGradedDiagram, Functor.ofSequence_map_homOfLE_succ]; rfl
  let baseColim := fiveGradedSeqLimitIsColimit cl11FiveGradedDiagram cl11Bond
    (fun _ => rfl) hPp hPm (fun _ => rfl) hmap
  refine IsColimit.ofIsoColimit baseColim (Cocone.ext cl11SeqLimitIsoLimit ?_)
  intro n
  apply FiveGradedHom.ext
  ext x
  rfl

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem mat2Real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_noncommutative ℝ

/-- Non-commutativity witness inside `cl11LimitFiveGradedObj` (Trap T16). -/
theorem cl11LimitFiveGradedObj_noncommutative :
    ∃ a b : cl11LimitFiveGradedObj.A, a * b ≠ b * a := by
  refine ⟨Cl11TensorTowerLimit.ofStage 1 (jwCreation 1 0),
    Cl11TensorTowerLimit.ofStage 1 (jwAnnihilation 1 0), ?_⟩
  intro h
  have hinj : Function.Injective (Cl11TensorTowerLimit.ofStage 1) :=
    directLimitOf_injective Cl11TensorTowerLimit.stageBond matStageEmbed_injective 1
  rw [← map_mul, ← map_mul] at h
  have h1 := hinj h
  let idx0 : TowerMatrix.Idx 0 := (0 : Fin 1)
  let idx1 : TowerMatrix.Idx 1 := (idx0, (0 : Fin 2))
  have hentry := congrFun (congrFun h1 idx1) idx1
  dsimp [idx1, idx0] at hentry
  simp only [jwCreation, jwAnnihilation, jwStringWithBase, globalChirality,
    wittCreationBase, wittAnnihilationBase, TowerMatrix.kronPow] at hentry
  change (((1 : MatStage 0) ⊗ₖ !![(0 : ℝ), 1; 0, 0]) *
      ((1 : MatStage 0) ⊗ₖ !![(0 : ℝ), 0; 1, 0])) ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2)) =
    (((1 : MatStage 0) ⊗ₖ !![(0 : ℝ), 0; 1, 0]) *
      ((1 : MatStage 0) ⊗ₖ !![(0 : ℝ), 1; 0, 0])) ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2)) at hentry
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hentry
  have hm1 : (1 : MatStage 0) * (1 : MatStage 0) = 1 := mul_one (1 : MatStage 0)
  rw [hm1] at hentry
  have h100 : (1 : MatStage 0) idx0 idx0 = 1 := Matrix.one_apply_eq idx0
  have hLHS : ((1 : MatStage 0) ⊗ₖ (!![(0 : ℝ), 1; 0, 0] * !![(0 : ℝ), 0; 1, 0]))
      ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2)) =
      (1 : MatStage 0) idx0 idx0 *
        (!![(0 : ℝ), 1; 0, 0] * !![(0 : ℝ), 0; 1, 0]) (0 : Fin 2) (0 : Fin 2) := rfl
  have hRHS : ((1 : MatStage 0) ⊗ₖ (!![(0 : ℝ), 0; 1, 0] * !![(0 : ℝ), 1; 0, 0]))
      ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2)) =
      (1 : MatStage 0) idx0 idx0 *
        (!![(0 : ℝ), 0; 1, 0] * !![(0 : ℝ), 1; 0, 0]) (0 : Fin 2) (0 : Fin 2) := rfl
  rw [hLHS, hRHS, h100, _root_.one_mul, _root_.one_mul] at hentry
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hentry
  norm_num at hentry

end Cl11TowerFiveGraded

/-! ## 3. Cantor Double-Cylinder Complex Colimit & `ℝ`/`ℂ` Scalar Bridge -/

section DoubleCylinderAndScalarBridge

private theorem doubleCylinderBond_algebraMap_complex (n : ℕ) (z : ℂ) :
    doubleCylinderBond ℂ n (algebraMap ℂ (DoubleCylinderStage ℂ n) z) =
      algebraMap ℂ (DoubleCylinderStage ℂ (n + 1)) z := by
  ext v w
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  dsimp [doubleCylinderBond, doubleCylinderBondFun]
  by_cases hvw : v = w
  · subst hvw
    simp
  · have hnot : ¬ (v ⟨n, Nat.lt_succ_self n⟩ = w ⟨n, Nat.lt_succ_self n⟩ ∧
        prefixSucc n v = prefixSucc n w) := by
      intro h
      apply hvw
      funext i
      by_cases hi : i.1 < n
      · exact congrFun h.2 ⟨i.1, hi⟩
      · have hi' : i.1 = n := by omega
        have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi'
        rw [hi_eq, h.1]
    by_cases hlast : v ⟨n, Nat.lt_succ_self n⟩ = w ⟨n, Nat.lt_succ_self n⟩
    · have hpref : prefixSucc n v ≠ prefixSucc n w := fun hp => hnot ⟨hlast, hp⟩
      simp [hvw, hlast, hpref]
    · simp [hvw, hlast]

private theorem doubleCylinderInclusion_algebraMap_complex (n : ℕ) (z : ℂ) :
    colimitInclusion ℂ n (algebraMap ℂ (DoubleCylinderStage ℂ n) z) =
      colimitInclusion ℂ 0 (algebraMap ℂ (DoubleCylinderStage ℂ 0) z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← doubleCylinderBond_algebraMap_complex n z, doubleCylinderInclusion_bond, ih]

private def doubleCylinderComplexAlgebraMap : ℂ →+* CantorDoubleCylinderColimitRing ℂ :=
  (colimitInclusion ℂ 0).comp (algebraMap ℂ (DoubleCylinderStage ℂ 0))

private theorem doubleCylinderComplexAlgebraMap_commutes
    (z : ℂ) (X : CantorDoubleCylinderColimitRing ℂ) :
    doubleCylinderComplexAlgebraMap z * X = X * doubleCylinderComplexAlgebraMap z := by
  induction X using DirectLimit.induction with
  | _ n M =>
    change colimitInclusion ℂ 0 (algebraMap ℂ (DoubleCylinderStage ℂ 0) z) *
        colimitInclusion ℂ n M =
      colimitInclusion ℂ n M *
        colimitInclusion ℂ 0 (algebraMap ℂ (DoubleCylinderStage ℂ 0) z)
    rw [← doubleCylinderInclusion_algebraMap_complex n z]
    rw [← (colimitInclusion ℂ n).map_mul, ← (colimitInclusion ℂ n).map_mul, Algebra.commutes]

/-- Canonical `Algebra ℂ` instance on `CantorDoubleCylinderColimitRing ℂ`
via `RingHom.toAlgebra'`. -/
instance instAlgebraComplexCantorDoubleCylinderColimitRing :
    Algebra ℂ (CantorDoubleCylinderColimitRing ℂ) :=
  RingHom.toAlgebra' doubleCylinderComplexAlgebraMap doubleCylinderComplexAlgebraMap_commutes

/-- Promote `doubleCylinderBond ℂ n` to a unital `ℂ`-algebra homomorphism. -/
def doubleCylinderBondAlgHom (n : ℕ) :
    DoubleCylinderStage ℂ n →ₐ[ℂ] DoubleCylinderStage ℂ (n + 1) where
  toRingHom := doubleCylinderBond ℂ n
  commutes' z := doubleCylinderBond_algebraMap_complex n z

/-- Promote `colimitInclusion ℂ n` to a unital `ℂ`-algebra homomorphism. -/
def colimitInclusionAlgHom (n : ℕ) :
    DoubleCylinderStage ℂ n →ₐ[ℂ] CantorDoubleCylinderColimitRing ℂ where
  toRingHom := colimitInclusion ℂ n
  commutes' z := doubleCylinderInclusion_algebraMap_complex n z

/-- Stage-2 positive projector `P₊ = E_{00, 00}` in `DoubleCylinderStage ℂ 2`. -/
def dcPp2 : DoubleCylinderStage ℂ 2 := doubleCylinderProj ℂ 2 (fun _ => false)

/-- Stage-2 negative projector `P₋ = E_{11, 11}` in `DoubleCylinderStage ℂ 2`. -/
def dcPm2 : DoubleCylinderStage ℂ 2 := doubleCylinderProj ℂ 2 (fun _ => true)

private lemma w00_ne_w11 : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := by
  intro h
  have h0 := congrFun h 0
  cases h0

/-- 2-mode `SplitPeirceFrame` on `DoubleCylinderStage ℂ 2`. -/
def dcFrame2 : SplitPeirceFrame (DoubleCylinderStage ℂ 2) where
  Pp := dcPp2
  Pm := dcPm2
  hpp := doubleCylinderOp_proj ℂ 2 (fun _ => false)
  hmm := doubleCylinderOp_proj ℂ 2 (fun _ => true)
  hpm := by
    change doubleCylinderUnit ℂ 2 (fun _ => false) (fun _ => false) *
        doubleCylinderUnit ℂ 2 (fun _ => true) (fun _ => true) = 0
    rw [doubleCylinderUnit_mul]
    simp [w00_ne_w11]
  hmp := by
    change doubleCylinderUnit ℂ 2 (fun _ => true) (fun _ => true) *
        doubleCylinderUnit ℂ 2 (fun _ => false) (fun _ => false) = 0
    rw [doubleCylinderUnit_mul]
    simp [w00_ne_w11.symm]

/-- Inductive `SplitPeirceFrame` on `DoubleCylinderStage ℂ (n + 2)` transported
by `doubleCylinderBond ℂ`. -/
def doubleCylinderStageFrame : (n : ℕ) → SplitPeirceFrame (DoubleCylinderStage ℂ (n + 2))
  | 0 => dcFrame2
  | n + 1 => mapSplitPeirceFrame (doubleCylinderBond ℂ (n + 2)) (doubleCylinderStageFrame n)

@[simp]
theorem doubleCylinderBond_stageFrame_Pp (n : ℕ) :
    doubleCylinderBondAlgHom (n + 2) (doubleCylinderStageFrame n).Pp =
      (doubleCylinderStageFrame (n + 1)).Pp := rfl

@[simp]
theorem doubleCylinderBond_stageFrame_Pm (n : ℕ) :
    doubleCylinderBondAlgHom (n + 2) (doubleCylinderStageFrame n).Pm =
      (doubleCylinderStageFrame (n + 1)).Pm := rfl

/-- `DoubleCylinderStage ℂ (n + 2)` as an object in `FiveGradedObj ℂ`. -/
@[reducible]
def doubleCylinderStageObj (n : ℕ) : FiveGradedObj.{0, 0} ℂ where
  A := DoubleCylinderStage ℂ (n + 2)
  frame := doubleCylinderStageFrame n
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- One-step `FiveGradedHom` between `doubleCylinderStageObj n` and `doubleCylinderStageObj (n + 1)`. -/
@[reducible]
def doubleCylinderStageStepHom (n : ℕ) :
    doubleCylinderStageObj n ⟶ doubleCylinderStageObj (n + 1) :=
  fiveGradedHomOfAlgHom (doubleCylinderBondAlgHom (n + 2))
    (fun _ => Submodule.mem_top)
    (doubleCylinderBond_stageFrame_Pp n)
    (doubleCylinderBond_stageFrame_Pm n)
    rfl

/-- Sequential 5-graded diagram of `DoubleCylinderStage ℂ (n + 2)` in `FiveGradedObj ℂ`. -/
@[reducible]
def doubleCylinderFiveGradedDiagram : ℕ ⥤ FiveGradedObj.{0, 0} ℂ :=
  Functor.ofSequence doubleCylinderStageStepHom

/-- `CantorDoubleCylinderColimitRing ℂ` as an object in `FiveGradedObj ℂ`. -/
@[reducible]
def doubleCylinderLimitFiveGradedObj : FiveGradedObj.{0, 0} ℂ where
  A := CantorDoubleCylinderColimitRing ℂ
  frame := mapSplitPeirceFrame (colimitInclusion ℂ 2) dcFrame2
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

lemma colimitInclusion_stageFrame_Pp (n : ℕ) :
    colimitInclusionAlgHom (n + 2) (doubleCylinderStageFrame n).Pp =
      doubleCylinderLimitFiveGradedObj.frame.Pp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change colimitInclusion ℂ (n + 3) (doubleCylinderBond ℂ (n + 2) (doubleCylinderStageFrame n).Pp) = _
    rw [doubleCylinderInclusion_bond]
    exact ih

lemma colimitInclusion_stageFrame_Pm (n : ℕ) :
    colimitInclusionAlgHom (n + 2) (doubleCylinderStageFrame n).Pm =
      doubleCylinderLimitFiveGradedObj.frame.Pm := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change colimitInclusion ℂ (n + 3) (doubleCylinderBond ℂ (n + 2) (doubleCylinderStageFrame n).Pm) = _
    rw [doubleCylinderInclusion_bond]
    exact ih

/-- Canonical stage inclusion `doubleCylinderStageObj n ⟶ doubleCylinderLimitFiveGradedObj`. -/
def doubleCylinderLimitStageHom (n : ℕ) :
    doubleCylinderStageObj n ⟶ doubleCylinderLimitFiveGradedObj :=
  fiveGradedHomOfAlgHom (colimitInclusionAlgHom (n + 2))
    (fun _ => Submodule.mem_top)
    (colimitInclusion_stageFrame_Pp n)
    (colimitInclusion_stageFrame_Pm n)
    rfl

private abbrev dcBond (k : ℕ) :
    (doubleCylinderFiveGradedDiagram.obj k).A →ₐ[ℂ]
      (doubleCylinderFiveGradedDiagram.obj (k + 1)).A :=
  doubleCylinderBondAlgHom (k + 2)

private lemma dcDiagram_map_toNonUnitalAlgHom (m n : ℕ) (h : m ≤ n) :
    (doubleCylinderFiveGradedDiagram.map (homOfLE h)).toNonUnitalAlgHom =
      (seqBondAlg dcBond m n h).toNonUnitalAlgHom :=
  diagram_map_toNonUnitalAlgHom doubleCylinderFiveGradedDiagram dcBond
    (fun k => by
      simp only [doubleCylinderFiveGradedDiagram, Functor.ofSequence_map_homOfLE_succ]
      rfl) m n h

/-- Cocone with vertex `doubleCylinderLimitFiveGradedObj` over `doubleCylinderFiveGradedDiagram`. -/
def doubleCylinderLimitCocone : Cocone doubleCylinderFiveGradedDiagram where
  pt := doubleCylinderLimitFiveGradedObj
  ι :=
    { app := doubleCylinderLimitStageHom
      naturality := by
        intro m n f
        apply FiveGradedHom.ext
        ext x
        have hdm := congrArg (fun φ : (doubleCylinderFiveGradedDiagram.obj m).A →ₙₐ[ℂ]
            (doubleCylinderFiveGradedDiagram.obj n).A => φ x)
          (dcDiagram_map_toNonUnitalAlgHom m n (leOfHom f))
        change colimitInclusion ℂ (n + 2)
            ((doubleCylinderFiveGradedDiagram.map (homOfLE (leOfHom f))).toNonUnitalAlgHom x) =
          colimitInclusion ℂ (m + 2) x
        erw [hdm]
        clear hdm
        refine Nat.le_induction (m := m)
          (motive := fun t ht =>
            colimitInclusion ℂ (t + 2) (seqBondAlg dcBond m t ht x) =
            colimitInclusion ℂ (m + 2) x)
          ?base ?succ n (leOfHom f)
        · simp [seqBondAlg_refl]
        · intro t hmt ih
          rw [seqBondAlg_succ dcBond m t hmt, AlgHom.comp_apply]
          change colimitInclusion ℂ (t + 3)
            (doubleCylinderBond ℂ (t + 2) (seqBondAlg dcBond m t hmt x)) = _
          erw [doubleCylinderInclusion_bond]
          exact ih }

private lemma bondMap_doubleCylinder_algebraMap (m n : ℕ) (h : m ≤ n) (z : ℂ) :
    bondMap (doubleCylinderBond ℂ) m n h (algebraMap ℂ (DoubleCylinderStage ℂ m) z) =
      algebraMap ℂ (DoubleCylinderStage ℂ n) z := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht =>
      bondMap (doubleCylinderBond ℂ) m t ht (algebraMap ℂ (DoubleCylinderStage ℂ m) z) =
        algebraMap ℂ (DoubleCylinderStage ℂ t) z)
    ?base ?succ n h
  · rw [bondMap_refl]; rfl
  · intro t hmt ih
    rw [bondMap_succ]
    change doubleCylinderBond ℂ t
        (bondMap (doubleCylinderBond ℂ) m t hmt (algebraMap ℂ (DoubleCylinderStage ℂ m) z)) =
      algebraMap ℂ (DoubleCylinderStage ℂ (t + 1)) z
    rw [ih, doubleCylinderBond_algebraMap_complex]

private lemma dc_seqBondAlg_eq_bondMap (m n : ℕ) (h : m ≤ n) :
    (seqBondAlg dcBond m n h).toRingHom =
      bondMap (doubleCylinderBond ℂ) (m + 2) (n + 2) (Nat.add_le_add_right h 2) := by
  refine Nat.le_induction (m := m)
    (motive := fun t ht =>
      (seqBondAlg dcBond m t ht).toRingHom =
        bondMap (doubleCylinderBond ℂ) (m + 2) (t + 2) (Nat.add_le_add_right ht 2))
    ?base ?succ n h
  · rw [seqBondAlg_refl, bondMap_refl]; rfl
  · intro t hmt ih
    rw [seqBondAlg_succ dcBond m t hmt,
      bondMap_succ (doubleCylinderBond ℂ) (m + 2) (t + 2) (Nat.add_le_add_right hmt 2)]
    apply RingHom.ext
    intro x
    change doubleCylinderBond ℂ (t + 2) ((seqBondAlg dcBond m t hmt).toRingHom x) =
      doubleCylinderBond ℂ (t + 2)
        (bondMap (doubleCylinderBond ℂ) (m + 2) (t + 2) (Nat.add_le_add_right hmt 2) x)
    rw [ih]
    rfl

/-- Isomorphism in `FiveGradedObj ℂ` between `fiveGradedSeqLimitObj doubleCylinderFiveGradedDiagram`
and `doubleCylinderLimitFiveGradedObj`. -/
def doubleCylinderSeqLimitIsoLimit :
    fiveGradedSeqLimitObj doubleCylinderFiveGradedDiagram dcBond ≅
      doubleCylinderLimitFiveGradedObj := by
  let seqObj := fiveGradedSeqLimitObj doubleCylinderFiveGradedDiagram dcBond
  let toFunAlg : seqObj.A →ₐ[ℂ] CantorDoubleCylinderColimitRing ℂ :=
    DirectLimit.Algebra.lift (fun n => (doubleCylinderFiveGradedDiagram.obj n).A)
      (fun m n h => seqBondAlg dcBond m n h)
      (CantorDoubleCylinderColimitRing ℂ)
      (fun n => colimitInclusionAlgHom (n + 2))
      (fun i j hij x => by
        have hdm := congrArg (fun φ : DoubleCylinderStage ℂ (i + 2) →+*
            DoubleCylinderStage ℂ (j + 2) => φ x)
          (dc_seqBondAlg_eq_bondMap i j hij)
        change colimitInclusion ℂ (j + 2) ((seqBondAlg dcBond i j hij).toRingHom x) =
          colimitInclusion ℂ (i + 2) x
        erw [hdm]
        exact directLimitOf_bondMap (doubleCylinderBond ℂ) (i + 2) (j + 2)
          (Nat.add_le_add_right hij 2) x)
  let seqOf (n : ℕ) : (doubleCylinderFiveGradedDiagram.obj n).A →ₐ[ℂ] seqObj.A :=
    fiveGradedSeqOf doubleCylinderFiveGradedDiagram dcBond n
  let invLegs : ∀ m : ℕ, DoubleCylinderStage ℂ m →+* seqObj.A := fun m =>
    (seqOf m).toRingHom.comp
      (bondMap (doubleCylinderBond ℂ) m (m + 2) (Nat.le_add_right m 2))
  let invCompat : CompatibleCone (doubleCylinderBond ℂ) invLegs := by
    intro m x
    change seqOf (m + 1) (bondMap (doubleCylinderBond ℂ) (m + 1) (m + 3)
      (Nat.le_add_right (m + 1) 2) (doubleCylinderBond ℂ m x)) =
      seqOf m (bondMap (doubleCylinderBond ℂ) m (m + 2) (Nat.le_add_right m 2) x)
    have h0 : doubleCylinderBond ℂ m x =
        bondMap (doubleCylinderBond ℂ) m (m + 1) (Nat.le_succ m) x := by
      rw [bondMap_succ (doubleCylinderBond ℂ) m m (Nat.le_refl m), bondMap_refl]
      rfl
    erw [h0, ← bondMap_apply_trans (doubleCylinderBond ℂ) m (m + 1) (m + 3)
      (Nat.le_succ m) (Nat.le_add_right (m + 1) 2) x]
    have h1 : m ≤ m + 2 := Nat.le_add_right m 2
    have h2 : m + 2 ≤ m + 3 := Nat.le_succ (m + 2)
    have htrans : (Nat.le_succ m).trans (Nat.le_add_right (m + 1) 2) = h1.trans h2 :=
      Subsingleton.elim _ _
    erw [htrans, bondMap_apply_trans (doubleCylinderBond ℂ) m (m + 2) (m + 3) h1 h2 x]
    have hstep : bondMap (doubleCylinderBond ℂ) (m + 2) (m + 3) h2 =
        (dcBond m).toRingHom := by
      rw [bondMap_succ (doubleCylinderBond ℂ) (m + 2) (m + 2) (Nat.le_refl (m + 2)),
        bondMap_refl, RingHom.comp_id]
      rfl
    erw [hstep]
    have hof := DirectLimit.Algebra.of_f (G := fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
      (f := fun i j h => seqBondAlg dcBond i j h) (Nat.le_succ m)
      (bondMap (doubleCylinderBond ℂ) m (m + 2) h1 x)
    rw [seqBondAlg_succ dcBond m m (Nat.le_refl m), seqBondAlg_refl, AlgHom.comp_id] at hof
    exact hof
  let invFunRing : CantorDoubleCylinderColimitRing ℂ →+* seqObj.A :=
    directLimitLift (doubleCylinderBond ℂ) invLegs invCompat
  let invFunAlg : CantorDoubleCylinderColimitRing ℂ →ₐ[ℂ] seqObj.A :=
    { toRingHom := invFunRing
      commutes' := fun z => by
        change invFunRing (colimitInclusion ℂ 0 (algebraMap ℂ (DoubleCylinderStage ℂ 0) z)) =
          algebraMap ℂ seqObj.A z
        erw [directLimitLift_of]
        change seqOf 0 (bondMap (doubleCylinderBond ℂ) 0 2 (Nat.le_add_right 0 2)
          (algebraMap ℂ (DoubleCylinderStage ℂ 0) z)) = _
        have halg : bondMap (doubleCylinderBond ℂ) 0 2 (Nat.le_add_right 0 2)
            (algebraMap ℂ (DoubleCylinderStage ℂ 0) z) =
            algebraMap ℂ (DoubleCylinderStage ℂ 2) z :=
          bondMap_doubleCylinder_algebraMap 0 2 (Nat.le_add_right 0 2) z
        erw [halg, AlgHom.commutes] }
  let homMor : seqObj ⟶ doubleCylinderLimitFiveGradedObj :=
    fiveGradedHomOfAlgHom toFunAlg (fun _ => Submodule.mem_top)
      (by change toFunAlg (DirectLimit.Algebra.of
            (fun n => (doubleCylinderFiveGradedDiagram.obj n).A)
            (fun i j h => seqBondAlg dcBond i j h) 0 dcFrame2.Pp) =
            doubleCylinderLimitFiveGradedObj.frame.Pp
          rfl)
      (by change toFunAlg (DirectLimit.Algebra.of
            (fun n => (doubleCylinderFiveGradedDiagram.obj n).A)
            (fun i j h => seqBondAlg dcBond i j h) 0 dcFrame2.Pm) =
            doubleCylinderLimitFiveGradedObj.frame.Pm
          rfl)
      rfl
  let invMor : doubleCylinderLimitFiveGradedObj ⟶ seqObj :=
    fiveGradedHomOfAlgHom invFunAlg (fun _ => Submodule.mem_top)
      (by change invFunRing (colimitInclusion ℂ 2 dcFrame2.Pp) = seqObj.frame.Pp
          erw [directLimitLift_of]
          change seqOf 2 (bondMap (doubleCylinderBond ℂ) 2 4 (Nat.le_add_right 2 2)
            dcFrame2.Pp) = seqOf 0 dcFrame2.Pp
          have hb := congrArg (fun φ : DoubleCylinderStage ℂ 2 →+* DoubleCylinderStage ℂ 4 =>
            φ dcFrame2.Pp) (dc_seqBondAlg_eq_bondMap 0 2 (Nat.zero_le 2))
          erw [← hb]
          exact DirectLimit.Algebra.of_f (G := fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
            (f := fun i j h => seqBondAlg dcBond i j h)
            (Nat.zero_le 2) dcFrame2.Pp)
      (by change invFunRing (colimitInclusion ℂ 2 dcFrame2.Pm) = seqObj.frame.Pm
          erw [directLimitLift_of]
          change seqOf 2 (bondMap (doubleCylinderBond ℂ) 2 4 (Nat.le_add_right 2 2)
            dcFrame2.Pm) = seqObj.frame.Pm
          have hb := congrArg (fun φ : DoubleCylinderStage ℂ 2 →+* DoubleCylinderStage ℂ 4 =>
            φ dcFrame2.Pm) (dc_seqBondAlg_eq_bondMap 0 2 (Nat.zero_le 2))
          erw [← hb]
          exact DirectLimit.Algebra.of_f (G := fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
            (f := fun i j h => seqBondAlg dcBond i j h)
            (Nat.zero_le 2) dcFrame2.Pm)
      rfl
  refine ⟨homMor, invMor, ?_, ?_⟩
  · apply FiveGradedHom.ext
    apply DirectLimit.NonUnitalAlgebra.hom_ext
    intro n
    ext x
    change invFunRing (toFunAlg (DirectLimit.Algebra.of
      (fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
      (fun i j h => seqBondAlg dcBond i j h) n x)) = seqOf n x
    have hto : toFunAlg (DirectLimit.Algebra.of
        (fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
        (fun i j h => seqBondAlg dcBond i j h) n x) = colimitInclusion ℂ (n + 2) x := rfl
    erw [hto, directLimitLift_of]
    change seqOf (n + 2) (bondMap (doubleCylinderBond ℂ) (n + 2) (n + 4)
      (Nat.le_add_right (n + 2) 2) x) = seqOf n x
    have hle : n ≤ n + 2 := Nat.le_add_right n 2
    have hb := congrArg (fun φ : DoubleCylinderStage ℂ (n + 2) →+*
        DoubleCylinderStage ℂ (n + 4) => φ x) (dc_seqBondAlg_eq_bondMap n (n + 2) hle)
    erw [← hb]
    exact DirectLimit.Algebra.of_f (G := fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
      (f := fun i j h => seqBondAlg dcBond i j h) hle x
  · apply FiveGradedHom.ext
    ext x
    change toFunAlg.toRingHom (invFunRing x) = x
    have hcomp : toFunAlg.toRingHom.comp invFunRing =
        RingHom.id (CantorDoubleCylinderColimitRing ℂ) := by
      apply DirectLimit.Ring.hom_ext
      intro m
      ext y
      change toFunAlg (invFunRing (colimitInclusion ℂ m y)) = colimitInclusion ℂ m y
      erw [directLimitLift_of]
      change toFunAlg (DirectLimit.Algebra.of
        (fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
        (fun i j h => seqBondAlg dcBond i j h) m
        (bondMap (doubleCylinderBond ℂ) m (m + 2) (Nat.le_add_right m 2) y)) = _
      have hto : toFunAlg (DirectLimit.Algebra.of
          (fun k => (doubleCylinderFiveGradedDiagram.obj k).A)
          (fun i j h => seqBondAlg dcBond i j h) m
          (bondMap (doubleCylinderBond ℂ) m (m + 2) (Nat.le_add_right m 2) y)) =
          colimitInclusion ℂ (m + 2)
            (bondMap (doubleCylinderBond ℂ) m (m + 2) (Nat.le_add_right m 2) y) := rfl
      rw [hto]
      exact directLimitOf_bondMap (doubleCylinderBond ℂ) m (m + 2)
        (Nat.le_add_right m 2) y
    exact congrArg (fun φ : CantorDoubleCylinderColimitRing ℂ →+*
      CantorDoubleCylinderColimitRing ℂ => φ x) hcomp

/-- Genuine `IsColimit` proof for `doubleCylinderLimitFiveGradedObj` in `FiveGradedObj ℂ`. -/
def doubleCylinderLimitIsColimit : IsColimit doubleCylinderLimitCocone := by
  let hPp : ∀ n, dcBond n (doubleCylinderFiveGradedDiagram.obj n).frame.Pp =
      (doubleCylinderFiveGradedDiagram.obj (n + 1)).frame.Pp :=
    fun n => doubleCylinderBond_stageFrame_Pp n
  let hPm : ∀ n, dcBond n (doubleCylinderFiveGradedDiagram.obj n).frame.Pm =
      (doubleCylinderFiveGradedDiagram.obj (n + 1)).frame.Pm :=
    fun n => doubleCylinderBond_stageFrame_Pm n
  let hmap : ∀ n, (doubleCylinderFiveGradedDiagram.map (homOfLE (Nat.le_succ n))).toNonUnitalAlgHom =
      (dcBond n).toNonUnitalAlgHom := fun n => by
    simp only [doubleCylinderFiveGradedDiagram, Functor.ofSequence_map_homOfLE_succ]; rfl
  let baseColim := fiveGradedSeqLimitIsColimit doubleCylinderFiveGradedDiagram dcBond
    (fun _ => rfl) hPp hPm (fun _ => rfl) hmap
  refine IsColimit.ofIsoColimit baseColim (Cocone.ext doubleCylinderSeqLimitIsoLimit ?_)
  intro n
  apply FiveGradedHom.ext
  ext x
  rfl

/-! ### Explicit `ℝ`/`ℂ` Scalar Restriction Functor and `Cl(1,1)^{⊗N} ↪ DoubleCylinder` Bridge -/

/-- Restrict scalars on `FiveGradedObj ℂ` to `FiveGradedObj ℝ`. -/
@[reducible]
def restrictScalarsFiveGraded : FiveGradedObj.{0, 0} ℂ ⥤ FiveGradedObj.{0, 0} ℝ where
  obj S :=
    { A := S.A
      ringInst := S.ringInst
      algInst := by
        letI := S.ringInst
        letI := S.algInst
        exact Algebra.restrictScalars ℝ ℂ S.A
      frame := S.frame
      sub := S.sub.restrictScalars ℝ
      isSuperalgebra := S.isSuperalgebra
      gradeP2_mem := fun {_} hX => S.gradeP2_mem hX
      gradeP1_mem := fun {_} hX => S.gradeP1_mem hX
      grade0_mem  := fun {_} hX => S.grade0_mem hX
      gradeM1_mem := fun {_} hX => S.gradeM1_mem hX
      gradeM2_mem := fun {_} hX => S.gradeM2_mem hX
      bracket_mem := fun p q {_ _} hX hY hp hq => S.bracket_mem p q hX hY hp hq }
  map {S₁ S₂} f :=
    { toNonUnitalAlgHom :=
        { toFun := f.toNonUnitalAlgHom
          map_zero' := f.toNonUnitalAlgHom.map_zero
          map_add' := f.toNonUnitalAlgHom.map_add
          map_mul' := f.toNonUnitalAlgHom.map_mul
          map_smul' := fun r x => by
            change f.toNonUnitalAlgHom ((r : ℂ) • x) = (r : ℂ) • f.toNonUnitalAlgHom x
            exact f.toNonUnitalAlgHom.map_smul (r : ℂ) x }
      map_sub := fun {_} hX => f.map_sub hX
      map_gradeP2 := fun {_} hX => f.map_gradeP2 hX
      map_gradeP1 := fun {_} hX => f.map_gradeP1 hX
      map_grade0  := fun {_} hX => f.map_grade0 hX
      map_gradeM1 := fun {_} hX => f.map_gradeM1 hX
      map_gradeM2 := fun {_} hX => f.map_gradeM2 hX
      compat_bracket := fun p q {_ _} hX hY hp hq => f.compat_bracket p q hX hY hp hq }
  map_id _ := by apply FiveGradedHom.ext; ext x; rfl
  map_comp _ _ := by apply FiveGradedHom.ext; ext x; rfl

/-- Bijection `Fin 2 ≃ Bool` sending `0 ↦ false`, `1 ↦ true`. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := if i = 0 then false else true
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Canonical recursive bijection between `TowerMatrix.Idx n` and `BitWord n`. -/
def idxEquivBitWord : (n : ℕ) → TowerMatrix.Idx n ≃ BitWord n
  | 0 =>
    { toFun := fun _ => fun i => Fin.elim0 i
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun x => Subsingleton.elim (0 : Fin 1) x
      right_inv := fun w => by funext i; exact Fin.elim0 i }
  | n + 1 => ((idxEquivBitWord n).prodCongr finTwoEquivBool).trans (bitWordSuccEquiv n).symm

lemma idxEquivBitWord_symm_extendSucc (n : ℕ) (w : BitWord n) (b : Bool) :
    (idxEquivBitWord (n + 1)).symm (extendSucc n w b) =
      ((idxEquivBitWord n).symm w, finTwoEquivBool.symm b) := by
  change (((idxEquivBitWord n).prodCongr finTwoEquivBool).trans (bitWordSuccEquiv n).symm).symm
      (extendSucc n w b) = ((idxEquivBitWord n).symm w, finTwoEquivBool.symm b)
  rw [Equiv.symm_trans_apply, Equiv.symm_symm]
  have h1 : bitWordSuccEquiv n (extendSucc n w b) = (w, b) :=
    (bitWordSuccEquiv n).apply_symm_apply (w, b)
  rw [h1]
  rfl

/-- Complexification of `MatStage n` into `DoubleCylinderStage ℂ n` as a unital `ℝ`-algebra
homomorphism. -/
def complexifyMatStage (n : ℕ) : MatStage n →ₐ[ℝ] DoubleCylinderStage ℂ n where
  toFun A := Matrix.reindex (idxEquivBitWord n) (idxEquivBitWord n) (A.map Complex.ofReal)
  map_one' := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.one_apply]
    by_cases huv : u = v
    · simp [huv]
    · have hneq : (idxEquivBitWord n).symm u ≠ (idxEquivBitWord n).symm v :=
        fun h => huv ((idxEquivBitWord n).symm.injective h)
      simp [huv, hneq]
  map_mul' A B := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact (Equiv.sum_comp (idxEquivBitWord n).symm _).symm
  map_zero' := by ext u v; simp
  map_add' A B := by ext u v; simp
  commutes' r := by
    ext u v
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.one_apply, Complex.ofReal_mul]
    by_cases huv : u = v
    · simp [huv]
    · have hneq : (idxEquivBitWord n).symm u ≠ (idxEquivBitWord n).symm v :=
        fun h => huv ((idxEquivBitWord n).symm.injective h)
      simp [huv, hneq]

theorem complexifyMatStage_injective (n : ℕ) : Function.Injective (complexifyMatStage n) := by
  intro A B h
  ext i j
  have h1 := congrFun (congrFun h (idxEquivBitWord n i)) (idxEquivBitWord n j)
  simp only [complexifyMatStage, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
    Equiv.symm_apply_apply] at h1
  exact Complex.ofReal_injective h1

theorem complexifyMatStage_stageEmbed (n : ℕ) (A : MatStage n) :
    complexifyMatStage (n + 1) (stageEmbed n A) =
      doubleCylinderBond ℂ n (complexifyMatStage n A) := by
  ext u v
  have hu : u = extendSucc n (prefixSucc n u) (u ⟨n, Nat.lt_succ_self n⟩) :=
    ((bitWordSuccEquiv n).left_inv u).symm
  have hv : v = extendSucc n (prefixSucc n v) (v ⟨n, Nat.lt_succ_self n⟩) :=
    ((bitWordSuccEquiv n).left_inv v).symm
  conv_lhs => rw [hu, hv]
  simp only [complexifyMatStage, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
    idxEquivBitWord_symm_extendSucc, stageEmbed_apply, matStageEmbed, doubleCylinderBond_apply]
  change Complex.ofReal ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((idxEquivBitWord n).symm (prefixSucc n u), finTwoEquivBool.symm (u ⟨n, Nat.lt_succ_self n⟩))
      ((idxEquivBitWord n).symm (prefixSucc n v), finTwoEquivBool.symm (v ⟨n, Nat.lt_succ_self n⟩))) =
    if u ⟨n, Nat.lt_succ_self n⟩ = v ⟨n, Nat.lt_succ_self n⟩ then
      Complex.ofReal (A ((idxEquivBitWord n).symm (prefixSucc n u))
        ((idxEquivBitWord n).symm (prefixSucc n v)))
    else 0
  rw [Matrix.kroneckerMap_apply]
  cases bu : u ⟨n, Nat.lt_succ_self n⟩ <;> cases bv : v ⟨n, Nat.lt_succ_self n⟩ <;>
    simp [finTwoEquivBool]

lemma complexifyMatStage_Pp2 :
    complexifyMatStage 2 cl11Frame2.Pp = dcFrame2.Pp := by
  ext u v
  let idx000 : TowerMatrix.Idx 2 := (((0 : Fin 1), (0 : Fin 2)), (0 : Fin 2))
  have hu : (idxEquivBitWord 2).symm u = idx000 ↔ u = (fun _ => false) := by
    constructor <;> intro h
    · rw [← Equiv.apply_symm_apply (idxEquivBitWord 2) u, h]
      have h0 : (fun _ : Fin 2 => false) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) false) false := by
        funext i; fin_cases i <;> rfl
      rw [h0]
      apply (idxEquivBitWord 2).symm.injective
      rw [Equiv.symm_apply_apply, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
    · rw [h]
      have h0 : (fun _ : Fin 2 => false) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) false) false := by
        funext i; fin_cases i <;> rfl
      rw [h0, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
  have hv : (idxEquivBitWord 2).symm v = idx000 ↔ v = (fun _ => false) := by
    constructor <;> intro h
    · rw [← Equiv.apply_symm_apply (idxEquivBitWord 2) v, h]
      have h0 : (fun _ : Fin 2 => false) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) false) false := by
        funext i; fin_cases i <;> rfl
      rw [h0]
      apply (idxEquivBitWord 2).symm.injective
      rw [Equiv.symm_apply_apply, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
    · rw [h]
      have h0 : (fun _ : Fin 2 => false) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) false) false := by
        funext i; fin_cases i <;> rfl
      rw [h0, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
  rcases h1 : (idxEquivBitWord 2).symm u with ⟨⟨u0, u1⟩, u2⟩
  rcases h2 : (idxEquivBitWord 2).symm v with ⟨⟨v0, v1⟩, v2⟩
  have hu0 : u0 = (0 : Fin 1) := Subsingleton.elim _ _
  have hv0 : v0 = (0 : Fin 1) := Subsingleton.elim _ _
  subst hu0 hv0
  rw [h1] at hu
  rw [h2] at hv
  have hgoal : (complexifyMatStage 2) cl11Frame2.Pp u v =
      Complex.ofReal (((1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) * e00Real u1 v1) *
        e00Real u2 v2) := by
    change Complex.ofReal ((cl11Pp1 ⊗ₖ e00Real)
        ((idxEquivBitWord 2).symm u) ((idxEquivBitWord 2).symm v)) = _
    rw [h1, h2]
    rfl
  rw [hgoal]
  change Complex.ofReal (((1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) * e00Real u1 v1) *
      e00Real u2 v2) =
    Matrix.single (fun _ : Fin 2 => false) (fun _ : Fin 2 => false) (1 : ℂ) u v
  have h100 : (1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) = 1 := Matrix.one_apply_eq (0 : Fin 1)
  rw [h100, _root_.one_mul]
  by_cases h : u = (fun _ => false) ∧ v = (fun _ => false)
  · have hsu : (((0 : Fin 1), u1), u2) = idx000 := h1 ▸ hu.mpr h.1
    have hsv : (((0 : Fin 1), v1), v2) = idx000 := h2 ▸ hv.mpr h.2
    have hu1 : u1 = 0 := congrArg (fun x => x.1.2) hsu
    have hu2 : u2 = 0 := congrArg (fun x => x.2) hsu
    have hv1 : v1 = 0 := congrArg (fun x => x.1.2) hsv
    have hv2 : v2 = 0 := congrArg (fun x => x.2) hsv
    rw [hu1, hu2, hv1, hv2, h.1, h.2]
    simp [e00Real]
  · have hneq : ¬ (u1 = 0 ∧ u2 = 0 ∧ v1 = 0 ∧ v2 = 0) := by
      rintro ⟨hu1, hu2, hv1, hv2⟩
      apply h
      refine ⟨hu.mp (by subst hu1 hu2; rfl), hv.mp (by subst hv1 hv2; rfl)⟩
    have hrhs : ¬ ((fun _ : Fin 2 => false) = u ∧ (fun _ : Fin 2 => false) = v) := by
      rintro ⟨h1', h2'⟩
      exact h ⟨h1'.symm, h2'.symm⟩
    rw [Matrix.single_apply]
    simp only [hrhs, ↓reduceIte, e00Real, Matrix.single_apply]
    split_ifs with ha hb
    · exact absurd ⟨ha.1.symm, hb.1.symm, ha.2.symm, hb.2.symm⟩ hneq
    · simp
    · simp
    · simp

lemma complexifyMatStage_Pm2 :
    complexifyMatStage 2 cl11Frame2.Pm = dcFrame2.Pm := by
  ext u v
  let idx011 : TowerMatrix.Idx 2 := (((0 : Fin 1), (1 : Fin 2)), (1 : Fin 2))
  have hu : (idxEquivBitWord 2).symm u = idx011 ↔ u = (fun _ => true) := by
    constructor <;> intro h
    · rw [← Equiv.apply_symm_apply (idxEquivBitWord 2) u, h]
      have h1 : (fun _ : Fin 2 => true) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) true) true := by
        funext i; fin_cases i <;> rfl
      rw [h1]
      apply (idxEquivBitWord 2).symm.injective
      rw [Equiv.symm_apply_apply, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
    · rw [h]
      have h1 : (fun _ : Fin 2 => true) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) true) true := by
        funext i; fin_cases i <;> rfl
      rw [h1, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
  have hv : (idxEquivBitWord 2).symm v = idx011 ↔ v = (fun _ => true) := by
    constructor <;> intro h
    · rw [← Equiv.apply_symm_apply (idxEquivBitWord 2) v, h]
      have h1 : (fun _ : Fin 2 => true) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) true) true := by
        funext i; fin_cases i <;> rfl
      rw [h1]
      apply (idxEquivBitWord 2).symm.injective
      rw [Equiv.symm_apply_apply, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
    · rw [h]
      have h1 : (fun _ : Fin 2 => true) =
          extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) true) true := by
        funext i; fin_cases i <;> rfl
      rw [h1, idxEquivBitWord_symm_extendSucc, idxEquivBitWord_symm_extendSucc]
      rfl
  rcases h1 : (idxEquivBitWord 2).symm u with ⟨⟨u0, u1⟩, u2⟩
  rcases h2 : (idxEquivBitWord 2).symm v with ⟨⟨v0, v1⟩, v2⟩
  have hu0 : u0 = (0 : Fin 1) := Subsingleton.elim _ _
  have hv0 : v0 = (0 : Fin 1) := Subsingleton.elim _ _
  subst hu0 hv0
  rw [h1] at hu
  rw [h2] at hv
  have hgoal : (complexifyMatStage 2) cl11Frame2.Pm u v =
      Complex.ofReal (((1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) * e11Real u1 v1) *
        e11Real u2 v2) := by
    change Complex.ofReal ((cl11Pm1 ⊗ₖ e11Real)
        ((idxEquivBitWord 2).symm u) ((idxEquivBitWord 2).symm v)) = _
    rw [h1, h2]
    rfl
  rw [hgoal]
  change Complex.ofReal (((1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) * e11Real u1 v1) *
      e11Real u2 v2) =
    Matrix.single (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) (1 : ℂ) u v
  have h100 : (1 : MatStage 0) (0 : Fin 1) (0 : Fin 1) = 1 := Matrix.one_apply_eq (0 : Fin 1)
  rw [h100, _root_.one_mul]
  by_cases h : u = (fun _ => true) ∧ v = (fun _ => true)
  · have hsu : (((0 : Fin 1), u1), u2) = idx011 := h1 ▸ hu.mpr h.1
    have hsv : (((0 : Fin 1), v1), v2) = idx011 := h2 ▸ hv.mpr h.2
    have hu1 : u1 = 1 := congrArg (fun x => x.1.2) hsu
    have hu2 : u2 = 1 := congrArg (fun x => x.2) hsu
    have hv1 : v1 = 1 := congrArg (fun x => x.1.2) hsv
    have hv2 : v2 = 1 := congrArg (fun x => x.2) hsv
    rw [hu1, hu2, hv1, hv2, h.1, h.2]
    simp [e11Real]
  · have hneq : ¬ (u1 = 1 ∧ u2 = 1 ∧ v1 = 1 ∧ v2 = 1) := by
      rintro ⟨hu1, hu2, hv1, hv2⟩
      apply h
      refine ⟨hu.mp (by subst hu1 hu2; rfl), hv.mp (by subst hv1 hv2; rfl)⟩
    have hrhs : ¬ ((fun _ : Fin 2 => true) = u ∧ (fun _ : Fin 2 => true) = v) := by
      rintro ⟨h1', h2'⟩
      exact h ⟨h1'.symm, h2'.symm⟩
    rw [Matrix.single_apply]
    simp only [hrhs, ↓reduceIte, e11Real, Matrix.single_apply]
    split_ifs with ha hb
    · exact absurd ⟨ha.1.symm, hb.1.symm, ha.2.symm, hb.2.symm⟩ hneq
    · simp
    · simp
    · simp

/-- Ring homomorphism embedding `Cl11TensorTowerLimit.Limit` into
`CantorDoubleCylinderColimitRing ℂ`. -/
def cl11ToDoubleCylinderLimitRingHom :
    Cl11TensorTowerLimit.Limit →+* CantorDoubleCylinderColimitRing ℂ :=
  directLimitLift Cl11TensorTowerLimit.stageBond
    (fun n => (colimitInclusion ℂ n).comp (complexifyMatStage n).toRingHom)
    (by
      intro n A
      change colimitInclusion ℂ (n + 1) (complexifyMatStage (n + 1) (stageEmbed n A)) =
        colimitInclusion ℂ n (complexifyMatStage n A)
      rw [complexifyMatStage_stageEmbed, doubleCylinderInclusion_bond])

theorem cl11ToDoubleCylinderLimitRingHom_ofStage (n : ℕ) (A : MatStage n) :
    cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage n A) =
      colimitInclusion ℂ n (complexifyMatStage n A) :=
  directLimitLift_of Cl11TensorTowerLimit.stageBond _ _ n A

theorem cl11ToDoubleCylinderLimitRingHom_injective :
    Function.Injective cl11ToDoubleCylinderLimitRingHom := by
  intro x y hxy
  induction x, y using DirectLimit.induction₂ with
  | _ n A B =>
    change cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage n A) =
      cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage n B) at hxy
    rw [cl11ToDoubleCylinderLimitRingHom_ofStage, cl11ToDoubleCylinderLimitRingHom_ofStage] at hxy
    have h1 := doubleCylinderInclusion_injective ℂ n hxy
    have h2 := complexifyMatStage_injective n h1
    rw [h2]

/-- Injective `FiveGradedHom` embedding `cl11LimitFiveGradedObj` into
`restrictScalarsFiveGraded.obj doubleCylinderLimitFiveGradedObj`. -/
def cl11ToDoubleCylinderLimitHom :
    cl11LimitFiveGradedObj ⟶
      restrictScalarsFiveGraded.obj doubleCylinderLimitFiveGradedObj :=
  let φ : cl11LimitFiveGradedObj.A →ₐ[ℝ]
      (restrictScalarsFiveGraded.obj doubleCylinderLimitFiveGradedObj).A :=
    { toRingHom := cl11ToDoubleCylinderLimitRingHom
      commutes' := fun r => by
        change cl11ToDoubleCylinderLimitRingHom
            (Cl11TensorTowerLimit.ofStage 0 (algebraMap ℝ (MatStage 0) r)) =
          algebraMap ℂ (CantorDoubleCylinderColimitRing ℂ) (r : ℂ)
        rw [cl11ToDoubleCylinderLimitRingHom_ofStage, (complexifyMatStage 0).commutes r]
        rfl }
  fiveGradedHomOfAlgHom φ (fun _ => Submodule.mem_top)
    (by
      change cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage 2 cl11Frame2.Pp) =
        colimitInclusion ℂ 2 dcFrame2.Pp
      rw [cl11ToDoubleCylinderLimitRingHom_ofStage, complexifyMatStage_Pp2])
    (by
      change cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage 2 cl11Frame2.Pm) =
        colimitInclusion ℂ 2 dcFrame2.Pm
      rw [cl11ToDoubleCylinderLimitRingHom_ofStage, complexifyMatStage_Pm2])
    rfl

theorem cl11ToDoubleCylinderLimitHom_injective :
    Function.Injective cl11ToDoubleCylinderLimitHom.toNonUnitalAlgHom :=
  cl11ToDoubleCylinderLimitRingHom_injective

end DoubleCylinderAndScalarBridge

/-! ## 4. `CAR_∞ / O_2` Embedding in `FiveGradedObj ℂ` -/

section CuntzO2FiveGraded

/-- Infinite-mode Kawamura creation generators `ePlus k` in `ComplexStarCuntzAlg Bool`. -/
def kawamuraEPlus : ℕ → ComplexStarCuntzAlg Bool
  | 0 => Sℂ false * Tℂ true
  | k + 1 => Sℂ false * kawamuraEPlus k * Tℂ false - Sℂ true * kawamuraEPlus k * Tℂ true

/-- Infinite-mode Kawamura annihilation generators `eMinus k` in `ComplexStarCuntzAlg Bool`. -/
def kawamuraEMinus : ℕ → ComplexStarCuntzAlg Bool
  | 0 => Sℂ true * Tℂ false
  | k + 1 => Sℂ false * kawamuraEMinus k * Tℂ false - Sℂ true * kawamuraEMinus k * Tℂ true

private lemma cs_mul_assoc (x y z : ComplexStarCuntzAlg Bool) :
    x * y * z = x * (y * z) := by noncomm_ring

private lemma cs_sub_mul (x y z : ComplexStarCuntzAlg Bool) :
    (x - y) * z = x * z - y * z := _root_.sub_mul x y z

private lemma cs_mul_sub (x y z : ComplexStarCuntzAlg Bool) :
    x * (y - z) = x * y - x * z := _root_.mul_sub x y z

private lemma cs_mul_add (x y z : ComplexStarCuntzAlg Bool) :
    x * (y + z) = x * y + x * z := _root_.mul_add x y z

private lemma cs_add_mul (x y z : ComplexStarCuntzAlg Bool) :
    (x + y) * z = x * z + y * z := _root_.add_mul x y z

private lemma cs_neg_mul (x y : ComplexStarCuntzAlg Bool) :
    (-x) * y = -(x * y) := _root_.neg_mul x y

private lemma cs_mul_neg (x y : ComplexStarCuntzAlg Bool) :
    x * (-y) = -(x * y) := _root_.mul_neg x y

private lemma cs_neg_neg (x : ComplexStarCuntzAlg Bool) :
    -(-x) = x := _root_.neg_neg x

private lemma cs_mul_zero (x : ComplexStarCuntzAlg Bool) :
    x * 0 = 0 := by noncomm_ring

private lemma cs_neg_zero :
    -(0 : ComplexStarCuntzAlg Bool) = 0 := by abel

private lemma cs_zero_mul (x : ComplexStarCuntzAlg Bool) :
    0 * x = 0 := by noncomm_ring

private lemma cs_mul_one (x : ComplexStarCuntzAlg Bool) :
    x * 1 = x := by noncomm_ring

private lemma cs_one_mul (x : ComplexStarCuntzAlg Bool) :
    1 * x = x := by noncomm_ring

private lemma cs_sub_zero (x : ComplexStarCuntzAlg Bool) :
    x - 0 = x := by noncomm_ring

private lemma cs_zero_sub (x : ComplexStarCuntzAlg Bool) :
    0 - x = -x := by noncomm_ring

private lemma cs_sub_neg_eq_add (x y : ComplexStarCuntzAlg Bool) :
    x - (-y) = x + y := by noncomm_ring

@[simp]
lemma star_kawamuraEPlus (k : ℕ) : star (kawamuraEPlus k) = kawamuraEMinus k := by
  induction k with
  | zero => simp [kawamuraEPlus, kawamuraEMinus, StarMul.star_mul]
  | succ k ih =>
    simp only [kawamuraEPlus, kawamuraEMinus, star_sub, StarMul.star_mul, star_Sℂ, star_Tℂ, ih,
      ← cs_mul_assoc]

@[simp]
lemma star_kawamuraEMinus (k : ℕ) : star (kawamuraEMinus k) = kawamuraEPlus k := by
  rw [← star_kawamuraEPlus, _root_.star_star]

lemma cuntz_T_mul_S (b c : Bool) :
    Tℂ (ι := Bool) b * Sℂ (ι := Bool) c = if b = c then 1 else 0 := by
  change ((1 : ℂ) ⊗ₜ[ℝ] T (R := ℝ) b) * ((1 : ℂ) ⊗ₜ[ℝ] S (R := ℝ) c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  have h11 : (1 : ℂ) * 1 = 1 := mul_one 1
  rw [h11, T_mul_S]
  by_cases h : b = c
  · simp [h]; rfl
  · simp [h]

lemma cuntz_T_mul_S_right (b c : Bool) (z : ComplexStarCuntzAlg Bool) :
    Tℂ (ι := Bool) b * (Sℂ (ι := Bool) c * z) = if b = c then z else 0 := by
  rw [← cs_mul_assoc, cuntz_T_mul_S]
  by_cases h : b = c
  · simp only [h, ↓reduceIte]; exact cs_one_mul z
  · simp only [h, ↓reduceIte]; exact cs_zero_mul z

lemma cuntz_partition_two :
    Sℂ (ι := Bool) false * Tℂ (ι := Bool) false +
      Sℂ (ι := Bool) true * Tℂ (ι := Bool) true = 1 := by
  have hp : (∑ i : Bool, S (R := ℝ) i * T (R := ℝ) i) = 1 := partition_one
  rw [Fintype.sum_bool, add_comm] at hp
  change ((1 : ℂ) ⊗ₜ[ℝ] S (R := ℝ) false) * ((1 : ℂ) ⊗ₜ[ℝ] T (R := ℝ) false) +
    ((1 : ℂ) ⊗ₜ[ℝ] S (R := ℝ) true) * ((1 : ℂ) ⊗ₜ[ℝ] T (R := ℝ) true) = _
  have h11 : (1 : ℂ) * 1 = 1 := mul_one 1
  simp only [Algebra.TensorProduct.tmul_mul_tmul, h11, ← TensorProduct.tmul_add]
  rw [hp]
  rfl

private lemma kawamura_step_mul (x y : ComplexStarCuntzAlg Bool) :
    (Sℂ false * x * Tℂ false - Sℂ true * x * Tℂ true) *
      (Sℂ false * y * Tℂ false - Sℂ true * y * Tℂ true) =
    Sℂ false * (x * y) * Tℂ false + Sℂ true * (x * y) * Tℂ true := by
  simp only [cs_sub_mul, cs_mul_sub, cs_mul_assoc, cuntz_T_mul_S_right, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, cs_mul_zero, cs_sub_zero, cs_zero_sub, cs_sub_neg_eq_add]

private lemma kawamura_e0_anticomm_step (x : ComplexStarCuntzAlg Bool) :
    kawamuraEPlus 0 * (Sℂ false * x * Tℂ false - Sℂ true * x * Tℂ true) +
      (Sℂ false * x * Tℂ false - Sℂ true * x * Tℂ true) * kawamuraEPlus 0 = 0 := by
  dsimp [kawamuraEPlus]
  simp only [cs_sub_mul, cs_mul_sub, cs_mul_assoc, cuntz_T_mul_S_right, Bool.true_eq_false,
    ↓reduceIte, cs_mul_zero, cs_zero_sub]
  abel

private lemma kawamura_e0m_anticomm_step (x : ComplexStarCuntzAlg Bool) :
    kawamuraEMinus 0 * (Sℂ false * x * Tℂ false - Sℂ true * x * Tℂ true) +
      (Sℂ false * x * Tℂ false - Sℂ true * x * Tℂ true) * kawamuraEMinus 0 = 0 := by
  dsimp [kawamuraEMinus]
  simp only [cs_sub_mul, cs_mul_sub, cs_mul_assoc, cuntz_T_mul_S_right, Bool.false_eq_true,
    ↓reduceIte, cs_mul_zero, cs_sub_zero]
  abel

/-- Full infinite-mode CAR relations for `kawamuraEPlus` and `kawamuraEMinus` in
`ComplexStarCuntzAlg Bool`. -/
theorem kawamura_car_relations :
    (∀ j k : ℕ, kawamuraEPlus j * kawamuraEPlus k + kawamuraEPlus k * kawamuraEPlus j = 0) ∧
    (∀ j k : ℕ, kawamuraEMinus j * kawamuraEMinus k + kawamuraEMinus k * kawamuraEMinus j = 0) ∧
    (∀ j k : ℕ, kawamuraEPlus j * kawamuraEMinus k + kawamuraEMinus k * kawamuraEPlus j =
      if j = k then 1 else 0) := by
  have hpp : ∀ j k : ℕ, kawamuraEPlus j * kawamuraEPlus k + kawamuraEPlus k * kawamuraEPlus j = 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      cases k with
      | zero =>
        dsimp [kawamuraEPlus]
        simp only [cs_mul_assoc, cuntz_T_mul_S_right, Bool.true_eq_false, ↓reduceIte,
          cs_mul_zero, add_zero]
      | succ k => exact kawamura_e0_anticomm_step (kawamuraEPlus k)
    | succ j ih =>
      intro k
      cases k with
      | zero =>
        rw [add_comm]
        exact kawamura_e0_anticomm_step (kawamuraEPlus j)
      | succ k =>
        dsimp [kawamuraEPlus]
        rw [kawamura_step_mul, kawamura_step_mul]
        have hih := ih k
        calc
          (Sℂ false * (kawamuraEPlus j * kawamuraEPlus k) * Tℂ false +
              Sℂ true * (kawamuraEPlus j * kawamuraEPlus k) * Tℂ true) +
            (Sℂ false * (kawamuraEPlus k * kawamuraEPlus j) * Tℂ false +
              Sℂ true * (kawamuraEPlus k * kawamuraEPlus j) * Tℂ true)
            = Sℂ false * (kawamuraEPlus j * kawamuraEPlus k +
                kawamuraEPlus k * kawamuraEPlus j) * Tℂ false +
              Sℂ true * (kawamuraEPlus j * kawamuraEPlus k +
                kawamuraEPlus k * kawamuraEPlus j) * Tℂ true := by
              simp only [cs_mul_add, cs_add_mul, cs_mul_assoc]; abel
          _ = 0 := by rw [hih]; simp
  have hmm : ∀ j k : ℕ, kawamuraEMinus j * kawamuraEMinus k +
      kawamuraEMinus k * kawamuraEMinus j = 0 := by
    intro j k
    have h1 := congrArg star (hpp k j)
    simpa [StarAddMonoid.star_add, StarMul.star_mul] using h1
  have hpm : ∀ j k : ℕ, kawamuraEPlus j * kawamuraEMinus k +
      kawamuraEMinus k * kawamuraEPlus j = if j = k then 1 else 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      cases k with
      | zero =>
        simp only [ite_true]
        dsimp [kawamuraEPlus, kawamuraEMinus]
        simp only [cs_mul_assoc, cuntz_T_mul_S_right, ↓reduceIte]
        exact cuntz_partition_two
      | succ k =>
        simp only [Nat.zero_ne_add_one, ite_false]
        exact kawamura_e0_anticomm_step (kawamuraEMinus k)
    | succ j ih =>
      intro k
      cases k with
      | zero =>
        simp only [Nat.add_one_ne_zero, ite_false]
        rw [add_comm]
        exact kawamura_e0m_anticomm_step (kawamuraEPlus j)
      | succ k =>
        dsimp [kawamuraEPlus, kawamuraEMinus]
        rw [kawamura_step_mul, kawamura_step_mul]
        have hih := ih k
        calc
          (Sℂ false * (kawamuraEPlus j * kawamuraEMinus k) * Tℂ false +
              Sℂ true * (kawamuraEPlus j * kawamuraEMinus k) * Tℂ true) +
            (Sℂ false * (kawamuraEMinus k * kawamuraEPlus j) * Tℂ false +
              Sℂ true * (kawamuraEMinus k * kawamuraEPlus j) * Tℂ true)
            = Sℂ false * (kawamuraEPlus j * kawamuraEMinus k +
                kawamuraEMinus k * kawamuraEPlus j) * Tℂ false +
              Sℂ true * (kawamuraEPlus j * kawamuraEMinus k +
                kawamuraEMinus k * kawamuraEPlus j) * Tℂ true := by
              simp only [cs_mul_add, cs_add_mul, cs_mul_assoc]; abel
          _ = Sℂ false * (if j = k then (1 : ComplexStarCuntzAlg Bool) else 0) * Tℂ false +
              Sℂ true * (if j = k then (1 : ComplexStarCuntzAlg Bool) else 0) * Tℂ true := by
            rw [hih]
          _ = if j + 1 = k + 1 then 1 else 0 := by
            by_cases hjk : j = k
            · subst hjk
              simp only [ite_true, cs_mul_one]
              exact cuntz_partition_two
            · simp [hjk]
  exact ⟨hpp, hmm, hpm⟩

/-- Positive 2-mode Kawamura projector `P₊ = e⁺₀ e⁻₀ e⁺₁ e⁻₁ = S₀ S₀ T₀ T₀`. -/
def cuntzO2Pp : ComplexStarCuntzAlg Bool :=
  kawamuraEPlus 0 * kawamuraEMinus 0 * kawamuraEPlus 1 * kawamuraEMinus 1

/-- Negative 2-mode Kawamura projector `P₋ = e⁻₀ e⁺₀ e⁻₁ e⁺₁ = S₁ S₁ T₁ T₁`. -/
def cuntzO2Pm : ComplexStarCuntzAlg Bool :=
  kawamuraEMinus 0 * kawamuraEPlus 0 * kawamuraEMinus 1 * kawamuraEPlus 1

lemma cuntzO2Pp_eq_word :
    cuntzO2Pp = Sℂ false * Sℂ false * Tℂ false * Tℂ false := by
  dsimp [cuntzO2Pp, kawamuraEPlus, kawamuraEMinus]
  simp only [cs_mul_sub, cs_mul_assoc, cuntz_T_mul_S_right, Bool.false_eq_true, ↓reduceIte,
    cs_mul_zero, cs_sub_zero]

lemma cuntzO2Pm_eq_word :
    cuntzO2Pm = Sℂ true * Sℂ true * Tℂ true * Tℂ true := by
  dsimp [cuntzO2Pm, kawamuraEPlus, kawamuraEMinus]
  simp only [cs_mul_sub, cs_neg_mul, cs_mul_assoc, cuntz_T_mul_S_right, Bool.true_eq_false,
    ↓reduceIte, cs_mul_zero, cs_neg_zero, cs_zero_sub, cs_neg_neg]

/-- `SplitPeirceFrame` on `ComplexStarCuntzAlg Bool` from the 2-mode Kawamura CAR projectors. -/
def cuntzO2Frame : SplitPeirceFrame (ComplexStarCuntzAlg Bool) where
  Pp := cuntzO2Pp
  Pm := cuntzO2Pm
  hpp := by
    rw [cuntzO2Pp_eq_word]
    simp only [cs_mul_assoc, cuntz_T_mul_S_right, ↓reduceIte]
  hmm := by
    rw [cuntzO2Pm_eq_word]
    simp only [cs_mul_assoc, cuntz_T_mul_S_right, ↓reduceIte]
  hpm := by
    rw [cuntzO2Pp_eq_word, cuntzO2Pm_eq_word]
    simp only [cs_mul_assoc, cuntz_T_mul_S_right, Bool.false_eq_true, ↓reduceIte, cs_mul_zero]
  hmp := by
    rw [cuntzO2Pp_eq_word, cuntzO2Pm_eq_word]
    simp only [cs_mul_assoc, cuntz_T_mul_S_right, Bool.true_eq_false, ↓reduceIte, cs_mul_zero]

/-- `ComplexStarCuntzAlg Bool` (`CAR_∞ / O_2`) as an object in `FiveGradedObj ℂ`. -/
@[reducible]
def cuntzO2FiveGradedObj : FiveGradedObj.{0, 0} ℂ where
  A := ComplexStarCuntzAlg Bool
  frame := cuntzO2Frame
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Word isometry `S_u` in `ComplexStarCuntzAlg Bool` for `u : BitWord n`. -/
def cuntzWordS : (n : ℕ) → BitWord n → ComplexStarCuntzAlg Bool
  | 0, _ => 1
  | n + 1, w => cuntzWordS n (prefixSucc n w) * Sℂ (w ⟨n, Nat.lt_succ_self n⟩)

/-- Word coisometry `S_v^*` in `ComplexStarCuntzAlg Bool` for `v : BitWord n`. -/
def cuntzWordT : (n : ℕ) → BitWord n → ComplexStarCuntzAlg Bool
  | 0, _ => 1
  | n + 1, v => Tℂ (v ⟨n, Nat.lt_succ_self n⟩) * cuntzWordT n (prefixSucc n v)

/-- Matrix-unit partial isometry `S_u S_v^*` in `ComplexStarCuntzAlg Bool`. -/
def cuntzUnit (n : ℕ) (u v : BitWord n) : ComplexStarCuntzAlg Bool :=
  cuntzWordS n u * cuntzWordT n v

@[simp]
lemma cuntzWordS_extendSucc (n : ℕ) (u : BitWord n) (b : Bool) :
    cuntzWordS (n + 1) (extendSucc n u b) = cuntzWordS n u * Sℂ b := by
  dsimp [cuntzWordS]
  have hp : prefixSucc n (extendSucc n u b) = u := by
    funext i; exact congrFun (prefixSucc_extendSucc n u b) i
  have hl : (extendSucc n u b) ⟨n, Nat.lt_succ_self n⟩ = b := by
    dsimp [extendSucc]; split_ifs with h <;> first | omega | rfl
  rw [hp, hl]

@[simp]
lemma cuntzWordT_extendSucc (n : ℕ) (v : BitWord n) (b : Bool) :
    cuntzWordT (n + 1) (extendSucc n v b) = Tℂ b * cuntzWordT n v := by
  dsimp [cuntzWordT]
  have hp : prefixSucc n (extendSucc n v b) = v := by
    funext i; exact congrFun (prefixSucc_extendSucc n v b) i
  have hl : (extendSucc n v b) ⟨n, Nat.lt_succ_self n⟩ = b := by
    dsimp [extendSucc]; split_ifs with h <;> first | omega | rfl
  rw [hp, hl]

lemma cuntzWordT_mul_cuntzWordS (n : ℕ) (v w : BitWord n) :
    cuntzWordT n v * cuntzWordS n w = if v = w then 1 else 0 := by
  induction n with
  | zero =>
    have hvw : v = w := by funext i; exact Fin.elim0 i
    subst hvw
    simp [cuntzWordT, cuntzWordS]
  | succ n ih =>
    dsimp [cuntzWordT, cuntzWordS]
    calc
      (Tℂ (v ⟨n, Nat.lt_succ_self n⟩) * cuntzWordT n (prefixSucc n v)) *
          (cuntzWordS n (prefixSucc n w) * Sℂ (w ⟨n, Nat.lt_succ_self n⟩))
        = Tℂ (v ⟨n, Nat.lt_succ_self n⟩) *
            ((cuntzWordT n (prefixSucc n v) * cuntzWordS n (prefixSucc n w)) *
            Sℂ (w ⟨n, Nat.lt_succ_self n⟩)) := by simp only [cs_mul_assoc]
      _ = if v = w then 1 else 0 := by
        rw [ih (prefixSucc n v) (prefixSucc n w)]
        by_cases hpref : prefixSucc n v = prefixSucc n w
        · simp only [hpref, ↓reduceIte, cs_one_mul]
          rw [cuntz_T_mul_S]
          have hiff : (v ⟨n, Nat.lt_succ_self n⟩ = w ⟨n, Nat.lt_succ_self n⟩) ↔ (v = w) := by
            constructor
            · intro hlast
              apply (bitWordSuccEquiv n).injective
              exact Prod.ext hpref hlast
            · intro hvw; rw [hvw]
          by_cases hlast : v ⟨n, Nat.lt_succ_self n⟩ = w ⟨n, Nat.lt_succ_self n⟩
          · simp [hiff.mp hlast]
          · simp [mt hiff.mpr hlast, hlast]
        · have hne : v ≠ w := fun hvw => hpref (by rw [hvw])
          simp [hpref, hne]

lemma cuntzUnit_mul (n : ℕ) (u v w z : BitWord n) :
    cuntzUnit n u v * cuntzUnit n w z = if v = w then cuntzUnit n u z else 0 := by
  dsimp [cuntzUnit]
  calc
    (cuntzWordS n u * cuntzWordT n v) * (cuntzWordS n w * cuntzWordT n z)
      = cuntzWordS n u * ((cuntzWordT n v * cuntzWordS n w) * cuntzWordT n z) := by
        simp only [cs_mul_assoc]
    _ = if v = w then cuntzWordS n u * cuntzWordT n z else 0 := by
      rw [cuntzWordT_mul_cuntzWordS]
      by_cases h : v = w <;> simp [h]

lemma cuntzUnit_subdivide (n : ℕ) (u v : BitWord n) :
    cuntzUnit (n + 1) (extendSucc n u false) (extendSucc n v false) +
      cuntzUnit (n + 1) (extendSucc n u true) (extendSucc n v true) =
    cuntzUnit n u v := by
  dsimp [cuntzUnit]
  rw [cuntzWordS_extendSucc, cuntzWordT_extendSucc,
    cuntzWordS_extendSucc, cuntzWordT_extendSucc]
  calc
    (cuntzWordS n u * Sℂ false) * (Tℂ false * cuntzWordT n v) +
        (cuntzWordS n u * Sℂ true) * (Tℂ true * cuntzWordT n v)
      = cuntzWordS n u * ((Sℂ false * Tℂ false + Sℂ true * Tℂ true) * cuntzWordT n v) := by
        simp only [cs_mul_add, cs_add_mul, cs_mul_assoc]
    _ = cuntzWordS n u * cuntzWordT n v := by
      rw [cuntz_partition_two, cs_one_mul]

lemma cuntzUnit_sum_diag (n : ℕ) : (∑ u : BitWord n, cuntzUnit n u u) = 1 := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
    · simp [cuntzUnit, cuntzWordS, cuntzWordT]
    · intro u _ hu
      exact absurd (Subsingleton.elim u (fun i => Fin.elim0 i)) hu
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    rw [bitword_sum_last_split n (fun u => cuntzUnit (n + 1) u u)]
    have hswap : ∀ u : BitWord n,
        cuntzUnit (n + 1) (extendSucc n u true) (extendSucc n u true) +
          cuntzUnit (n + 1) (extendSucc n u false) (extendSucc n u false) =
        cuntzUnit n u u := fun u => by
      rw [add_comm, cuntzUnit_subdivide]
    simp_rw [hswap]
    exact ih

/-- Stagewise `ℂ`-algebra homomorphism `DoubleCylinderStage ℂ n →ₐ[ℂ] ComplexStarCuntzAlg Bool`
sending `E_{u, v}` to `S_u S_v^*`. -/
def cuntzStageAlgHom (n : ℕ) :
    DoubleCylinderStage ℂ n →ₐ[ℂ] ComplexStarCuntzAlg Bool where
  toFun M := ∑ u : BitWord n, ∑ v : BitWord n, M u v • cuntzUnit n u v
  map_one' := by
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact cuntzUnit_sum_diag n
  map_mul' M N := by
    symm
    calc
      (∑ u : BitWord n, ∑ v : BitWord n, M u v • cuntzUnit n u v) *
          (∑ w : BitWord n, ∑ z : BitWord n, N w z • cuntzUnit n w z)
        = ∑ u : BitWord n, ∑ v : BitWord n, ∑ w : BitWord n, ∑ z : BitWord n,
            (M u v * N w z) • (cuntzUnit n u v * cuntzUnit n w z) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ u : BitWord n, ∑ v : BitWord n, ∑ w : BitWord n, ∑ z : BitWord n,
            (if v = w then (M u v * N v z) • cuntzUnit n u z else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
          rw [cuntzUnit_mul]
          by_cases h : v = w
          · subst h; simp
          · simp [h]
      _ = ∑ u : BitWord n, ∑ v : BitWord n, ∑ z : BitWord n, ∑ w : BitWord n,
            (if v = w then (M u v * N v z) • cuntzUnit n u z else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ u : BitWord n, ∑ v : BitWord n, ∑ z : BitWord n,
            (M u v * N v z) • cuntzUnit n u z := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun z _ => ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ u : BitWord n, ∑ z : BitWord n, ∑ v : BitWord n,
            (M u v * N v z) • cuntzUnit n u z := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : BitWord n, ∑ z : BitWord n, (M * N) u z • cuntzUnit n u z := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
          have hmul : (M * N) u z = ∑ v : BitWord n, M u v * N v z := Matrix.mul_apply
          rw [hmul, Finset.sum_smul]
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, _root_.mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.smul_sum, cuntzUnit_sum_diag]

private lemma doubleCylinderBond_extendSucc (n : ℕ) (M : DoubleCylinderStage ℂ n)
    (u v : BitWord n) (b c : Bool) :
    doubleCylinderBond ℂ n M (extendSucc n u b) (extendSucc n v c) =
      if b = c then M u v else 0 :=
  doubleCylinderBondFun_extendSucc ℂ n M u v b c

lemma cuntzStageAlgHom_compat (n : ℕ) (M : DoubleCylinderStage ℂ n) :
    cuntzStageAlgHom (n + 1) (doubleCylinderBond ℂ n M) = cuntzStageAlgHom n M := by
  change ∑ u : BitWord (n + 1), ∑ v : BitWord (n + 1),
      doubleCylinderBond ℂ n M u v • cuntzUnit (n + 1) u v =
    ∑ u : BitWord n, ∑ v : BitWord n, M u v • cuntzUnit n u v
  rw [bitword_sum_last_split]
  simp_rw [bitword_sum_last_split, Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [doubleCylinderBond_extendSucc n M u v true true,
    doubleCylinderBond_extendSucc n M u v true false,
    doubleCylinderBond_extendSucc n M u v false true,
    doubleCylinderBond_extendSucc n M u v false false]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_smul, add_zero, zero_add,
    ← smul_add]
  rw [add_comm (cuntzUnit (n + 1) _ _), cuntzUnit_subdivide]

lemma cuntzStageAlgHom_dcPp2 :
    cuntzStageAlgHom 2 dcPp2 = cuntzO2Frame.Pp := by
  let w0 : BitWord 2 := fun _ => false
  change ∑ u : BitWord 2, ∑ v : BitWord 2,
      Matrix.single w0 w0 (1 : ℂ) u v • cuntzUnit 2 u v = cuntzO2Pp
  rw [Finset.sum_eq_single w0]
  · rw [Finset.sum_eq_single w0]
    · simp only [Matrix.single_apply, true_and, ↓reduceIte, one_smul]
      rw [cuntzO2Pp_eq_word]
      have h0 : w0 = extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) false) false := by
        funext i; fin_cases i <;> rfl
      rw [h0]
      dsimp [cuntzUnit]
      rw [cuntzWordS_extendSucc, cuntzWordS_extendSucc, cuntzWordT_extendSucc, cuntzWordT_extendSucc]
      simp only [cuntzWordS, cuntzWordT, cs_one_mul, cs_mul_one, ← cs_mul_assoc]
    · intro v _ hv
      simp [hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cuntzStageAlgHom_dcPm2 :
    cuntzStageAlgHom 2 dcPm2 = cuntzO2Frame.Pm := by
  let w1 : BitWord 2 := fun _ => true
  change ∑ u : BitWord 2, ∑ v : BitWord 2,
      Matrix.single w1 w1 (1 : ℂ) u v • cuntzUnit 2 u v = cuntzO2Pm
  rw [Finset.sum_eq_single w1]
  · rw [Finset.sum_eq_single w1]
    · simp only [Matrix.single_apply, true_and, ↓reduceIte, one_smul]
      rw [cuntzO2Pm_eq_word]
      have h1 : w1 = extendSucc 1 (extendSucc 0 (fun i => Fin.elim0 i) true) true := by
        funext i; fin_cases i <;> rfl
      rw [h1]
      dsimp [cuntzUnit]
      rw [cuntzWordS_extendSucc, cuntzWordS_extendSucc, cuntzWordT_extendSucc, cuntzWordT_extendSucc]
      simp only [cuntzWordS, cuntzWordT, cs_one_mul, cs_mul_one, ← cs_mul_assoc]
    · intro v _ hv
      simp [hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cuntzStageAlgHom_stageFrame_Pp (n : ℕ) :
    cuntzStageAlgHom (n + 2) (doubleCylinderStageFrame n).Pp = cuntzO2Frame.Pp := by
  induction n with
  | zero => exact cuntzStageAlgHom_dcPp2
  | succ n ih =>
    change cuntzStageAlgHom (n + 3) (doubleCylinderBond ℂ (n + 2) (doubleCylinderStageFrame n).Pp) = _
    rw [cuntzStageAlgHom_compat]
    exact ih

lemma cuntzStageAlgHom_stageFrame_Pm (n : ℕ) :
    cuntzStageAlgHom (n + 2) (doubleCylinderStageFrame n).Pm = cuntzO2Frame.Pm := by
  induction n with
  | zero => exact cuntzStageAlgHom_dcPm2
  | succ n ih =>
    change cuntzStageAlgHom (n + 3) (doubleCylinderBond ℂ (n + 2) (doubleCylinderStageFrame n).Pm) = _
    rw [cuntzStageAlgHom_compat]
    exact ih

/-- Stagewise `FiveGradedHom` from `doubleCylinderStageObj n` into `cuntzO2FiveGradedObj`. -/
def doubleCylinderStageToCuntzHom (n : ℕ) :
    doubleCylinderStageObj n ⟶ cuntzO2FiveGradedObj :=
  fiveGradedHomOfAlgHom (cuntzStageAlgHom (n + 2))
    (fun _ => Submodule.mem_top)
    (cuntzStageAlgHom_stageFrame_Pp n)
    (cuntzStageAlgHom_stageFrame_Pm n)
    rfl

/-- Cocone over `doubleCylinderFiveGradedDiagram` with vertex `cuntzO2FiveGradedObj`. -/
def doubleCylinderToCuntzCocone : Cocone doubleCylinderFiveGradedDiagram where
  pt := cuntzO2FiveGradedObj
  ι :=
    { app := doubleCylinderStageToCuntzHom
      naturality := by
        intro m n f
        apply FiveGradedHom.ext
        ext x
        have hdm := congrArg (fun φ : (doubleCylinderFiveGradedDiagram.obj m).A →ₙₐ[ℂ]
            (doubleCylinderFiveGradedDiagram.obj n).A => φ x)
          (dcDiagram_map_toNonUnitalAlgHom m n (leOfHom f))
        change cuntzStageAlgHom (n + 2)
            ((doubleCylinderFiveGradedDiagram.map (homOfLE (leOfHom f))).toNonUnitalAlgHom x) =
          cuntzStageAlgHom (m + 2) x
        erw [hdm]
        clear hdm
        refine Nat.le_induction (m := m)
          (motive := fun t ht =>
            cuntzStageAlgHom (t + 2) (seqBondAlg dcBond m t ht x) =
            cuntzStageAlgHom (m + 2) x)
          ?base ?succ n (leOfHom f)
        · simp [seqBondAlg_refl]
        · intro t hmt ih
          rw [seqBondAlg_succ dcBond m t hmt, AlgHom.comp_apply]
          change cuntzStageAlgHom (t + 3)
            (doubleCylinderBond ℂ (t + 2) (seqBondAlg dcBond m t hmt x)) = _
          erw [cuntzStageAlgHom_compat]
          exact ih }

/-- Unique `FiveGradedHom` factoring the finite double-cylinder/CAR tower through
`doubleCylinderLimitFiveGradedObj ⟶ cuntzO2FiveGradedObj` via `IsColimit.desc`. -/
def doubleCylinderLimitToCuntzHom :
    doubleCylinderLimitFiveGradedObj ⟶ cuntzO2FiveGradedObj :=
  doubleCylinderLimitIsColimit.desc doubleCylinderToCuntzCocone

theorem doubleCylinderLimitToCuntzHom_fac (n : ℕ) :
    doubleCylinderLimitCocone.ι.app n ≫ doubleCylinderLimitToCuntzHom =
      doubleCylinderStageToCuntzHom n :=
  doubleCylinderLimitIsColimit.fac doubleCylinderToCuntzCocone n

theorem doubleCylinderLimitToCuntzHom_unique
    (g : doubleCylinderLimitFiveGradedObj ⟶ cuntzO2FiveGradedObj)
    (hg : ∀ n, doubleCylinderLimitCocone.ι.app n ≫ g = doubleCylinderStageToCuntzHom n) :
    g = doubleCylinderLimitToCuntzHom :=
  doubleCylinderLimitIsColimit.uniq doubleCylinderToCuntzCocone g hg

end CuntzO2FiveGraded

/-! ## 5. Fin-to-∞ Stabilization Functors, `B_∞`, and `N=2` Unification -/

section StabilizationUnification

/-- Functor `ℕ ⥤ Arrow (FiveGradedObj R)` mapping each finite stage `n` to the
cocone leg `D.obj n ⟶ c.pt`. -/
def finToInfFiveGradedConeFunctor {R : Type uR} [CommRing R]
    (D : ℕ ⥤ FiveGradedObj.{uR, uA} R) (c : Cocone D) :
    ℕ ⥤ Arrow (FiveGradedObj.{uR, uA} R) where
  obj n := Arrow.mk (c.ι.app n)
  map {m n} f := Arrow.homMk' (D.map f) (𝟙 c.pt) (by
    dsimp
    rw [Category.comp_id]
    exact c.w f)
  map_id n := by
    apply Arrow.hom_ext
    · exact D.map_id n
    · rfl
  map_comp f g := by
    apply Arrow.hom_ext
    · exact D.map_comp f g
    · simp

/-- Functor `ℕ ⥤ Arrow GrpCat` mapping each finite braid stage `B_{n+1}` to the
stabilization morphism `B_{n+1} ⟶ B_∞` factoring through `braidGroupColimitIsoInfinite`. -/
def braidStageToInfFunctor : ℕ ⥤ Arrow GrpCat where
  obj n := Arrow.mk ((GrpCat.FilteredColimits.colimitCocone braidGroupDiagram).ι.app n ≫
    braidGroupColimitIsoInfinite.hom)
  map {m n} f := Arrow.homMk' (braidGroupDiagram.map f) (𝟙 (GrpCat.of braid_group_inf)) (by
    dsimp
    rw [Category.comp_id]
    erw [← Category.assoc, (GrpCat.FilteredColimits.colimitCocone braidGroupDiagram).w f])
  map_id n := by
    apply Arrow.hom_ext
    · exact braidGroupDiagram.map_id n
    · rfl
  map_comp f g := by
    apply Arrow.hom_ext
    · exact braidGroupDiagram.map_comp f g
    · simp

/-- The arrow of `braidStageToInfFunctor.obj n` agrees with the canonical
`finiteToInfiniteGroupHom n : B_{n+1} → B_∞`. -/
theorem braidStageToInfFunctor_obj_hom (n : ℕ) :
    (braidStageToInfFunctor.obj n).hom = GrpCat.ofHom (finiteToInfiniteGroupHom n) := by
  change (GrpCat.FilteredColimits.colimitCocone braidGroupDiagram).ι.app n ≫
      groupFromColimit = GrpCat.ofHom (finiteToInfiniteGroupHom n)
  exact groupFromColimit_ι n

/-- On Artin generators, `braidStageToInfFunctor` stabilizes `σ_i` to `σ_∞(i)`. -/
theorem braidStageToInfFunctor_sigma_stabilizes (n : ℕ) (i : Fin n) :
    (braidStageToInfFunctor.obj n).hom (σ' n i) = σi i.1 := by
  rw [braidStageToInfFunctor_obj_hom]
  exact finiteToInfiniteGroupHom_sigma n i

/-- Compatibility of the `ℝ`/`ℂ` scalar bridge on finite-stage `MatStage (n + 2)` elements:
mapping through `cl11LimitCocone` then `cl11ToDoubleCylinderLimitHom` then
`restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom` agrees with
complexifying, injecting into `DoubleCylinderStage ℂ (n + 2)`, and evaluating
`doubleCylinderStageToCuntzHom n`. -/
theorem cl11_to_cuntz_stage_factorization (n : ℕ) (X : MatStage (n + 2)) :
    (restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom).toNonUnitalAlgHom
        (cl11ToDoubleCylinderLimitHom.toNonUnitalAlgHom
          (((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n).hom.toNonUnitalAlgHom
            X)) =
      (doubleCylinderStageToCuntzHom n).toNonUnitalAlgHom (complexifyMatStage (n + 2) X) := by
  dsimp [finToInfFiveGradedConeFunctor]
  change doubleCylinderLimitToCuntzHom.toNonUnitalAlgHom
      (cl11ToDoubleCylinderLimitRingHom (Cl11TensorTowerLimit.ofStage (n + 2) X)) =
    cuntzStageAlgHom (n + 2) (complexifyMatStage (n + 2) X)
  rw [cl11ToDoubleCylinderLimitRingHom_ofStage]
  have hfac := congrArg
    (fun (g : doubleCylinderStageObj n ⟶ cuntzO2FiveGradedObj) =>
      g.toNonUnitalAlgHom (complexifyMatStage (n + 2) X))
    (doubleCylinderLimitToCuntzHom_fac n)
  exact hfac

/-- Unification of `FiniteInfiniteModeBridge.finite_iterate_n2_closure_structural_plus_central`
with the `Cl(1,1)^{⊗N} → DoubleCylinder → CAR_∞/O_2` 5-graded colimit chain:
any finite-stage `N=2` closure `anticommutator Q R_op = H + Z` stabilized by `k` iterates
of a stage endomorphism `φ` lifts compatibly along `finToInfFiveGradedConeFunctor`,
`cl11ToDoubleCylinderLimitHom`, and `doubleCylinderLimitToCuntzHom`. -/
theorem finite_iterate_n2_closure_colimit_unification
    (n k : ℕ) (φ : MatStage (n + 2) →+* MatStage (n + 2))
    (Q R_op H Z : MatStage (n + 2))
    (hQR : anticommutator Q R_op = H + Z) :
    let fn := ((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n).hom
    let bridge := fn ≫ cl11ToDoubleCylinderLimitHom ≫
      restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom
    anticommutator
        (bridge.toNonUnitalAlgHom (iterateEnd φ k Q))
        (bridge.toNonUnitalAlgHom (iterateEnd φ k R_op)) =
      bridge.toNonUnitalAlgHom (iterateEnd φ k H) +
        bridge.toNonUnitalAlgHom (iterateEnd φ k Z) := by
  intro fn bridge
  have hfin := finite_iterate_n2_closure_structural_plus_central φ k Q R_op H Z hQR
  let F : MatStage (n + 2) →ₙₐ[ℝ] ComplexStarCuntzAlg Bool := bridge.toNonUnitalAlgHom
  have hmap : F (iterateEnd φ k Q * iterateEnd φ k R_op +
      iterateEnd φ k R_op * iterateEnd φ k Q) =
    F (iterateEnd φ k H + iterateEnd φ k Z) := congrArg F hfin
  unfold anticommutator
  change F (iterateEnd φ k Q) * F (iterateEnd φ k R_op) +
      F (iterateEnd φ k R_op) * F (iterateEnd φ k Q) =
    F (iterateEnd φ k H) + F (iterateEnd φ k Z)
  rw [F.map_add, F.map_mul, F.map_mul, F.map_add] at hmap
  exact hmap

/-- Non-commutativity witness inside `cuntzO2FiveGradedObj.A` (`ComplexStarCuntzAlg Bool`). -/
theorem cuntzO2FiveGradedObj_noncommutative :
    ∃ a b : cuntzO2FiveGradedObj.A, a * b ≠ b * a := by
  refine ⟨kawamuraEPlus 0, kawamuraEMinus 0, ?_⟩
  intro hcomm
  have hcar := (kawamura_car_relations.2.2 0 0)
  simp only [ite_true] at hcar
  have hsq : (kawamuraEPlus 0 * kawamuraEMinus 0) +
      (kawamuraEPlus 0 * kawamuraEMinus 0) = 1 := by
    rw [← hcomm] at hcar
    exact hcar
  have hidem : (kawamuraEPlus 0 * kawamuraEMinus 0) *
      (kawamuraEPlus 0 * kawamuraEMinus 0) = kawamuraEPlus 0 * kawamuraEMinus 0 := by
    dsimp [kawamuraEPlus, kawamuraEMinus]
    simp only [cs_mul_assoc, cuntz_T_mul_S_right, ↓reduceIte]
  have hp_eq : (kawamuraEPlus 0 * kawamuraEMinus 0) = 0 := by
    have hmul := congrArg (fun x => x * (kawamuraEPlus 0 * kawamuraEMinus 0)) hsq
    rw [cs_add_mul, hidem, cs_one_mul] at hmul
    exact add_eq_left.mp hmul
  rw [hp_eq, add_zero] at hsq
  have h10 : (1 : ComplexStarCuntzAlg Bool) ≠ 0 := by
    intro h10
    let realHlpLift : CuntzAlg ℝ Bool →ₐ[ℝ] (H_lp ℝ →L[ℝ] H_lp ℝ) :=
      InfoGeometry.Topology.AlgebraicCuntzQuotient.lift (R := ℝ)
        cuntzBranchCLM
        cuntzPullbackCLM
        (fun b c => by
          change (cuntzPullbackCLM b).comp (cuntzBranchCLM c) = _
          rw [cuntzPullbackCLM_comp_cuntzBranchCLM]
          by_cases hbc : b = c <;> simp [hbc]; rfl)
        (by
          rw [Fintype.sum_bool, add_comm]
          exact cuntz_o2_partition_of_unity)
    let bilin : ℂ →ₗ[ℝ] CuntzAlg ℝ Bool →ₗ[ℝ] (H_lp ℝ →L[ℝ] H_lp ℝ) :=
      { toFun := fun z => z.re • realHlpLift.toLinearMap
        map_add' := fun z w => by
          apply LinearMap.ext
          intro a
          simp [Complex.add_re, add_smul]
        map_smul' := fun r z => by
          apply LinearMap.ext
          intro a
          simp [Complex.real_smul, mul_smul] }
    let evalMap : ComplexStarCuntzAlg Bool →ₗ[ℝ] (H_lp ℝ →L[ℝ] H_lp ℝ) :=
      TensorProduct.lift bilin
    have heval1 : evalMap (1 : ComplexStarCuntzAlg Bool) = ContinuousLinearMap.id ℝ (H_lp ℝ) := by
      change evalMap ((1 : ℂ) ⊗ₜ[ℝ] (1 : CuntzAlg ℝ Bool)) = _
      simp [evalMap, bilin]
      rfl
    have heval_eq : ContinuousLinearMap.id ℝ (H_lp ℝ) = 0 := by
      rw [← heval1, h10, map_zero]
    classical
    let b0 : Topology.BinaryCantorBoundary := fun _ => OperatorAlgebra.ErlangenNet.BinarySector.plus
    let e0 : Krein.DoubledSpace ℝ := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
    let v0 : H_lp ℝ := lp.single 2 b0 e0
    have hv0 := congrArg (fun f : H_lp ℝ →L[ℝ] H_lp ℝ =>
      ((f v0) b0).ofLp.1) heval_eq
    have hv1 : ((ContinuousLinearMap.id ℝ (H_lp ℝ) v0) b0).ofLp.1 = (1 : ℝ) := by
      simp [v0, e0]
    have hv2 : (((0 : H_lp ℝ →L[ℝ] H_lp ℝ) v0) b0).ofLp.1 = (0 : ℝ) := rfl
    rw [hv1, hv2] at hv0
    exact one_ne_zero hv0
  exact h10 hsq.symm

/-- Non-commutativity witness inside `doubleCylinderLimitFiveGradedObj.A` (Trap T16). -/
theorem doubleCylinderLimitFiveGradedObj_noncommutative :
    ∃ a b : doubleCylinderLimitFiveGradedObj.A, a * b ≠ b * a :=
  colimitRing_noncommutative ℂ

/-- Model non-degeneracy witness packet for `FiveGradedColimitContinuumFunctor` (Trap T17). -/
structure ColimitContinuumWitnessPacket where
  cl11Obj : FiveGradedObj.{0, 0} ℝ
  dcObj : FiveGradedObj.{0, 0} ℂ
  cuntzObj : FiveGradedObj.{0, 0} ℂ

instance : Inhabited ColimitContinuumWitnessPacket where
  default :=
    { cl11Obj := cl11LimitFiveGradedObj
      dcObj := doubleCylinderLimitFiveGradedObj
      cuntzObj := cuntzO2FiveGradedObj }

end StabilizationUnification

end InfoGeometry.Categorical.FiveGradedColimitContinuumFunctor
